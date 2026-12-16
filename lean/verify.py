#!/usr/bin/env python3
"""Clean, local verification with the stock Lean binary. No Lake or downloads."""

from hashlib import sha256
from pathlib import Path
import os
import re
import shlex
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
F = Path(os.environ["FORMAL_CONJECTURES_DIR"]).expanduser().resolve()
LEAN = shutil.which(os.environ.get("LEAN_BIN", "lean"))
if not LEAN:
    raise SystemExit("Set LEAN_BIN to the stock Lean 4.33.1 executable.")
LIBS = sorted(p for p in (F / ".lake/packages").glob("*/.lake/build/lib/lean") if p.is_dir())
BUILD = Path("build")
OUT = BUILD / "olean"
OFFICIAL = "FormalConjecturesForMathlib.Combinatorics.SimpleGraph."
RAMSEY = OFFICIAL + "Ramsey"
EDGE = OFFICIAL + "EdgeColouring"
AUDIT = "AuditR3P11"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TYPES = {
    "R3P11Main.r3_p11_lower_bound_20":
        ": 20 < SimpleGraph.multicolourRamsey (SimpleGraph.pathGraph 11) 3",
    "R3P11Main.r3_p11_upper_bound_21":
        ": SimpleGraph.multicolourRamsey (SimpleGraph.pathGraph 11) 3 ≤ 21",
    "R3P11Main.r3_p11_eq_21":
        ": SimpleGraph.multicolourRamsey (SimpleGraph.pathGraph 11) 3 = 21",
    "referee_raw_r3_p11_upper_bound":
        "(c : Fin 21 → Fin 21 → Fin 3) : (∀ (x y : Fin 21), c x y = c y x) → "
        "∃ (k : Fin 3) (f : Fin 11 → Fin 21), Function.Injective f ∧ "
        "∀ (i : Fin 10), c (f (Fin.castSucc i)) (f (Fin.succ i)) = k",
    "referee_raw_r3_p11_lower_bound":
        ": ∃ (c : Fin 20 → Fin 20 → Fin 3), (∀ (x y : Fin 20), c x y = c y x) ∧ "
        "¬∃ (k : Fin 3) (f : Fin 11 → Fin 20), Function.Injective f ∧ "
        "∀ (i : Fin 10), c (f (Fin.castSucc i)) (f (Fin.succ i)) = k",
}
BANNED = re.compile(
    r"\b(?:sorry|sorryAx|admit|axiom|postulate|native_decide|nativeDecide|unsafe|extern|"
    r"implemented_by|ofReduce\w*|trustCompiler|reduceBool|reduceNat|partial|opaque|"
    r"elab|run_tac|run_cmd|initialize|builtin_initialize|addDecl|mkSorry|mkSyntheticSorry|"
    r"nonrec|unhygienic|meta|bv_decide|exact\?|evalExpr|evalConst)\b|"
    r"#(?:eval|reduce|compile|exit|run|guard_msgs)\b|\+native\b"
)
OPTIONS = {
    "set_option maxHeartbeats 4000000", "set_option maxRecDepth 8000",
    "set_option synthInstance.maxSize 1024",
    "set_option pp.funBinderTypes true", "set_option pp.piBinderTypes true",
    "set_option pp.fieldNotation false",
}


def require(cond, message):
    if not cond:
        raise RuntimeError(message)


def inspect_audit(output):
    """Match the actual #check text and check every axiom name printed by Lean."""
    data = " ".join(output.split())
    for name, expected in TYPES.items():
        prefix = name + " " + expected + " '" + name + "' "
        require(data.startswith(prefix), f"Unexpected statement or missing axiom report for {name}")
        data = data[len(prefix):]
        m = re.match(r"depends on axioms: \[([^\]]+)\]|does not depend on any axioms", data)
        require(m, f"Malformed axiom report for {name}")
        axioms = set(map(str.strip, m[1].split(","))) if m[1] else set()
        require(axioms <= ALLOWED, f"Unexpected axioms for {name}: {axioms - ALLOWED}")
        data = data[m.end():].lstrip()
    require(not data, f"Unexpected audit output: {data}")


def sources():
    """Allow only the official sources, local files, and installed Mathlib imports."""
    files = {p.stem: p for p in sorted(Path("src").rglob("*.lean"))}
    require(len(files) == len(list(ROOT.rglob("*.lean"))), "Extra Lean source outside src or duplicate module")
    require(all(p.parent == Path("src") and not p.is_symlink() for p in files.values()),
            "Expected a flat src directory of regular files")
    for module in (EDGE, RAMSEY):
        files[module] = F / (module.replace(".", "/") + ".lean")
    for name, expected in ((EDGE, "3cfb94cb7964f8a6b39398e0ccd20c73eb77461f666f4e40a3c72b791669c1eb"),
                           (RAMSEY, "6e52e0b8c4bb54f0a6dc53035577f48d4866008c7c23151f0ded8f17d4a82a91")):
        require(sha256(files[name].read_bytes()).hexdigest() == expected, "Unexpected upstream source " + name)
    order = []
    active = set()
    imports = {}

    def visit(name):
        if name in order:
            return
        require(name not in active and name in files, f"Missing or circular dependency {name}")
        active.add(name)
        path = files[name]
        text = path.read_text(encoding="utf-8")
        hit = BANNED.search(text)
        require(hit is None, f"Prohibited construct in {path}: {hit}")
        for line in text.splitlines():
            if "set_option" in line:
                require(line.strip() in OPTIONS, f"Unexpected option in {path}: {line}")
        deps = re.findall(r"^(?:public )?import ([\w.]+)\s*$", text, re.M)
        imports[name] = deps
        for dep in deps:
            if dep.startswith("Mathlib."):
                key = dep.replace(".", "/") + ".olean"
                require(any((lib / key).is_file() for lib in LIBS), f"Missing installed module {dep}")
            else:
                visit(dep)
        active.remove(name)
        order.append(name)

    visit(RAMSEY)
    visit(AUDIT)
    require(set(order) == set(files), f"Unbuilt modules: {set(files) - set(order)}")
    return [(name, files[name], imports[name]) for name in order]


def build(log):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [ROOT / OUT, *LIBS]))
    for name in ("LEAN_SYSROOT", "LEAN_SRC_PATH", "LEAN_OPTS", "LEAN_TRUST_LEVEL"):
        env.pop(name, None)

    def note(line):
        print(line, file=log, flush=True)
        print(line, flush=True)

    def run(*args):
        command = list(map(str, [LEAN, *args]))
        note("$ " + shlex.join(command))
        proc = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              text=True, encoding="utf-8", env=env, check=False)
        if proc.stdout:
            note(proc.stdout.rstrip())
        note(f"exit {proc.returncode}")
        require(proc.returncode == 0, f"Lean failed on {args[-1]}")
        require(not re.search(r"\bwarning(?:\(|:)", proc.stdout, re.I), "Unexpected warning")
        return proc.stdout

    note(f"cwd {ROOT}")
    note("LEAN_PATH=" + env["LEAN_PATH"])
    version = run("--version")
    require(version.startswith("Lean (version 4.33.1,"), "Wrong Lean version")
    require(not OUT.is_symlink(), "Refusing to clean a symlink")
    if OUT.exists():
        shutil.rmtree(OUT)
    OUT.mkdir()
    require(not any(OUT.iterdir()), "Output directory is not empty")
    note("Empty build/olean confirmed")
    modules = sources()
    note(f"Source scan passed for {len(modules)-2} local and 2 official modules")
    digests = {path: sha256(path.read_bytes()).hexdigest() for _, path, _ in modules}
    for name, path, deps in modules:
        dst = OUT / (name.replace(".", "/") + ".olean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        note("imports " + name + " <- " + ", ".join(deps))
        root = F if name in (EDGE, RAMSEY) else Path("src")
        out = run("-t0", "-j2", "-DwarningAsError=true", "-R", root, "-o", dst, path)
        require(dst.is_file(), f"Missing {dst}")
        if name == AUDIT:
            (BUILD / "audit.log").write_text(out, encoding="utf-8")
            inspect_audit(out)
        else:
            require(not out.strip(), f"Unexpected diagnostics for {name}")
    require(all(sha256(p.read_bytes()).hexdigest() == digest for p, digest in digests.items()),
            "Source changed during the build")
    (BUILD / "sources.sha256").write_text(
        "".join(f"{digest}  {p}\n" for p, digest in digests.items()), encoding="utf-8")
    note(f"PASS {len(modules)} compiled modules, {len(TYPES)} checked signatures and axiom sets")


def main():
    os.chdir(ROOT)
    require(not BUILD.is_symlink(), "Invalid build directory")
    BUILD.mkdir(exist_ok=True)
    for name in ("audit.log", "sources.sha256", "build.log"):
        path = BUILD / name
        if path.exists() or path.is_symlink():
            path.unlink()
    with (BUILD / "build.log").open("w", encoding="utf-8") as log:
        try:
            build(log)
        except Exception as exc:
            print(f"FAIL {exc}", file=log)
            print(f"FAIL {exc}", file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
