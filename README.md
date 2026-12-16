# The three-colour Ramsey number of the eleven-vertex path

Alexander J. D. Russell · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0 ([Zenodo DOI 10.5281/zenodo.25296294](https://doi.org/10.5281/zenodo.25296294))

[Read the paper](paper/r3-p11.pdf) · [LaTeX source](paper/r3-p11.tex) · [Palomar metadata](formalization.yaml)

> **Palomar branch (`palomar`):** This branch ports the archived Lean 4.33.1 formalization (preserved immutably at tag [`v1.0.0`](https://github.com/AlexxRussell/faudree-schelp-r3-p11/releases/tag/v1.0.0) and Zenodo [`10.5281/zenodo.25296294`](https://doi.org/10.5281/zenodo.25296294)) to Lean `4.37.0` with `module` headers, `R3P11Challenge.lean`, `R3P11Solution.lean`, `comparator.json`, and `formalization.yaml` for independent verification on the Palomar Registry. Run `lake build R3P11 R3P11Challenge R3P11Solution` to build directly.

We prove R₃(P₁₁) = 21, where P₁₁ is a simple path on eleven vertices. A colouring of K₂₀ gives the lower bound. In a colouring of K₂₁, a colour class has at least 70 edges. Analysing its connected components forces one of four graphs in its complement, each of which contains a monochromatic eleven-vertex path under every two-colouring. The release includes a separate Lean proof without a SAT dependency and independently replayable certificates for supplementary finite checks.

## Two independent checks

[The equality](lean/src/R3P11Main.lean) and [the raw colouring statements](lean/src/AuditR3P11.lean) use 32 local source files (4,036 lines) and two upstream graph modules. The recorded clean-room run began with zero project `.olean` files and finished in 49 seconds. All 34 modules compiled with zero warnings. All five headline checks passed. The formal proof uses no SAT solver, certificate file or solver output.

The independent finite check uses CaDiCaL 3.1.0 and online reverse unit propagation (RUP). Its 18 instances comprise 14 refutations and four positive controls. They check specific two-colour hosts and connected order-thirteen configurations. The manuscript explains the additional mathematical deductions needed to prove the Ramsey theorem.

## Proof environment

Use Python 3.11 or newer and the unmodified Lean 4.33.1 release (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). Set `LEAN_BIN` to the absolute path of its `lean` executable and `FORMAL_CONJECTURES_DIR` to a prepared [Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with the package libraries built under `.lake/packages`. The [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) is `0df444a360eaa60ab8c11dca51a86af692955474`.

The verifier checks the upstream `EdgeColouring` and `Ramsey` source hashes and compiles them in their original namespaces. No problem statement with an assumed solution is imported. Inspect [the recorded output](lean/KERNEL_AUDIT_RECEIPT.txt) and [the source digests](lean/SOURCES_SHA256.txt). Each headline declaration reports exactly `propext`, `Classical.choice` and `Quot.sound`.

From the package root, check the 32 local file digests and run the build in a working copy. The second command replaces the previous local build output. It checks the five theorem types and their axiom lists. See the [proof map](lean/README.md) for the component lemmas.

```sh
(cd lean && shasum -a 256 -c SOURCES_SHA256.txt)
./lean/build.sh
```

## Replaying the finite certificates

Use a fresh copy, a C++20 compiler and Python 3.11 or newer. The reference gzip files are stored losslessly as hexadecimal text. The restoration step verifies all 18 original SHA-256 values before replay. Replaying needs no solver. It regenerates the replay report in the working copy.

```sh
cd verifier
shasum -a 256 -c SHA256SUMS
python3 -B restore.py
./replay.sh
```

For independent regeneration, use a separate copy, set `CADICAL` to a built CaDiCaL 3.1.0 source tree and run `./run.sh` there. Read the [report](verifier/REPORT.md) and [certificate specification](verifier/FORMAT.md). The manuscript lists the SHA-256 fingerprints of the 34 sources, the restored certificates and the twelve verifier programs. The two original reports retain their historical source hashes. Use the included `SHA256SUMS` for the portable scripts.

## Typesetting

With Tectonic 0.17.0 and its standard resources, run the following from the package root. All bibliography entries are in the TeX file.

```sh
tectonic --untrusted -r 2 paper/r3-p11.tex
```

## Licence

© 2026 Alexander J. D. Russell. All original files in this repository snapshot (including the Lean 4 formalization, verification scripts, manuscript files in `paper/`, and explanatory text) are released under the [MIT License](LICENSE), which permits redistribution and archiving of the full snapshot. (The separately archived immutable `v1.0.0` deposit on Zenodo also makes the manuscript available under CC BY 4.0.) External dependencies retain their own licences.
