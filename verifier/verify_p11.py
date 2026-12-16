#!/usr/bin/env python3
"""Run the P11 checks. By default replay existing certificates without a solver."""
import sys
sys.dont_write_bytecode = True

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile
from time import perf_counter

import audit
import cycles
import formula
import graphs
from audit import need


ROOT = Path(__file__).resolve().parent
BUILD = ROOT / 'build'
PROOFS = ROOT / 'certificates'
CADICAL = Path(os.environ.get('CADICAL', 'cadical')).expanduser().resolve()
TIMEOUT = 180
SOURCES = ('verify_p11.py', 'graphs.py', 'cycles.py', 'formula.py', 'audit.py',
           'generate.cpp', 'replay.cpp', 'search.hpp', 'self.cpp',
           'build.sh', 'run.sh', 'replay.sh')


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1048576), b''):
            h.update(block)
    return h.hexdigest()


def timed(command):
    start = perf_counter()
    result = subprocess.run(command, check=True, timeout=TIMEOUT, stdout=subprocess.PIPE,
                            text=True, encoding='ascii')
    return json.loads(result.stdout), round(perf_counter() - start, 6)


def unpack(archive, proof):
    with gzip.open(archive, 'rb') as src, proof.open('wb') as out:
        while block := src.read(1048576):
            out.write(block)
            need(out.tell() < 1 << 30, 'oversized certificate')


def pack(proof, archive):
    with proof.open('rb') as src, archive.open('wb') as dest:
        with gzip.GzipFile(filename='', mode='wb', fileobj=dest,
                           compresslevel=1, mtime=0) as out:
            shutil.copyfileobj(src, out, 1048576)


def run_one(name, generate, tmp, reference):
    spec = formula.Input(name)
    checked = audit.check(spec)
    instance, proof = tmp / 'instance', tmp / 'trace'
    spec.write(instance)
    archive = PROOFS / (name+'.p11.gz')
    record = dict(spec_sha256=digest(instance), base_groups=spec.groups)
    if generate:
        gen, seconds = timed([BUILD/'generate', name, instance, proof])
        need(gen['solver'] == '3.1.0', 'wrong solver')
        record.update(generator=gen, generation_seconds=seconds)
        archive = tmp / archive.name
        pack(proof, archive)
        before = digest(proof)
    unpack(archive, proof)
    record.update(sha256=digest(archive), trace_sha256=digest(proof),
                  bytes=archive.stat().st_size, trace_bytes=proof.stat().st_size,
                  archive='certificates/'+archive.name)
    if generate:
        need(before == record['trace_sha256'], 'archive mismatch')
    result, elapsed = timed([BUILD/'replay', name, instance, proof])
    need(result['base'] == checked, 'incomplete base')
    orig = checked + result['paths_zero'] + result['paths_one'] + result['cycles']
    result['original'] = orig
    if name in formula.SAT:
        need(result['status'] == 'SAT', 'expected model')
        result['model'] = graphs.check_model(name, result['bits'])
    else:
        need(result['status'] == 'UNSAT' and 0 < result['rup'] and
             result['empty_id'] == orig + result['rup'], 'no final refutation')
    if generate:
        need((orig, result['rup'], result['deletions']) ==
             (gen['original'], gen['derived'], gen['deleted']), 'event loss')
        archive.replace(PROOFS/archive.name)
    else:
        for key in ('sha256', 'trace_sha256', 'spec_sha256'):
            need(reference[key] == record[key], 'hash mismatch ' + name + ' ' + key)
        need(reference['verified'] == result, 'replay differs from original result')
    record.update(verified=result, replay_seconds=elapsed)
    print(name, result['status'], 'paths', orig-checked-result['cycles'],
          'cycles', result['cycles'], 'RUP', result['rup'], 'empty', result['empty_id'],
          flush=True)
    return record


def negative_tests(tmp):
    """Run corrupted certificates directly on the checker, bypassing digests."""
    failures = {}
    bad = tmp/'mutant'
    instance = tmp/'bad-instance'
    def reject(test, name, lines, reason):
        bad.write_bytes(b''.join(lines))
        proc = subprocess.run([BUILD/'replay', name, instance, bad], timeout=TIMEOUT,
                              capture_output=True, text=True, encoding='ascii')
        need(proc.returncode == 1 and reason in proc.stderr, (test, proc.stderr))
        failures[test] = proc.stderr.strip()

    def read(name, through=None):
        formula.Input(name).write(instance)
        with gzip.open(PROOFS/(name+'.p11.gz'), 'rb') as f:
            data = []
            for line in f:
                data.append(line)
                if through and line.startswith(through):
                    break
            return data

    name = 'h13_44_0'
    lines = read(name)
    idx = next(i for i, x in enumerate(lines) if x.startswith(b'r '))
    _, empty, zero, a, b, end = lines[idx].split()
    need(zero == end == b'0', 'unexpected proof')
    p = lines[:idx]
    def mutation(test, line, reason):
        reject(test, name, p + [line+b'\n'] + lines[idx+1:], reason)

    mutation('no_conflict', b'r '+empty+b' 0 '+a+b' 0', 'missing RUP')
    mutation('nonunit', b'r '+empty+b' 0 1 0', 'nonunit')
    mutation('future_id', b'r '+empty+b' 0 '+empty+b' 0', 'unknown id')
    unit = next(x.split()[2] for x in p if x.startswith(b'o '+a+b' '))
    mutation('stale_hint', b'd '+a+b' '+unit+b' 0\n'+lines[idx].rstrip(), 'inactive')
    mutation('bad_deletion', b'd '+a+b' '+str(-int(unit)).encode()+b' 0', 'wrong deletion')
    mutation('repeated_deletion', (b'd '+a+b' '+unit+b' 0\n')*2, 'inactive')
    mutation('extra_hint', b'r '+empty+b' 0 '+a+b' '+b+b' 1 0', 'hint after conflict')
    mutation('satisfied_hint', b'r '+empty+b' 0 '+a+b' '+a+b' 0', 'satisfied antecedent')
    mutation('duplicate_id', b'r 1 0 1 0', 'nonconsecutive')
    mutation('rat', b'r '+empty+b' 0 -1 0', 'unknown id')
    mutation('assumption', b'a '+empty+b' 1 0', 'unknown operation')
    mutation('unrecognized', b'? '+empty+b' 1 0', 'unknown operation')
    reject('delete_empty', name, lines[:idx+1]+[b'd '+empty+b' 0\n']+lines[idx+1:],
           'event after contradiction')
    reject('missing_footer', name, lines[:-1], 'missing evidence')
    reject('missing_empty', name, p+lines[-1:], 'bad UNSAT')
    reject('wrong_conclusion', name, lines[:-1]+[b'u 1\n'], 'bad UNSAT')
    reject('trailing_event', name, lines+[b'u 1\n'], 'framing')
    reject('truncated', name, lines[:-1]+[lines[-1].rstrip()], 'framing')
    reject('changed_core_input', name, lines[:1]+[b'o 1 1 0\n']+lines[2:], 'base mismatch')

    name = 'k14'
    lines = read(name)
    i = next(i for i, x in enumerate(lines) if x.startswith(b'p '))
    row = lines[i].split()
    def cut(test, body, reason, op=b'p'):
        line = b' '.join([op, row[1], *body, b'0\n'])
        reject(test, name, lines[:i]+[line]+lines[i+1:], reason)
    cl = row[2:-1]
    cut('repeated_edge', cl[:-1]+cl[:1], 'repeated variable')
    cut('nine_edges', cl[:-1], 'cut length')
    cut('edge_range', cl[:-1]+[b'92'], 'invalid or repeated')
    cut('polarity', [str(-int(cl[0])).encode()]+cl[1:], 'polarity')
    cut('branch', [str(x).encode() for x in range(1, 11)], 'branching')
    cut('cycle_on_two_color', cl, 'cycle cut', b'c')
    # A triangle and a disjoint seven-edge path have the right degree counts.
    s = formula.Input(name)
    pairs = [(0, 1), (0, 2), (1, 2)] + [(v, v+1) for v in range(3, 10)]
    cut('disconnected_path', [str(s.edge(*e)).encode() for e in pairs], 'disconnected')
    reject('bad_model', name, lines[:-1]+[b's '+b'0'*91+b'\n'], 'violates original')
    reject('bad_symmetry', name, lines[:1]+[b'o 1 -1 0\n']+lines[2:], 'base mismatch')
    reject('wrong_host', name, [b'P11 1 k15\n']+lines[1:], 'wrong certificate')
    for key in sorted(formula.SAT):
        try:
            graphs.check_model(key, '1'*formula.HOSTS[key][-1])
        except AssertionError as exc:
            need(exc.args[0][0] == 'P11', 'unrelated model failure')
            failures['mono_'+key] = 'P11 found'
        else:
            raise RuntimeError('accepted monochromatic model')
    name = 'h13_42_0'
    lines = read(name, b'c ')
    i = next(i for i, x in enumerate(lines) if x.startswith(b'c '))
    row = lines[i].split()
    cut('wrong_cycle_sign', [str(abs(int(x))).encode() for x in row[2:-1]], 'polarity', b'c')
    cut('cycle_as_path', row[2:-1], 'wrong pattern')
    # The two cycles below have ten different vertices and all degrees two.
    pairs = [(j, 5*(j//5) + (j+1) % 5) for j in range(10)]
    s = formula.Input(name)
    cut('disconnected_cycle', [str(-s.edge(*e)).encode() for e in pairs], 'disconnected', b'c')
    return failures


def reductions(report):
    """Check the numerical interface between the paper lemmas and all host proofs."""
    cases = report['cases']
    rows = {r['n']: r for r in report['cycle_checks']['bounds']}
    for n, row in rows.items():
        need(graphs.g(n) == row['cap'], 'cap discrepancy')
    # The endpoint overlap argument is used both for K15 and core coverage.
    tested = 0
    for k in range(3, 11):
        for a in range(1 << (k-1)):
            for b in range(1 << (k-1)):
                if a.bit_count()+b.bit_count() >= k:
                    need(a & b, 'no crossing index')
                tested += 1
    need(2 * ((7*15)//2) < 105, 'K15 P9 threshold')
    routes = []
    for row in report['graph_checks']['arithmetic']['p11_21']['survivors']:
        parts = row['parts']
        if row['hits']:
            size = row['hits'][0]
            host = {9: 'b9_12', 10: 'b10_11'}[size]
            need(formula.HOSTS[host][:3] == (21, size, 0), 'wrong cut host')
            rule = 'component union of size '+str(size)
        else:
            n = parts[0]
            bound = rows[n]['stability']
            threshold = 70 - sum(map(graphs.g, parts[1:]))
            need(threshold >= bound['edge_threshold'], 'insufficient edges')
            alpha = min(bound['c8_alpha_lower'], bound['c9_alpha_lower'])
            if n == 13:
                need(parts == (13, 8) and alpha >= 7, 'K7 inside right side')
                for m in (0, 6, 7, 8, 9):
                    need(cases[f'h13_42_{m}']['verified']['status'] == 'UNSAT', 'core proof')
                host = 'b8_13_7'
            else:
                need(parts in ((21,), (20, 1)) and alpha + 21 - n >= 15, 'K15 embedding')
                host = 'k15'
            rule = f'order {n}, at least {threshold} edges, alpha at least {alpha}'
        need(cases[host]['verified']['status'] == 'UNSAT', 'unproved host')
        routes.append(dict(parts=parts, host=host, using=rule))
    return dict(conditional_on_paper_reductions=True, endpoint_mask_pairs=tested, routes=routes)


def coverage():
    return {
        'K20': 'explicit coloring and exact search',
        'partition_enumeration': 'arithmetic conditional on connected caps',
        'two_color': 'four RUP refutations and four checked colorings with normalization in FORMAT.md',
        'H13': 'ten RUP refutations with core coverage and encoding in FORMAT.md',
        'caps_and_stability': 'paper proof in CYCLES.md with finite checks in cycles.py',
        'formal_status': 'no kernel verification of mathematical reductions or implementation',
        'unverified': ['59-edge optimality', 'probe timeouts or heuristic maxima'],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--generate', action='store_true', help='solve, archive, and replay all cases')
    args = parser.parse_args()
    os.chdir(ROOT)
    (BUILD/'tmp').mkdir(exist_ok=True, parents=True)
    os.environ['TMPDIR'] = str(BUILD/'tmp')
    for key in ('CADICAL_API_TRACE', 'CADICAL_DIMACS', 'CADICAL_PROOF'):
        os.environ.pop(key, None)
    start = perf_counter()
    if args.generate:
        PROOFS.mkdir(exist_ok=True)
        reference = {}
    else:
        reference = json.loads((ROOT/'results.json').read_text())['cases']
        need(set(reference) == set(formula.ALL), 'incomplete results')
    report = dict(mode='generate' if args.generate else 'replay', python=platform.python_version(),
                  compiler=(BUILD/'compiler.txt').read_text().splitlines()[:2],
                  timeout_seconds_per_subprocess=TIMEOUT, solver_seed=11, search_seed=110021,
                  graph_checks=graphs.run(), coverage=coverage())
    report['cpp_checks'], report['cpp_seconds'] = timed([BUILD/'self'])
    report['cycle_checks'] = cycles.run()
    report['sources'] = {name: digest(ROOT/name) for name in SOURCES}
    if args.generate:
        report['dependency'] = {key: digest(CADICAL/key) for key in
                                ('build/libcadical.a', 'src/cadical.hpp', 'src/tracer.hpp')}
    report['cases'] = {}
    with tempfile.TemporaryDirectory(dir=BUILD/'tmp') as work:
        for name in formula.ALL:
            report['cases'][name] = run_one(name, args.generate, Path(work), reference.get(name))
        report['rejected'] = negative_tests(Path(work))
    report['reduction'] = reductions(report)
    results = [r['verified'] for r in report['cases'].values()]
    report['totals'] = {key: sum(r[key] for r in results) for key in
                        ('base','paths_zero','paths_one','cycles','original','rup','hints','deletions')}
    report['seconds'] = round(perf_counter()-start, 6)
    report['checks_passed'] = True
    out = ROOT/('results.json' if args.generate else 'replay.json')
    staging = BUILD/'report.tmp'
    staging.write_text(json.dumps(report, indent=2, sort_keys=True)+'\n')
    staging.replace(out)
    print('PASS', len(results), 'instances,', len(report['rejected']), 'negative tests,',
          report['totals']['rup'], 'RUP checks in', report['seconds'], 'seconds')


if __name__ == '__main__':
    main()
