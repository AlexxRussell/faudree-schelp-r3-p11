# P11 clean-room verification

All 18 instances passed. The 14 refutations contain 1,220,337 checked RUP steps ending in 14 live empty clauses. Including the four model searches, replay checked **1,294,773** RUP steps, 28,132,153 antecedents and 1,361,392 deletions. The 90,770 base clauses, 518,844 path clauses and 83,925 cycle clauses were checked independently. All 36 negative tests failed as intended.

The computation and the separate [connected-graph proof](CYCLES.md) cover the proposed Ramsey argument. The finite certificate checker is separate from the Lean proof in this release. The certificates alone establish the finite claims under the specified encodings.

## Reproduce

Run in a working copy of this directory. The reference certificates are supplied in hexadecimal text. Restore their exact gzip bytes before the first replay. Use a different copy for regeneration. The replay command rebuilds the solver-free checker and replays the included archives. The generation command rebuilds both programs, regenerates the archives and verifies them.

```sh
python3 -B restore.py
./replay.sh
```

Equivalently, use `./build.sh --checker && python3 -B verify_p11.py` for replay. For regeneration in a separate working copy, run `./run.sh` with `CADICAL` set. Build flags are `-std=c++20 -O3 -Wall -Wextra -Werror`. All temporary paths are under `build/`. Each generator and checker call has a 180-second timeout. Only a successful exit and a complete new report indicate success. Missing evidence, unknown responses and timeouts raise errors.

* Local environment was Apple clang version 21.0.0 (clang-2100.5.3.3), Target: arm64-apple-darwin27.2.0, Python 3.14.3. Only the generator links CaDiCaL 3.1.0, plain configuration, seed 11. Set `CADICAL` to the absolute path of the built solver source tree for generation. Its archive SHA-256 was `2bdf254ab5e3523b374ed5f69d6b46c463cbebaa3e6d446e608fead46024b4a1`.
* Python random seed 211110 and C++ xorshift32 seed 110021. Two-colour paths use increasing labels. H13 uses the seeded rotating neighbour scan.
* The fresh generation suite took 62.593 s and separate solver-free replay took 5.712 s, excluding compilation. The full scripts took 68.32 s and 8.11 s respectively. Two clean generations produced **byte-identical archives** for all 18 instances. They occupy 83,331,264 bytes compressed and 337,132,708 bytes decoded.
* [results.json](results.json) records all timings, model bits, clause groups, conflicts, hashes and graph checks. [replay.json](replay.json) records an independent run. The historical reports identify the original build scripts. The portable versions use an environment variable for the solver path. The supplied snapshot is indexed by [SHA256SUMS](SHA256SUMS). Regenerated reports contain fresh timings. Each `certificates/NAME.p11.gz` is specified in [FORMAT.md](FORMAT.md), including the soundness argument and normalization proofs.

## Coverage

| Claim | Evidence | Scope |
|---|---|---|
| Lower bound 21 | Exact K20 checks on 190 edges, layer sizes 90, 50, 50, components 10+10 in each | Explicit witness. Python and C++ detector comparisons passed 1,314 and 1,216 times |
| Cap arithmetic | All 792 partitions, 18 survivors including 21, all refinements and 34 tested constructions | [GRAPHS.md](GRAPHS.md) gives the full list and callable extension. Upper bounds require the connected proof |
| Two-colour hosts | Four checked refutations and four explicit models | The normalized inputs preserve representatives by [FORMAT.md](FORMAT.md). K15 uses a short endpoint-counting argument |
| H13 | All five 5-core orders at 42 edges with α ≤ 6 and at 44 edges with no α condition | Connectivity, minimum degree, peeling, counters and all cuts checked. A 43-edge witness proves sharpness |
| Connected caps and stability | [CYCLES.md](CYCLES.md) and finite checks of rim neighbourhoods, forbidden walks, losses and integer bounds | Paper argument for longest cycle 9, 8 or at most 7. No reliance on timed-out searches, external stability theorems or the conjectural 59-edge optimum |
| Full Ramsey implication | Reduction below, with one route recorded per surviving partition | Mathematical deductions remain outside the RUP checker and no stock Lean kernel verification is claimed |

For the upper bound, take a colour with at least 70 of the 210 edges on 21 vertices. Under path avoidance, the connected caps leave 18 partitions. In 15 of them, a union of whole components of order 9 or 10 yields a cut entirely in the two remaining colours. Apply the corresponding bipartite refutation. In 13+8 the large component has at least 42 edges and no 10-cycle, hence has an independent seven-set by H13. Together with the cut this gives all 125 edges of the augmented host in the two other colours. In 20+1 and 21 the large component has at least 70 edges. The cycle proof gives independent sets of size at least 15 and 16 respectively. Either contains a K15 in the two remaining colours. This exhausts the cases. The lower colouring therefore gives the matching bound, subject to the stated paper and computational checks.

A component of order 10 can be a K10 under path avoidance alone. Its cap falls from 45 to 37 if C10 is separately forbidden. The unrestricted count of 18 uses 45. The optional stronger count is 13. No 10-cycle exclusion is needed to handle a 10-vertex component in the argument above.

## Per-instance results

The name is the archive stem. H13 suffixes give threshold and core order. Base, P and C count the original clauses. For each refutation, RUP includes the contradiction. The final column gives generator and standalone checker seconds respectively, excluding compression and Python model checks. A model replaces the empty ID for SAT cases.

| Name | Edges | Base | P | C | RUP | Empty ID | Gen / replay s |
|---|---:|---:|---:|---:|---:|---:|---:|
| k15 | 105 | 100 | 56474 | 0 | 116229 | 172803 | 4.790 / 0.211 |
| b10_11 | 110 | 276 | 75458 | 0 | 127509 | 203243 | 5.321 / 0.177 |
| b9_12 | 108 | 276 | 71937 | 0 | 87324 | 159537 | 6.300 / 0.137 |
| b8_13_7 | 125 | 259 | 138006 | 0 | 186826 | 325091 | 20.597 / 0.275 |
| k14 | 91 | 83 | 124 | 0 | 110 | model | 0.047 / 0.004 |
| b10_10 | 100 | 260 | 17916 | 0 | 10843 | model | 0.459 / 0.016 |
| b8_13 | 104 | 277 | 818 | 0 | 846 | model | 0.217 / 0.004 |
| b8_13_6 | 119 | 258 | 70971 | 0 | 62637 | model | 6.309 / 0.104 |
| h13_42_0 | 78 | 9027 | 24648 | 23442 | 119375 | 176492 | 1.758 / 0.154 |
| h13_42_6 | 78 | 9270 | 11804 | 11292 | 60133 | 92499 | 0.680 / 0.077 |
| h13_42_7 | 78 | 9653 | 11076 | 10634 | 128363 | 159726 | 2.301 / 0.233 |
| h13_42_8 | 78 | 10215 | 13000 | 12620 | 193059 | 228894 | 2.797 / 0.448 |
| h13_42_9 | 78 | 11004 | 10244 | 9910 | 103534 | 134692 | 2.037 / 0.249 |
| h13_44_0 | 78 | 7185 | 0 | 0 | 1 | 7186 | 0.021 / 0.013 |
| h13_44_6 | 78 | 7343 | 0 | 0 | 106 | 7449 | 0.022 / 0.015 |
| h13_44_7 | 78 | 7777 | 4404 | 4294 | 20750 | 37225 | 0.097 / 0.031 |
| h13_44_8 | 78 | 8351 | 6356 | 6187 | 32979 | 53873 | 0.279 / 0.053 |
| h13_44_9 | 78 | 9156 | 5608 | 5546 | 44149 | 64459 | 0.566 / 0.082 |
