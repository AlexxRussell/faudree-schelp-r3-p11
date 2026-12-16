# Three colours and a path on eleven vertices

Alexander J. D. Russell · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460)

The main result is `R3P11Main.r3_p11_eq_21` in [R3P11Main.lean](src/R3P11Main.lean).

```lean
SimpleGraph.multicolourRamsey (SimpleGraph.pathGraph 11) 3 = 21
```

[AuditR3P11.lean](src/AuditR3P11.lean) also states both bounds directly for symmetric functions. A path is an injection on eleven vertices with ten consecutive pairs of a common colour. Chords are unrestricted.

## Replay

From this directory run

```sh
./build.sh
```

This runs `python3 -B verify.py`. It deletes only the previous local compilation tree and its three reports, checks the installed version, and compiles the two official modules and every local source in dependency order. The compiler options include `-t0 -j2 -DwarningAsError=true`. The full invocations, direct imports and exit codes are in `build/build.log`. `build/audit.log` is the compiler output from the audit module. `build/sources.sha256` records all 34 compiled source files.

Set `FORMAL_CONJECTURES_DIR` to the prepared checkout described in the [package instructions](../README.md) and `LEAN_BIN` to the absolute path of the stock Lean 4.33.1 executable. The verifier reads the official `EdgeColouring.lean` and `Ramsey.lean` from the formal-conjectures checkout and writes their outputs with their original module paths under `build/olean`. Mathlib's installed `SimpleGraph.Hasse` module supplies `pathGraph`. No package manager, network access, solver, or intermediate data generator is needed to replay the proof.

The audit checks both the types printed by Lean and the five axiom reports. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The source scan is a supplementary check. Lean verifies the proofs, including the explicit finite path certificates.

## Proof guide

### From colours to paths

[Bridge](src/Bridge.lean) constructs a partition of the complete graph from a symmetric function, discarding the diagonal. Disjointness makes the colour of every off-diagonal pair unique in the reverse construction. The two possible orientations of a consecutive pair give the equivalence between a graph copy and an injective sequence. [HostBase](src/HostBase.lean) expresses avoidance as a bound of ten on the length of any duplicate-free monochromatic list.

[Lower](src/Lower.lean) uses a half bit and a five-vertex group bit. Edges within halves have colour 0. Across halves the colour is 1 for equal group bits and 2 for unequal ones. The preserved bit in the three cases is respectively the half bit, the group bit and their exclusive-or. Every fibre has ten vertices. The witness restricts along each inclusion into `Fin 20`.

An independent finiteness argument starts with at least 4^31 vertices and repeatedly chooses a pivot and its largest colour neighbourhood. Prepending each pivot to the path in the corresponding colour yields three paths with at least 31 vertices in total. This proves nonemptiness of the set defining the infimum, even before applying the sharp upper bound.

### The densest colour

[Counts](src/Counts.lean), [OuterBase](src/OuterBase.lean), [Partition](src/Partition.lean) and [Combine](src/Combine.lean) count the 420 ordered pairs and obtain a colour with at least 70 edges. Components of order at most eight contribute at most 28 + 28 + 10 = 66 edges together. The packing inequality is applied inductively to every component. A component of order 9 through 12 gives a two-colour cut containing a complete bipartite graph with sides 9 and 11. Otherwise a component of order n ≥ 13 has at least 70 − binom(21 − n, 2) edges.

### The large component

Take a longest path P with m ≤ 10 vertices and let X be the remaining vertices.

* [Slots](src/Slots.lean) and [Depth](src/Depth.lean) splice exterior paths into P. If a vertex x adjacent to P starts an exterior path of t edges, its number of neighbours on P is at most 4 − t. Two adjacent exterior vertices have at most five such neighbours counted with multiplicity. [Outer](src/Outer.lean) and [OuterCost](src/OuterCost.lean) split off a vertex of maximum attachment degree in each nontrivial exterior component. Internal edges and edges to P together cost at most three per vertex in such a component.
* [Rotate](src/Rotate.lean), [Ends](src/Ends.lean), [EndCut](src/EndCut.lean) and [Light](src/Light.lean) treat the case where every vertex in X sees at most three vertices of P. A neighbour on P of a vertex in X cannot be an endpoint of a spanning path on P. For an attainable endpoint of maximum degree, let t count its possible opposite endpoints. Rotation bounds the degrees of those t vertices by t. Closing a cycle would make every vertex attainable, so their degrees are also at most m − 1 − t. Counting incident edges and treating the single-partner case separately gives a total component bound of 3n + 2.
* If a vertex in X has four neighbours on P, their positions are nonconsecutive and internal. There is one pattern for m = 9 and five for m = 10. [Frames](src/Frames.lean) and [Frame](src/Frame.lean) index P and up to three vertices outside P. [Routes](src/Routes.lean) checks each proposed longer path for length, distinctness, index bounds and every adjacency. [RouteData](src/RouteData.lean) supplies the witnesses, checked with `decide +kernel`. [Heavy](src/Heavy.lean) counts the forbidden chords to get at most 4m − 9 edges on P. If X has an edge, a two-vertex exterior path attached to P sharpens this to 4m − 15. If X is independent, [Interior](src/Interior.lean) adds at least m − 6 vertices of P to it.
* [Core](src/Core.lean) compares these bounds with the required density for every n from 13 to 21. Only 13, 20 and 21 survive, with an independent set of size at least n − 6.

### Two-colour hosts

* [Clique](src/Clique.lean) treats a clique of order 15 by extending a path in the opposite colour using the endpoints of a longest monochromatic path and common neighbours from disjoint consecutive pairs.
* [BipRows](src/BipRows.lean) and [Bip](src/Bip.lean) select five rows with the same majority colour on eleven columns. Two of their neighbourhoods of size at least six must be disjoint if a path on eleven vertices is absent, which is impossible.
* [TrapRows](src/TrapRows.lean), [TrapPaths](src/TrapPaths.lean), [TrapSeparation](src/TrapSeparation.lean), [TrapArm](src/TrapArm.lean) and [Trap](src/Trap.lean) treat the complete bipartite graph with sides 8 and 13 and a clique of order 7 in the larger side. Each colour has four majority rows. A minority neighbourhood of size at least two forces a separation from all four opposite majority rows. The clique and the common columns allow a monochromatic two-edge path to extend through a four-row block.

At order 13 the independent set supplies the seven-vertex clique in the other two colours. At order 20 the outside vertex augments the independent set to size 15. At order 21 the independent set already has size 15. These contradictions finish the upper bound.
