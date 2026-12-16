# Graph checks and conditional arithmetic

From this directory, run `python3 -B graphs.py`. The standard-library module
prints JSON including the witnesses, connected components, partition results
and elapsed seconds. A failed check raises an exception even under `python -O`.
The module imports no solver code, certificates or generated tables.

## Graph search

A path has 11 **distinct vertices** and 10 edges. A cycle has exactly 10
distinct vertices, including an edge from the last vertex to the first.
Extra edges are allowed. For a prefix, the set of used vertices and its
last vertex determine all possible path extensions. For cycles the start
also determines the closing edge. The search tries all unused neighbours
until the required number of vertices is reached. It caches results for
these states. For cycles only, it skips vertices smaller than the root,
since a cycle can start at its least vertex. Every possible start is tried
before concluding absence. The search does not use component sizes.

A separate stack search enumerates ordered simple walks directly, using an
edge set and no cache or symmetry reduction. On 144 seeded graphs of orders
1 to 8 it checks all path orders from 1 through one past the graph order,
and cycle orders from 3 through one past the graph order. Nine additional
controls at the actual target lengths include a chordless 11-cycle, a
10-cycle with a chord and pendant vertex, two cycles sharing a cut vertex,
and the bipartite threshold examples K(4,7) and K(5,6). All 801 path
comparisons and 513 cycle comparisons agree. Returned witnesses are checked
for distinctness and all required edges.

For K20, label each group of five consecutive vertices by its two-bit
index. The colour table agrees in both directions with the XOR of the
indices mapped through `[0, 0, 1, 2]`. The 190 edges split into 90, 50
and 50 with respective constant degrees 9, 5 and 5. Each colour has two
components of order 10. All three contain a C10, and the exact search
finds no P11. This verifies the lower-bound colouring.

## Candidate connected caps

For connected P11-free graphs, take the candidate upper bound
`g(s) = binom(s,2)` for `s <= 10` and `max(s+27,4s-9)` for larger orders.
**The partition conclusions assume these upper bounds.** Witnesses verify
attainability for the orders used here. They do not prove optimality.

* Through order 10, the complete graph attains the edge count.
* At each order 10 through 21, attach all additional vertices as leaves
  at one vertex of K9. The edge count is `36 + s - 9 = s + 27`.
* Also at orders 10 through 21, join K4 to the disjoint union of K2 and
  `s - 6` isolates. This gives `6 + 4(s - 4) + 1 = 4s - 9` edges.

All 34 graphs are checked for connectivity, edge count, P11 and C10.
Of these graphs, only K10 has a C10. The leaf construction attains the
larger branch at 11, the branches tie at 12, and the join wins from 13.

**The C10-free restriction changes the bound at 10 from 45 to 37.**
For a proof, suppose a 10-vertex graph with at least 38 edges has no
Hamilton cycle. Add edges preserving this property until maximal. Choose
a missing edge. Adding it makes a Hamilton cycle through it, hence there
is a spanning path `v1,...,v10` before addition with those endpoints.
For every index `i = 1,...,9`, the edges `v1 v(i+1)` and `vi v10` cannot
both occur, since they would close a Hamilton cycle by reversing the
suffix after `vi`. Thus the endpoint degree sum is at most 9. At most
28 edges avoid both endpoints, giving at most 37 edges, a contradiction.
K9 with one leaf attains 37. This argument applies only when a C10 is
forbidden. The P11-only count must allow K10.

## Partitions

The largest part is chosen first, and the recursion permits every smaller
or equal part thereafter. This includes `(21,)` and all refinements without
permuting equal-size choices. A separate coefficient calculation for the
product of `1/(1-x^j)` through order 21 checks completeness, with duplicate
and order checks on the enumeration.

A largest colour class on K21 has at least `210/3 = 70` edges. Exactly 18 of
792 partitions have a sum of candidate caps at least 70. The final column
lists all obtainable target sums from whole components. A shifted bit mask
and direct enumeration of subsets agree.

| Orders | Cap sum | Targets |
|---|---:|---|
| 21 | 75 | none |
| 20+1 | 71 | none |
| 13+8 | 71 | none |
| 12+9 | 75 | 9 |
| 11+10 | 83 | 10 |
| 11+9+1 | 74 | 9, 10 |
| 10+10+1 | 90 | 10 |
| 10+9+2 | 82 | 9, 10 |
| 10+9+1+1 | 81 | 9, 10 |
| 10+8+3 | 76 | 10 |
| 10+8+2+1 | 74 | 9, 10 |
| 10+8+1+1+1 | 73 | 9, 10 |
| 10+7+4 | 72 | 10 |
| 10+6+5 | 70 | 10 |
| 9+9+3 | 75 | 9 |
| 9+9+2+1 | 73 | 9, 10 |
| 9+9+1+1+1 | 72 | 9, 10 |
| 9+8+4 | 70 | 9 |

If the colour also avoids C10, subtract 8 per part of order 10. This
leaves 13 partitions. The exceptions to the subset-sum property are the
connected case, 20+1 (at least 70 edges on 20 vertices) and 13+8 (at
least 42 edges on 13 vertices and 27 on eight).

| Largest component | All splits of remainder | Maximum cap sum |
|---|---:|---:|
| 14 | 15 | 68 |
| 15 | 11 | 66 |
| 16 | 7 | 65 |
| 17 | 5 | 65 |
| 18 | 3 | 66 |
| 19 | 2 | 68 |

Each maximum uses the unsplit remainder. Splitting it loses the cross
pairs because all its parts are small enough to use the clique bound.
These counts cover refinements that keep the indicated large component.

Among all 101 partitions of 13, the P11-only counts at or above 42 are
13 (43), 10+3 (48), 10+2+1 (46), 10+1+1+1 (45) and 9+4 (42). With C10
also forbidden, the three counts involving a 10 become 40, 38 and 37.
Only 9+4 then survives among the disconnected partitions.

## Reuse

* `adjacency(n, edges)` converts a simple undirected edge list on
  `range(n)` to bit masks. Pass those masks and an optional vertex count
  to `find_path` or `find_cycle`. The result is a vertex tuple or `None`.
* `check_coloring(n, edges, digits, colors=2)` takes one zero-based colour
  digit per edge in the supplied order. It raises on malformed inputs
  or a monochromatic P11 and reports C10 witnesses without rejecting them.
* `check_model(name, bits)` uses one bit per host edge in increasing
  lexicographic order of pairs `u < v`. The supported names are `k14`
  (91 bits), `b10_10` (100), `b8_13` (104) and `b8_13_6` (119).
  Left vertices precede right vertices. The last host adds all 15 edges
  on right vertices 8 through 13 inclusive.
* `partition_data(n, cutoff, cap=g, targets=(9,10))` accepts a callable
  cap on positive orders and any nonnegative target sums. For example,
  `partition_data(13, 42, g_no_c10)` reproduces the restricted order-13
  computation. Enumeration is intended for small orders.
