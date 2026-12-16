# Connected graphs with no path on eleven vertices

Let \(G\) be a finite simple connected graph of order \(11\le n\le21\)
containing no \(P_{11}\). Paths and cycles may have chords. Write \(e\)
for its number of edges and \(\alpha\) for its independence number. We prove

\[
e\le \max\{n+27,4n-9\}.
\]

When the number of edges reaches or exceeds the threshold shown, the
following additional conclusions hold.

| Order | Edge threshold | Lower bound on \(\alpha\) |
|---:|---:|---:|
| 13 | 42 | 7 |
| 20 | 70 | 15 |
| 21 | 70 | 16 |

A cycle of length at least eleven contains the forbidden path. A 10-cycle
also gives that path by taking one edge from outside it and traversing
all ten vertices. Such an edge exists by connectedness and \(n>10\).
This is the only point where we need to rule out a longest cycle of length
ten separately.

## Local restrictions on a longest cycle

Label a longest cycle of length \(c\) by the integers modulo \(c\) in
cyclic order. Call it the rim. For each outside vertex \(x\), let \(A_x\)
be the set of its neighbours on the rim. Throughout, \(d=\max_x |A_x|\).

* No \(A_x\) contains consecutive labels, since \(x\) could be inserted
  between them. In particular \(d\le\lfloor c/2\rfloor\).
* For an outside edge \(xy\), any **distinct** \(i\in A_x,j\in A_y\)
  have cyclic distance at least three. Otherwise replace a shorter rim arc
  by \(i,x,y,j\) to increase the cycle length.
* Both \(A_x+1\) and \(A_x-1\) are independent in \(G\).
  Indeed, an edge between \(i+1,j+1\) for distinct \(i,j\in A_x\)
  gives a longer cycle. Start at \(x\), go to \(i\), follow the rim
  backwards to \(j+1\), cross to \(i+1\), then go forwards to \(j\)
  and return to \(x\). Reverse the orientation for the predecessor claim.

For \(c=8,9\), these last two independent sets force at least the
following numbers of missing pairs among rim vertices.

| \(c\) | \(d=1\) | \(d=2\) | \(d=3\) | \(d=4\) |
|---:|---:|---:|---:|---:|
| 8 | 0 | 2 | 5 | 6 |
| 9 | 0 | 2 | 5 | 9 |

For a largest attachment set, count the pairs in both shifts and subtract
the pairs in their intersection. The shifts can coincide only when the
set is invariant under addition of two. For \(c=9\) this would require
the whole rim. For \(c=8\) the smallest nonempty invariant set has
size four. In all other cases the intersection has size at most \(d-1\).

## Circumference at most seven, including forests

First we show \(2e\le7(n-1)\) for **every** connected graph of
circumference at most seven, by induction on its order. Equality for
\(n\ge2\) requires a graph obtained from copies of \(K_7\) by gluing
graphs together at single vertices.

For \(n\le7\), use \(2e\le n(n-1)\). At a cut vertex split the
graph into two smaller connected graphs of order at least two meeting
only there, with disjoint edge sets. The bounds add exactly, and equality
requires equality in both pieces.

Suppose now that \(n>7\) and there is no cut vertex. The graph has
minimum degree at least two, so it has a cycle. Choose a longest one,
of length \(c\le7\), and a component \(H\) outside the rim. The set
\(A\) of vertices of \(H\) with a rim neighbour sees at least two
distinct labels in total, since otherwise the only label seen would be
a cut vertex. A path between two distinct rim labels with all its internal
vertices in \(H\) has at most three edges. Indeed, a shorter arc on the
rim has length at most three, and replacing it cannot increase the length.

If \(A\) has at least two vertices, join two distinct members of \(A\)
whenever they can choose distinct rim labels. Each such pair must be an
edge of \(H\) and a bridge there, since any path between them inside
\(H\) must have at most one edge. These edges connect \(A\). To see
this, choose a pair witnessing different labels. Each remaining member
can choose a label different from at least one of those two. For
\(|A|=1\), connectivity of this one-vertex subgraph is automatic.

Any component of \(H-A\) would attach to at least two distinct members
of \(A\), as otherwise its sole attachment would be a cut vertex of
\(G\). A path through this component and the path in the connected
bridge subgraph on \(A\) would form a cycle through a bridge. Thus
\(H=A\), and the connecting bridges form a tree with no further edges.

A singleton \(H\) has degree at most three in \(G\). Otherwise choose
a leaf of this tree and fix a rim label of its tree neighbour. The leaf
can see only that label and labels at cyclic distance at least three from
it. When \(c\le7\) the latter labels are at most two consecutive
positions, so the leaf sees at most two rim vertices. Its total degree
is at most three. Deleting the chosen vertex leaves a connected graph,
and induction gives \(2e\le7(n-2)+6<7(n-1)\).

This proves the equality description as well. For \(n>7\), equality
would give two copies of \(K_7\) meeting at a vertex. In the final
gluing, each piece contains a copy through the shared vertex. A path
entering the shared vertex through six vertices of one clique and leaving
through four vertices of the other gives \(P_{11}\). Consequently in
our range the edge bound is \(\lfloor(7(n-1)-1)/2\rfloor\).

## Longest cycle of length nine

Put \(t=n-9\). All outside vertices are independent. Otherwise some
outside edge incident with a vertex seeing the rim can be followed by
all nine rim vertices, giving \(P_{11}\). Such an edge exists in each
nonsingleton outside component. The union of all attachment sets contains
no consecutive labels. Two different outside vertices at consecutive
labels would be the endpoints of a path using the long arc through all
nine rim vertices. A single vertex at both labels is already excluded.

Thus all \(t\) outside vertices together with the successors of a largest
attachment set are independent, giving \(\alpha\ge t+d\).

For \(d\ge2\), at least six pairs are missing on the rim. Suppose at
most five are missing and take the induced graph on the rim and an
outside vertex with two or more rim neighbours. Every nonadjacent pair
\(u,v\) on the rim has degree sum at least \(2\cdot8-5-1=10\)
there, because only the pair \(uv\) is charged twice among the missing
pairs. Add missing rim edges one at a time. The resulting clique on the
rim plus the outside vertex has a Hamiltonian cycle.

Undoing each addition preserves such a cycle. If the cycle uses the
added edge \(uv\), deleting it gives a spanning path
\(u=w_1,\ldots,w_{10}=v\). Among the nine indices \(1\le i\le9\),
the sets for which \(uw_{i+1}\) and \(vw_i\) are present before
addition have sizes summing to at least ten. They overlap, and following
the path from \(u\) to \(w_i\), crossing to \(v\), and following the
path backwards to \(w_{i+1}\) closes a spanning cycle. This contradicts
maximality of the 9-cycle.

Combining both missing-pair bounds with at most \(dt\) outside edges
gives the following bounds in order of increasing \(d\).

| \(d\) | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|
| Upper bound on \(e\) | \(36+t\) | \(30+2t\) | \(30+3t\) | \(27+4t\) |

## Longest cycle of length eight

Put \(s=n-8\). Starting at any outside vertex with a rim neighbour,
a path inside its outside component has at most two vertices. Three
could be traversed in reverse and followed by all eight rim vertices.
Hence each outside component is a singleton, an isolated edge, or a star
with at least two leaves and only the centre seeing the rim. Indeed all
neighbours of a vertex seeing the rim have no further outside neighbour.

For an isolated edge, the attachment sets at its two ends have total
size at most four. This is immediate if one is empty or both have size
at most two. Otherwise choose a label \(i\) at the end with the smaller
nonempty set. The other set is contained in
\(\{i,i+3,i+4,i+5\}\) by the distance restriction. To have three or
more members it must equal \(\{i,i+3,i+5\}\). Now the first set has
only \(i\), again by the distance restriction. Counting the outside
edge itself gives at most five edges from this component.

When \(d\le2\), singletons and stars contribute at most two edges per
vertex including attachments, and isolated edges at most five per pair.
For \(d=3,4\), every component contributes at most \(d\) edges per
vertex on average. Using the missing-pair bounds gives

| \(d\) | At most 2 | 3 | 4 |
|---:|---:|---:|---:|
| Upper bound on \(e\) | \(28+\lfloor5s/2\rfloor\) | \(23+3s\) | \(22+4s\) |

Only \(d=4\) can reach any of the three thresholds in the first table.
Rotate labels so some outside vertex \(x\) sees all four even labels.
The odd labels form an independent set \(B\) by the successor rule.

Every outside vertex \(y\) touching \(B\) has exactly one rim neighbour.
For a proof, rotate by an even number so it sees label 1. The vertex
\(y\) is different from \(x\). A second neighbour cannot be 0 or 2.
For a second neighbour \(k\in\{3,5,7\}\) the following is a 10-cycle,
where each bracket denotes an inclusive rim segment traversed in the
indicated direction. A segment with equal endpoints is a singleton.

\[
0,x,[k-1\downarrow1],y,[k\uparrow7],0.
\]

For a second neighbour 4 use the 9-cycle
\(1,y,4,3,2,x,6,7,0,1\). Reflection fixing 1 gives the case of 6.
All these cycles contradict maximality.

Compare each outside component's contribution with four times its order.
A singleton touching \(B\) loses three edges. An isolated edge loses at
least three, or at least five if both ends touch \(B\). A star with
\(r\ge2\) leaves loses at least \(3r\). At the three thresholds the
total loss is bounded above by \(22+4s-e\), which is at most 0, 0 and 4
respectively. This excludes stars and permits at most one isolated edge
or one singleton touching \(B\). In the isolated edge case at least one
end avoids \(B\). We can therefore take \(B\) together with all but
at most 0, 0 and 1 outside vertices respectively, giving independent sets
of sizes at least 9, 16 and 16.

## Reproduction and scope

Run `python3 -B cycles.py` in this directory, or call `cycles.run()`.
It enumerates the rim neighbourhoods and isolated-edge pairs, checks the
explicit successor and predecessor cycles, the consecutive-label paths,
and the mixed attachment cycles, and evaluates every bound above at each
integer order from 11 through 21. The table in the output records the
individual case bounds. The 9-cycle columns for \(d=1,4\) equal the
two expressions in the stated edge cap, and the remaining columns
never exceed their maximum. At the three thresholds the 9-cycle case gives
independent sets of sizes at least 7, 15 and 16.

The induction, component classifications, and Hamiltonian cycle argument
are mathematical steps proved here. The program checks their finite
consequences. It does not enumerate all connected graphs or rely on a
solver result.
