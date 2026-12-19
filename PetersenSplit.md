# Three Eulerian multigraphs can fail on a core of order fifteen

**Result.** A simple 4-regular, 4-edge-connected graph on 15 vertices has a split with no uniform three-member cover.
Even disconnected multigraphs with unlimited edge use fail.
Six connected members suffice.

This answers [Conjecture 10 in the first version](https://zenodo.org/records/24960563/files/tsp43_halfint_np10.pdf#page=10)
and [Conjecture 13(i) in the third version](https://zenodo.org/records/24971816/files/tsp43_bounded_excess_v3.pdf#page=13)
of the preprint deposited by Matteo Fischetti.
The deposit describes the manuscript as unverified.
The finite results through order ten and the third-integral question have different hypotheses.

The metric TSP conjecture at `4/3` remains open.

## The split and the claim

In a 4-regular graph, a split divides the four incident edges at each vertex into two pairs.
For a positive integer `q`, consider `3q` connected spanning multigraphs on the same edges.
Each member has even degrees and uses each edge at most two times.
The conditions are as follows.

- Each edge has total multiplicity at most `2q`.
- At each vertex, `2q` or more members have odd total multiplicity on the first pair.

The second pair has the same parity as the first.
For `q = 1`, these are the conditions of [Definition 5 in the third version](https://zenodo.org/records/24971816/files/tsp43_bounded_excess_v3.pdf#page=5).

Use a connected bridgeless simple cubic graph `G`.
The core is its line graph. Its vertices are the edges of `G`.
At each vertex of `G`, the three incident edges give a triangle in the core.
Each core vertex belongs to two such triangles.
Split its four incident edges by triangle.

**Matching criterion.** The split has a cover if and only if `G` has `3q` perfect matchings that cover each edge `q` times.
Repetitions are permitted. See [the Lean equivalence](LineCore.lean).

The core has degree four and no loops.
Each nonconstant coloring of the edges of `G` with two colors gives two or more mixed vertices.
Connectivity gives one mixed vertex.

A single mixed vertex would have a unique incident edge of the minority color.
A cycle through that edge must change color at a second vertex.
Bridgelessness supplies such a cycle.
Each mixed vertex contributes two core edges to the cut.

The [cubic cut proof](CubicCuts.lean) uses the majority color at each vertex.

## Proof of the criterion

For each member, mark the edges of `G` with even incidence on their first pair.
Even total degree makes the mark independent of the endpoint.
At each core triangle, the three local incidence counts sum to two times the total multiplicity on that triangle.
The three counts cannot all be odd.
Thus each member marks one or more edges at each vertex of `G`.

Each edge receives at most `q` marks by the odd incidence condition.
The three edges at a vertex can receive at most `3q` marks.
There are `3q` members. Thus equality holds.

Each member marks one edge there. Each edge receives `q` marks.
These marks give the required perfect matchings.
This argument uses only even degree and the odd incidence condition.

Now start with the perfect matchings. In each triangle keep the path of length two through the matched label.
The path connects all three vertices. Its degrees are two at the matched label and one at each other label.
The union of the paths is connected and has even degrees.

Each path omits the edge opposite the matched label.
Thus each edge occurs in `2q` members, and each incidence pair has odd sum in `2q` members.

## The Petersen example

The [indexed graph and split](PetersenSplits.lean) have 15 vertices and 30 distinct unordered edges.
Lean checks each hypothesis. Each nonempty proper cut has four or more edges.

Each [Petersen perfect matching](PetersenFactors.lean) has one or five spokes.
Let `a` of the `3q` matchings have five spokes.
The five spokes require `5q` uses. Hence `3q + 4a = 5q`.
Thus `q` is even.

Six explicit perfect matchings cover each edge two times.
Repetition gives each even `q`.

No three even multigraphs meet the odd incidence condition.
This obstruction gives no metric with tour cost above four thirds of the subtour optimum.

## Relation to the walk and tour results

[Wang, Proposition 7.3](https://zenodo.org/records/24630526/files/Wang-Fixed-Terminal-Metric-TSP.pdf#page=15)
gives the matching criterion for support walks on sufficiently long triangle expansions.
It includes the Petersen example and the link with the Berge–Fulkerson conjecture.
For `3q` walks, Wang uses paths with more than `3q` edges.
The core argument above needs no subdivisions.

Replace each Petersen edge by a path of `L` unit edges.
Use different endpoints on the ten triangles and give each triangle edge weight one half.
There are `n = 15(L + 1)` cities and `15L + 30 = n + 15` positive edges.

For `L ≥ 4`, three support walks cannot have total multiplicities at most `4x`.
Each walk can omit at most one edge of a path. Two omissions would isolate an interval.
Thus one edge on each path occurs in all three walks.
The total budget of four forces two or more odd counts on that edge.
Even degrees propagate this parity to the endpoint pair.
Contraction would give the impossible split above.

[Wang, Theorem 7.7](https://zenodo.org/records/24630526/files/Wang-Fixed-Terminal-Metric-TSP.pdf#page=21)
reports a uniform three-walk theorem through `n + 11`.
If that result holds, the first excess for failure lies between 12 and 15.
This does not identify the minimum excess.

[Fixed Hamiltonian tours](MetricBounds.md#six-tours-and-perfect-matchings) give a different necessity question.
All edges of the complete graph are available.
The paths that realize the shortcuts of a tour in the support can change with the metric.
The Lean argument tests different metrics on the same tours.
On long expansions, six fixed tours of arbitrary weights suffice if and only if the double-cover condition holds.
