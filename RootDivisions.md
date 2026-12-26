# The division at the root of a degree block

[Cut hierarchy](DegreeCuts.md) · [Root laws](PathLaws.lean) · [Substitution](PathQuotient.lean) · [Metric theorem](BipartiteDepth.lean)

## The result in Lean

Let `x` be a half-integral subtour point on `n` cities.
A tight set has cut weight two.
On contraction of its tight children and its exterior, the copies of `2x` give a quartic graph.
The root represents the exterior. Keep the four edges at the root distinct.

A Hamiltonian decomposition partitions the edges into two Hamiltonian cycles.
The two pairs of ends at the root give a **division**.
Reversal and interchange of the cycles give the same division.

**Theorem.** Use a tight quotient with two or more children.

* At the top, one Hamiltonian decomposition suffices.
* At arbitrary depth, two decompositions with different divisions at the root suffice.
  There is no condition on their divisions at the children.

The children must have certificates for the [three boundary laws](DegreeCuts.md#parity-at-a-boundary).
Singletons qualify. A [binary split](ChosenQuotient.lean) of tight sets also preserves the certificate.
At other splits, the new [recursive step](PathQuotient.lean) has no depth limit.

Use the top test on the complement of one city.
The [metric bound](TerminalRatio.lean) is four thirds.
If each city has a top certificate, the bound is `4/3 − 2/(3n)`.
These are bounds on the cost of a tour for each symmetric metric.

The [mixed theorem](BipartiteDepth.lean) gives the latter bound when each tight quotient passes one of its four tests.
It includes the new path test, small blocks, and classes of cubic and bipartite blocks.
There is no size bound in the path test.

For a hierarchy of binary splits and path decompositions, [six rooted trees](SixTreeTours.md) keep the same list size at every depth.
For [three fixed tours](SixTreeCycles.lean), one decomposition can also suffice at an internal split.
Each child must accept a triangle on any three pins.
An odd number of children or a singleton child then [suffices](TripleQuotient.lean).

There is also a [test with separate paths](OnePath.md#use-in-a-block).
For each pair in two divisions, select a path whose complement after closure meets each four-edge cut.
The paths need no common decomposition. They give the [three laws](TripleCorners.lean).
For one prescribed pair the [recursive test](ReserveJoin.lean) needs only the requests along one such path.

On a simple quotient with no nontrivial four-edge cut, each path can also be a [trail with one repeated vertex](OneRepeat.md).
At a repeated child the [exchange](VisitChildren.lean) permits a pair as the first request.
Thus the [six-pair condition](VisitBlocks.lean) passes to the parent.

## What to check

One [realization of the quotient cuts](PathQuotient.lean) suffices.
Label the four ports at each child in an arbitrary order.
Delete the root. Keep its edge ends as pins.
Each decomposition gives two paths through all children. The four pins complete the paths at their ends.

Use the same test for all child orders.
The sizes of the singleton and pair cuts give all internal edge counts.
The degrees give the number of root pins at each child.
Thus [equal cuts](CutTransport.lean) give a common bijection of the edges and one permutation of the root pins.

Use this bijection to [move the paths](PathTransport.lean) to the actual child orders.
The two divisions at the root remain different.
One order of the pins puts these divisions at the two required positions.

## One path decomposition

Write `L,R` for the two paths through `d ≥ 2` children. Include the pins in local degrees.
An odd set at a vertex consists of the incidences that have odd multiplicity.

* Law A assigns probability `1/6` to each pair.
* Law `B(D)` assigns probability `1/3` to each pair of division `D`.
  The empty set and the full set have probability `1/6` each.

The three laws in the recursive proof are A and `B(D)` for two different divisions.
At each child, one division is unavailable. The two other divisions and A are permitted.

**Local claim.** A decomposition of division `D` at the root gives A and `B(D)` there.
In each construction all but at most one child receive A.
The possible exception receives a permitted `B` law.

Use a second set `F` of edges and pins.
Require even degree in `F` at each child and at the root.
The **turn** at a vertex is the parity of the intersection of `F` with the two incidences of `L` there.

Choose six odd sets with equal probabilities.
Use `L, F, L △ F` and their complements, with the pins included.

* A turn of one gives the six different pairs.
* A turn of zero gives the two pairs of the local path division two times each, plus one empty and one full set.

This [pattern calculation](PathTurns.lean) also covers a constant second pattern.
At the root, prescribe one pin from each path for A. Prescribe no pins for `B(D)`.

The only restriction on the child turns is that their sum modulo two equals the root turn.
Count each internal edge at its two ends.

For sufficiency, subtract the contributions of the root pins from the specified turns on each path.
Each remaining boundary has even size. Each path is connected.
The [two boundary equations](PathMix.lean) thus have independent solutions. Use their union.

Give all children turn one if `d` has the parity of the root turn.
For the other parity select one child for turn zero.

If all local divisions are unavailable, use a [binary exchange](BundleTours.md#a-binary-exchange).
The new trees have the same boundaries with the same root pins.
At each child the two trees have positive even degrees, with the pins included. Their degrees sum to four.
Thus they each have degree two.

The [exchange](PathSwap.lean) changes the division at some child.
That division is permitted. Use that child for turn zero.
This proves the claim about the local laws.

## The cost of the four mixed sets

Each internal edge is odd in three of the six samples.
The two paths are connected. The four other sets give all choices of a part of `L` and a part of `R`.
The two parts of each path are complementary.

Select a set `P` of paid internal edges.
For each sample add all free edges. Use the number of components minus one as its deficit.
The [four-choice bound](BundleRepair.lean) puts the sum of the four deficits below or at the deficit with free edges alone.

Each of the two paths can connect the free components.
They are disjoint. Thus the latter deficit is at most `|P|/2`.
The [mean deficit](PathSampleRank.lean) is at most `|P|/12`.

The repair adds two copies with probability at most `1/12` on each edge.
All odd sets stay the same. The mean multiplicity is at most `1/2 + 2/12 = 2/3`.

The [Lean rule](PathMix.lean) uses the partition bound.
For an integral list, use two copies of the six samples.
The [integral repair theorem](RepairPack.lean) then permits one repair on each edge across the list.

## Why the root condition matters

**Written example.** A simple quartic graph can have all nontrivial cuts of size six or more and only one division at a specified root.
The new test and the [previous test on child orders](DegreeCuts.md#two-connected-samples-and-their-complements) give different results on this family.

Use the line graph of a simple three-edge-connected cubic graph `H`.
Use [Kotzig's criterion](research/Literature.md#hamiltonian-decompositions-of-line-graphs) and record the division at one vertex.
Each vertex of `H` gives a triangle in the line graph. Each edge `e` gives a label.

In a Hamiltonian decomposition of the line graph, the two cycles split each triangle into a path of two sides and a single side.
The middle label of that path has even degree in the triangle in each color.
The other labels have degree one in each color.
The same parity holds at both ends of a label. Thus the middle labels give a perfect matching `M` of `H`.

The complement of `M` is a Hamiltonian cycle.
In fact the line graph cycles follow that complement, with a detour through each middle label at one of its ends.
Thus the complement can have only one cycle.

For sufficiency, start with a Hamiltonian cycle of `H`.
Select the end of each detour independently.
The opposite choices give the other cycle of the line graph.

If `e` belongs to a Hamiltonian cycle of `H`, the two distinct matching edges at its ends give the two cross divisions.
Suppose `H` is Hamiltonian but no Hamiltonian cycle contains `e`.
Then only the division by ends is possible.

### A forced division

Use the Petersen graph with outer cycle `01234`, inner cycle `0′ 2′ 4′ 1′ 3′` and spokes `i i′`.
Delete `0`. Subdivide `23` with `v` and add a vertex `u` adjacent to `1,4`.
The vertices `v,u,0′` are the three ports of this graph `F`.

There is no spanning path from `u` to `0′`.
Such a path must use `2 v 3`. Restore `23`, rename `u` to `0` and add `0 0′`.
This gives a Hamiltonian cycle of the Petersen graph.

The number of spokes must be two or four.
Two spokes require an adjacent pair on each five-cycle. These two orders have no common adjacent pair.
With four, use symmetry to omit `0 0′`.
The remaining sides on each five-cycle are forced. They close the shorter cycle `1 0 4 4′ 1′ 1`.

There is a spanning path from `v` to `u` in `F`.

```text
v 2 2′ 0′ 3′ 3 4 4′ 1′ 1 u
```

Use two copies of `F`, and two new vertices `a,b` joined by `e`.
Join `a` to each copy of `v` and `b` to each copy of `u`.
Join the two copies of `0′`.
The two displayed paths give a Hamiltonian cycle.

A Hamiltonian cycle crosses each of the two cuts of size three in two edges.
Its path must use the port `v` at one end.
Thus the cycle needs the two edges from `a` to the copies. The edge `e` cannot occur.

The graph `H` has 24 vertices.
The nine vertices of `F` other than `u,v` have a spanning cycle in the displayed order. The closing edge is `1 2`.
Each of `u,v` has two neighbors on this cycle. Thus a cut through a copy has two or more internal edges.

If all three ports agree, restoration of the Petersen graph gives a lower bound of three internal edges.
Restoration cannot increase the cut size. The ports `u` and `0′` agree. Replace `2 v 3` by `23`.

For the latter bound, the Petersen graph has girth five. A set of up to five vertices has at most its size in edges.
Sets of one and two vertices have cuts of size three or more. For sizes three to five the same bound follows by degree count.

If a cut of size two or less splits one copy, the other is intact. This cut uses no external edge.
The intact copy then forces all three ports of the split copy to agree. This contradicts the lower bound.
With two intact copies the quotient is `K₄`. Thus `H` is three-edge-connected.

Its line graph has 36 vertices. The vertex for `e` has a forced division.
A mixed vertex of `H` has incident labels on each side of a cut of the line graph.
It contributes two edges to that cut.
For a cut with two or more labels on each side and size at most four, there are at most two mixed vertices.

Each side has an unmixed vertex since `H` is simple.
The two unmixed sets each need three or more edges to the mixed vertices.
This uses all six incidences there. The first set has two neighbors of one mixed vertex and one neighbor of the other.
Add the former vertex to that set. The cut in `H` has size two, a contradiction.

### Different tests on the same block

Replace a vertex of `H` away from `e` by a triangle.
Each initial edge has a different attachment.
A cut through the triangle uses two triangle edges. It must also use an external edge or split the connected graph on the other vertices.
Thus the cubic graph retains minimum cut three.

A Hamiltonian cycle uses two edges of the cut of the triangle.
Contraction gives a Hamiltonian cycle. Each initial Hamiltonian cycle also extends.
No Hamiltonian cycle contains `e`.

Use a triangle edge on a Hamiltonian cycle of the cubic graph as the new line graph root.
The two cross divisions occur at this root. The [new connector](PathLaws.lean) applies.
The [short-cycle test](DegreeCuts.md#open-cubic-line-graphs) does not apply at this root.

At the child for `e`, make the division by ends unavailable.
All path decompositions use this division at this child.
No root order passes the previous test with two connected samples for this child order.
There is no limit on the number of triangle expansions.

The example distinguishes two sufficient tests on the same block.
It does not give a counterexample to the metric bound or to a second law at the forced root.

## Remaining question

For one decomposition, the local claim supplies A and one aligned law.
At a forced root the second law remains open in general.
The [three-row rule](SixTreeTours.md#when-one-decomposition-suffices) can avoid this law when the parent needs only a triangle.
The [written construction for cubic line graphs](CubicRoots.md) works even at the forced root above.
At a root that represents a real city only A is necessary.
A general degree block can also lack a Hamiltonian decomposition.
