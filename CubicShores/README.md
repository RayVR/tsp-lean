# Nine walks for a cubic bipartite graph

## The theorem

Let G be a 3-edge-connected cubic bipartite multigraph.
Mark a cut if it has four edges and some perfect matching contains all four.
No two marked cuts may cross.
For an equivalent test, select one root and use the shore away from the root at each marked cut.
Two such shores must be disjoint or nested.

Lean proves three bounds.

* [Nine connected even spanning walks](Walks.lean) use each edge at most eight times in total.
  After the choice of three colors, reserve three specified edges of each color.
  The same construction uses each reserved edge at most six times.
* On `n = 2k ≥ 6` vertices, a list of [9k tours](Tours.lean) has mean cost at most
  `(4/3 − 2/n)c·x` for each symmetric metric c.
  The point x gives weight `2/3` to each edge copy.
* In the [six-cycle expansion](../SquarePoints.md#unequal-squares-on-six-cycles), each square can have its own light weight in `[1/3,1/2]`.
  All orders of the slots are valid. The [tour bound](Squares.lean) saves one sixth of the sum of the cheaper pair prices.
  Each pair price is the sum of the costs of two opposite sides of one square.

The first result gives the uniform cover in [Haddadan, Newman and Ravi, Conjecture 2](https://arxiv.org/pdf/1707.05387#page=3) with these two hypotheses.
The general and half-integral [four-thirds conjectures](../FourThirds.md) remain open.

## A choice of colors

A [proper coloring](Coloring.lean) with three colors exists for **each prescribed family** of pairwise compatible four-edge cuts.
Each of those cuts gets two or more colors.
Other four-edge cuts can cross them.
This part applies to cuts inside and outside perfect matchings.

Use two [partitions of the edge set](Stars.lean), one into stars at left vertices and one into stars at right vertices.
The two sets of edges X and Y with left and right ends in a shore describe the cut.
The boundary is their symmetric difference.

1. At a [nontrivial three-edge cut](Reduce.lean), contract each shore in turn to a vertex.
   Color both smaller graphs.
   Each color occurs one time at the three contacts. A [permutation of colors](Glue.lean) gives agreement.
   A missed cut cannot cross this split.
   In fact, if a monochromatic cut splits a three-edge shore, its internal part on that shore has three or more edges.
   To see this, add the widths of the two parts of the shore.
   The sum is `3 + 2q`, where q counts these internal edges.
   Each part has width `≥ 3`. Thus `q ≥ 2`.
   If `q = 2`, one part has width three. Two edges in its cut have the same color.
   This contradicts the [color count](Balance.lean) at width three.
   The [two shores together](Corners.lean) must contain six or more edges.
2. In the absence of such a split, select a [minimum prescribed shore](Protect.lean) with four or more vertices on each side.
   Smaller cuts of width four have two or more colors in each proper coloring.
   Replace the opposite shore by two adjacent vertices, one at each type of contact.
   Each new vertex sees two contacts and the new edge.
   The [width argument](Width.lean) excludes a new cut of size one or two.
   The key step treats a cut that separates the two new vertices.
   Each part in the initial shore would then have cut size three and hence consist of a single vertex.
3. Color the exterior first. The two contacts of each type have the same two colors.
   Select one pair of equal color, with one contact of each type.
   In the inside graph these edges are disjoint and have the new edge as a common neighbor.
   A [Hall inequality](Adjacent.lean) gives a [perfect matching](Matching.lean) through the pair.
   [Color the complement](Paint.lean) with the two other colors.
   The [order at the contacts](Ports.lean) agrees after a permutation.
   The chosen cut has two colors. Each other possible missed request survives in the exterior graph.

Each operation decreases the number of edges.
The induction uses [requests in each orientation](Family.lean).
The [translation to vertices](Wiring.lean) uses the three slots at each vertex.

## Connect the cycles

Use the marked cuts as the prescribed family.
Fix one color and keep the other two. They form a disjoint union of cycles.

Each cut between complete cycles lies in the omitted matching.
It has even size since each cycle has as many left vertices as right vertices.
Size four is excluded. Thus each such cut has [six or more edges](MatchingCuts.lean).

Contract the cycles. Each nontrivial partition into t blocks has `≥ 3t` edges between blocks.
Even after a reserve of three edges, `≥ 3(t−1)` remain available.

[Integral repair](../RepairLaw.lean) gives [three disjoint connections](Connectors.lean).
Double one connection in each of three copies of the cycles. Remove redundant pairs.

Repeat for each omitted color.
Each edge occurs in six rows with count one. In the other three rows it can occur two times in at most one row.
[Rotate the reserves](Rotate.lean) through each matching of size k.
In k repetitions each edge has a total of at most `8k−6` uses.
Metric shortcuts give the claimed ratio.

## Independent square weights

The [price argument](Prices.lean) applies to any finite uniform list of cubic walks with three properties.

* Each vertex has two edges of count one in each walk.
* Each edge has count one in two thirds of the walks.
* Each mean count is at most `8a/3` for its light weight a, where `a ≤ 1/2`.

Let H and L be the heavy and light pair prices.
Let U be the price of the two unit edges assigned to this square in the [slot estimate](../HexagonPrices.lean).
Write m for the edge count and I for the indicator of `m ≠ 1`.
The charge is at most

```text
U + 3H/4 + min(H,L)/2 + I (U − H/4) + m max(L−H,0)/2.
```

Use the two means for `H ≤ L` and for `L ≤ H`.
The result is at most `(4/3)(U + (1−a)H + aL) − min(H,L)/6`.
[Sum before the choice of a walk](Weighted.lean).
Only the average price matters.
At three prescribed edges the [price bound](Squares.lean) permits `a ≥ 1/4`.
For weights below `1/3`, check the subtour inequalities separately.

## More cuts than a single charge budget permits

This example and the obstruction below are written proofs.

Use the complete bipartite graph with parts of size four and s, for even `s ≥ 6`.
Replace each vertex by a cycle in the order of the opposite part.
Keep one link for each initial edge. Give its two ends opposite colors by the parity of the sum of their indices.
This gives a cubic bipartite graph with four long cycles and s squares.

A cut of size at most four splits at most two cycles.
Each split costs two or more cycle edges.
If no cycle splits, the cut is an initial cut.
A split of the four initial vertices costs `≥ s` links.
Thus the only proper initial cuts of size at most four isolate one square.

If one cycle splits, at most two links cross.
All unsplit cycles must be on the same side, since their links form a complete bipartite graph of minimum cut `≥ 3`.
At most two vertices of the split cycle are on the other side.
One such vertex gives a cut of size three.
Two must be consecutive and give a cut with adjacent edges.

If two cycles split, no links cross.
All unsplit cycles again have the same side.
Only the two ends of the link between the split cycles can be on the other side.
Again the cut has adjacent edges.

Thus the graph has minimum cut three. The marked cuts isolate the s disjoint squares.
The perfect matching of all links needs two units on each square for the [charge condition](../CubicCharges.lean) with budget six.
This would cost `2s`. The coloring theorem can select the three matchings together.

## Crossing ladders

Even a mixture of perfect matchings with marginal `1/3` can exceed the budget for individual connections.

Use two ladders A and B, each with `g+1` rungs.
Each of the g gaps has two rails.
Each end of a ladder has one black and one white vertex.
Number its ends 0 and 1.

Add one link from end i of A to end j of B for each pair `(i,j)`.
When `i=j`, use the black vertex in A and the white one in B.
When `i ≠ j`, use white in A and black in B.
All four end vertices on each ladder receive one link each.

The result is cubic, bipartite and 3-edge-connected.
Each ladder has no bridge. A cut of size at most two can split at most one ladder.
If no ladder splits, a proper cut costs four links.

If one splits, no link can cross. Its four end vertices have the same side.
A change in one row costs two or more rail edges.
With only two changes there must also be a cut rung.

In a perfect matching the parity of the number of selected rails is the same at each gap of a ladder.
Count matching edges across each prefix of complete rungs to see this.
For odd parity, each gap has one selected rail and each end has one selected link.

The odd events exclude each other.
The selected links would form a diagonal of the two-by-two array.
The two links use the same vertex color in A.
This contradicts the equal sizes of the color classes in A.

For even parity, let q count the gaps with two selected rails.

* If the complement must meet each four-edge cut, then `q ≤ 1`.
  Two full gaps bound a proper interval of rungs.
* Even if three disjoint connections suffice, `q ≤ 3`.
  For `q ≥ 2`, use the `q−1` intervals between successive full gaps and one block for the rest.
  The complement has no edge between blocks.
  Three connections use `≥ 3(q−1)` crossing edges, but only `2q` exist.
  For a random connection, use expectations.
  Conditional edge probabilities of at most `1/3` give the same bound.

Let p be the probability of odd parity on one ladder.
If `q ≤ b` in each even sample and each edge has marginal `1/3`, then

```text
2g/3 ≤ p g + (1−p) 2b.
```

For `g > 6b` this forces `p > 1/2` on each ladder.
The odd events are disjoint, a contradiction.
The first restriction fails for `g ≥ 7` and the second for `g ≥ 19`.

The [mean count theorem](Weighted.lean) needs only the unconditional load.
A repair can use a rail with high probability if the matching contains the two rails together.
The missing step is to meet the marginal and repair bounds in one joint distribution on arbitrary cubic bipartite graphs.
