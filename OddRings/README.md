# Balanced six-edge cuts can force repeated colors

[Tour and cut theorem](Family.lean) · [Parity proof](Bundles.lean) · [Tours](Network.lean) · [Insertion](Expanders.lean) · [Three lines](../ThreeLines.md) · [Expander reduction](../ExpanderTours.md)

## A linear number of failures

**[Theorem in Lean](Family.lean).** For each integer `m ≥ 2` there is a simple bipartite quartic graph on `72m` cities with these properties.

* Each nonconstant cut has width four or more. Each cut with two or more cities on each side has width six or more.
* The smaller side of each cut has at most `2334` times its width in cities.
* A proper four-edge-coloring exists.
* For **each** such coloring there are `m` disjoint balanced shores of width six. Their boundaries are also pairwise disjoint.
* In each shore, two or more of the three left exits have the same color. Removal of this color leaves at most two edges of the cut.

The shores and the repeated colors can change with the coloring.
Thus a linear number of cuts violate the first [cubic cut condition](../ThreeLines.md#result).
No test on three shores of width four in a cubic graph is necessary for this conclusion.

Give each edge weight one half to get the feasible point `x`.
Let `L` contain all links between the blocks of nine cities.
For each start, **one list of eighteen tours** has mean cost at most

`(11/9)c·x − c(L)/9`

for all symmetric metrics `c`. Here `c(L)` denotes the sum of the costs of the links.
The [proof](../SixBlocks/README.md#one-repair-edge-in-each-complementary-pair) uses two colors on the links and nine choices of internal edges.
The [general expander problem](../ExpanderTours.md) remains open.

## Four triples of each parity

A proper four-edge-coloring partitions the edges into four perfect matchings.
For each color, the [number of exits](../TripleLines/Colors.lean) from a shore has the parity of its order.
Each internal edge of the matching covers two cities.

Consider eight consecutive gaps, numbered `0` through `7`.
Each gap has three edges. Each two gaps bound a shore.
The shore has even order if and only if the gap indices have the same parity.

Assume that each two gaps of the same parity have at most two edges of each color in total.
Select the four gaps of one parity. For each color its four counts have the same parity.

* A color with odd counts has one edge in each gap.
* A color with even counts has at most two edges in total. Only one gap can contain it.

Let `s` be the number of colors with odd counts.
The twelve edges give `12 ≤ 4s + 2(4−s)`. Thus `s ≥ 2`.
A single gap has three edges. Thus `s` is odd. Thus `s ≥ 3`.

Apply this argument to the two groups of four gaps.
The shore between gaps zero and one has odd order.
Thus each color has odd counts in one group only.
There are only four colors, a contradiction.

The [parity theorem](Bundles.lean) thus gives two gaps of the same parity with four or more edges of one color.
This shore has even order.
All four matching counts on the cut are even. The cut has size six. Thus one or more counts are zero.

For each matching, the left exit count minus the right exit count equals the difference in class sizes in the shore.
The missing color proves that the shore is balanced.
Each other matching has equal numbers of exits on the two sides.
Hence [one color repeats on the left](Balance.lean) and on the right.

This proof concerns simultaneous choices.
A [single prescribed balanced cut](../ThreeLines.md#one-prescribed-cut) permits distinct colors.

## The graph

Use a [block on nine cities](Frame.lean) with classes `0,1,2,3,4` and `5,6,7,8`.
Start with all edges between the classes. Delete

`(0,6), (1,7), (2,8), (3,5), (4,5)`.

The six cities of degree three are the ports.
Use `0,1,2` at the front and `3,4,5` at the back, in that order.

At each of `m` positions put eight blocks in a chain.
Use the opposite bipartition in each second block.
Join the first two backs by three links of equal indices.
Join the next two fronts by the same rule. Alternate to the end of the chain.

Use [two cyclic orders](Orders.lean) on the positions. Their union has expansion parameter `32`.
Use the first order for indices `0,2` and the second for index `1`.
For each index join the first front at each position to the last front at its successor in that order.
Each port has one link. The [graph](Bands.lean) is simple and bipartite.

The three links in gap zero start at the first front.
The next seven gaps are the internal triples of the chain.
The shore between gaps `a < b` has `9(b−a)` cities.
It uses only the first seven blocks. No two positions share a gap edge.
This proves [the two disjointness assertions](Disjoint.lean).

## Cuts and expansion

Each cyclic order contributes two or more edges to each nonconstant cut of the positions.
The three orders give minimum cut six. The third order cannot increase the expansion parameter.

The [projection proof](../SixBlocks/PortCuts.lean) has two applications.
First replace each position by a chain of eight vertices with triple edges.
Then replace each vertex by a block of nine cities.

In each step, each split piece costs three or more internal cut edges.
Assign each piece the majority bit of its six port ends. Break ties arbitrarily.
The internal cut pays for the changes of port bits, at most three.
Thus the width on the quotient is at most the initial width.

At width below six all quotient bits agree. At most one piece can split.
Count its internal cut and the ports that disagree with the common bit.

* In a [chain](Orders.lean) each nonempty exception costs six or more.
* In a [block](PoleCuts.lean) one exception costs four. Two or more cost six or more.

For pieces of order `a` and quotient parameter `K`, the new parameter is at most `aK + ⌈a/3⌉`.
Indeed, count `a` cities for each vertex on the smaller quotient side and allow `a` more for each split piece.
The two steps give `32 → 259 → 2334`.

## Insertion in a given graph

The [insertion theorem](Expanders.lean) starts from a simple bipartite quartic graph with the two width bounds above.
Choose three edges with no common city. Put the left end first on each edge.
Replace them by one chain of eight blocks.
Join the left ends to its first front and the right ends to its last front, by index.

The two width bounds persist. The expansion parameter increases by at most twelve.
Each proper coloring fails the test on a balanced cut in the chain.

For the [tour proof](Tours.lean), assign two colors to the three edges. Use each color.
In one block the minority color uses one path and the majority color uses two.
For minority index zero use these paths.

```text
0 8 1 5 2 6 4 7 3
1 6 3 8 4
2 7 0 5
```

For minority index `i`, exchange `0` with `i` and `6` with `6+i`.
The back indices exchange `0` with `i`.
The next block reverses this exchange. The [full chain](Routes.lean) preserves all three indices.
Each color covers all cities of the chain.

* For [three complementary pairs](../ThreeLines.md#three-complementary-pairs-without-a-common-coloring), choose paths for each pair. Each pair must use the two colors on the selected edges.
  The four spare edges persist. Start with three edges of distinct colors in a graph that meets the two cubic hypotheses.
  On the new order `n` this gives `6n` tours at `4/3 − 2/(3n)`.
* For [long complementary factors](../CycleMixtures/README.md), one mixed pair suffices.
  The ratio `(67L−82)/(51L−80)` persists with the initial length and cut bounds.
  No new length bound on the blocks is necessary.

The new end links have the initial bits. Thus the same path argument permits more insertions.
