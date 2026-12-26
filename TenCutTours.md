# Twelve tours across ten-edge cuts

[Half-integral target](FourThirds.md) · [Complementary factors](Complementary.md) · [Lean theorem](TenCutTours.lean)

## Which cuts count

Let `G` be bipartite and quartic. For `k = 1,2,3,4`, use the [cut bound](TenCutPairs.lean) below.

| Minimum number of vertices on each side | Minimum cut size |
| ---: | ---: |
| 1 | 4 |
| 2 | 6 |
| 3 | 8 |
| 4 | 10 |

Count shores with two properties.

- The two classes have equal size on the shore.
- The ten edges of the cut are pairwise disjoint.

Each disjoint family of these shores must have size six or less.

**[Theorem in Lean](TenCutTours.lean).** The point `x` with weight one half on each edge satisfies the subtour constraints.
For each start there is one list of twelve tours with mean cost at most `(4/3)c·x` for all symmetric metrics `c`.
The proof selects the list before the choice of costs.

An arbitrary number of other ten-edge cuts can occur. They can cross.
The [ring below](#arbitrarily-many-disjoint-cyclic-shores) has arbitrarily many disjoint cyclic shores with boundary ten.
The [width test](QuarticWide.lean) and the [limit of two disjoint cyclic shores](GirthPrice/Packing.lean) fail there.

## How to select the colors

Use two complementary 2-factors, red and blue.
A color misses a cut if it has no edge on the cut.

**Small shores.** Let one color miss a nontrivial cut below twelve.
On each side that factor covers all vertices by even cycles.
Thus the side is balanced and each vertex has at most two cut edges.
The cut bound gives six or more vertices on each side. Only ten is possible by parity.

Assume two adjacent vertices on the same side each have two cut edges.
Move one across the cut. The size stays ten.
The other has three or more cut edges. Move this vertex across the cut.
This gives a cut of size at most eight with four or more vertices on each side.

On a side of size `s`, add the cut degrees at the two ends of each of the `s` factor edges.
Each sum is at most three. The sum counts each cut incidence two times. Thus `20 ≤ 3s`.
[Each side has eight or more vertices](TenCutSizes.lean) by parity.

**One instruction at a vertex.** At a vertex with two cut edges, require different colors on them.
Use all ten-edge cuts with eight or more vertices on each side.
The [pair lemma](TenCutPairs.lean) gives one partition into pairs at each vertex that meets all these requests.

Consider two cuts with a common cut edge at the vertex `v`.
Label the sides that contain `v` by zero.
The boundaries of corners `01` and `10` have sum less than twenty.
The common edge goes from `00` to `11`, so the sum omits the two counts of that edge.
One of the two corners has size at most three.

If the requested pairs differ, move `v` across the second cut.
Its size stays ten. The edge unique to the first pair becomes common.
The same argument gives a corner of size at most three from the other two corners, after exclusion of `v`.
Together the small corners give a side with at most seven vertices, a contradiction.

Split each vertex into its two pairs. Use arbitrary pairs at vertices without requests.
The graph on these pairs is bipartite of degree two.
[A perfect matching](TenCutColors.lean) gives one red edge at each pair. Make the rest blue.
A missed cut below twelve must have twenty distinct ends.

## Why six marks suffice

Select one color and contract its components. A cut of this quotient has size ten or more.
Select the inclusion-minimal nonempty shores of cuts of size ten.

Two distinct selected shores `X,Y` are incomparable.
If they meet, the two differences are nonempty unions of components of this color.
Their boundary sizes have sum at most `|δX| + |δY| = 20`.
Each must have size ten, contrary to minimality.
Thus the [minimal shores are disjoint](TenCutMarks.lean).

Put two units at one vertex in each selected shore.
The hypothesis gives a total of at most twelve units for each color.
Each missed ten-edge shore contains a selected shore and receives two or more units.

Partition into `r ≥ 2` parts closed under this color.
For each part add its units to its cut size. Each sum is twelve or more.
The sum counts each edge between parts two times. The [partition bound](AvoidedRank.lean) gives

```text
2 · (number of edges between parts) + 12 ≥ 12r.
```

Thus six copies of the factor can use six disjoint connector sets.
For each color the other color supplies the connectors.
Use two copies of each connector. Each edge occurs six times in its own color and at most two times more.
[Shortcut the twelve walks](QuarticWide.lean). The mean edge count before shortcuts is at most `8/12 = (4/3)(1/2)`.

## Arbitrarily many disjoint cyclic shores

**Written construction.** Start with a large quartic bipartite Ramanujan graph `H` of girth above 64.
Such graphs exist by [Morgenstern, Theorem 4.13(b)](https://www.cs.ubc.ca/sites/default/files/tr/1991/TR-91-11.pdf).
Use `q = 3` and the minimal polynomial of a generator of the multiplicative group of a large even-degree extension.
The generator is a nonsquare and lies in no proper subfield.

Write `N` for the order of `H`. For `57 ≤ s ≤ N/2` a set of `s` vertices has boundary larger than fifteen.
Apply the Laplacian to the indicator minus its mean. The boundary has the lower bound

```text
(4 − 2√3) s (1 − s/N) ≥ (4 − 2√3) · 57/2 > 15.
```

Remove five edges of one perfect matching with distance above 64 between different edges.
Such a choice exists since each fixed-radius ball has bounded size and the order can grow.
The ten free ends are the ports. In the remaining block all port distances exceed 56, also for former mates by girth.

Use an even number `m ≥ 8` of these blocks in a ring. Use classes `L,R` in each block.
Add three links from `L` in each block to `R` in the next.
In each gap add a vertex with two edges to each adjacent block.

In alternate gaps use the two residual `L` ports of each adjacent block.
In the other gaps use the two residual `R` ports of each adjacent block.
Give each new vertex the class opposite its neighbors. The graph is again bipartite and quartic.

**Check all cuts of size at most ten.** Each block has a strict majority side.
The minority has size at most 56, since the five deletions decrease a boundary by at most five.
Its induced graph is a forest. Each tree contains at most one port.

For a tree on `s` vertices with `p ≤ 1` ports, its internal boundary in the block has size `2s+2−p`.
Move it to the majority side. At most `p` new external edges cross. Thus the cut decreases by `2s` or more.

The same count excludes a cut of size zero in the block. It contains cycles by its edge count.

If the majorities differ, there are two or more changes around the ring.
After the moves each change costs five edges, two at the new vertex in the gap.
Thus the initial cut has size ten and no moves were necessary. The cut is not a matching.

If the majorities agree, the other side is a forest.
The new vertices are independent. Each tree in a block has at most one attachment to them.
A nonempty forest on `s` vertices has boundary `2s+2` or more in a quartic graph.
Each component has a leaf of internal degree at most one. Thus the cut is not a matching.

This proves the cut bound with no counted shores.
Each block gives a cyclic shore with a cut of size ten.

## Why the choice matters

**Written obstruction.** Use the same blocks, with five direct links from `L` to `R` in each gap and no new vertices.
The same majority proof applies. Each cut of size ten between blocks uses two full gaps.
Each block is a counted shore.

Replace the deleted matching edges by the links. This gives a perfect matching of the ring.
Add a second matching from the remainder to make the red factor. No blue edge joins different blocks.
Six copies of blue require `6(m−1)` or more connectors between blocks.
Only `5m` links exist. For `m > 6` this factor pair fails the disjoint connector test.

The [disjoint region theorem](CircuitFactors/Regions.lean) gives a different pair.
In each block specify three of its five links to the next block.
Each color then meets each gap.

A missed ten-edge cut must have cycles on each side. The majority proof shows that it uses two full gaps.
Thus each color meets such a cut. The [width theorem for chosen factors](QuarticWide.lean) gives twelve tours.

This obstruction applies to a fixed pair. The tour bound holds here for arbitrary ring lengths.
The [laminar theorem](NestedCutTours.md) handles arbitrary numbers of these cuts when large ten-edge cuts do not cross.
The [boundary theorem](TenCutBoundaries.md) permits crossings if all major cuts have distinct endpoints.
The open step is a joint choice with repeated endpoints and arbitrary crossings.
