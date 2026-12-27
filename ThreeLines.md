# Three binary lines and four spare edges

[Tour theorem](TripleLines/Tours.lean) · [Four-edge cuts](TripleLines/Splice.lean) · [Root prices](TripleLines/Root.lean) · [Open conjectures](FourThirds.md)

## Result

Give a loopless quartic multigraph `G` a proper edge coloring with four colors.
Each vertex has one edge of each color. Delete one color to get a cubic graph `H`.
For each of the four choices assume these [two cut properties](TripleLines/Count.lean).

1. Each nontrivial cut has size three or more.
2. If three shores partition `H` and all three boundaries have size four, none has size six in `G`.

Here a nontrivial cut has two nonempty sides.
No bipartition of the vertices is necessary. The first property implies minimum cut four in `G`.
Use the [subtour point](RegularGraphPoint.lean) `x` with weight one half on each edge copy.

**[Theorems in Lean](TripleLines/Tours.lean).** Select the start. Each list works for all symmetric metrics `c` on the same `n` cities.

| Choice before the metric | Number of tours | Upper bound on mean cost |
| --- | ---: | --- |
| A set `Z` of up to four edges | `12` | `(4/3)c·x − c(Z)/6` |
| Equal savings on all edges | `6n` | `(4/3 − 2/(3n))c·x` |

The [four-edge reserve also gives twelve walks](LinkPairs/Walks.lean) with the exact quota for each pair of incident edges.
Thus [twelve tours](LinkPairs/Tours.lean) suffice after path expansion with all rotations and path lengths, including zero.
The mean cost saves one sixth of the cost on the four specified cap edges.

The [sum of the three split prices](TripleLines/Root.lean) is nonpositive for all admissible prices at each root.
The [median inequality](Complementary.md#the-two-price-inequalities) is open for these graphs.

The [proof after root deletion](TripleLines/Root.lean) only needs protection of the four edges at the root.
The [cubic block theorem](CubicLinks/Root.lean) uses this weaker hypothesis.
One color can contain all links, so deletion of that color disconnects the graph.
Even the [full reserve](CubicLinks/Reserve.lean) can hold with this disconnection.
The [two sides](CubicLinks/Partitions.md) can use different cycle partitions.

All three conclusions extend to repeated joins across four-edge cuts.
Use the same color on each port in the two contractions.
Each contraction has four distinct colors at its new vertex. Thus a permutation of the names suffices at each join.
The [Lean composition proof](TripleLines/Splice.lean) takes the common coloring as input.
It does not require the two cut properties on the joined graph.

[Three independent assignments](#three-complementary-pairs-without-a-common-coloring) extend the tour theorem to graphs on which no coloring meets the two cut properties.
On some [simple bipartite expanders](#the-expander-test) of this type each four-edge cut isolates one city.

[A join on six links](#twelve-tours-across-a-six-edge-join) permits each bijection between triples of edges of distinct colors.
Twelve tours suffice even when the paths on the two sides disagree.
[Repeated joins](TripleLines/README.md) preserve four spare edges under different conditions.
Six connected factors on each piece and the stated cubic cut bounds give [eighteen tours at `11/9`](TripleLines/FactorRank.lean).

A [network of blocks with odd or even cycles](SixBlocks/README.md) permits cycles away from the six ports.
The proof uses internal cut bounds and minimum cut six on the quotient.
It selects three interiors for the same boundary colors.
This gives [twelve tours](SixBlocks/Network.lean) even on [expander families](SixBlocks/README.md#expanders-on-which-every-coloring-fails-the-joint-test) where every proper coloring fails the joint test.

## The common bound

There are six factors, one for each unordered color pair.
For a set `P` of paid edges, contract each edge not in `P`.
Keep the edges of each factor for free in its own test.
Write `dᵢⱼ` for the number of components in that test minus one. Put `D = ∑ dᵢⱼ`.

The [reserve theorem](TripleLines/Budget.lean) gives

```text
D = 0    or    2D + 4 ≤ |P|.
```

This holds for all paid sets. It also holds for arbitrary labels constant on the free edges and on the two colors.
In that version each deficit is the number of labels minus one.

**Twelve tours.** Use each factor two times. Each edge occurs six times.
Across the twelve rows [integral connector packing](RepairLaw.lean) needs `2D ≤ |P ∖ Z|` for each `P`.
Thus disjoint connectors can avoid `Z`.

Use two copies of each connector. Apply metric shortcuts.
Each edge has total multiplicity at most eight before shortcuts. On `Z` the bound is six.

**Strict bound.** Use each factor `n` times. The order `n` is even.
Permit `n/2 − 1` connectors on each edge. For `D > 0` use `|P| ≤ 2n` to get

```text
nD ≤ n(|P| − 4)/2 ≤ (n/2 − 1)|P|.
```

Each edge has total multiplicity at most `4n − 2`. Divide by `6n`.

**Prices.** After root deletion, select a paid set of interior edges. Add the root and pay its four edges.
The two ends of a factor at the root have the [same interior label](PartRoot.lean) by parity.
Thus the extension has the same deficit.

The four spare edges pay for all the new edges in the test.
This gives the [interior rank bound](TripleLines/Root.lean) with mass `1/3` on each split and capacity `1/6` for each edge.
The [three state prices](PartColors.lean) at each other vertex have nonpositive sum.

## Three complementary pairs without a common coloring

**[Lean result](TripleLines/Rows.lean).** Select three binary edge assignments. The assignments can differ at each city.
Each assignment and its complement must have even degrees.
Use the same [reserve inequality](TripleLines/Budget.lean) on these six rows for all paid sets.

These conditions suffice for the [tour proof](TripleLines/Tours.lean).
Each edge belongs to three rows. The proof gives the twelve tours with four prescribed savings.
For even order `n` with at most `2n` edges it also gives the strict bound with `6n` tours.

The reserve implies minimum cut four.
A cut of size below six must meet each row.
If one row misses the cut, that row can give the shores different labels.
Pay only the cut and use constant labels in the other rows. Then `D ≥ 1` implies six or more paid edges.
Each of two complementary rows must cross the cut a positive even number of times.

The [root price proof](TripleLines/Root.lean) has a different hypothesis.
It uses the three different local splits at each vertex. Two new rows can use the same local split.

### Substitution along selected edges

Select edges `uᵢvᵢ` of the initial graph. Remove them.
In a new graph select pairs of pins `aᵢ,bᵢ`. Add links `uᵢaᵢ` and `vᵢbᵢ`.
Each link uses the three bits of its initial edge.

Use these [conditions](TripleLines/Passage.lean) in the new graph.

1. For each of the three assignments, partition its edges into two rows.
   Include the selected links in the degree count at the new cities. Each new city must have degree two in each row.
2. In each row, connect `aᵢ` to `bᵢ` for each active pair. Each new city must have a path to an active pin.
3. For each assignment of labels to the new cities, count the pairs of pins with different labels.
   This count must be at most the number of internal edges with different end labels.
   Edge-disjoint paths for all pairs suffice. The paths can use edges from different rows.

**[Substitution theorem](TripleLines/Passage.lean).** These conditions preserve the reserve and the parity of all six rows.

For the proof, use simultaneous labels on the new graph with a common paid set `P`.
Restrict the labels to the initial cities.
Each label in a row occurs at an initial city because an active link carries it there.
Thus all six deficits stay the same. Active paths transmit the required equalities.

At each city form the tuple of its **six labels**.
Pay for an initial edge if its ends have different tuples.
For a removed edge, a link or a pair of pins must have different tuples.
The third condition bounds the total number of these differences by the number of changed internal edges.
Each changed edge belongs to `P`. Apply the initial reserve to the smaller bill.

This use of a single tuple is essential to the argument.
A bound for each row can count the same edge six times.

### Three edges and one complete bipartite graph

Use the [complete bipartite graph](TripleLines/Insertion.lean) with three cities on each side.
Label the two sides `A₀,A₁,A₂` and `B₀,B₁,B₂`. The pins for edge `i` are `Aᵢ,Bᵢ`.
The three diagonal edges give the label bound.

Choose three initial edges. Each binary assignment must use **zero and one** on the chosen edges.
For a proper four-coloring it suffices to choose edges of three distinct colors.
In each assignment give index zero to the unique edge with the minority bit. Use indices one and two for the other edges.
This numbering can change with the assignment.

| Row | Internal paths |
| --- | --- |
| Edge zero active | `A₀ B₁ A₂ B₂ A₁ B₀` |
| Edges one and two active | `A₁ B₁` and `A₂ B₀ A₀ B₂` |

The paths use each of the nine internal edges in one of the two rows.
Each row visits all six cities.
The [frequency and reserve proof](TripleLines/Insertion.lean) also applies to the result.
Each triple of links has the two bit values in each assignment.

## Why a choice of coloring cannot suffice for the cut test

**[Lean obstruction](TripleLines/Series.lean).** Let three nonempty shores partition the cities.
Each has even size and boundary six.
No proper four-coloring satisfies the two cubic cut properties.

Let each triple have minimum cut three. Each boundary then has counts `2,2,2,0` in some order.
Each misses only one color. There are four colors and only three shores.

Thus one color crosses all three boundaries.
Its deletion gives three shores of width four. This contradicts the second cut property.

This proof also applies to nonbipartite graphs. The obstruction concerns the cut test.
A direct reserve proof for a different proper coloring remains open.

### The expander test

A quartic graph has singleton cuts of size four.
Here the six-edge condition concerns cuts with two or more cities on each side.

Let `G` be a simple bipartite quartic graph of minimum cut four with this six-edge condition.
Let `K` bound the ratio of the smaller shore size to the boundary size on each nonconstant cut.
Orient three distinct edges from left to right. No city can meet all three.
Use two copies of `K₃,₃` in series along the three edges.

```text
old left ── first block ── second block ── old right
```

Each line denotes three links. Each link joins pins of the same index.
All other initial edges stay in place.

**[Lean result](TripleLines/Expanders.lean).** The graph stays simple, bipartite and quartic.
The cut bounds hold. The [expansion parameter](TripleLines/Expansion.lean) is at most `K+3`.
The two new blocks and the set of initial cities are three even shores of width six.
Thus **no** coloring can pass the joint test.

For expansion, the [diagonal paths](TripleLines/Expansion.lean) show that restriction to the initial cities cannot increase the cut size.
The smaller side can gain at most twelve cities. Each nonconstant cut has size four or more.

For the six-edge condition it suffices to check one insertion.
A cut with two initial cities on each side already has six edges.
If all initial cities lie together, put two or more new cities on the other side.
The [internal cut and the links](BranchRows/SixGraph.lean) supply six edges or more.

The last possibility is one initial city on a side with one or more new cities.
Let `a ≤ 2` count its removed edges. Let `k` count the new cities on that side.
Let `C` be the internal boundary in the block.

The cut has size at least `4 − a + |k − a| + C`.
For `k = 1` use `C ≥ 3`. For `k ≥ 2` use `C + k ≥ 6` and `a ≤ 2`.

If the initial graph meets the two cubic cut conditions, choose three edges of distinct colors.
On the resulting graph, [the same Lean proof](TripleLines/Series.lean) gives a feasible point and six rows with four spare edges.
The ratio is at most `4/3 − 2/(3n)` for one list of `6n` tours on the new order `n`.
The [asymptotic test](ExpanderTours.md) remains open on unrestricted expanders.

### The distinct colors on a balanced six-edge cut

A balanced shore has the same number of left and right cities.
For each matching, count its exits from the left and from the right.
Their difference is the difference in the two city counts.
An unbalanced cut of size six thus has counts `3,1,1,1` in each proper four-coloring.
On a balanced cut of size six, the three left exits have distinct colors if and only if the counts are `2,2,2,0`.
The right exits then use the same three colors.

**Written observation.** In the family below even the distinct-color test on all balanced six-edge cuts can hold.
The conflict on three shores still applies to all possible colorings.

Let each initial cubic triple have minimum cut three.
Choose three disjoint edges of distinct colors from a connected cubic triple.
The triple must stay connected after their removal.
Keep the three colors on the links. In each block use the fourth color on the three diagonal edges.

On `Aᵢ Bⱼ` for `i ≠ j` use the link color of the third index.
This gives a proper coloring.

Delete a color. The graph on the initial cities stays connected.
If a link color disappears, at most two edges of its initial cubic triple were removed.
If the fourth color disappears, use the choice of the three edges.
Each new block retains a six-cycle or a six-cycle with one more edge.
Each group of three links retains two or more.

* A cut that splits two or more pieces thus has size three or more.
* If only the initial cities split and the blocks agree, the links replace each initial cut edge.
  If the blocks differ, two or more links cross between them and one initial edge crosses.
* If only one block splits and its neighbors have different values, the other links give two more crossings.
* If its neighbors agree, let `k` count the cities on the other side in that block.
  For `1 ≤ k ≤ 4` the cubic boundary is `≥ 3k − 2⌊k²/4⌋ ≥ 3`.
  For `k = 5` start with the four or more links at the full block. Omission of one city loses at most one link.
* With no split piece, two groups of links cross each nonconstant cut.

Thus each triple has minimum cut three.
The left exits have distinct colors on each balanced six-edge cut.

**[Counterexample in Lean](OddRings/README.md).** The distinct-color test alone fails on a different family.
For each `m ≥ 2` there is a simple bipartite expander on `72m` cities with no nontrivial four-edge cut.
Each proper coloring has `m` disjoint balanced shores of width six with repeated left colors.
The cuts have no edge in common. [Eighteen tours](OddRings/Family.lean) give `11/9` on the same graphs.
The [proof by insertion](OddRings/Tours.lean) also preserves the reserve on a host with three mixed assignments.

### One prescribed cut

**Written consequence of [Traverso Gianini, Theorem 1.1](https://zenodo.org/records/25645081/files/stars-en.pdf#page=2).**
In a bipartite quartic graph of minimum cut four with the six-edge condition, fix one balanced cut of size six.
At least four of the six bijections between the left and right exits occur in proper colorings with three distinct left colors.

To prove this, consider one shore with its six exposed ends.
If a partition of its cities into two nonempty sets has `d` internal edges between them, their full boundaries sum to `6+2d`.
Thus `d ≥ 1`. Equality gives two boundaries of size four.
Each set must then be a singleton. On this two-city shore all six orders work.

On a larger shore the interior is connected and has no bridge.
Add two adjacent cities. Join each to the three ends in the opposite class.
This is a quartic bipartite multigraph, with a single edge between the new cities.
The cited theorem gives five or more orders on this shore. It permits repeated endpoints.

Apply the result to the other shore and invert its orders.
The two sets of orders have four or more members in common.
Select a common order and rename the colors on one side. This gives a coloring on the full graph.
Other cuts can restrict the same choice.

### Initial graphs of unbounded order

**Written proof.** The two insertions apply to an unbounded family with one expansion constant.
A probability argument gives the initial graphs and colors.

On two sets of `m` cities select four independent uniform perfect matchings. Give each matching a different color.
The probability of no parallel edges and no four-cycle has a positive limit.

Count the cycles of length two or four. A pair of parallel edges is one cycle.
Let `X` be their total.

Each cycle with specified colors fixes some permutation entries.
For `d` distinct entries of one permutation the probability is `1/(m)₍d₎`.
The denominator is a falling factorial.
Thus `E X` has a finite limit `λ`. There are finitely many color types, each with equal numbers of edges and vertices.

For each fixed `r`, the ordered lists of `r` disjoint cycles contribute a limit `λʳ` to `E (X)₍r₎`.
Indeed, the choices of disjoint vertices and the probabilities factor up to ratios that tend to one.
For distinct cycles that overlap, some connected component has more edges than vertices.
Each such pattern contributes `O(1/m)` at most.
The finite upper and lower bounds of inclusion and exclusion give `Pr(X=0) → exp(−λ)`.

**Cuts in a triple.** Select the smaller shore, with `a` cities on the left and `b` on the right.
By symmetry use `a ≥ b`. A boundary of size at most four implies `3(a−b) ≤ 4`.

* Let `a = b = t`. The three matchings have at most two exits in total from the left.
  For one matching the probability of `j` such exits is `binom(t,j) binom(m−t,j) / binom(m,t)`.
  Thus the expected number of these shores is at most `C t²m² / binom(m,t)` for an absolute constant `C`.
  For `t = 2` the event implies a four-cycle in a simple graph. The sum for `t ≥ 3` tends to zero.
* Let `a = b+1`. Each matching must send all `b` right cities into the `b+1` left cities.
  The expected number is at most `m (b+1)² / binom(m,b)`.
  For `b = 1` the graph has parallel edges. The sum for `b ≥ 2` tends to zero.

For each sum first check the fixed indices below seven.
For the other indices use `binom(m,t) ≥ binom(m,7)` up to the middle.
There are only four triples.

Thus two properties hold together with probability bounded away from zero.

* The graph is simple.
* In each triple each cut of size at most four isolates a singleton or an adjacent pair.

Above order six no partition can then have three shores of width four.
For the full graph a cut of size at most six has size at most four in some triple, by averaging.
This gives the cut bounds.

**Expansion.** With probability tending to one, the initial graph has parameter `K = 100`.
Let a cut violate this bound. Use `a ≥ b` and `a+b ≤ m`.

For each matching form the symmetric difference of the image of the left set and the right set.
It has fewer than `(a+b)/100` elements.
Thus `a ≤ 0.505m`.

Each of the last three images differs from the first in fewer than `a/25` elements.

Given the first image, there are at most `N = (25 e m/a)^(a/25)` possible images for each of the other three matchings.
Indeed, the symmetric difference determines the image.
In the expansion of `(1+u)^m` set `u = a/(25m)` and use `(1+u)^m ≤ exp(mu)` to bound the sum through degree `a/25`.

Use all `binom(m,a)` left sets. The probability for this size and choice of larger side is at most

```text
N³ / binom(m,a)² ≤ [ (25e)^(3/25) (a/m)^(47/25) ]^a .
```

The bracket is below `1/2` for `a/m ≤ 0.505`. For each fixed `a` it tends to zero.
The geometric tail bound gives a sum that tends to zero. Exchange the sides for the same estimate.

Thus arbitrarily large initial graphs meet all the requirements simultaneously.
Choose three disjoint edges in three prescribed colors. In the triple of those colors a cut of size three isolates a city.
Removal of the three edges cannot disconnect that triple.
The new graphs have expansion parameter at most `103`.

The [mixture theorem](CycleMixtures/README.md#two-insertions-that-prevent-the-joint-coloring-test) permits a different choice of the three edges.
It needs both colors of a factor pair. Two edges can belong to the same matching.
At initial girth 25 the [series theorem](CycleMixtures/Series.lean) gives `1593/1195` under the stated expansion bound.
The [exit count](CycleMixtures/Exits.lean) gives `301/226` from girth twelve with the [smaller shore bounds](CycleMixtures/README.md#the-tour-bound).
The same two insertions preserve this certificate.

[A distribution of colorings](FactorSwaps/README.md) also suffices at girth ten with the specified small sides below width ten.
A [local exchange](FactorSwaps/Exchange.lean) limits the frequency of a shortest cycle.
The [tour theorem](FactorSwaps/Tours.lean) uses no cut condition on any cubic complement.
The [six-factor theorem](FactorSwaps/SixTours.lean) needs no girth condition in the bipartite case with the same small sides.
It gives a [strict ratio](FactorSwaps/SixFactors.md) but no bound of twelve on the number of tours.

## Twelve tours across a six-edge join

**[Lean theorem](TripleLines/JoinedTours.lean).** Start with two loopless quartic graphs.
Each has a proper four-coloring with the [two cubic cut properties](#result).
Each cut with two or more cities on each side must have six or more edges.

Select three edges of distinct colors in each graph. No city can meet all three selected edges in its graph.
Use an arbitrary bijection of the triples.

For each matched pair `uv,ab`, delete the two edges. Add `ua,vb` or `ub,va` at choice.
These choices are independent. The six new edges are the **links**.

The half-weight point on the result is feasible.
Fix a start. Use one list of twelve tours for all symmetric metrics.
Its mean cost is at most `4/3` times the value of this point.
The two sides can have different orders.
There is no condition on the paths in their two-color factors.

The [more general version](TripleLines/JoinedTours.lean) uses a coloring only on the first graph.
On the second it suffices to have [six rows](TripleLines/Rows.lean) with the reserve.
Their three bits on the selected edges must agree with the first graph.
All other input conditions still apply.
With two proper colorings, a permutation of the four colors gives this agreement.

**Scope.** The join can exclude all global colorings with the two cut properties.
In the first graph choose adjacent cities `u,v`.
From the six exits of `{u,v}` select two at `u` and one at `v`, with three different colors.
At order four or more a cubic triple with two parallel edges would have a cut of size at most two.

After the join, the pair, the other initial cities and the second graph each have six exits.
All three sets have even size. The [three-shore obstruction](TripleLines/Series.lean) applies.
For simple bipartite inputs, use three disjoint edges on the second side and join opposite classes.
The result is again simple and bipartite.

### A join that preserves the reserve

Use two graphs with six rows each. Match the three bits on each pair of selected edges.

First suppose that each active pair of ends reconnects in the complete row after the join.
The path can use the two sides. Other cycles can have no active pin.
At most one row can miss all six links.

**[Lean theorem](TripleLines/Join.lean).** With these conditions, the join of two graphs with six rows preserves all four spare edges.
The result can be an input to the next join.
This version uses neither colors nor the lower bounds of six on cuts.

Use the tuple of six labels at each city. A link is unchanged if its two tuples agree.
Each row uses the labels of its own coordinate.
An active edge is free for that row even if its tuples are different.

Write `A,B` for the sums of deficits on the two sides and `D` for the sum on the result.
Let `u,v` count the internal changes on the two sides. Use `L` for the changed links and `X,Y` for the changes on the two initial triples.

The paths make the labels valid on each initial graph.
Each positive side deficit gives one of the bounds

```text
2A + 4 ≤ u + X,      2B + 4 ≤ v + Y,      X,Y ≤ 3.
```

* If there are unchanged links and all have the same tuple, then `D ≤ A+B`.
  Each initial pair with distinct tuples has a changed link. Thus `X,Y ≤ L`.
* If two unchanged links have different tuples, then `A,B > 0` and `D+1 ≤ A+B`.
  Each row has a common label. One row has two or more.
* If all six links change, then `D ≤ A+B+1`. Each row with an active link has a common label.

These estimates give `2D+4 ≤ u+v+L` for `D > 0`.
For instance in the first case with two positive deficits, `X+Y ≤ L+3`.
When only one side has a positive deficit, its pin count is at most `L`.

### How to dispense with the paths

Return to the hypotheses of the twelve-tour theorem.
A division into two pairs of colors selects one edge of the triple in one row and two in the other.
In the first row parity forces equal labels at the ends of the selected edge.
In the second row, if one active pair has unequal labels, the other has the same two unequal labels.
Indeed, each label must occur an even number of times at the active pins.

[Identify the two labels](TripleLines/Coarsen.lean) in each such row.
Let `m` be the number of these identifications. Use `A,B,D,X,Y,L` **after** the identifications.
Keep `u,v` from **before** the identifications. The initial demand is at most `2(D+m)`.
The new labels are valid in each initial graph.

* Each identification uses a different pair from the three initial edges.
  The number of pairs from `s ≤ 3` edges is at most `s`.
  Thus `m ≤ 3` and `m` or more initial edges on each side have different tuples before identification.
* [Each side](TripleLines/Pins.lean) has no more changes on its initial triple than on its internal edges.
  For a binary cut of size four, at most two selected edges cross. For size six or more, at most three cross.
  Add these inequalities for all classes of equal tuples. Each change counts two times. Thus `m ≤ u,v`.
* [The fifth spare edge](#the-fifth-spare-edge) gives `2A+5 ≤ u+X` if `A > 0`, `X = 3` and one tuple touches all three initial edges.

**[Price proof in Lean](TripleLines/Price.lean).** It remains to prove `2(D+m) ≤ u+v+L`.
Every row has an active link. Thus `D ≤ A+B`.
If one side deficit is zero, all tuples there agree. The other side has at most `L` changes on its initial triple.

Use `2m ≤ 4 + min(u,v)`. If the deficits are zero, use `2m ≤ u+v`.

Let `A,B` be positive. Set `J = A+B−D`.
In each row subtract one from the number of common labels. By inclusion and exclusion the sum is `J`.
It suffices to prove `X+Y ≤ L+2+2J`. The fifth spare edge permits one more unit on the left when it applies.

* For `J ≥ 2` or `L = 6`, use `X+Y ≤ 6`.
* For `J = 0`, all unchanged links have the same tuple. Thus `X,Y ≤ min(3,L)`.
  Only `X = Y = L = 3` can use this unit.
  Each initial edge on the first side then has one changed link. The unchanged ends have the common tuple.
* For `J = 1`, the unchanged links use at most two tuples.
  Only one coordinate can have two common labels. All other coordinates have one.
  If `L = 0`, that coordinate has an active pair. Its two ends have the same tuple on each side.
  Thus `X,Y ≤ 2`. For `L ≥ 2` the bound follows from `X+Y ≤ 6`.
  The last possibility is `L = 1` and `X = Y = 3`.
  The two pairs with no changed link each see the two tuples.
  The unchanged end of the third pair supplies a tuple on all three. The fifth spare edge applies again.

[Integral repair](RepairLaw.lean) applies to two copies of each row. Each edge occurs at most eight times in total before shortcuts.

### The fifth spare edge

**[Lean result](TripleLines/Budget.lean).** Use a test with `D > 0` and `2D+4 = |P|` in the graph with the specified coloring.
Select a class of equal tuples.
If its width exceeds four, its exits have at most two colors.
The class can be disconnected.

The [binary rank argument](#the-rank-saving) below gives this conclusion as follows.

1. For a nonempty set of marks `T`, the [dimension bound](TripleLines/Detection.lean) is strict.
   The number of distinct tests is larger than the dimension.
   Even with two free parts, `3 dim L < 2|T|` for nonempty `T`.
   Equality in the total estimate thus forces all four sets of marks to be empty.
2. For an even part, suppose one color `a` has two exits.
   Use a triple `a,b,c` and the indicator of that part.
   Equality forces the indicator into the image of the addition map.
   Otherwise its span increases the isotropic dimension by one.
3. In a representation `x+y+z` of the indicator, `x` is constant on `b,c` and `y,z` are constant on `a`.
   Thus `x` changes on the two exits of color `a` and nowhere else in the triple.
   This [contradicts minimum cut three](TripleLines/Deficit.lean).
4. The [summed bound](TripleLines/Six.lean) excludes a count of two for each color at an even part.
   Equality in the cut count forces width four for odd parts and at most eight for even parts.
   Each positive count at an even part is four or more.

If a tuple touches three changed edges of distinct colors, its class has three or more exit colors.
A width-four cut cannot contain all three selected edges under the hypotheses of the join.
Thus [one more unit](TripleLines/Pins.lean) covers the two possible exceptions.

**Limit.** This proof gives the full repair budget after an arbitrary join on three edges of distinct colors.
It gives no new four-edge reserve in that generality. A [different hypothesis](TripleLines/README.md) permits repeated joins even when the paths disagree.

### Why a join can use the reserve

**Written obstruction.** A join of two colored inputs can destroy the reserve for the inherited rows.
Use two copies of a simple input as [above](#initial-graphs-of-unbounded-order).
Choose an edge `uv` of color `d`. Select the edges of colors `a,b` at `u` and the edge of color `c` at `v`.

Use the same choices on the other copy. Match corresponding ends.

Two parallel links join `u` to its copy. The factor `ab` has a separate cycle on these two cities.
Pay only for the four exits of the pair. The deficit sum is positive, so `2D+4 > 4`.
The cut conditions for the inputs put no restriction on four-edge cuts of the result.

This excludes a repeated application of the reserve proof to these fixed rows.
The [twelve-tour theorem](TripleLines/JoinedTours.lean) applies.
The example uses parallel links. It leaves open the case of a simple result with no nonsingleton four-edge cut.

## Why the part count fails

Use a simple quartic graph with a proper four-coloring. Delete the root.
Set one matching free and give all other interior edges price one.
The free parts are `n/2 − 1` pairs and one singleton. The paid set has size `3n/2 − 3`.

The [previous sufficient test](PartPrices.lean) asks for `2(m + q − 1) = 2n − 4` paid edges.
Here `m` counts parts and `q` counts even parts after deletion.
The test fails for all `n > 2`. This refutes the count as a universal method, even for the graphs below.

## The rank saving

Use the full graph. For a partition into `M ≥ 2` free parts let `q` count the even parts.
A part is even if its number of vertices is even. Write `t` for the number of even parts with boundary six.

[Each cut](TripleLines/Budget.lean) has four or more edges.
On an even part each color crosses an even number of times.

A color that crosses uses two or more edges. The other three need three or more. The total is even.
Thus each even part needs eight edges unless its boundary has size six.
At size six the [four counts](TripleLines/Colors.lean) are `2,2,2,0` in some order.

Consequently `2(M + q) ≤ |P| + t`.
The [new rank estimate](TripleLines/Six.lean) pays the full difference.

```text
2D + 4 + t ≤ 2(M + q).
```

Select three colors `a,b,c`.
Mark each even part with six exits if one of the three colors misses its boundary.
Write `T` for the marks. Each has four exits in the triple, two of each of two colors.

Use binary functions `x` of the `bc` labels, `y` of the `ac` labels and `z` of the `ab` labels.
Each function has one value on each free part. Put `s = x + y + z`.

The [addition map](PartDimension.lean) has kernel of dimension two.
Indeed, in a relation, each function is constant along all three colors. Their union is connected.
Its image `W` has dimension `d_bc + d_ac + d_ab + 1`.

Use the binary dot product on odd parts. The form vanishes on `W`.
Two terms in a product share a color. The [vertex sum](PartTriple.lean) cancels along that matching.

Let `R` contain all vectors supported on `T`. The form also vanishes on `W + R`.
The radical has dimension `q`. Thus `dim(W + R) ≤ (M + q)/2`.

Put `L = W ∩ R`. The [binary plane argument](TripleLines/Plane.lean) gives `3 dim L ≤ 2|T|`.
Subtract `dim R = |T|` and add `dim L`. This yields the [triple estimate](TripleLines/Deficit.lean)

```text
6(d_bc + d_ac + d_ab) + 6 + 2|T| ≤ 3(M + q).
```

Add the four estimates. Each pair occurs two times. Each of the `t` parts has a mark three times.
Division by six gives the stated bound. For one free part all six deficits are zero.

## The three lines

For each `s ∈ L` select a representation `s = x + y + z`. The choice need not be linear.
At each part use these three functions of `s` with values in the binary plane.

| Edge color | Value | Reason for transmission |
| --- | --- | --- |
| `a` | `(y+z,y) = (x+s,y)` | The labels `y,z` are constant along `a`. |
| `b` | `(x,x+z) = (x,y+s)` | The labels `x,z` are constant along `b`. |
| `c` | `(x,y)` | The labels `x,y` are constant along `c`. |

Their differences use the three lines of the [four-end plane](BoundaryFlags.md#the-space-at-four-ends).
On unmarked parts the three functions agree. At a mark keep the two functions for the two exit colors.
At an unmarked part keep two copies of the common function.
The two functions agree on an input if and only if that coordinate of `s` is zero.

Let `m` count the distinct functions. The [dimension lemma](TripleLines/Detection.lean) gives `dim L + 1 ≤ m`.
If a coordinate is nonzero on `L`, restrict the domain to its kernel.
This costs one dimension and identifies two distinct functions. Induct on `m`.

For `m > 1` select one function `p`.
A switch for `p` is a part with one copy of `p`.
Use all parts with two copies and an arbitrary subset of the switches.

The [cut count](TripleLines/Transmission.lean) in the triple is at most two edges for each switch.
Indeed, an edge transmits one function. At one end of a crossing edge, the side differs from the test for `p`.
Only one color at that switch can cause the difference.

**[Switch count](TripleLines/Count.lean).** There must be two or more switches by minimum cut three.
Assume there are only two, `X,Y`, and `M ≥ 3`.
On one side there is a nonempty set `U` of parts that cannot switch. Use that side.

The cuts of `U`, `U ∪ X` and `U ∪ Y` have sizes from three to four.
Write `b` for the first size. The number of edges from `U` to `X` is

```text
(b + 4 − |δ_H(U ∪ X)|)/2 ≥ b/2.
```

Equality forces `b = 4` by parity. The three shores `U,X` and their joint complement would contradict the second cut property.
Thus each switch uses more than half the edges of `U`, a contradiction.

Each switch counts for at most two functions. Thus `3m ≤ 2|T|` for `M ≥ 3`.
For `M = 2` use `2m ≤ 2|T| ≤ 4` and `dim L ≤ m − 1`.
The two bounds give the required dimension estimate. For `m = 1` the dimension is zero.

## Composition at a four-edge cut

Let `D₁,D₂` be the sums of deficits on the two shores before contraction.
Each pair meets the cut in two edges. Its label at the new vertex is the [common value](TripleLines/Shared.lean) on those two edges.
For each pair subtract one from the number of common labels. Sum these differences to get `J`.
Inclusion and exclusion give `D = D₁ + D₂ − J`.

If `D > 0` put a shore with positive deficit first.
On the second contraction pay all four ports and the paid interior edges. The reserve gives `2D₂ ≤ |P₂|` for the interior cost.

On the first contraction keep the paid edges of `P` except those internal to the second shore.
A free port can differ from the new vertex only if its label is a second common value for that pair.
Only the two other ports can do this. Thus `2J` additional edges suffice.

The first contraction gives `2D₁ + 4 ≤ |P| − |P₂| + 2J`.
Add the two bounds to get the [same reserve](TripleLines/Splice.lean) at each join.

## A family with six-edge cuts

The arguments in this section are written proofs. The tour and composition theorems above have Lean proofs.

**Base graph.** For `m ≥ 3` use two copies of `(ℤ/mℤ)²` with coordinate vectors `a,b`.
Join left `v` to right `v+d` for `d ∈ {0,a,b,a+b}`. Give each offset a distinct color.
For two distinct offsets the difference has order `m`.
Each factor has `m` cycles of length `2m`.

Thus the number of components before repair has no fixed bound.

The two left vertices `0,a` and the two right vertices `a,a+b` form a square with cut size eight.
The [size test at four vertices](TenCutTours.md#which-cuts-count) needs ten edges.

In each cubic graph the three offsets reduce to `0,a,b` by translation and a change of basis with determinant `±1`.
A shore with sets `X,Y` of left and right indices has cut size `∑ |(X+d) △ Y|` for these three offsets.
Assume the cut has size four or less. Its two counts differ by at most one.

- For equal counts one offset has difference zero. Use this offset as zero and the other two as the new basis.
  Then `Y = X`. If one shift gives `X` again, the other changes a multiple of `m` entries in each direction.
  Thus each shift must change one entry in each direction on a nontrivial cut.
- For unequal counts put the smaller set on the left, with offsets negated if necessary.
  Each translate of `X` lies in `Y` of size `|X| + 1`. Thus each shift adds at most one entry to `X`.
  If one shift gives `X` again, the other must do the same. This gives a singleton shore.

The remaining sets have a single incomplete row and a single incomplete column.
All other rows and columns are constant. At their intersections those constants must agree.
Only the intersection of the two partial lines can differ. Thus `X` is a singleton or its complement.
For unequal counts, a singleton cannot have its three translates in a set of size two.

It follows that cuts of size three isolate a vertex. Cuts of size four isolate an adjacent pair.
No smaller cut occurs. Three shores of width four would imply an order of six. Thus the two hypotheses hold.

**Join at six edges.** Use two such graphs. Delete the ends of a color-zero edge on each.
Join the six ports by color, left to right. Permute the three nonzero color names on the second graph first.
Give the diagonal `a+b` different names in the two graphs.

To check the cut hypotheses, select a deleted color for the cubic test.
Write `u,v` for the two removed vertices of each initial cubic graph.
Their joint boundary has size `k = 4` for adjacent ends and `k = 6` for nonadjacent ends.
All `k` ports have distinct surviving ends by bipartiteness and the simplicity of the base graph.

Split one piece into two nonempty sets. Let `q` count internal edges across this split and `p` count ports on the first set.
In the initial cubic graph the two boundaries have sizes `p+q` and `k−p+q`.
Each has size three or more. These facts force `q ≥ 2`.

- For `q ≤ 1` and `k = 4` the two sides would be singletons.
  For `k = 6` a side has width at most four. It has one or two vertices, each with at most one port.
  A singleton has two internal exits and an adjacent pair has two or more. These bounds contradict `q ≤ 1`.
- If `q = 2`, one side has width at most four unless `k = 6` and `p = 3`.
  One of `u,v` has two or more neighbors in the first set. Add that vertex to the set.
  Its previous width five decreases to four or less. But the enlarged set and its complement each have three or more vertices.
  Thus the exception is impossible.

Consider a cut of size four or less that splits the two pieces. Then `q = 2` in each piece, with no crossing port.
Each small side is a singleton with one port or an adjacent pair with two ports.
The port counts force the two small sides to face each other and have the same size.
Two singletons isolate an adjacent pair in the join.

Two pairs imply `k = 6`. For `k = 4` the opposite set in the piece would also have width four.
For `k = 6` the two ports of the pair complete a path of length three from `u` to `v`.
The removed edge had offset zero. Thus the path offsets from `{a,b,a+b}` satisfy `d₁ + d₃ = d₂`.

Thus the two end colors are the names of `a,b`.
The different diagonal names preclude agreement on both ports.

A cut that splits only one piece is a cut of its initial cubic graph with `u,v` together.
With no split the only nontrivial cut is the join itself.
Thus only singleton cuts, adjacent pairs and the join can have width four or less.

Each piece has `2m² − 2 ≥ 16` vertices.
Three shores of width four would need two disjoint pairs and one more shore.
Its complement of size four rules out a third width of four.
This proves the hypotheses with a six-edge cut between two large cyclic shores.

## Why minimum cut three alone fails

This is a written counterexample for a **fixed** coloring. The excess in the six deficits is unbounded.
It applies even to simple bipartite graphs in which each four-edge cut isolates a vertex.

Use `m ≥ 7` coprime to six. Index `m` disjoint squares `uᵢ vᵢ wᵢ xᵢ` modulo `m`.
Make a cubic graph `K` with these color classes.

| Color | Edges |
| --- | --- |
| `a` | `uᵢ vᵢ` and `wᵢ xᵢ` |
| `b` | `uᵢ xᵢ` and `wᵢ vᵢ` |
| `c` | `wᵢ uᵢ₊₁` |
| `d` | `vᵢ xᵢ₊₂` |

If `a` or `b` is removed, the other three colors form a Hamiltonian cycle.
Start at `wᵢ` with color `c`. Four steps give a change of index `−1` or `3`.
If `c` or `d` is removed, the squares form a ring with steps two or one.
Thus deletion of each color leaves a connected graph without bridges.
It follows that `K` has minimum cut three. A cut of size one or two contradicts the deletion test for a color on the cut.

Replace each vertex of `K` with a pair of vertices in layers zero and one.
Add a rung between them with the missing color.
Replace each edge by its two copies between opposite layers, with the initial color.
This gives a proper four-coloring of a simple bipartite quartic graph `G`.

**Cuts.** Remove a color `j`. Write `B` for the graph after removal of `j` from `K`.
For a cut in the lift let `A` be the pairs wholly on the first side and `C` those wholly on the second.
The other pairs are split. The cut has size at least

```text
|δ_B A| + |δ_B C| + number of split pairs with a surviving rung.
```

If `A,C` are nonempty the first two terms give four or more.
If all pairs split, the rung count gives `2m` or more.
In the remaining nontrivial cuts one of `A,C` is empty and there is a split pair.
The first two terms give two or more. One surviving split rung suffices.

If no split rung survives, then `j` is `c` or `d`.
Each split pair has degree three in `B`. The vertices of `B` for these pairs induce a subgraph of a matching.
A single such vertex has three exits and two or more have four or more exits.
This proves minimum cut three for each triple.
With no color removed, the same count uses minimum cut three in `K` and all rungs.
Each cut of size four in `G` therefore isolates one vertex.

**Deficits.** Give the rungs price zero and the other `12m` edges price one.
After contraction the factors have the following component counts in `K`.

- `ab` has `m` squares.
- `cd` has `2m` independent edges.
- Each other pair has `m` paths on four vertices. The two ends of each `c` or `d` edge have distinct partners in the square matching.

Thus `D = 7m − 6`. Even `2D ≤ 12m` fails.
Thus the second cut property has a role in the proof.

**Change of rows.** The [twisted lift theorem](Rungs.md) gives `5/4` on this entire family.
The base is `K`, and all twist bits are one.
The [exact schedule](Rungs/Lists.lean) gives each edge rate `5/8` before shortcuts.
The construction needs no proper coloring.

## Open step

The plane argument uses the second cut property only to rule out a value with two switches.
The example shows that the loss can persist across the four triples.
Can a change of color on selected alternating cycles, or a mixture of colorings, always pay for the split prices on bipartite atoms?

For tours the question is different.
The [six-link proof](#twelve-tours-across-a-six-edge-join) permits disagreement of all three pairs of paths.
[A second proof](TripleLines/Repeated.lean) permits the next join without a new coloring of the host.
Can cycles away from the six links use the same budget as the paths in an arbitrary sequence of joins?
