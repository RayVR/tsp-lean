# The four-thirds bound for square points

[Proof guide](README.md) · [Results by question](Results.md) · [General metric bounds](MetricBounds.md)

| Fractional edges | Result and scope |
| --- | --- |
| Disjoint half-weight squares | The theorem below permits arbitrary unit paths. |
| Half-weight triangles and squares | [Mixed cycles](#triangles-and-squares) also permit [one pentagon](#one-pentagon-with-triangles-and-squares). |
| Half-weight triangles and two pentagons | The [Lean proof](PentagonRanks.md#the-lean-proof) uses the rank test after contraction. |
| Triangles with up to three squares or pentagons in total | [Three caps](ThreeCaps.md) uses a written argument and an exact certificate. |
| Three walks from a flow | [Three short cycles](ThreeColorWords.md) suffice with triangles. [Four squares](KleinNecklace.lean) can fail. |
| Longer cycles | [Expansions](#expansions-by-longer-cycles) use additional hypotheses. |
| Unequal squares | [Special classes](#unequal-squares) have constructions. The [common light weight reduction](MetricBounds.md#a-common-light-weight-on-all-squares) leaves the general bound open. |
| Two perfect matchings as a construction | [A 50-city example](#a-limit-of-the-two-matching-construction) exceeds the budget before shortcuts. |

**Theorem.** Let `x` be a feasible point of the symmetric subtour relaxation on three or more cities.
Suppose the fractional edges are vertex-disjoint four-cycles with weight one half on each edge.
The list of squares can be empty. The other edges have weight zero or one.

For each symmetric metric `c`, there is a Hamiltonian tour of cost at most `(4/3)c·x`.
The [Lean proof](SquareFourThirds.lean) permits zero distances and puts no restriction on the lengths of the unit paths.
The point `x` need not be extreme or optimal.

A different [square theorem](SquareSwitch/README.md) concerns the graph after contraction of unit paths.
Its two factors are unions of squares. The prescribed visits can form one circuit of unbounded length.

| Lean theorem in `SquareAxes` | Conclusion |
| --- | --- |
| `Point.exact_walks` | For some positive integer `k`, the multigraph `4k·x` splits into `3k` connected even spanning multigraphs. |
| `Point.tours` | One list of Hamiltonian tours has mean cost at most `(4/3)c·x` for all symmetric metrics at the same time. |
| `Point.four_thirds` | For each metric, one tour has the stated cost bound. |

The exact edge counts apply to the walks before metric shortcuts.
The proof gives no polynomial bound on the list size.

[Boyd and Sebő, Theorem 8](https://arxiv.org/pdf/1705.02385#page=11) give the factor `10/7` for this class.
See also the [journal article](https://doi.org/10.1007/s10107-019-01455-3).
Their [donut family and Corollary 4](https://arxiv.org/pdf/1705.02385#page=12) give the lower bound `4/3` in the limit.
Thus the factor in Lean matches the published lower bound.

[Jin, Klein and Williamson](https://doi.org/10.1007/s10107-025-02193-5) give a randomized algorithm with expected factor `4/3` for half-integral cycle-cut instances.
The [comparison of the hypotheses](CycleCuts.md) includes square points that fail the cycle-cut condition.
The proof here uses no cycle-cut hypothesis.

The proof uses the value one half.
The [uniform reduction](MetricBounds.md#a-common-light-weight-on-all-squares) explains why unequal squares matter for the general problem.
The [extension to triangles and squares](#triangles-and-squares) also uses weight one half.
The [unequal case below](#unequal-squares) permits light weights from `4/9` to `1/2` on squares between different heavy circles.
[Unit chords](#longer-cycles-from-unit-chords) allow cycles of unbounded length in the mixed theorem.

[Cycle expansions](#expansions-by-longer-cycles) permit triangles, squares and all longer cycles in the same instance.
The quotient graph must satisfy a girth condition and a separator condition.
The general cases of unequal weights and fractional cycles of length five or more remain open.

## Four active ports on each cycle

Use a simple graph. Each site has degree four, five or six.
Replace each site by a cycle with one port for each incident rail.
A rail is a path of one or more unit edges. Each end has its own port.
The paths are disjoint and cover the cities. Give each cycle side weight one half.

**Theorem.** Suppose that a finite probability law on sets of marked rails has these properties.

- Each rail has probability at most `1/3` of a mark.
- Each site has four unmarked ports. Two marked ports cannot be adjacent on the cycle.
- After deletion of the marked rails, the graph remains connected after deletion of up to two sites.

The [Lean proof](MarkedCycles.lean) gives a feasible subtour point `x`.
One list of tours has mean cost at most `(4/3)c·x` for all symmetric metrics.
Before shortcuts, the edge counts in `3t` walks sum to `4t·x` for some positive integer `t`.

A square has no mark, a pentagon has one, and a hexagon has two.
At a hexagon each of the six rails must have mark probability `1/3`.
These conditions limit the result. The proof does not cover all half-integral points.

### An infinite family of hexagons

Use two sets of `n ≥ 6` sites with indices modulo `n`.
Connect left site `i` to right sites `i+j` for `j = 0,1,2,3,4,5`.
Use the three pairs of shifts `{0,5}`, `{1,2}` and `{3,4}`.
At each site, put the two shifts of each pair at nonadjacent ports.
For example, use the order `1,0,3,2,4,5`.

[Select one pair](SixRing.lean) uniformly. Put a mark on all rails of its two shifts.
This leaves three consecutive shifts, which suffice for [vertex connectivity three](SwitchRing.lean).
The construction starts with the complete bipartite graph on six sites on each side.
It has four-cycles for all `n`. No girth hypothesis is necessary.

### The price of a mark

For a port `z`, let `u(z)` be the lower of the two adjacent side prices.
Give rail `e`, with ports `x,y`, the price

```text
t(e) = 2 · cost(e) + u(x) + u(y).
```

[Select a set](GapExpansion.lean) of marked rails with at most one third of the total price.
Use two copies of each marked rail and one copy of each other rail.
The four unmarked ports at a site are active.
In cyclic order they give [four gaps](GapOrder.lean) of one or two sides each.

At each site select two opposite gaps. Use one copy of each selected side.
These passages give [even degrees](GapParity.lean) with the rail copies.
For each gap let `S` be its side cost and let `A` be the fee `u(z)` at its marked port.
A gap with one side has fee zero.
The price of the choice is the sum of `S` on selected gaps and `A` on omitted gaps.

The [connectivity hypothesis](GapGraph.lean) lets the [circuit argument](#the-cut-condition) connect the active rails.
To [connect the doubled rails](GapAttach.lean), designate one end of each rail by the same end index.
If that port lies in an omitted gap, add two copies of its cheaper adjacent side.
The other port of that side is active.
The cheaper of the two end indices costs at most the sum of the fees on omitted gaps.

Let `h,t` be the two prices at one site and let `B = min(h,t) + (2/3)|h−t|`.
For each gap, `S − A` is the larger side price or the only side price.
Thus each active end has `u(z) ≤ S − A`.
Each opposite pair covers all four active ends.
The [local estimate](GapPorts.lean) is

```text
6B ≤ 4∑ S + 2∑ A − ∑_{active z} u(z).
```

Add the bounds for all sites. The [side cost bound](GapTour.lean) has a correction of `3∑_{marked z} u(z) − ∑_z u(z)` in units of one sixth.
The choice of the marks pays for this correction and the second copies of the rails together.
This gives four thirds.

To check feasibility, apply the tour bound to [cut metrics](RailNecessaryCut.lean).
Each nonconstant cut of the rails has three or more side crossings. The count is even. Thus the cut has four or more side crossings.

## Pentagons with three or more rails across each cut

Let the site graph be simple, five-regular and three-vertex-connected.
Replace each site by a pentagon. The cyclic order of the five incident rails is arbitrary.

Replace each rail by a path of one or more unit edges.
The paths have no common vertices and cover all cities.
Give each pentagon side weight one half.

Write `R` for the total rail cost and `P` for the total cost of the pentagon sides.
The [expansion theorem](FiveRegular.lean) gives a feasible subtour point `x` of cost `R + P/2`.
**One fixed list of tours** satisfies the mean cost bound for each symmetric metric.

| Hypothesis on the site graph | Mean tour cost, at most |
| --- | --- |
| Each nontrivial cut has four or more rails | `(6/5)R + (2/3)P` |
| A perfect matching `A` contains all the rails of each three-edge cut | `(4/3)R_A + (7/6)(R − R_A) + (2/3)P` |

Here `R_A` is the rail cost in `A`. Each bound is at most `(4/3)(R + P/2)`.
For five-edge connectivity, [three-vertex connectivity follows](WideSeparation.lean) from odd regularity.
For three-edge cuts, use **one** matching for all the cuts.
The graph can have a separator of size two after deletion of a matching.

A second list gives the exact counts at four thirds.
For some positive integer `t`, the `3t` walks before shortcuts have total edge counts `4t·x`.
The counts on individual tours can change at shortcuts.

### An example with many three-edge cuts

Start with a loopless cubic graph of edge connectivity three.
Replace each vertex by `K₃,₄` with a four-cycle on the side of size four.
Connect the three vertices on the other side to the three incident edges, one for each edge.

The result is simple and five-regular.
Each copy stays connected after two vertex deletions. These deletions remove at most two external edges.
Thus the site graph stays connected.

A cut that splits a copy has four or more edges in that copy.
Indeed, the smaller part has size `s ≤ 3`, and the internal minimum degree is four.
The lower bound on the cut size is `s(5 − s) ≥ 4`.

Select all external edges and two opposite edges of each four-cycle for `A`.
It contains each three-edge cut.
The cut around each copy has size three. Each perfect matching meets it because the copy has seven vertices.

Remove a perfect matching. The cut has at most two edges left.
Thus three-vertex connectivity after deletion fails.

### Why the matching law exists

With four-edge connectivity, a cut of an odd number of sites has odd size, hence size five or more.
The [odd cut test](OddCutPoint.lean) gives a [matching list](CycleMatching.lean) with frequency `1/5` on each rail.

For a graph with three-edge cuts, [duplicate each rail of A](AugmentedMatching.lean).
The new graph has degree six.
A three-edge cut now has size six.
Each other odd cut had five or more edges. The perfect matching adds one or more.

The odd cut test applies again. [Add the frequencies of the two copies](MatchingProjection.lean) of each rail of `A`.
This gives [frequency one third](PinnedMatching.lean) on `A` and one sixth elsewhere.

### Two links from each triple

Use a graph with free edges. Divide the paid edges into triples.
Each nontrivial cut with no free edge must have three or more other edges.
For **arbitrary signed prices**, the [selection theorem](GroupedRepair.lean) gives a set with these properties.

- The set contains two paid edges from each triple.
- The set and the free edges connect the graph.
- The cost is at most two thirds of the total price of the edges in the triples.

For an edge set `A`, make the edges in its complement free.
Let `r(A)` be the minimum number of paid edges necessary for connectivity.
The [rank function](RepairRank.lean) is integer-valued and supermodular.
The [cut bound](ThreeLinkRank.lean) gives `r(A) ≤ x(A)` for the point with value `2/3` on paid edges and zero on free edges.

The [rounding theorem](RankRounding.lean) applies to each integer supermodular lower bound with fixed integer sums on a partition.
Minimize the linear cost on this section of the unit box.
An [extreme minimizer](RankSection.lean) exists.
Unions and intersections of tight sets stay tight.
They give [classes with integer sums](TightClasses.lean).

Suppose some coordinates are fractional. Each group or class with one such coordinate has a second one.
On the fractional coordinates, the [two partitions](PartitionDirection.lean) give a nonzero direction with all group and class sums zero.

The number of nonempty rows is at most the number of fractional coordinates.
One row is redundant because each partition has the same total.
Small steps of [each sign](RankDirection.lean) preserve feasibility, contrary to extremality.
The integral minimizer gives the required links.

### From matched rails to triples

Fix one matching. Use two copies of each matched rail.
The other rails are active. Each has one copy.
At each site, number the doubled port zero and the active ports one to four in cyclic order.

Let `sⱼ` be the price of the side from port `j` to port `j + 1` modulo five.

Use the cheaper side at port zero to attach the doubled rail. Its price is `f = min(s₄,s₀)`.
The two local choices have these prices.

| Active pairs | Single sides | Price |
| --- | --- | --- |
| `(1,4), (2,3)` | `4,0,2` | `h = s₄ + s₀ + s₂` |
| `(1,2), (3,4)` | `1,3` | `t = s₁ + s₃ + f` |

For the first choice, the doubled rail has an attachment.
For the second, two copies of the cheaper side cost `2f` at a required end.
For an ordinary doubled rail, choose one end by a common fair bit.
A selected bridge has an attachment at each end.
Thus the [mean attachment cost](FiveWalk.lean) in the second choice is `f` without the bridge and `2f` with it.

**The auxiliary graph.** Its vertices are the active rails.
Start with the cheaper of `h` and `t + f` at each site. Its two pairs are free links.
A switch connects ports one and three.
A bridge connects the active ports next to the cheaper sides at the two ends of a doubled rail.

Use one triple for each bridge and its two switches.

Use a cut that avoids the free links.
Let `a` count sites with two active ports on each side. Let `b` count bridges across the cut.
Each mixed site contributes one switch.

If `a ≤ 2`, each color has [three or more pure sites](FivePure.lean).
A site with one port of that color has two or more.
Simplicity gives two distinct neighbors of that color.
One or more of these three sites are pure.
Its four distinct neighbors and the pure site give five sites with that color.
At most two are mixed.

Give each site the color of its active port next to the cheaper side.
Remove the mixed sites and one endpoint of each bridge across the cut.
No rail connects pure sites of different colors that remain.
If `a + b ≤ 2`, a site of each color remains.
This contradicts [three-vertex connectivity](FiveBridgeCut.lean). Thus `a + b ≥ 3`.

### The three possible omissions

[Keep two links](TripleLinks.lean) in each triple.
The [switch lemma](BridgeSwitch.lean) can change the local pairs at a subset of the selected switches to give connectivity with the selected bridges.
The [price bounds](BridgePrice.lean) at one site depend on the omitted link.

| Omitted link | Upper bound | Reason |
| --- | --- | --- |
| Switch at this site | `min(h,t+f)` | The initial choice stays fixed. |
| Bridge | `max(h,t)` | One attachment suffices. |
| Switch at the other site | `max(h,t+f)` | The bridge uses the two ends. |

The bounds sum to `h + t + f + max(h,t)`.
Their mean is `charge(h,t) + f/3`, where `charge(h,t) = min(h,t) + (2/3)|h − t|`.
The selection omits one link in each triple.
Thus these three costs are affine in the indicators of the selected links.
The selection theorem gives a total cost no higher than the sum of the means.

For a marked port `j`, put `fⱼ = min(sⱼ₋₁,sⱼ)`.
Write `S` for the sum of the five side prices.
The [local inequality](SwitchPrice.lean) is

```text
3 charge(hⱼ,tⱼ) + fⱼ ≤ 2S + 2fⱼ − fⱼ₊₂ − fⱼ₊₄.
```

To see this, use `3 charge(h,t) = 2(h + t) − min(h,t)` and `hⱼ + tⱼ = S + fⱼ`.
The sum `fⱼ + fⱼ₊₂ + fⱼ₊₄` is a lower bound for `hⱼ` and `tⱼ`.
For `hⱼ`, use `sⱼ₊₄ + sⱼ ≥ fⱼ + fⱼ₊₄` and `sⱼ₊₂ ≥ fⱼ₊₂`.
For `tⱼ`, use `sⱼ₊₁ ≥ fⱼ₊₂` and `sⱼ₊₃ ≥ fⱼ₊₄`.

The fee terms cancel for equal port frequencies. The [connected walk](FiveBridges.lean) has even degrees.

### The exact local price test

Let `pⱼ` be the probability that port `j` has the doubled rail at one site.
The [local theorem](BridgeCriterion.lean) gives a necessary and sufficient test for the indicated price bound.

```text
∑ⱼ pⱼ · bridgeCharge(s,j) ≤ (2/3)∑ⱼ sⱼ    for all real side prices s
                     ⇔
pⱼ ≤ 1/3   and   1/3 ≤ pⱼ + pⱼ₊₁ ≤ 1/2   for each j.
```

This is a criterion for the charge of this construction. Other tours can have different conditions.
Three binary price vectors give necessity. Give price one to the specified sides and zero to the others.

| Sides of price one | Required inequality |
| --- | --- |
| `j−1, j` | `pⱼ ≤ 1/3` |
| `j−1, j, j+1` | `pⱼ + pⱼ₊₁ ≤ 1/2` |
| All except `j` | `pⱼ + pⱼ₊₁ ≥ 1/3` |

For sufficiency, a [finite check](BinaryFees.lean) covers the 32 binary vectors.
A [decomposition by price](OrderedFees.lean) extends the bound to all real vectors.
Subtract the minimum price. This changes the two sides of the inequality by the same amount.

Write the remainder as a sum of positive multiples of indicators of nested sets.
On this sum, the minimum of the two adjacent prices is additive.
Thus the two passage prices are additive, and their charge is subadditive.

### From signed prices to one list

Use a specified list of matchings. For each signed side price vector, select one connected walk for each matching.
The [mean price](FiveBridgeMean.lean) of the sides is at most two thirds of their total price.
The result holds in each row of the table.

[Signed prices](SignedLoads.lean) give exact counts. For a count `L ≤ K`, constrain `L` and `K − L`.
The two upper bounds force equality.
A [common schedule](FiveSchedule.lean) uses each matching the same number of times.
Each side has mean multiplicity two thirds across the schedule.

Select one set of [shortcuts](ScheduledTours.lean) for each walk.
The [tour bound](PentagonTours.lean) charges each rail with coefficient one plus its frequency in the matching list.
The same tours suffice for all metrics.

## A circuit through many pentagons

**Theorem.** Use a simple graph of degree five. Use a pentagon at each vertex.
The graph must have three edge-disjoint perfect matchings.
After deletion of one matching at a time, the graph must have vertex connectivity three or more.

At each vertex, put the five incident edges in arbitrary cyclic order around the pentagon.
Replace each graph edge by a path of unit edges between its two ports.
Use disjoint paths with one or more edges each. Give the pentagon sides weight one half.

The [result](FiveGraph.lean) gives a feasible subtour point `x` and one list of tours.
Its mean cost is at most `(4/3)c·x` for all symmetric metrics.
Before shortcuts, `3t` walks have exact edge totals `4t·x` for some positive integer `t`.

**Example with four-cycles.** Use two sets of `n ≥ 5` vertices with indices modulo `n`.
Connect left vertex `i` to right vertices `i, i+1, i+2, i+3, i+4`.
Shifts zero, one and four give the three matchings.
The removal of one of them keeps three consecutive shifts.
[Three shifts suffice](SwitchRing.lean) for vertex connectivity three.
For example, left vertices zero and one have common neighbors one and two on the right.

The [family](FiveCirculant.lean) starts with the complete bipartite graph with five vertices on each side.
It has `2n` pentagons and `5n` unit paths. Each site can have a different cyclic order.

### The cut condition

The [general theorem](FiveExpansion.lean) uses a nonempty finite list of perfect matchings.
Each rail occurs in at most one third of the list.
For each matching, color the remaining rails with two colors.
Test only cuts that use the two colors and have an even count of each color at each site.
Each such cut must have three or more sites with two colors.

[Vertex connectivity three](SwitchSeparator.lean) implies this condition for simple graphs.
If each color has a monochromatic site, the set of mixed sites is a vertex cut.
If a color has no monochromatic site, select a site with that color.
It has two rails of that color to different neighbors. The three sites are mixed.

### The price of one circuit

Number the ports from zero to four. Give the matched port number zero.
Use two copies of each matched rail. Each other rail has one copy.
Side `i` joins ports `i` and `i+1` modulo five.
Choose one of the two [passages](FiveWalk.lean) at each site.

| Sides | Pairs of single rails | Local price |
| --- | --- | --- |
| `4,0,2` | `14,23` | `h = s₄+s₀+s₂` |
| `1,3` | `12,34` | `t = s₁+s₃+min(s₄,s₀)` |

Here `sᵢ` is the price of side `i`. The last term of `t` pays for connections to doubled rails.
Give each rail a first end and a second end.
The two choices use all first ends or all second ends.

At a selected end with the second passage, add two copies of the cheaper side next to port zero.
The cheaper of the two global choices costs at most the sum of the fees.
It connects each doubled rail to the circuit.

Start with the cheaper passage at each site.
The pairs give a set of circuits on the single rails.
In an auxiliary graph, each circuit is a vertex. Each site supplies a link between its two passages.
Each proper cut has three or more links by the cut condition.

A [connection](ThirdConnection.lean) costs at most two thirds of the sum of the link prices `|h−t|`.

At a link between distinct circuits, change the pairs to merge the circuits.
The [parity proof](SwitchCut.lean) uses the intersection of two cuts to justify this change.
Thus [one circuit](SwitchCost.lean) costs at most the sum of the local charges
`min(h,t) + (2/3)|h−t|`.

### Why the charges fit the budget

Write `S` for the total side price of a pentagon.
Three times the charge at port zero equals `2S` minus

```text
min(|s₄−s₀| + s₂, s₁+s₃ − min(s₄,s₀)).
```

If this minimum is `−d < 0`, then `s₄` and `s₀` each have value `s₁+s₃+d` or more.
The four other choices of matched port have minimum `d` or more.
Thus [two distinct choices](SwitchPrice.lean) have total charge at most `4S/3`.
The [mean charge](FiveAverage.lean) is at most `2S/3` if no port has more than half the mass.
The rail bound requires the stronger one-third limit.
Thus one matching pays for the rails and the sides together.

The cut condition can fail. For example, take two pentagons with five rails between them.
After deletion of a perfect matching, give two of the four remaining rails each color.
Only two sites are mixed. This limits the circuit argument.

## One pentagon with triangles and squares

**Theorem.** Let the fractional edges of a feasible subtour point be disjoint cycles of weight one half.
Allow one pentagon and arbitrary numbers of triangles and squares.
No other conditions apply to the support, unit paths or cuts.
For each symmetric metric, there is a tour of cost at most `(4/3)c·x`.

The [Lean proof](PentFourThirds.lean) gives two stronger conclusions.

* `OnePentagon.exact_walks` splits `4k·x` into `3k` connected even spanning multigraphs for some positive integer `k`.
* `OnePentagon.tours` gives a single list of tours. Its mean cost meets the bound for all symmetric metrics.

### The cut in the pentagon

The [reduction on squares](OnePentagon.lean) keeps the triangles and the pentagon fixed.
Each pinned square requires a tight cut on which the alternating change of its edge weights has nonzero effect.
The same change on each other square has zero effect.
The pinned square contributes one to the cut. Thus the cut contains at most two pentagon sides.

First try a cut that separates at most one pentagon city from the others.
If no such cut exists, the square requires a pair of adjacent pentagon cities.
Select one such pair for each of these squares.
[Distinct pairs are disjoint](PentCompatible.lean).

To see this, suppose two pairs share one city.
The intersection and union of the two shores are tight by submodularity.
No tight cut can split the two squares and the pentagon. That would cost three or more.
Thus the intersection pins one square with only one pentagon city. This contradicts the need for a pair.

A [rotation](PentRotate.lean) puts the selected pairs at `01` or `34`.
Replace the pentagon by the [three triangles](PentTree.lean)
`(0,1,a)`, `(b,2,c)` and `(d,3,4)`, with new unit edges `ab` and `cd`.
The [expanded point](PentRigidity.lean) is feasible and keeps the necessary tight cuts.

### The walk on the five cities

Use the triangle and square construction with city `2` as the root.
Each triangle has one port with a doubled unit edge. Each port has this role with probability one third.
The [pentagon path](PentPath.lean) omits side `40`.
It uses side `01` if and only if the unit edge at port `0` has one copy.
The same rule applies to sides `12`, `23` and `34` with ports `a`, `d` and `4` in that order.

The [degrees are even](PentDegree.lean) and the [edge counts meet the budget](PentBudget.lean).
For [connectivity](PentConnected.lean), suppose a proper cut misses the walk.
Give `a,b` the color of city `1` and `c,d` the color of city `3`.
In each new triangle the two ports with single unit edges have the same color.
All three new triangles are on the root side of each selected shore.

The [square argument](MixedConnected.lean) then makes each square monochromatic.
Only pentagon sides can be in the cut. Feasibility requires four or more, but the walk omits at most three.

This proof uses one pentagon. Consider two pentagons with unit edges between cities of equal index.
Suppose each pentagon omits side `40` and the unit edge between the two copies of `0` has two copies.
The path rule omits side `01` on each pentagon. This isolates the two cities of index `0`.

### Two pentagons with triangles

The [two-pentagon theorem](TwoPentagons.lean) permits arbitrary triangles and unit path lengths.
The [circuit test](PentagonRanks.md#two-visits-at-one-city) permits two visits at a city on a path of zero steps.
The [two-bit flow test](KleinWalks.md) gives three exact walks, always for two pentagons alone.
It is necessary for three walks when all paths have at least two steps.
For a fixed permutation of the path ends, the [number of walks](PentagonRanks.md#the-lean-proof) can stay fixed.
It uses a fair choice between two complementary sets of sides at each pentagon.
The [integral repair test](RepairLaw.lean) gives [`12k` walks from `3k` retained rows](CapPairTours.lean).
The [written proof with a finite check](ThreeCaps.md) permits three caps per block or at most three labels per block.
The [choice of a triangulation](CapContractions.md#five-labels-in-a-block) increases the label limit to five.
This extension selects the path parities before the side choices.
The same number of walks suffices for these blocks.

The [ring obstruction](PentagonRanks.md#a-limit-for-three-words) applies to the choice of the matching distribution.
Each path still has the correct probability of a second copy.
For [rings of pairs](PentagonRanks.md#why-the-cap-choices-must-communicate), no such distribution suffices with independent choices of sides.
The [twelve-walk construction](PentagonRanks.md#ordered-bundles-of-paths) uses dependent choices. It also permits longer cycles on these rings.
Two pentagons with arbitrarily many squares remain open in general.

## Omit one arc in each cycle

Start with disjoint cycles. Each city has one unit edge to its partner.
A *side* is an edge of a cycle. Each side has weight one half.
Select unit edges that connect all cycles after contraction. The core consists of these edges.

**[Three tours](ArcLabels.lean).** Give each side one of three colors. Check the conditions that follow.

- At each end of each core edge, the two incident sides have different colors.
  The two ends must have the same missing color.
- At each end of each other unit edge, the two incident sides have the same color.
  The two ends must have different colors.
- Orient each cycle. At its core ports, the outgoing sides have distinct colors.

There are three connected even spanning walks with total edge counts `4x`.
After metric shortcuts, the three tours have mean cost at most `(4/3)c·x` for each symmetric metric `c`.
The proof also gives subtour feasibility. Thus the cut constraints on `x` follow from the local tests and core connectivity.

For each color, omit all sides of this color. The [multiplicities](PortArcs.lean) on unit edges are as follows.

| Edge | Condition | Copies | Copies if false |
| --- | --- | ---: | ---: |
| Core | Its missing color is the selected color. | 2 | 1 |
| Other | One end has the selected color. | 2 | 0 |

At each core port, one or two sides remain. The core edge has the same multiplicity as this number.
At each other port, zero or two sides remain. Its unit edge has even multiplicity.

The omitted sides have at most one start on each cycle.
Thus all sides that remain on that cycle lie in one component.
All core ports belong to such components. The core edges connect them.
Each port with no side has a doubled unit edge to a port with two sides.
This gives [connectivity](ArcSpanning.lean).

Each side occurs in two walks. Each unit edge has four copies in total.
The [sum and tour proof](ArcTours.lean) also works for `3k` omissions if the list omits each side `k` times.
Each walk must satisfy the local conditions in `Omission`.

### Cycles of arbitrary length on a complete bipartite graph

For each `p ≥ 3`, use two sets of `p` cycles of length `p`.
Number the cycles and their ports from zero to `p−1`. Calculate the indices modulo `p`.
Join port `i` of left cycle `a` to right cycle `a+i`.
On the right, interchange ports zero and one. Keep the other indices.

The graph of cycles is `K_{p,p}`. The table has `2p²` cities.
The [three-tour theorem](BipartiteLabels.lean) also applies to odd `p`. For `p = 5` it gives ten pentagons.
The graph of cycles has four-cycles for all these sizes. The minimum cut of that graph has `p` edges.

The [core](BipartiteArcs.lean) consists of the edges from left ports zero, one and two.
The first two shifts connect the cycles.
On each left cycle use colors `2, 0, 1, …, 1` in order on the outgoing sides.
Use `2, 1, 0, …, 0` on each right cycle.
The missing color on each core edge is its left port index.
Each other edge has color one at the left end and zero at the right end.

The proof also applies to two sets of cycles of equal size.
Each shift can be an arbitrary permutation between the two sets.
Only the first three permutations must connect all cycles together.
The port order is part of the construction. The proof does not give the bound for all port orders.

### Labels from three-edge cuts

The [label theorem](TightLabels.lean) permits the edges of a nonempty 3-edge-connected cubic graph as labels.
Use the same tests with these changes.

- At each end of a core edge, the two side labels and a third label must constitute a three-edge cut.
  Use the same third label at the two ends.
- For each other unit edge, the two labels at opposite ends must occur together in some three-edge cut.
  The two side labels at each end must agree.
- For each pair of different core ports of one cycle, the outgoing labels must occur together in some three-edge cut.

Use a uniform list of perfect matchings with frequency one third for each label.
Each matching uses one edge of each [three-edge cut](CubicTight.lean).
Omit a side if its label belongs to the matching.
The first test synchronizes the two ends of each core edge.
The second prevents an omitted arc at the two ends of an edge that is not in the core.
The last gives at most one start on each cycle.

This proof applies to cubic graphs without a proper three-edge coloring.
The list can have more than three walks.
The theorem assumes a core and labels with the specified properties. General half-integral cycles remain open.

## Expansions by longer cycles

**[Four-thirds theorem](MixedExpansion.lean).** Start with a simple graph `D` of minimum degree three or more.
Replace each vertex of degree `d` by a cycle of `d` cities.
Use an arbitrary bijection from its incident edges to these cities.

Replace each edge of `D` by a path between the two assigned cities.
These paths, called rails, have one or more edges and have no common cities.
Give each rail edge weight one and each cycle side weight one half.

The graph `D` must satisfy two conditions.

- The girth is six or more.
- Consider two disjoint sets of four or more vertices each with no edge between them.
  Their union must omit six or more vertices.

The resulting table `x` is subtour-feasible.
For some positive integer `t`, one list of `3t` tours works for all symmetric metrics `c`.
Its mean cost is no more than `(4/3)c·x`.
There is also a list of `3t` connected even spanning multigraphs with total edge counts exactly `4t·x`.
The proof gives no fixed value of `t`.

For a regular graph of degree `k`, a [cut test](CycleRegularCut.lean) can replace the separator condition.
This test also gives the connectivity for the stronger cost bound below.
Each cut with four or more vertices on each side must have more than `5 floor(k/2)` edges.
For pentagons this means eleven or more edges.

For the separator condition, color each edge that touches the first set red and the other edges blue.
Give each vertex the majority color of its edges, with blue for a tie.
Each edge across this cut has one end of the other color.

Only vertices in the complement of the union can supply those ends.
Each supplies no more than `floor(k/2)`. Thus six or more vertices are necessary.
For a shore of size `1 ≤ s ≤ 3`, simplicity gives a cut size of `s(k+1−s) ≥ k` or more.

### The cut around one pentagon

Contract the rails to labels. The five labels at one pentagon have ten edges to the other labels.
Each side has five or more labels.
Thus the earlier [test for cuts between cycles](MetricBounds.md#four-thirds-from-cuts-between-cycles) cannot certify this instance.
The new proof selects the doubled rails first.
This choice excludes that cut from the set of cuts that need repair.

### Different cycle lengths

The first step applies to each loopless graph of minimum degree three or more without a bridge.
The [reserve theorem](ReserveLaw.lean) gives a distribution on sets of rails.
Each rail has probability one third of selection.
At each vertex, an even number of rails stay single, with two or more such rails.

Use one port for each incident edge. Add two auxiliary vertices at each vertex of `D`.
Use a fractional perfect matching with these weights at degree `d`.

- Give the edge between the two ports of a rail weight `1/3`.
- Give each edge from a local auxiliary vertex to a local port weight `1/d`.
- Give each pair of distinct local ports weight `(2/3 − 2/d)/(d−1)`.

Each row has sum one. The [odd cut proof](ReserveCut.lean) uses twice these weights.
A cut between the two auxiliary vertices already has weight one in the initial units.
If each auxiliary pair stays together, an odd number of rails cross the cut.
If only one crosses, the cut must separate some local ports, since no rail is a bridge.
The local edges there contribute the other two thirds or more.

Use the decomposition of the matrix into perfect matchings.
Select a rail if the matching pairs its two ports.
The two auxiliary vertices reserve two distinct ports for single rails.
The remaining single ports have local partners.

The conditions on `D` exclude a [bridge](MixedNoBridge.lean).
On each shore of a bridge, each vertex retains two or more neighbors.
Girth six gives six or more vertices on each shore.
Remove the two endpoints. The two remaining sets violate the separator condition.

[Select rails](ReserveFactors.lean) of total cost at most one third of the rail cost.
Use a minimal subset with the same degree parities.
Use two copies of each rail in this subset. The parity equations give two complementary choices of cycle sides.
Each single port touches one selected side.
For a doubled rail, one end touches two selected sides and the other touches none.

Take a cut that crosses no rail or selected side.
Color each rail by the side of the cut that contains it.
For each color, let `U` contain the vertices with a single rail of that color.
[Parity and the two reserved ports](MixedActive.lean) give a nonempty set with induced minimum degree two.
Thus `|U| ≥ 6`.

Assume that the set `X` of vertices with two colors has size five or less.
Let `A` contain the vertices with only the chosen color. Set `T = A ∪ X`.
This set contains `U` and all neighbors of each vertex in `A`.
Thus each vertex in `A` has degree three or more in `T`.

**[Small sets](SmallCore.lean).** In a graph of girth six or more, let `T` have eight or fewer vertices and contain a cycle.
Then six or more vertices of `T` have induced degree two or less.
To see this, [remove vertices](CoreLeaves.lean) of degree zero or one until all degrees are two or more.
Each removal decreases the number of vertices of degree three or more by one or less.
The cycle remains.

If the remaining degrees are all two, the result follows from girth.
If a vertex has three or more neighbors, examine the first two layers of its [ball](CycleBall.lean).
There are three or more neighbors and three or more distinct vertices at distance two.
No two vertices in the second layer are adjacent, since this would give a cycle of length three or five.
Each has one neighbor in the first layer. Each needs a neighbor in the third layer.

This accounts for eight vertices.
The two layers each have size three, with one edge from each first neighbor to a distinct second neighbor.
Only one vertex remains in the third layer.
Thus all six vertices in the layers have degree two.

If `|A| ≤ 3`, then `|T| ≤ 8`.
The six vertices of low degree must all lie in `X`, a contradiction.
Thus [four or more vertices](MixedSpread.lean) have only this color.

The two sets of vertices with only one color have no edge between them.
The separator condition gives six or more vertices with two colors, a contradiction.
Each such vertex gives two or more sides across the cut.
Thus the [repair bound](MixedMetric.lean) can use twelve sides, as in the regular case below.

### The stronger cost bound for equal lengths

Let `D` be [regular of degree k](CycleExpansion.lean).
For odd `k`, each nontrivial cut must have `k` or more edges.

For even `k`, use one copy of each rail.
For odd `k`, use two copies of each rail in a [perfect matching](CycleMatching.lean) of `D`.
The uniform matching law gives a choice with cost no more than `1/k` of the rail cost.

Select the two incident cycle sides at one end of each doubled rail.
Select no side at the other end.
[Alternate the sides](CycleAlternation.lean) on the rest of each cycle.
Each city has even degree. The complement of the selected sides also works.

Consider a nontrivial cut that crosses no selected side and no rail.
Color each rail by its side of the cut.
A single rail means a rail with one copy.
Each color occurs on a single rail, because one end of a doubled rail touches two selected sides.
At each vertex with a single rail of one color, a second single rail has that color.

Trace a selected side to the next port. At a doubled rail, continue on the second selected side.

[Fix one color](CycleSpread.lean). The vertices of `D` with a single rail of this color have induced minimum degree two.
Thus there are six or more such vertices.
If five or fewer vertices have two colors, some vertex has only this color.
It has four or more single rails.

A [ball of radius two](CycleBall.lean) in the induced graph then has nine or more vertices.
Girth six ensures that all the vertices in this count are distinct.

Thus four or more vertices have only the chosen color.
The same argument applies to the other color.
No edge can connect these sets. The separator condition now gives six or more vertices with two colors.
Each corresponding cycle contributes two or more [cut edges](CycleBoundary.lean).

Let `m` count the rails, `R` be their total cost and `P` be the total cost of the cycle sides.
Use the cheaper of the two complementary sets of sides, with cost `p ≤ P/2`.
The [connection bound](ThirdConnection.lean) gives a repair set of cost no more than `(2−2/m)(P−p)/12`.
Use [two copies of each repair edge](CycleRepair.lean) and apply metric shortcuts.
The [tour cost](CycleMetric.lean) is no more than

```text
(1 + (k mod 2)/k) R + (2/3 − 1/(6m)) P.
```

For pentagons the coefficient on the rails is `6/5`.
The coefficient on each part is below four thirds of its coefficient in `R + P/2`.
Short cycles in `D` and small separators remain open in general.

### A 210-city example

This example has a separate proof on paper.
Use two copies of the residues modulo 21.
Connect `i` in the first copy to `i+d` in the second copy for `d ∈ {0,1,4,14,16}`.
The twenty ordered differences of distinct offsets give all twenty nonzero residues.
Thus each pair in one copy has one common neighbor.
The graph is bipartite and has no four-cycle.

Let `H` be the incidence matrix between the copies. Then `HHᵀ = 4I + J`, where each entry of `J` equals one.
On vectors perpendicular to the constants, the operator norm of `H` is two.
For the adjacency matrix `A` of the full graph, the difference of the two copy indicators has eigenvalue `−5`.
Thus `zᵀAz ≤ 2‖z‖²` for each vector with total zero.

For a shore of size `s`, subtract the mean from its indicator to obtain `z`.
The cut has size `zᵀ(5I−A)z ≥ 3s(42−s)/42`.
This is greater than ten for `4 ≤ s ≤ 38`.
Thus the cut test applies to the 42 pentagons, in all cyclic orders.
Longer unit paths give examples of unbounded size.

For a mixed example on paper, remove one edge of `D` before the expansion.
The result has two squares and forty pentagons, with 208 cities for rails of one edge.
Each four-vertex shore was a forest. Its cut had fourteen or more edges.
For `5 ≤ s ≤ 37`, the spectral bound exceeds thirteen.
Thus each cut with four or more vertices on each side retains thirteen or more edges.
Five vertices can supply only ten minority ends, since the maximum degree is five.
The same majority argument proves the separator condition.

Remove a second edge at one endpoint of the first edge.
This gives one triangle, two squares and 39 pentagons on 206 cities.
Each large cut retains twelve or more edges.
Thus the result also applies to this mixture, in all cyclic orders.

## Longer cycles from unit chords

**[Four-thirds theorem](ChordFourThirds.lean).** Start with a feasible point on three or more cities.
Its fractional edges are disjoint triangles and squares of weight one half.
Use these operations in a finite sequence.

- Select consecutive cities `a,m,b` on a fractional cycle. The center `m` must have a unit edge.
  Replace `a-m-b` with `a-p-m-q-b`, where `p,q` are new cities.
  Give the four sides weight one half. Give the chord `p-q` weight one.
- Replace a unit edge by [two pentagons](#substitution-of-two-pentagons) with four unit edges between them.
- [Subdivide a unit edge](ChordSubdivision.lean) into two unit edges.
- [Change the city labels](ChordRelabel.lean) by a bijection.

Each new point is subtour-feasible and satisfies the four-thirds bound for all symmetric metrics.
One positive integer `k` for the start point suffices for all these expansions.
Each expansion has one list of `3k` tours. Its mean cost meets the bound for all symmetric metrics.

Each chord insertion adds two sides to the cycle.
One insertion turns a triangle into a pentagon or a square into a hexagon.
The next insertion can use a new city as the center.
The cycle lengths have no upper bound, but the [positions of the unit chords](ChordTable.lean) matter.
The theorem does not cover arbitrary pentagons with all five unit paths to other cycles.

### Why the list size stays fixed

The [stronger base theorem](MixedFourThirds.lean) gives a list of `3k` connected even spanning multigraphs.
Each edge has total multiplicity at most `4k` times its weight.
Each member contains **all unit edges**.
A [midpoint of two feasible points](ChordMidpoint.lean) preserves this last condition because each unit edge of the midpoint has weight one in the two points.

For a chord insertion, let `A,B` be the counts of `a-m,m-b` in one member.
Keep them on `a-p,q-b`.
Let `l,r,t` be the new counts of `m-p,m-q,p-q`.

| Parities of A and B | l | r | t |
| --- | --- | --- | --- |
| Even, even | 1 | 1 | 1 |
| Odd, odd | 1 | 1 | 2 |
| Even, odd | 1 | 0 | 1 |
| Odd, even | 0 | 1 | 1 |

For equal parities, the remaining edges at `m` have even total and include the unit edge.
Thus their total is two or more.
For different parities, their total is one or more.
Their total over the list is at most `4k`.
Thus [the number of members with different parities](ChordParity.lean) is `2k` or more.

Use `c` for the count of the third row, `d` for the fourth and `p₁₁` for the second.
By symmetry, let `c ≤ d`.
If `c ≥ k`, the table meets all three budgets.
If `c < k`, change `(0,1,1)` to `(1,0,2)` in `k − c` members of the last row.

The new counts of the two single-side choices are `k` and `d + c − k ≥ k`.
Hence each inner side occurs at most `2k` times.
Since `p₁₁ + d ≤ 2k ≤ c + d`, the chord has two copies in at most `p₁₁ + k − c ≤ k` members.

The [schedule](ChordSchedule.lean) keeps the three degrees even.
The chord and one or two inner sides [connect the three cities](ChordWalk.lean) in each member.
Each member keeps all unit edges. This proves the [insertion rule](ChordInsert.lean) without replication.

For [subtour feasibility](ChordFeasible.lean), each new path has cut weight equal to or greater than that of the initial side.
A nontrivial cut with all initial cities on the same side has weight two.

### Substitution of two pentagons

The [pentagon substitution](PentagonFeasible.lean) adds ten cities.
Delete a unit edge `uv`. Add two disjoint pentagons with half-weight sides.
Join `u` to one vertex of the first pentagon and `v` to one vertex of the second.
Use a perfect matching between the four other vertices of each pentagon.
All six new links have weight one.

**All 24 matchings work.** Each pentagon has five unit edges to other vertices and no unit chord.
Each unit edge can receive a pair of pentagons. This also applies to new unit edges.
The number of walks stays at `3k`.
The girth has no restriction. The cut with the two links to the initial cities is tight.

**Connectivity.** Let `m` be the multiplicity of `uv` in one walk.
Use `m` copies of each link to the initial cities.
The internal edges must connect all ten new cities.

Only the two attachment vertices can have odd internal degree.
Their parity must agree with `m`.
The [cut proof](RailPair.lean) then gives a connected even spanning multigraph.

All multiplicities on `uv` are positive and their sum is at most `4k`.
Thus at most `k` of the `3k` multiplicities can be even.
[Put the walks](PairInsertion.lean) in groups of three with two odd multiplicities first.
This gives two possible parity patterns. The even multiplicities can occur in zero to `k` groups.

**Internal edges.** Give the attachment vertex label zero on each pentagon.
Number the first pentagon in cyclic order. Give the ends of each internal unit edge the same label.
The [first pentagon](PentagonSides.lean) uses the sides in the table.
Side `i` joins label `i` to label `i + 1` modulo five.

| Position in the group | Parity of `m` | First pentagon sides | Internal unit edges with two copies |
| --- | --- | --- | --- |
| First | Odd | 0, 1, 3 | 1 |
| Second | Odd | 1, 2, 4 | 2 |
| Third | Odd | 0, 2, 3 | 3 |
| Third | Even | 0, 2, 3, 4 | 3, 4 |

All other internal unit edges have one copy.
For each pattern, the [finite proof](PentagonOrders.lean) checks the second pentagon in each possible order.
Its sides attach label zero and connect the parts of the first pentagon.
Each side occurs at most two times in a group. Each internal unit edge occurs at most four times.

The [general rule](ChordFourThirds.lean) works for two attachment vertices with these two groups of internal walks and the same budget conditions.
The [cut calculation](PairFeasible.lean) preserves subtour feasibility when two unit edges in feasible tables give the two new links.
The [walk test](BudgetCuts.lean) gives a feasibility test for half-integral symmetric tables of degree two with zero diagonal.
A walk budget with ratio less than two forces subtour feasibility.
Each nontrivial cut then has weight more than one, and its weight is an integer.

There is no upper bound on the number of pairs of pentagons.
An arbitrary network of pentagons without the specified pairs remains open.

## Unequal squares

**Theorem.** Let `M`, `H` and `L` be three disjoint perfect matchings on the cities.
The partner maps of `H` and `L` commute. Their edges give disjoint squares.

Give `M` weight one. On square `i`, give `H` weight `1 − aᵢ` and `L` weight `aᵢ`.
Let `x` be the resulting subtour-feasible table.

The [Lean theorem](UnequalSquares.lean) uses two conditions.

- Each real light weight `aᵢ` lies in `[4/9, 1/2]`.
- Each light edge joins two different cycles of `M ∪ H`.

Then `x` is in the convex hull of feasible square points with light weights zero or one half.
The same decomposition applies to all costs.
For each symmetric metric on three or more cities, a tour has cost at most `(4/3)c·x`.

The matchings can have different orders around the cycles.
The cycles of `M ∪ H` can have different lengths.
The proof has no Hamiltonian hypothesis on `M ∪ L`.
The [reduction for the full conjecture](MetricBounds.md#a-common-light-weight-on-all-squares) needs light weights arbitrarily close to zero.
The [bounds by connectivity](#bounds-by-connectivity) permit arbitrarily small weights for quotients of high connectivity.

### Which cuts control the weights

Each cycle of `M ∪ H` is a heavy circle.
Contract each heavy circle to a vertex.
Use one edge of the quotient for each square. It corresponds to two light sides.
Parallel edges have distinct labels.

For weights in `[0, 1/2]`, the [cut criterion](SquareWeights.lean) is exact.
The table is feasible if and only if each nontrivial quotient cut has weight two or more with edge weights `2aᵢ`.
A cut of full circles gives this weight directly.

For a cut that [splits two or more circles](SplitFiber.lean), each split circle contributes one or more from its internal edges.
A cut can also split only one circle.
Each heavy side that crosses has a light side of the same square across the cut.
The opposite heavy side lies in a different circle and has its ends on the same side of the cut.
Thus each heavy crossing costs one with its light side.
The split circle has two or more crossings of unit or heavy edges.

### Two-edge connectivity and half-square choices

Allow each light weight to change to zero, one half or one.
Weight one interchanges the roles of the heavy and light pairs at that square.
Write `a` for the initial vector of light weights, each in `[0,1/2]`.

**[Exact criterion](BridgeSquareHull.lean).** These conditions are equivalent for three or more cities.

- The vector `a` is a convex combination of these choices with feasible square tables.
- The vector `2a` is a convex combination of spanning two-edge-connected multigraphs on the quotient.
  Each quotient edge can have zero, one or two copies.

The Lean statement uses half the multiplicity in the second condition.
The first condition implies the second by the cut inequality for full circles.
For the reverse direction, use a signed price `wᵢ` for each coordinate.
First use only the positive parts of these prices to select a multigraph with cost at most `Σᵢ 2aᵢ max(wᵢ,0)`.

[Add all edges with negative prices](BridgeSquarePrice.lean) to the support and ignore multiplicities.
Give a bridge light weight one and each other edge of this support weight one half.
Give all edges outside the support weight zero.

A bridge with nonnegative price had two copies in the multigraph.
Each edge with negative price receives weight one half or more.
Thus the new vector has price at most `Σᵢ aᵢ wᵢ`.
[Separation](HalfPriceHull.lean) gives the convex combination when the new table is feasible.

**[Feasibility](BridgeSquarePoint.lean).** Each connected set of quotient edges contains a [binary choice](SquareSwitchTour.lean) that gives a tour.
The switches in the tour connect the quotient. Thus they include all bridges.
For each remaining edge, one such tour omits the edge and another uses it.

To omit the edge, delete it before the choice.
To [force its use](ForceSwitch.lean), select a minimum cut between its endpoints.
Keep only that edge and all edges internal to the two shores.
This set is connected. A component cut would permit a smaller cut between the endpoints by symmetric difference.

Select a city cut. Its [price](SquareCutPrice.lean) is affine in the light weights.
Each coefficient is zero or has absolute value two.
Keep the coordinates at zero and one unchanged. Minimize the cut over the free binary choices.

The minimum is nonnegative. At the center, each nonzero free coefficient adds one to this minimum.

If two or more coefficients contribute, the cut has weight two or more.
If only one contributes, use a tour with the cheaper choice there.
If none contribute, use a tour with the prescribed switches.

This [center argument](SquareCutCenter.lean) needs separate witnesses for each coordinate.
It requires no joint law for the binary choices.

**[Metric consequence](BridgeSquareTour.lean).** For `n ≥ 3` heavy circles, the four-thirds bound holds if

```text
0 ≤ aᵢ ≤ 1/2,    Σᵢ across each nontrivial quotient cut aᵢ ≥ 3/2 − 1/n.
```

Individual weights can be zero. The quotient need not be regular.

[Scale the edge weights](WeightedTourBudget.lean) by `2/(3/2 − 1/n)`.
Each cut then has weight two or more.
The [metric reduction](MetricSplit.lean) and [tour bound](MetricThreeHalves.lean) give a quotient tour within the budget `2a` for each metric.

Use [shortest paths](ParityCharacter.lean) for nonnegative edge prices.
The [result](QuotientTwoEdges.lean) uses one copy of each selected edge of an even subgraph and two copies of each repair edge.
Limit each multiplicity to two. Each cut retains two or more copies.
The signed price argument and the half-weight theorem give the metric bound on the cities.

**Limit at the target.** Use a regular quotient of degree `k` with `n ≥ 3` and common light weight `1/k`.
The expected degree in the second condition is two at each vertex.
Each multigraph has minimum degree two, so each with positive weight has degree two everywhere.
Connectivity makes it a Hamiltonian cycle.

Thus this particular decomposition requires a uniform tour cover of the quotient.
The four-thirds bound itself allows larger loads.
This last deduction is a direct degree count on paper.

### Bounds by connectivity

Let `n` count the heavy circles. Require `k` or more edges on each nontrivial quotient cut.
Write `b = (5 − 4/n)/(4k)` and `p = (2 − 2/n)/k`.
The results allow arbitrary orders on the circles.

| Light weights | Lower endpoint | Upper endpoint | Condition |
| --- | --- | --- | --- |
| [Independent](SquareConnectivity.lean) | `2(k−1)/k²` | `1/2` | `k ≥ 3` |
| [Independent](SquareReserve.lean) | `b` | `3/8` | `k ≥ 4` |
| [Independent](SquareTreeMix.lean) | `b` | `3/8 + p/4` | Regular quotient of degree `k ≥ 3` |
| [Common](SquareConnectivity.lean) | `b` | `1/2` | `k ≥ 4` |

The first row gives an exact decomposition into feasible half-weight square points.
For example, `k = 4, 5, 6` give lower endpoints `3/8, 8/25, 5/18`.
The other rows give the metric bound. The two independent intervals in the first two rows overlap for `k ≥ 4`.
A single row must cover all weights. Overlap alone cannot justify a mix of the two intervals.

The [full reduction](MetricBounds.md#a-common-light-weight-on-all-squares) needs the weight `1/k` on a regular quotient of degree `k = 4q`.
The common interval contains this weight for `n ≤ 4`.
The ratio of its lower endpoint to the required weight is `5/4 − 1/n`.
For example, at `k = 4` the lower endpoint tends to `5/16`. The reduction needs `1/4`.

### Selection by signed prices

Set `pᵢ = 2aᵢ`. Keep the edges with `pᵢ = 1`.
The [price lemma](BridgeSavings.lean) requires `k` or more edges on each nontrivial cut with at most one fixed edge.
For `k = 3`, feasibility gives this condition because a two-edge cut has two fixed edges.
For arbitrary real prices `wᵢ`, the lemma gives a spanning subgraph `K` without bridges and

```text
Σᵢ∈K wᵢ ≤ Σᵢ pᵢ wᵢ.
```

Give each fixed edge an auxiliary price of zero. Use `max(wᵢ,0)` on the other edges.
Let `P` be the sum of the auxiliary prices.
The [partition bound](ThirdConnection.lean) gives a connected set `T` that contains the fixed edges and costs no more than `2P/k`.

Select a root. The shores without the root that cross `T` in one edge form a [laminar family](BridgeLaminar.lean).
Each such shore has `k−1` or more cross edges in the complement of `T`.
Adapt the method of [Iglesias and Ravi](https://arxiv.org/pdf/1707.05240#page=7) to these shores.

[Assign two distinct colors](LaminarColors.lean) from a set of `k` colors to each edge in the complement of `T`.
The depth of an edge is the number of shores that contain both endpoints.
Process the edges in order of increasing depth.

For each endpoint, select the largest shore that contains only this endpoint of the edge and still lacks a color.
Select a color that this shore lacks.
If a previous edge crosses a smaller such shore, it must also cross the selected shore.
Otherwise, its depth would be greater than that of the new edge.
Thus the new color also serves each smaller shore.

If the two endpoints give the same color, add a different color.
Fill each unused position with a distinct color.

The first edge across each shore supplies two colors.
Each subsequent edge supplies one or more new colors until the shore has all `k` colors.
Thus [each color](BridgeColors.lean) covers all bridges.

The cheapest color costs no more than `2/k` of the price of the complement of `T`.
Retain `T`, that color and all edges of nonpositive price.
The saving is `(1 − 2/k)² P` or more.
Since `pᵢ ≥ 1 − (1 − 2/k)²`, this covers `Σᵢ (1 − pᵢ) wᵢ`.

### Return to the squares

For a fixed cost table, the [objective](SquareLinear.lean) is affine in the light weights.
Its coefficient on one square is the cost of its two light sides minus the cost of its two heavy sides.
Use these coefficients as prices.
Set the new light weight to one half on `K` and to zero on the other squares.
The cut criterion gives feasibility. The new cost is at most the initial cost.

[Square coordinates](SquareCoordinates.lean) identify the four corners of each orbit of the two commuting partner maps.
The [retained squares](RetainedSquares.lean) contain all fractional edges after the change.
The half-weight theorem now gives the tour bound.
Separation from the convex hull of the finite set of rounded tables would give a signed cost with no such choice.
Thus `FundamentalMatch.square_hull` gives an exact convex decomposition.

### A tour from a tree of switches

There is a [second bound](SquareLightTree.lean) for independent light weights `0 ≤ aᵢ ≤ 1/4`.
Require every nontrivial cut of the quotient to have weight `3 − 3/n` or more with edge weights `2aᵢ`.
This result holds for all nonnegative symmetric costs.

Start with all unit and heavy edges.
A switch on a square replaces both heavy edges with both light edges.
Every connected set of squares contains a [subset that gives one Hamiltonian cycle](SquareSwitchTour.lean) after the switches.

Let `wᵢ` be the signed cost of a switch.
Use the prices `max(wᵢ,0)` and capacities `bᵢ = 4aᵢ/3`.
Each class of a partition into `r ≥ 2` classes has cut capacity `2 − 2/n` or more.
The total capacity between classes is no less than `r(1−1/n) ≥ r−1`.
The [partition theorem](ThirdConnection.lean) gives a connected set with cost no more than `Σᵢ bᵢ max(wᵢ,0)`.
This bound also covers the switches in the subset.

The tour cost is no more than the base cost plus that sum.
Three times this upper bound equals `4c·x` minus the cost of a nonnegative table.
That table uses light weight `4aᵢ` where `wᵢ < 0` and zero elsewhere.
This proves the claim.

### Switches and parity correction

The [metric proof](SquareReserve.lean) applies to `0 ≤ aᵢ ≤ 3/8` if each nontrivial quotient cut satisfies

```text
Σᵢ across the cut aᵢ ≥ (5 − 4/n)/4.
```

Individual weights can be zero. The quotient need not be regular.
The proof uses two connections. Each can save `2/n` on each quotient cut.

Set `d = 2/n`, `tᵢ = 4aᵢ/(5 − 2d)` and `zᵢ = (2 − d)tᵢ`.
Thus `2zᵢ + tᵢ = 4aᵢ`.
The sum of `z` on each nontrivial cut is `2 − d` or more.
The sum of `t` is one or more.

**First tour.** Write `x(a)` for the square table.
Set `yᵢ = zᵢ` for nonnegative switch prices and `yᵢ = 0` for negative prices.
The [tree estimate](SquareLightTree.lean) gives a tour of cost at most `c·x(y)`.

**Second tour.** Split the remaining weight between a connection and a parity correction.

```text
jᵢ = max(tᵢ, 4aᵢ − yᵢ − 1)
sᵢ = (4aᵢ − yᵢ − jᵢ)/2
```

The [split theorem](SquareParityMix.lean) gives `0 ≤ jᵢ,sᵢ ≤ 1/2`, `2sᵢ ≥ zᵢ` and `jᵢ ≥ tᵢ`.
The table `x(j)` is thus subtour feasible.
The table `x(s)` can have cuts of weight less than two.

A cut that splits a circle has [weight two or more](SquareWeights.lean) in `x(s)`.
A nontrivial cut of complete circles has weight `2 − d` or more.
[Give one city per circle](SquareConnection.lean) a deficit of `d`.
These deficits cover all shortfalls and sum to two.
The [partition bound](SubtourConnection.lean) gives a connected graph of cost at most `c·x(s)`.
The [odd-cut theorem](TreeJoins.md#parity-correction-on-odd-cuts) gives a parity correction of cost at most `c·x(j)/2`.

The cheaper tour costs no more than the mean with probabilities `1/3` and `2/3`.
The square table is affine, so

```text
(1/3) c·x(y) + (2/3) c·x(s) + (1/3) c·x(j) = (4/3) c·x(a).
```

For common weights the half-weight theorem gives the upper endpoint.
The [endpoint comparison](SquareLinear.lean) gives the result for each intermediate weight.

### Cuts at the feasibility threshold

A [second criterion](SquareNarrow.lean) allows a minimum quotient cut sum of one.
Assume `0 ≤ aᵢ ≤ 3/8` and that all nontrivial cut sums are one or more.
Call a cut narrow if its sum is less than `5/4`.

Choose two sets of edges `J` and `K`, each of total light weight `1/16` or more.
Each narrow cut must contain all of `J` or all of `K`.
The sets can overlap or coincide.
There is no limit on the number of narrow cuts.

For example, let two rings share a single vertex.
Each ring has three or more vertices and one special link of weight `1/16`.
Use three parallel edges of weight `5/16` each for each other link.

A cut that splits the two rings has weight two or more.
A narrow cut crosses one special link and one other link of the same ring.
Its weight is one. No edge belongs to all these cuts.
Use the two special links as `J` and `K`.

**Proof.** [Give each set one unit](CommonLightCut.lean) in proportion to its light weights.
Use the larger of the two amounts on each edge as `uᵢ`.
Then `Σᵢ uᵢ ≤ 2`, `uᵢ ≤ 16aᵢ` and `uᵢ ≤ 1`.
Each nontrivial cut has total weight five or more with weights `4aᵢ + uᵢ`.

The [general bound](SquareReserve.lean) allows a uniform discount `d ∈ [0,2]` and nonnegative weights `u`.
It requires

```text
nd + Σᵢ uᵢ ≤ 2,
uᵢ ≤ (4 − 2d)4aᵢ,     2(4aᵢ + uᵢ) ≤ 5 − 2d,
Σᵢ across each nontrivial cut (4aᵢ + uᵢ) ≥ 5 − 2d.
```

Set `tᵢ = (4aᵢ + uᵢ)/(5 − 2d)` and `zᵢ = (4aᵢ − tᵢ)/2`.
Then `zᵢ + uᵢ/2 = (2 − d)tᵢ`.
Each connection can use the discount `d` and half the extra capacity `u`.
Use `d = 0` for the two sets above. Use `u = 0` and `d = 2/n` for the uniform cut bound.

At weight `1/k` on a regular quotient of degree `k`, all singleton cuts have sum one.
Each set of positive weight can belong to at most two singleton cuts.
For `n > 4`, the two sets cannot cover them all.

### Exact tree marginal

If the quotient has `nk/2` edges, the [constant table at p](SquareTreeHull.lean) belongs to the tour hull.
This statement holds for all signed symmetric objectives.

Add a constant to each switch price to make all prices nonnegative.
The tree estimate gives a tour with a total shifted switch price of at most `p` times the sum of all shifted prices.
The switched squares connect the quotient. The minimum possible count is `n − 1 = p(nk/2)`.

Subtract the shift. The same bound holds for the initial prices. Separation gives membership.

Use `yᵢ = zᵢ = p` and `tᵢ = 1/k` for all squares in the parity proof.
The interval `b ≤ aᵢ ≤ 3/8 + p/4` gives `p + 1/k ≤ 4aᵢ − yᵢ ≤ 3/2`.
Thus the [metric bound](SquareTreeMix.lean) applies to this larger interval.
The tour hull conclusion applies only to `x(p)` in this argument.

### Connections with even degrees

Let the quotient have degree and minimum cut size `k ≥ 3`. Set `p = (2 − 2/n)/k`.
Select a random connected spanning edge set `T` with a finite distribution.
Each edge must have probability at most `b ≤ 2/k`.

For each outcome, choose capacities `uᵢ ∈ [0,1/2]`.
Their sum must be one or more on each quotient cut with an odd number of edges from `T`.
The [tour bound](SquareJoinLaw.lean) gives four thirds for independent weights in this range.

```text
p + b + E[uᵢ] ≤ 4aᵢ ≤ p + b + 1/2
```

**Lift of one connection.** Write `m` for the cost of the unit matching.
In square `i`, the heavy pair costs `hᵢ` and the light pair costs `lᵢ`.
The [cost of the table](SquarePairCost.lean) is

```text
f(a) = m + ∑ᵢ ((1 − aᵢ)hᵢ + aᵢ lᵢ).
```

[Remove a most expensive heavy edge](SquareForest.lean) from each circle.
The [remaining edges](FiberDelete.lean) connect each circle.
Add the cheaper light edge for each square in `T`.
Each cut of complete circles has the same parity as its quotient cut in `T`.
Each cut that splits a circle has weight two or more in `x(u)`.
The [odd-cut bound](SquareOddLift.lean) thus gives a tour of cost at most

```text
m + (1 − 1/k)∑ᵢ hᵢ + (1/2)∑ᵢ∈T lᵢ + f(u)/2.
```

**Average cost.** Increase each mean capacity to `jᵢ = 4aᵢ − p − b` by interpolation with the constant one half.
This preserves each lower bound on a cut.
Use one tour at `p` and two tours from the lift.
Since `1 − 1/k ≤ 1 − b/2`, the [sum of their expected costs](LiftPrice.lean) is at most `4f(a)`.

**Even connections.** Let `t` be a lower bound on the probability that all degrees in `T` are even.
Use zero capacities in those outcomes. Use `1/k` elsewhere.
With `b = 2/k`, the lower endpoint becomes `(5 − 2/n − t)/(4k)`.

If `t ≥ 1 − 2/n`, the [common interval](SquareEvenInterval.lean) includes all of `[1/k,1/2]`.
A decomposition into Hamiltonian cycles suffices. Give each cycle the same probability.

The last sufficient condition has a limit.
In a non-Hamiltonian quotient each connected even spanning edge set has `n + 1` or more edges.
Each connected spanning edge set has `n − 1` or more edges.
The edge probabilities give a mean size of at most `n`. Thus `t ≤ 1/2`. The condition fails for `n > 4`.

**One specified even connection.** Let `S` be a connected even spanning edge set.
Let `X` be a set of edges. Each cut of size less than `k + 2` must contain at most two edges of `S ∖ X`.
The [construction](SquareEvenReserve.lean) gives the bound above for

```text
0 ≤ t ≤ 4/k²,     t |X| ≤ 1 − t.
```

Use `S` with probability `t`.
For the other outcomes, the [connection estimate](ReserveCycle.lean) gives edge probabilities of at most
`(2/k − t 1[i ∈ S])/(1 − t)`.
Cuts of size `k + 2` or more have sufficient capacity.
An increase of `t/(1 − t)` on each edge in `X` covers the deficits on the small cuts.
The total increase is at most one. Thus the connection estimate can omit it from the price bound.

For example, use a 4-regular quotient. Let each cut with two or more vertices on each side have size six or more.
Let two cycles meet at one vertex only and cover the quotient together.
Use their union for `S` and two of their edges at the common vertex for `X`.
Then `t = 1/4` works. This improves the lower endpoint from `(5 − 4/n)/16` to `(19/4 − 2/n)/16` when `n > 8`.

### Cycles on a subset of the circles

The [cycle and forest theorem](CoreCycle.lean) gives a different construction for unequal squares.
The matching `M` and the heavy edges `H` give the circles.
Each square gives one edge of the quotient between two circles.
Write `aᵢ` for the light weight of square `i`.

In each sample, select vertex-disjoint cycles `T` on a set `U` of quotient vertices.
The cycles can omit vertices. The collection can be empty.
Contract each cycle. Select edges `S` that give a tree on the contracted graph.
The tree can connect different cycles.

Use a finite distribution of samples. Define

```text
γᵥ = Pr(v ∈ U),     yᵢ = Pr(i ∈ S) + Pr(i ∈ T)/2.
```

Require `γᵥ ≤ 2/3`.
For each end `v` of each quotient edge `i`, require

```text
4aᵢ/3 − 1/3 + γᵥ/2 ≤ yᵢ ≤ 4aᵢ/3.
```

Then each symmetric metric has a tour of cost at most `4f(a)/3`.
For a regular quotient of degree `k`, the choice `yᵢ = 4/(3k)` suffices for `aᵢ = 1/k`.
The theorem does not give such a distribution on all quotients.

**Construction.** Start with `M` and `H`.
For each edge in `S`, replace the two heavy sides with the two light sides.
For each edge in `T`, add one light side. Select the cheaper of the two sets of light sides.

On each circle in `U`, [delete one heavy side](DoubleSlots.lean) at a cycle incidence.
Give its two incidences equal probability.

Use a [parity correction](CircleCapacity.lean) with capacity one half on the initial circle edges in `U`.
A cut that divides one of these circles has capacity one or more.
Each other cut has [even edge count](LinkedParity.lean).
The [internal correction](InternalJoin.lean) has no edge between circles.

**Connectivity after the correction.** Let a cut `A` miss all the edges after the correction.
A switch is bad if a heavy side crosses `A`.
The two light sides imply that the other heavy side also crosses `A`.

If a bad switch exists, cut the tree at that switch.
Use the intersection of `A` with one side of this tree cut.
A switch contributes an odd number to the new cut if and only if it is bad and crosses the tree cut.
All other edges contribute zero.
This [contradicts parity](SwitchedParity.lean).

Thus `A` respects all switches.
[At most one missing heavy side](RootedSwitch.lean) on each circle cannot divide that circle.
The tree and the cycles connect the circles.
This proves [connectivity](CircleTour.lean) even if the edges before the correction do not connect all cities.

**Prices.** The [mean price bound](CircleMean.lean) uses three coefficients.

| Edge | Coefficient | Maximum |
|---|---|---|
| Matching edge in circle `v` | `1 + γᵥ/2` | `4/3` |
| Heavy side of `i` at `v` | `1 − yᵢ + γᵥ/2` | `4(1 − aᵢ)/3` |
| Sum of the two light sides of `i` | `yᵢ` | `4aᵢ/3` |

The [more general law](CircleLaw.lean) permits an even set of links and at most one deletion in each selected circle.
Its three estimates use the actual deletion probabilities.

### Long cycles and the full interval of light weights

The [long cycle theorem](LongCycleInterval.lean) needs only a distribution of single cycles on the quotient.
The proof constructs the forest distribution.
Let the quotient have `n ≥ 4` vertices, degree `k ≥ 3` and edge connectivity `k`.
Let `m` be the mean length of the cycles. Use these conditions.

- Each cycle is nonempty and `m ≥ 2n/3`.
- Each vertex belongs to the cycle with probability `m/n`.
- Each edge belongs to the cycle with probability at most `5m/(6n)` for `k = 3`, or `2m/(kn)` for `k ≥ 4`.

Then four thirds holds for **each common light weight `1/k ≤ a ≤ 1/2`**.
The cyclic order at each vertex is arbitrary.
For `k ≥ 4`, the edge bound equals the average. Cubic graphs permit unequal edge probabilities.

**The forest construction.** The [more general result](CycleLift.lean) permits different light weights `aᵢ`.
Their sum must be `n/2` and each nontrivial cut must have weight `≥ 1`.
Let the sample be a cycle on `U` with edges `T`, or the empty set. Put

```text
p₀ = Pr(U = ∅),       γᵥ = Pr(v ∈ U),       hᵢ = Pr(i ∈ T),
dᵥ = 1/3 − γᵥ/2,      bᵢ = 4aᵢ/3 − hᵢ/2.
```

Require `dᵥ ≥ 0`, `bᵢ ≥ 0`, and `E|U| + 2p₀ = 2n/3`.
For each nonempty proper set `A`, use one or more of these conditions.

- Each sample uses at most two edges of the cut of `A`.
- The set has `|A| ≥ 2` and `b(δA) ≥ 2/3`.

The [cut estimate](CycleCutBudget.lean) is

```text
Pr(U misses A) ≤ b(δA)/2 + ∑ᵥ∈A dᵥ.
```

For each `v ∈ A`, the probability of a miss is at most `1/3 + 2dᵥ`.
Under the second condition, take the mean for two vertices.

Under the first condition, `h(δA)/2 ≤ Pr(U meets A)`.
Thus `b(δA) ≥ 1/3 + Pr(U misses A)`. Use this inequality with one vertex bound.

A single cycle joins all parts of a partition that it meets.
The [rank bound](MissedRank.lean) counts the missed parts and subtracts one for an empty sample.
The sum of the vertex terms is `p₀`. Each edge between parts occurs in two cuts.
The [common refinement argument](MissedBudget.lean) gives all the partition inequalities for the capacities `b`.

The [forest distribution](CycleReserve.lean) attains each capacity.
A tree after contraction needs `n − |U|` edges for a cycle, or `n − 1` edges for the empty sample.
The expected size is `n − E|U| − p₀ = ∑ᵢ bᵢ`.
Thus [each upper bound is an equality](SaturatedForest.lean). This gives `yᵢ = bᵢ + hᵢ/2 = 4aᵢ/3` in the price table above.

**The common weight.** [Scale the cycle probabilities](CycleScale.lean) by `(2n/3 − 2)/(m − 2)`.
Give the remaining probability to the empty sample.
This gives the required balance. Set `D = max(k, 4)`.
Each edge has probability at most `8/(3k) − 4/(3D)`.
Thus `bᵢ ≥ 2/(3D)` at `aᵢ = 1/k`.

Cuts of size less than `D` have at most three edges. [Parity](SlotCut.lean) limits each cycle to two of them.
The [interval theorem](CycleInterval.lean) extends the endpoint bound to `1/2`.

### A pair of colors at the reciprocal degree

Let the quotient have degree `k ≥ 4`, edge connectivity `k` and a proper edge coloring with `k` colors.
Each nontrivial cut of size `< 6(k − 2)` must contain edges of `k − 1` or `k` colors.
At degree four, each cut of size less than twelve must use three or four colors.

The [interval theorem](PaletteInterval.lean) proves subtour feasibility and the metric four-thirds bound for each common light weight in **`[1/k,1/2]`**.
The degree can be even or odd. The cyclic order of the slots is arbitrary.

**The cost of connectivity.** Use a uniform ordered pair of distinct colors. Let `T` be their union.
For a set `P` of quotient edges, let `r` be the number of components of `T ∪ (E ∖ P)` minus one.
The [endpoint theorem](PaletteEndpoint.lean) needs a connected quotient with this coloring and one condition for each `P`.

```text
E[r] ≤ |P|/(3k).
```

If `r > 0`, each component cut avoids the two colors.
The sum of the cut sizes is at most `2|P ∖ T|`.
Thus `3(k − 2)r ≤ |P ∖ T|`, and each edge belongs to the complement of `T` with probability `(k − 2)/k`.
This proves the [partition bound](PaletteBound.lean).

Write `R` for the total unit cost.
Let `H` and `L` be the total heavy and light costs.
[Select a forest](PaletteSelection.lean) to connect the cycles of `T` at mean cost at most `L/(3k)`.
Each forest edge replaces the two heavy sides of its square with the two light sides.
The estimate includes no credit for the removed sides.

**A local chord.** For each selected color, choose one of the two light sides with a fair bit.
Use the same bit for all squares of that color. Use independent bits for the two colors.
These sides cost `L/k` on average.

Each circle has two selected ends, one on each of two distinct heavy sides `A,B`.
[Delete one of these heavy sides](TurnState.lean).
Connect its opposite end to the other selected end.
Use the cheaper of the two choices.

This gives even degrees. [Connectivity](LinkConnected.lean) follows from parity on the cut of each forest edge.
A cut with no walk edge also avoids the two removed heavy sides of each forest square.
Only one other heavy side on each circle can belong to the cut.
The remaining path on the circle connects its ends.
The [tour construction](TurnTour.lean) applies.

**The mean price of a chord.** Write `h_A,h_B` for the costs of the heavy sides.
Let `m` be the minimum distance between their ends.
The [midpoint distance](MidpointCost.lean) is `d(A,B) = m + (h_A + h_B)/2` for distinct sides, with diagonal zero.

Fix two ends that attain `m`.
If one selected end differs and the other agrees, delete that side and pay at most `m` minus its cost.
If the two ends differ from this choice, delete the more expensive side. The triangle inequality gives a net cost at most `m`.
The same bound holds when the two ends agree with this choice.
Thus the mean net cost is at most `d(A,B) − 3(h_A + h_B)/4`.

On one circle, let `Rᵥ,Hᵥ` be the local totals.
The [midpoints have a tour](SlotDistance.lean) of length at most `Rᵥ + Hᵥ`.
On a tour of length `B` through `k` points, the [sum of all ordered distances](TourPairBound.lean) is at most `k²B/4`.
For a shift of `j` positions, the sum is at most `min(j,k − j)B`.

The two colors select a uniform ordered pair of distinct slots.
The [mean net cost](SlotFee.lean) satisfies

```text
E[net cost at v] ≤ k(Rᵥ + Hᵥ)/(4(k − 1)) − 3Hᵥ/(2k)
                 ≤ Rᵥ/3 + (1/3 − 4/(3k))Hᵥ.
```

Add the initial cost `R + H` and the light charges `L/k + L/(3k)`.
The result is `(4/3)(R + (1 − 1/k)H + L/k)`.
The other endpoint follows from the theorem for equal squares.
The objective is affine in the common light weight.

**Example by hand.** Let `k = 5ᵐ`, with `m ≥ 2`.
Use the vectors in `𝔽₅ᵐ` on each side of the complete bipartite graph `K_{k,k}`.
Give color `a` to the edge from `x` to `x + a`.
Two steps with distinct colors translate a vector by a nonzero difference of order five.
Each pair gives `k/5` cycles of length ten.

The quotient has edge connectivity `k`.
A shore of size `2 ≤ t ≤ k` contains at most `t²/4` edges.
Thus its cut has size `≥ kt − t²/2 ≥ k`. A singleton cut has size `k`.

A proper nonempty union has `s` vertices on each side, with `5 ≤ s ≤ k − 5`.
Its cut has size `2s(k − s) ≥ 10(k − 5) ≥ 6(k − 2)`.
Thus the number of cycles for each pair has no upper bound, even when each cycle has length ten.

### Two independent perfect matchings

Let the quotient have even order, degree `k ≥ 4` and edge connectivity `k`.
Each cut with a cycle on each side has size `D` or more, where

```text
D ≥ 6(k − 1)(k − 2)/(k − 3) = 6k + 12/(k − 3).
```

The [interval theorem](MatchingInterval.lean) gives subtour feasibility and the metric four-thirds bound for each common light weight in **`[1/k,1/2]`**.
There is no edge coloring hypothesis.
The [cut test](DenseSide.lean) looks for a nonempty subset on each side.
The minimum number of internal edges in the subset is its size.
Count each parallel edge.

**The probability law.** The [odd cut inequalities](EvenSlots.lean) give a finite list of perfect matchings.
Each edge occurs in a fraction `1/k` of the list.
Select two independent entries with uniform probabilities. Let `T` be their symmetric difference.
Each vertex has two distinct slots in `T` or no slot in `T`.
The probability of no slot is `1/k`.

Use a fair bit for each matching to select a light side on the edges in `T`.
The two bits are independent. The [tour construction](PairTurn.lean) uses a chord only at a vertex with two distinct slots.

At each vertex, the two slot choices are independent and uniform.
Conditional on distinct slots, the [net chord price](CircleFee.lean) has the same bound as for two colors.
The [unconditional mean](MatchingMeans.lean) has a factor `(k − 1)/k`. The upper bound on the total net price is nonnegative.

Each edge belongs to `T` with probability `2(k − 1)/k²`.
The [mean light cost](DifferenceMass.lean) is `(k − 1)L/k²` before the switches.
The [endpoint theorem](MatchingEndpoint.lean) uses the rest of the light budget for connectivity.
For each set `P` of quotient edges it suffices that

```text
E[components(T ∪ (E ∖ P)) − 1] ≤ (k + 3)|P|/(3k²).
```

**Proof of the [partition bound](DifferencePartition.lean).** A vertex is active if it has two slots in `T`.
If an active vertex exists, select one as the root. If none exists, select any root.
For each edge between components, charge `1/D` per active endpoint and `1/k` per inactive endpoint.

A component without active vertices receives one unit or more by edge connectivity.
Each active component that excludes the root contains a cycle of `T`. Its complement contains the root cycle.
Thus its cut has size `D` or more and it also receives one unit or more.

Only edges of `P ∖ T` pay. For one endpoint of a fixed edge in `P`, the [mean charge](SlotAverage.lean) is at most

```text
1/k² + (k − 1)(k − 2)/(k²D) ≤ (k + 3)/(6k²).
```

Sum the charges at the two endpoints. The [forest and slot selection](DifferenceSelect.lean) then gives a tour that satisfies the cost bound.

**Why independence alone does not suffice.** This calculation is by hand.
Use an even cycle of length `n ≥ 8` and replace each edge with `k/2` parallel edges for even `k ≥ 4`.
Each perfect matching uses one of the two alternating sets of bundles.
Uniform edge marginals give each set probability one half.

Set `P = E`. Different sets give one cycle in `T`.
Equal sets give `n/2` pairs, plus one component for each common edge.
The expected number of common edges is `|E|/k² = n/(2k)`. Only equal sets can have a common edge.

Thus the left side is `n/4 + n/(2k) − 1/2`. The right side is `n/6 + n/(2k)`.
The excess is `n/12 − 1/2 > 0`.

A dependent choice solves this example.
Use opposite sets and select a uniform edge in each bundle.
Then `T` is always Hamiltonian. The partition bound fails for independent choices even here. The metric conjecture remains open.

### A limit of the two matching construction

The [obstruction theorem](CrossBound.lean) gives a strictly positive metric on 50 cities.
For each positive integer `t`, the support has a multigraph representation of degree and edge connectivity `k = 4t`.
The uniform point gives weight `2/k` to each copy of an edge.
It is half-integral after the sum on parallel edges.

Let `A` and `B` be arbitrary perfect matchings. Put `T = A △ B`.
Select an edge set `S` such that `T ∪ S` is connected.
The table gives the costs on this metric.

| Quantity | Cost |
|---|---:|
| Subtour optimum at the uniform point | 17,650 |
| [Explicit optimal tour](CrossTour.lean) | 17,650 |
| Four thirds of the subtour optimum | 23,533⅓ |
| One copy of `T` and two copies of `S` | ≥ 23,600 |

The lower bound applies to each choice before metric shortcuts. It permits arbitrary dependence and unequal edge frequencies.
Thus the bound on the raw walk cost fails, even when the subtour optimum equals the tour optimum.
The theorem leaves open other choices of the even subgraph and estimates that use shortcut savings.

**One region.** Start with [four disjoint triangles](RailJunction.lean) in a ring.
Connect the first and second triangles by two paths of seven segments each.
Connect the third and fourth triangles by two paths of one segment each.

A single segment connects the second and third triangles.
A gate segment connects the fourth and first triangles.
Use one path end at each triangle vertex. Each segment has two parallel copies.

This gives 24 vertices, [degree four](JunctionRegular.lean) and [edge connectivity four](JunctionCuts.lean).
Each triangle edge costs five. Each copy of a long path segment costs one. All other edges cost zero.
The sum of the prices is `12 · 5 + 2 · 7 · 2 = 88`.

A [perfect matching](JunctionPattern.lean) uses alternating segments of each long path.
At a triangle it uses one or three external edges.
Three bits specify the triangle edges and the presence of each segment in the matching.

The first bit records gate use. The other two bits select the first segment of one path in each pair.

Let `u` be the sum of the gate bits of the two matchings.
Use one copy of each edge of `T` and two copies of each edge of `S`.

- On a [long path](JunctionRail.lean), different choices at the first segment give one edge in each segment.
  Equal bits give an even count on each segment. A connection needs six or more segments, for a count of 12 or more.
  If `u = 1`, the two matchings agree on the first segment of one long path and disagree on the other.
- On the [triangles](JunctionTriangles.lean), the count is eight or more. If `u = 2`, the count is ten or more.
  Contract the six paths. For each of the 64 pattern pairs, the proof gives labels constant on the triangle edges of `T`.
  With `p` distinct labels the connector must use `p − 1` triangle edges or more.

| Gate count `u` | Minimum count from the triangle bound | Lower bound on the two long paths | Lower bound on price |
|---:|---:|---:|---:|
| 0 | 8 | 14 | 54 |
| 1 | 8 | 19 | 59 |
| 2 | 10 | 14 | 64 |

The [regional price](JunctionEstimate.lean) is `54 + 5u` or more.
Uniform frequencies in each matching give a mean gate count of one and a mean price of 59 or more.
The edge budget of two thirds gives only `58⅔`.

**Removal of the frequency condition.** Use [two regions](CrossJunction.lean).
Remove the gates. Connect their first ends to one new vertex and their second ends to a second new vertex.
Use two parallel edges for each connection. The new graph has [degree four](CrossDegree.lean) and [edge connectivity four](CrossWidth.lean).

A [perfect matching](CrossCoverage.lean) uses zero or two external edges in each region by parity.
Thus it uses two in one region and zero in the other. Use the gate in the first region.
This gives a perfect matching in each region.
The connector can always use the gate at zero price.

For two matchings, the regional gate counts sum to two.
The [sum of the two bounds](CrossCount.lean) is `2 · 54 + 5 · 2 = 118`.
The [total edge price](CrossPrice.lean) is 176.
[Parallel replication](ParallelProjection.lean) preserves the lower bound.
If the matchings use different copies of the same edge, those copies can pay for a double connector edge after projection.

**Metric and optimality.** With each path as one group, the graph has 12 groups.
Each new vertex and its two neighbors constitute one group.
Use [cut weights](CrossMetric.lean) of five for each group and one for the interior of each long path.
Also use weight one for each singleton in those interiors.
The sum is `5 · 12 + 4 + 24 = 88`.

Let `d` be the sum of these weighted cut metrics.
On each graph edge, `d` equals two times its price.
The [positive metric](CrossCharge.lean) has cost `1 + 100 d(i,j)` for distinct cities and zero on the diagonal.
Each subtour point pays `50 + 200 · 88 = 17,650` or more by the degree and cut constraints.

The uniform point and the explicit tour give this value. Each group and each path interior occur in one interval of the tour.
The two matching construction pays `200 · 118 = 23,600` or more.

The [complementary even subgraph test](Complementary.md#two-nested-price-levels-on-the-50-city-graph) permits degrees zero and four.
On this graph the exact connector optimum is `21/139`. Two nested price levels give the lower bound.
This test applies directly to the half-integral point on the quotient. The cost of turns in a square expansion is a different condition.

### Cuts between cycles of a two-factor

Let the quotient be `k`-regular and `k`-edge-connected, with `k ≥ 4` even and `n` vertices.
The quotient can have parallel edges.
Let `d ≥ 4` be a lower bound on cuts between cycles.
For each spanning two-factor, select a nonempty proper union of its cycles.
Use the cut between this union and its complement.

The bound must hold for all such choices.
A cut that splits a cycle of each two-factor needs only the initial bound `k`.

Define

```text
p = (2 − 2/n)/k
ε = 2(2 − 2/n)(k − 2)/d
L = (k + 3ε)p + 2 + ε
b = L / (4(k + ε)).
```

The [common weight theorem](CyclicInterval.lean) gives four thirds on `[b,1/2]`.
The [independent weight theorem](CyclicSquares.lean) permits a different light weight in each square if

```text
L ≤ 4(k + ε)aᵢ ≤ L + k/2.
```

For example, at `k = 4` and `d = 12`, the lower endpoint tends to `17/56` as the order grows.
The estimate from connectivity alone tends to `5/16`.
The product `kb` tends to one as `n` and `d/k` tend to infinity.
For general quotients, the bound at `1/k` remains open.

**Construction.** Give each quotient edge its light pair price `lᵢ`. Write `W = ∑ᵢ lᵢ`.
A [two-factor](RegularFactorPrice.lean) of price `U ≤ 2W/k` exists.
Give its edges price zero for the connection step.

Only cuts between its cycles need more edges.
The [connection estimate](CyclicFactor.lean) gives edges of price at most `(2 − 2/n)(W − U)/d`.
[Take two copies](FactorDouble.lean) of these edges.
Since `d ≥ 4`, the total price satisfies

```text
U + 2(2 − 2/n)(W − U)/d ≤ (2 + ε)W/k.
```

**Square prices.** A connected even multiset with this price bound and at most three copies of each edge suffices.
All cuts of complete circles are even.
Thus the [lift](SquareOddLift.lean) works for all capacities `0 ≤ jᵢ ≤ 1/2`.
Set `jᵢ = (4(k + ε)aᵢ − L)/k`.

Give the tree tour weight `k + 3ε` and the second tour weight `2k`.
The [weighted sum of the cost bounds](CyclicPrice.lean) is at most `4(k + ε)f(a) − εm`.
The weights sum to `3(k + ε)`. Thus the cheaper tour meets the bound.
For a common weight, interpolation with the half-weight result gives the rest of the interval.

## Unequal squares on six-cycles

Let `D` be a loopless, 3-edge-connected cubic multigraph with two or more vertices.
Replace each vertex by a [cycle of six cities](Hexagon.lean) with three unit edges and three heavy edges in alternating order.
Each heavy edge is a slot for one incident edge of `D`.
For each edge of `D`, join its slots by the two light sides of a square.

Either order of the two ends is possible at each slot.
Give each light edge the same weight `a` and each heavy edge weight `1 − a`.
This [point](HexagonTable.lean) is [subtour feasible](HexagonFeasible.lean) for `1/3 ≤ a ≤ 1/2`.

**Theorem.** At `a = 1/3`, the following two statements are [equivalent in Lean](HexagonEquivalence.lean).

- Some finite nonempty list of connected even spanning multigraphs on `D` has mean load at most `8/9` on each edge.
- The expanded graph has such a list with mean loads at most `4/3` on unit, `8/9` on heavy and `4/9` on light edges.

The first statement is the uniform cover question in [Haddadan, Newman and Ravi, Conjecture 2](https://arxiv.org/pdf/1707.05387#page=3).
The Lean statement uses walk budgets and a variable list size.
For the cubic graph the subtour point gives weight `2/3` to each edge.
[Assignment to parallel edges](CubicWalks.lean) and repetition give a list of `9k` walks for some positive integer `k`.
[Contraction](HexagonProjection.lean) preserves the budget in the reverse direction.

If the cubic graph has this cover, the tour cost bound holds for each common light weight in `[1/3,1/2]`.
For each metric, the [cost](HexagonCost.lean) is affine in `a`.
Use the cheaper endpoint and the tour theorem for that endpoint.
This argument does not establish the cover for all cubic graphs.

### A choice of three matchings

Suppose D is bipartite. Mark each four-edge cut that is a subset of a perfect matching.
If the marked cuts do not cross, [nine walks](CubicShores/Walks.lean) give the cover.
The [square theorem](CubicShores/Squares.lean) permits independent light weights in `[1/3,1/2]`.
It saves one sixth of the sum of the cheaper pair prices across all squares.

The [coloring proof](CubicShores/README.md#a-choice-of-colors) selects the three matchings together.
The [example with disjoint squares](CubicShores/README.md#more-cuts-than-a-single-charge-budget-permits) excludes a charge budget of six for all perfect matchings.
The [crossing ladders](CubicShores/README.md#crossing-ladders) explain why a joint price bound matters for an extension.

### An interval that needs no cover hypothesis

**[Four-thirds theorem](HexagonVariable.lean).** For each graph `D` in this construction, the tour bound holds for independent light weights in `[3/8,1/2]`.
The [common weight proof](HexagonBound.lean) and the [independent weight proof](#independent-weights-on-six-cycle-expansions) use different local choices.
The hypothesis on `D` is 3-edge-connectivity. There is no restriction on the orientations of the squares.
A test on smaller cuts improves the lower endpoint.

| Parameter k | Sufficient cut condition | Mean load on D | Light weights per square |
| --- | --- | --- | --- |
| 4 | No additional condition | 1 | `[3/8, 1/2]` |
| 5 | No cut of size four lies in a perfect matching | 14/15 | `[7/20, 1/2]` |
| 6 | No cut of size four or five lies in a perfect matching | 8/9 | `[1/3, 1/2]` |

The [charge condition](CubicCharges.lean) also permits some cuts that the table excludes.
For each perfect matching `P`, assign nonnegative integer charges to the vertices with total at most `k`.
Each matching can use different charges.
Select a shore with four or more cut edges, all in `P`.
The cut size plus the charges on the shore must be `k` or more. The table uses zero charges.

**Common weight construction.** Use a [list of perfect matchings](CubicSlots.lean) that uses each edge in one third of its members.
Each matching uses one or more edges of a three-edge cut, by parity.
The mean is one. Thus [each matching uses one](CubicTight.lean).
Each nontrivial cut between complementary cycles has size four or more.

Give the edges of `D` nonnegative prices of total `S`.
Select a [matching](CubicThird.lean) in the list with price `p ≥ S/3`.
For a partition into `r` blocks of full complementary cycles, let `e` count the edges between blocks.

If `r ≥ 2`, sum the cut tests on the blocks. Each such edge contributes two. The sum includes each vertex charge one time.
Thus `k(r−1) ≤ 2e`.

The [partition bound](CubicPartition.lean) gives a connection of the cycles with cost at most `2p/k`.
Use two copies of the connection. Remove redundant pairs.
Each vertex still has two single edges and the cost is at most

```text
S − p + 4p/k ≤ (2k + 4) S / (3k).
```

The [uniform list theorem](CubicUniform.lean) gives one list of walks with this ratio as the mean load limit on each edge.
The proof for the expanded graph can use the prices directly.

Use the sum of the costs of the two light sides as the price of the cubic edge.
Set `a = (k+2)/(4k)`. The ratio on the cubic graph is `8a/3`.
[Select the light sides](HexagonSelect.lean) with fair bits.
Each light side has half the load of its cubic edge in the mean.
The mean light cost is thus at most `4a/3` times the sum of the light costs.

At each vertex, the two singles give unit and heavy means of at most `5/4` and `3/4`, respectively.
These meet the limits `4/3` and `(4/3)(1−a)` for the three lower endpoints in the table.
One choice of bits costs at most the mean.
[Metric shortcuts](HexagonTour.lean) give the [tour bound](HexagonPriced.lean).
Comparison with the half-weight endpoint gives the rest of each interval.

The result for `k = 4` does not give the uniform load `8/9` on all cubic graphs.
The [odd-prism obstruction](PrismObstruction.lean) limits the use of a spanning two-factor with doubled repairs.

### Independent weights on six-cycle expansions

The [independent weight theorem](HexagonVariable.lean) gives each square its own light weight `aₑ`.
The two light edges have weight `aₑ`. The two heavy edges have weight `1−aₑ`.
The table gives the permitted interval for each square.
For example, weights `3/8` and `1/2` can occur together on any of these cubic expansions.
The [feasibility proof](HexagonFeasible.lean) uses only `1/3 ≤ aₑ ≤ 1/2` and 3-edge-connectivity.

The proof with two common weights gives only the diagonal of this box.
For independent weights, let `H` and `L` be the total costs of the two heavy sides and the two light sides of one square.
The [objective](HexagonPrices.lean) contains `(1−aₑ)H + aₑL` for this square.
The table gives bounds on the mean cost of one square for a fixed perfect matching.

| Status of the quotient edge | Mean cost bound |
| --- | --- |
| [Outside the matching](HexagonSinglePrice.lean) | `Q = 3H/4 + L/2` |
| [In the doubled connection](HexagonMatchedPrice.lean) | `L` |
| In the matching, outside the connection | `H + min(L−H,0)/2` |

Use `max(L−H,0)` as the connection price.
The connection bound gives a total estimate for the matched edges by summation of

```text
R = H + min(L−H,0)/2 + (2/k) max(L−H,0).
```

Each edge belongs to one third of the matchings.
The [price comparison](HexagonChoose.lean) uses the inequality

```text
(2Q + R)/3 ≤ (4/3)((1−aₑ)H + aₑL).
```

When `L ≥ H`, this uses the lower bound `aₑ ≥ (k+2)/(4k)`.
When `L < H`, it uses the upper bound `aₑ ≤ 1/2`.

At each vertex only the unit edge between the two single slots can have a second copy.
Each unit edge has this role in one third of the matchings.
The proof selects a matching with total estimate at most the mean, then [selects one walk](HexagonAverage.lean).

**Why the replacements preserve connectivity.**
Select one active endpoint on each matching edge.
[Parity equations](CubicSolveBits.lean) and [cycle choices](CubicFairCycles.lean) make each vertex [active half the time](HexagonActive.lean).
At the inactive vertices, the light choices in the two single slots have equal local bits.
A common bit can invert all choices. A second bit selects a local pattern.

If the light pair costs less, the [local rule](HexagonAxis.lean) can replace a heavy pair outside the connection.
This occurs in two of the four bit states.
In those states, the positive ring edges at the active end [connect all six cities](HexagonAxisLocal.lean).
The two light edges then connect the two cities of the opposite slot by a path.
Thus each missing heavy edge has connected ends.

The [connectivity proof](HexagonAxisWalk.lean) can use the heavy edges again in the color test.
The other doubled edges are bridges. The parity test below applies to them.

This proof requires three slots at each vertex.
It does not give the endpoint `1/3` on all cubic graphs.

### Local choices and bridges

[Remove redundant pairs](HexagonReduction.lean) from each walk on `D` until all multiplicities are zero, one or two.
Each doubled edge is now a bridge of the support.
For a single edge, select one light side with a fair bit. For a doubled edge, use the two sides.
All vertices use the same bit for the same edge.

At a vertex with two single edges, let `A` be the unit edge between their slots.
Let `B` be the other arc between these slots. It contains two unit edges and the third heavy edge.
Each selected light side ends next to `A` or `B`.
The [base pattern](HexagonPattern.lean) has the following multiplicities.

| Selected ends | Unit on A | Units on B | Heavy on B | Heavy edges of the two single slots |
| --- | --- | --- | --- | --- |
| A and A | 0 | 1 each | 1 | 1 each |
| B and B | 1 | 2 each | 0 | 1 each |
| A and B | 2 | 1 each | 1 | 1 at the A choice, 0 at the B choice |

Each base connects all six cities.
Only the selected ends have odd degree.
[Uniform local bits](HexagonBits.lean) give [mean loads](HexagonMeans.lean) of `5/4` on unit edges and `3/4` on heavy edges.
At a vertex without single edges, start with one copy of the six-cycle.

For each doubled bridge, change the multiplicity at each of its two slots.
Add one copy if the heavy edge is absent. Otherwise remove one.
This [restores parity](HexagonParity.lean) with the two light sides.

For [connectivity](HexagonConnected.lean), give each edge of positive multiplicity the same color at its two ends.
Restrict one color to one shore of a bridge cut in the support of the cubic walk.
Only the two light sides of this bridge can cross the resulting cut.
Parity gives zero or two such edges.

Thus the ends of each bridge slot have the same color, even if the change removed the heavy edge.
The connected bases force a single color on each six-cycle.
Connectivity of the cubic walk gives a single color everywhere.

### Heavy edges at vertices without singles

At one vertex, let `z` count walks with two singles.
Let `bᵢ` count walks without singles that double slot `i`.
For each slot, the sum of its mean heavy loads in the `9k` walks is at most `9k − z/4 − bᵢ`.
The limit is `8k`.

For distinct slots `i,j`, the third slot is doubled in at most `4k` walks.
Each walk without singles doubles some slot. Thus `bᵢ + bⱼ ≥ 5k − z`.

If `4bᵢ + z < 4k`, then `z < 4k` and `4bⱼ + z ≥ 8k` for each other slot.
[Select](HexagonCorrection.lean) `k` walks without singles and with zero multiplicity at slot `i`.
There are `9k − z − bᵢ ≥ k` such walks.

In their bases, omit that heavy edge and double the other five edges.
Each base stays connected and even. Apply the same bridge rule.

This saves `k` uses of slot `i` and adds `k` to each of the other two slots.
Each unit edge now has total mean load at most `9k + z/4 + k ≤ 12k`.
The [total counts](HexagonTotals.lean) hold simultaneously because each vertex can select its own corrections.
The [lift](HexagonLift.lean) takes all bit assignments. Its list size can be exponential.

## Reduction to extreme points

**Theorem.** A point of this type is extreme if and only if each square has two distinct partners.

A cut splits a square along an axis if the cut separates one pair of opposite sides.
Two different squares are [partners](SquareAxes.lean) if a cut of weight two splits each along an axis.
The cut can use a different axis on each square.
It uses two edges from each square and no other positive edge.

The [extremality theorem](SquareExtremes.lean) concerns the full subtour polytope.
For `m` squares, the same file gives an exact equal-weight average of `2^m` extreme square points.
The list can contain repetitions. Each member keeps the initial values of all zero and unit edges.

## Why the cuts occur in classes

The degree sum on a tight shore gives an integer internal weight equal to the size of the shore minus one.
Thus the number of [internal half edges](SquareInterior.lean) is even.
A square has an odd internal count if and only if the cut splits it along an axis.
Thus one odd count requires a second odd count.
Each costs one on the cut. The two squares use the [full cut weight](SquareSeparation.lean).

Let `S` be a tight cut for squares `i,j`. A second cut `T` splits `i` along the other axis.
Each of the four intersections of their shores contains one corner of `i`.
The table gives [lower bounds on the weight of T](SquareCorners.lean).

| Action of T on j | Minimum weight of T |
| --- | ---: |
| All corners on one side | 3 |
| Same axis as S | 4 |

For each row, select two intersections with no corner of `j`, one on each side of `S`.
The sum of their cut weights is four or more.
On each edge, the sum of the two cut indicators is at most `2δ(S) + δ(T)`.
The difference on square `i` is one. On `j`, the difference is two in the first row and three in the second.
Since `S` has weight two, the table follows.

Thus two tight cuts with partners `i,j` and `i,k`, where `j ≠ k`, use the same axis at `i`.
Their [symmetric difference](SquarePartners.lean) gives a tight cut for `j,k`.
Thus the partner relation, with equality included, partitions the squares into classes.

## Why the test is exact

A strict convex decomposition fixes all entries of value zero or one.
On a square, each degree equation makes the changes on consecutive edges opposite.
One real parameter remains for each square.

If a class contains three or more squares, select three of them.
Measure the changes on the edges across the common axis at each square.
Each pair cut forces the sum of the two changes to be zero.
The [three equations](SquareTriangles.lean) force all three parameters to vanish.
Apply this argument to each square. If each class has three or more members, the point is extreme.

[Boyd and Elliott-Magwood, proof of Theorem 2.12](https://www.site.uottawa.ca/~sylvia/publications/boydelliottmagwoodsubtourptsKyoto2010.pdf#page=8)
use a small alternating change on one fractional four-cycle.
Here a [full change of one half](SquareAdjust.lean) works on one square or on two partner squares.

- In a class of size one, no tight cut changes weight. Each other proper cut has integer weight three or more.
  Its weight changes by at most one.
- In a class of size two, use opposite changes relative to the two axes of one pair cut.
  Each tight cut has zero change.
  A [change of two units](SquareMoves.lean) requires a different axis on only one square.
  Such a cut has weight four or more.

[The two choices of sign](SquareFreedom.lean) preserve all subtour inequalities.
Each sign makes the selected squares integral and leaves all other edges unchanged.
The point is the [midpoint of two smaller square points](SquareHalves.lean).
Iteration gives the equal-weight average.
For each cost table, a member exists with cost at most the cost of `x`.

## The row graph

Select an axis on each square. The rows are the two sides that do not cross that axis.
Contract all unit edges and rows. Replace the two remaining edges of each square with one graph edge.
Each such edge has a square label.

A [cut of this graph](SquareQuotient.lean) has size equal to its initial weight.
Thus each nontrivial cut has two or more edges.

Two labels give a two-edge cut if and only if their squares share a tight cut along the selected axes.
The [graph criterion](SquareSeries.lean) gives a unique choice of rows at an extreme point.
With this choice, each label belongs to a series class of size three or more.
Here two distinct edges belong to the same series class if they give a two-edge cut.
Each choice with this property gives the two required partners for each square.

A series class need not be a path of consecutive squares.
The [square-chain construction](MetricBounds.md#square-chains-with-no-degree-bound) assumes actual chains.
The next argument uses only the series classes, without any chain condition.

## From matchings to connected walks

The [walk theorem](SquareWalkLaw.lean) starts with a square point, a choice of rows with the series property, and a finite uniform law.
For some positive integer `k`, it gives `3k` connected even spanning multigraphs.
Their total multiplicity on each edge is at most `4k` times its initial value.
Each walk uses only the initial support. The same list works for all metric costs.

### The required law

A [state](SquareStates.lean) has one bit `D` at each city and one bit `M` at each square.
The bit `D` indicates a second copy of each incident unit edge.
It must agree at the ends of each unit edge. A square is matched if `M = 1`.

On each row, the sum of `M` and the two endpoint bits is one.
An unmatched square thus has one doubled end on each row.
Each city bit must be one in one third of the states.
The row equation gives the same frequency for each square bit.
No independence assumption is necessary.

### Existence of the initial law

The [auxiliary graph](SquareAuxiliary.lean) has one vertex for each square row.
An edge connects the two rows of each square.
Each unit edge at a square corner uses the vertex of its row.

Each city off the squares has two unit edges.
Replace that city by two vertices with two parallel edges between them.
Assign one incident unit edge to each vertex. This gives degree three at each vertex.
The [formal graph](SquareAuxGraph.lean) uses two copies of each edge and has degree six.

For an odd shore, the degree sum is two modulo four.
Each internal edge has a second copy. Thus the [boundary size](SquareAuxParity.lean) is two modulo four.
A boundary smaller than six must have size two.
A split of the two vertices of a city off the squares costs four.

The vertices occur in pairs. An odd shore must split at least one pair.
Thus a boundary of size two separates one square and crosses no unit edge.
This gives a [cut of size one](SquareAuxCut.lean) in the row graph, a contradiction.

Give each copy matching weight one sixth.
The [odd-cut inequalities](SquareThirds.lean) hold, with the matching degree scaled to two in Lean.
The [perfect matching theorem](MatchingDecomposition.lean) gives a mixture on vertex pairs.
A [finite list of matchings on edge labels](MatchingLabels.lean) gives each individual copy frequency one sixth.
The proof permits parallel edges between the same vertices.

For each matching, set `M` at a square if the matching uses a copy of the edge between its rows.
Set `D` at a city if a copy of an incident unit edge belongs to the matching.
The two vertices of a city off the squares use an internal edge together or each uses its incident unit edge.
Thus the [city bits agree](SquarePaths.lean) on unit edges.

The [matching condition at a row](SquareLabelLaw.lean) gives the required sum of three bits.
Each unit edge has two copies. Thus its selection frequency is one third.
This proves [existence of the law](SquareInitial.lean) for each choice of rows.

### Row selection

Each class has a [representative](SquareClasses.lean) `r` and two other selected squares `b,c`.
Select a root city.
For each `i ≠ r` in the class, use the cut with labels `r,i`.
Select its shore without the root. The row of `i` in this shore is optional. The opposite row is mandatory.

At the representative, select one row as mandatory.

On each square, label the ends of each row by zero and one.
The two cross edges connect ends of equal label.
An unmatched square has a disagreement if its doubled ends have different labels.

On a two-edge cut of the row graph, the two square bits agree by [parity](SquareRowParity.lean).
A [permutation on one shore](SquareSplice.lean) can thus keep their common status.
It preserves the city frequencies and the disagreement count at each other square.

1. Use the cut for `r,b`. For unmatched states, the doubled end of each row has each label with equal frequency.
   A permutation can make the labels agree at `r`.
2. Use the cut for `b,c`. For unmatched states, compare the two labels in this shore.
   The counts of `00` and `11` agree. The counts of `01` and `10` also agree.
   A [second permutation](SquareCouple.lean) can change the two labels at the same time.
   Use the initial and the permuted lists with equal weight.
   At each of `b,c`, disagreement occurs on one third of the full list.

The [induction on classes](SquareTuning.lean) preserves all previous conditions.

### The walks and their edge budgets

Use one copy of each unit edge. Add a second copy if its city bit is one.
Apply the [square rule](SquareCounts.lean) to each state.

- At an unmatched square, use the cross edge at the doubled end of the mandatory row.
  Keep the mandatory row. Keep the optional row if the two labels agree.
- At a matched square, use the two cross edges.
  In each matched class, add two copies of the optional row at `b` or at `c`.
  One fair bit for the complete walk selects between the two repairs.

Each city has [even degree](SquareEntries.lean).
The [mean edge counts](SquareEdgeBound.lean) follow from the frequencies.

| Edge | Mean copies |
| --- | ---: |
| Unit edge | 1 + 1/3 |
| Cross edge | 1/3 matched + 1/3 doubled at the mandatory row |
| Mandatory row | 2/3 |
| Optional row at b or c | 1/3 single + 1/3 from the repair |
| Other optional row | At most 2/3 |

### Why a walk cannot break into components

The selected shores are [laminar](SquareLaminar.lean).
If two shores overlap without containment, all four intersections of their sides are nonempty.
Their cut sizes sum to eight or more. Each label in the union of the two boundaries contributes two.

Thus the two boundaries are disjoint and the cut size of each intersection is two.
The intersection incident to the two representative labels pairs the two representatives.
They must be the same label, which contradicts disjointness.

Let a cut use no edge of a walk. A row changes if its ends have different cut values.
Each selected shore contains an even number of changed rows.
Indeed, the square corners in the shore on one side of the cut occur in pairs along unit paths.

At a matched square the rows change together. At an unmatched square only the optional row can change.
At an unmatched representative the two rows stay constant.

Select a [smallest shore](SquareMinimal.lean) of an unmatched square with a changed optional row.
The two boundary squares are unmatched. The total contribution from matched squares is even.
Thus a second unmatched square has a changed optional row in the shore.

The shore contains the two rows of this square. Its own shore contains only one of those rows.
Laminarity makes its shore strictly smaller, a contradiction.

Thus rows can change only in pairs. Parity on each two-edge cut makes this choice [constant across the class](SquareRowClass.lean).
The repair prevents a change in each matched class. Thus each square has constant cut value because it also has a cross edge.

The initial support is connected. Thus the cut is trivial.
This proves [connectivity of each walk](SquareConnected.lean).

## From walks to tours

The decomposition into extreme points has equal weights.
The [replication argument](WalkBarycenter.lean) puts their lists of walks on the same scale.
Concatenation gives a list for the initial point with the required upper bounds on edge counts.

The [exact walk theorem](SquareFourThirds.lean) also gives a list with equality on each edge.
This uses the integer values of `4k·x` and the [exact count equivalence](WalkExact.lean).
Euler circuits and [metric shortcuts](WalkBudgetTours.lean) give a common list of Hamiltonian tours.
For each metric, a cheapest member costs at most the mean.

## Triangles and squares

**Theorem.** The same three conclusions hold if the fractional edges are the edges of disjoint triangles and squares of weight one half.
The paths of unit edges can have all lengths.
The two lists of cycles can be empty.
See [the hypotheses](MixedAxes.lean) and [the Lean theorems](MixedFourThirds.lean) in `SquareAxes.Mixed`.

[Boyd and Carr](https://doi.org/10.1016/j.disopt.2011.05.002) give a four-thirds bound for half-triangle points.
The mixed theorem permits triangles and squares in one point.
It gives the same walk counts and the same bound for all metrics as the square theorem.

The proof changes three parts of the square construction.

### Cuts with one square

A tight cut can split a single square along an axis.
The square is pinned if the cut has zero alternating change on each other square.
The [reduction by opposite changes](MixedHalves.lean) keeps all triangle edges.
After this reduction, each class has three or more squares or a [pinned square](MixedFreedom.lean).

The pinned square uses one unit of cut weight.
The other unit can come from one unit edge, a triangle or a single corner of a second square.
In the last two cases, change the side of the isolated vertex.
This removes two half edges from the cut and adds the unit edge of that vertex.
The [new cut](MixedSocket.lean) separates the two rows of the pinned square and crosses one unit edge.
Use the pinned square as the [representative](MixedSelection.lean) of a class of size one or two.

### One path for each triangle

The auxiliary graph has one vertex for each triangle, one for each square row and two for each city on no fractional cycle.
The [odd cut argument](SquareAuxCut.lean) applies.
At each triangle, the matching selects one of the three incident unit edges for a second copy.
Connect its endpoint to the other two triangle vertices.
Each endpoint has probability one third of selection. Thus each [triangle edge](MixedTriangleCounts.lean) has mean use two thirds.

For the parity count, use only endpoints of unit edges with one copy.
Each full triangle contributes two such endpoints.
Thus a cut through two squares gives the same matching state at the two squares.
At a cut through one square and one unit edge, the square is matched if and only if the unit edge has two copies.
This permits [alignment at the representative](MixedAlign.lean) without a change to the unit edge.

### Connectivity

Color the cities by a cut that uses no edge of a walk.
A triangle has one color because the path connects all three vertices.
In each row, count the vertices of color one at unit edges with one copy.
The two rows have [equal counts](MixedColors.lean).
The [parity argument](MixedSingle.lean) gives equal parities at partner squares.

In a matched class, a repair or a unit edge with two copies gives even parity at the representative.
Thus each matched square has one color.
Alignment gives one color at each unmatched representative.
Only the optional rows of other unmatched squares can change color.

If such a row exists, select a [minimum selected shore](MixedShore.lean).
Laminarity excludes changes at interior squares.
Keep the colors on this shore and give all other cities the color of the representative.
This nontrivial cut uses edges of only one square and has weight at most one.
This contradicts feasibility and proves [connectivity](MixedConnected.lean).
The same count and shortcut arguments give the theorem.
