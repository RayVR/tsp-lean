# Three subsets from pairs of edges

[Price test](CheaperColor.md#the-test) · [Limit of three subsets](PricedMatchings.md) · [Cycle double covers](CycleCovers.md)

**Select pairs of edges between groups of vertices. Count each pair as one link.**
If the link graph has minimum cut three, [three subsets suffice](SelectedPairs.lean).
The Euler circuit is arbitrary. A group can have more than one local circuit.

Each group needs internal connections of price zero. Other edges can have positive prices.
If the link graph has minimum cut three, the graph with two edges for each link has minimum cut six.
The [three-tree theorem](UnpairedPrices.md) then gives a smaller bound with no pair hypothesis.
The proof below also applies to some cuts of size two in the link graph.

For a [subcubic link graph](SubcubicPrices.md) all cuts of size two are possible if the pairs include all exterior edges.
That proof keeps any specified list of even link sets with each link in two thirds of the rows.
It imposes no condition on local circuits.

## The result

Use the [price test on one Euler circuit](EulerChangeBound.lean). Put `W = w(E)`.
Select disjoint pairs of edges. The two edges in each pair must join the same two different groups.
The directions can differ.
The link graph `H` has one vertex for each group and one edge for each selected pair.
Parallel links are permitted. Other edges of the quartic graph can stay single.

Use the alternate colors along the circuit. In the link graph, let `A` contain the pairs with different colors.
Such a pair **splits**. A pair of equal colors does not split.
Let `H` be connected and bridgeless. Let `A` meet each cut of size two.
This last condition is empty if `H` has minimum cut three or more.

For each nonnegative price table with these free connections, some subset `D` of the quartic vertices satisfies

```text
g(V) + g(D) + g(V ∖ D) ≤ 2W.
```

Here `g` uses the cheaper color with its own doubled connectors.
Each vertex occurs in two of the three subsets. The mean cost is at most `2W/3`.
The [Lean statement](SelectedPairs.lean) gives the three counts and the total cost.
Its proof uses the displayed subsets.
Different prices can give different subsets `D`.

## A connection can change with the row

Give each link `j` price `m(j)` equal to the smaller of its two edge prices.
For a set `P` of links let `f(P)` be the minimum price to connect its components, with isolated vertices included.

Let an even edge set `X` split the pairs of `P` and no others.
Use `X` and its complement as the two colors. Each color meets all pairs of `P`.

Select a minimum connection of `P`. For each new link, one color misses the pair.
Add two copies of the cheaper edge to that color. Complete each group for free.

The two costs before repair sum to `W`.
Thus the cheaper repaired cost is [at most](PairPriceCuts.lean) `W/2 + f(P)`.
This estimate needs only the links of a connection. It can ignore other pairs of equal colors.

## The three fees

Let `b` be the number of vertices of `H`. Put `r = 1 − 1/b`.
There is an [even set](EvenThirds.lean) `S` of links with the two properties below.

* It meets each cut of size three.
* The links in the complement of `A ∪ S` cost at most one third of the price of the complement of `A`.

Use the [parity law](ManyPairs/ParityRates.lean) with frequency `2/3` on each link.
Each nonempty cut has size `≥ 2`. Thus the cut inequalities hold.
On a cut of size three a sample has zero or two links. The mean is two.

Thus each sample meets all these cuts at the same time.
Select a sample by price on the complement of `A`.

The [connection bound](ThirdConnection.lean) for minimum cut `k` after contraction is `2r/k` times the price of the other edges.
After contraction of `A` the minimum cut is `≥ 3`.
After contraction of `A ∪ S` it is `≥ 4`.
A graph with one vertex has zero connection cost.

Use the same connection of `A ∪ S` for `S` and its symmetric difference `S △ A`.
Add the two complementary parts of `A`, one to each set. This gives the [three estimates](VariableRepairs.lean)

```text
f(A)                 ≤ (2r/3) m(E(H) ∖ A)
f(S) + f(S △ A)     ≤ m(A) + 2 f(A ∪ S)
2 f(A ∪ S)          ≤ r m(E(H) ∖ (A ∪ S)) ≤ (r/3) m(E(H) ∖ A).
```

The total is at most `m(A) + r m(E(H) ∖ A) ≤ W/2`.
This argument applies to each set `A` that meets the cuts of size two.
With additional edges, `A` can have vertices of odd degree.

## The subsets on the circuit

[Lift](PairedFlow.lean) `S` to an even set `X` of quartic edges.
Select one edge in each pair of `S`. In each group there are an even number of odd vertices.
Join them by internal paths. Add the paths modulo two.

Let `Y` be the alternate color. Use `Y, X, X △ Y`.
Their sets of split pairs are `A, S, S △ A` in that order.

At a vertex of an even set the two visits have equal change bits.
The set `Y` changes at each visit. Thus if `X` changes at `D`, the last set changes at `V ∖ D`.
The three bounds of `W/2` plus the three fees give `2W` in total.

[Positive internal prices](VariablePairPrice.lean) are also possible.
Let the fixed internal connections cost `L`. Each of the three rows can charge `L` in addition.
The sufficient budget becomes

```text
6L + 2 m(A) + 2r m(E(H) ∖ A) ≤ W.
```

For example, unequal prices in pairs can offset part of `L`.
The [basic repair bound](PairConnectionPrice.lean) applies to lists with repetitions if the budget counts each use.

## A different result with specified flows

For this result the pairs include all exterior edges.
At each group, connect the two ends of each pair at that group. Keep the specified passages of the circuit.
Use one local circuit in each group.
The [potential test](LocalCircuits.lean) expresses the required condition on the visits.

This hypothesis gives an [equivalence](ThreePairedRows.lean) between two conditions.

* In three even sets, each vertex changes two times and each pair splits two times.
* The link graph admits a nowhere-zero flow with two binary coordinates.

For necessity use the first two sets. Their pair sums give the two coordinates.
They cannot vanish together on a link.
For sufficiency, lift the two coordinates to two sets.
The [lift](ThreePairedRows.lean) preserves the specified pair sums.
At each vertex one or two sets have a change.
The third set is the symmetric difference. Each nonzero pair of bits gives two ones in the three rows.

Here is the linear argument in the lift.
Keep the pair sums fixed. The admissible corrections can prescribe all change bits in one group at a time.
Corrections on at most two groups [span the space](SparsePairChanges.lean).
For each family of change tests the [dimension estimate](LocalDensity.lean) gives `2 rank ≥ size`.

Apply [independent representatives](IndependentChoice.lean) to two copies of this space.
Each test selects one coordinate. [Prescribe a one](TwoCoordinates.lean) in that coordinate, with the initial value included.

For the [price bound](SpanningPairs.lean) it suffices that the nonzero links connect the groups.
A fixed spanning tree of these links suffices.
[Each pair of the tree](PairRowPrices.lean) needs a repair in one row.

Minimum cut three guarantees [two flows with connected support](ConnectedFlowPair.lean).
Pack [three connected sets](SquarePacking.lean) with no edge in all three.
For the first two sets, prescribe a one on all edges in the complement of the set.
Correct parity in the set.
Their joint support contains the third set.

The specified flows constrain the rows more than the three fees require.
At maximum degree three, the [fixed list argument](SubcubicPrices.md#how-to-keep-the-list-length) removes the local circuit hypothesis for the equivalence.
The [general price question](CheaperColor.md) allows more than three subsets.
[Long paths on a cubic graph](PricedMatchings.md) can make six necessary, even at one price table.
