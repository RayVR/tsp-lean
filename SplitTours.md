# Tour mixtures for arbitrary cap cycles

[Integral triples](TriplePackings.md) · [Walks](PetersenSplit.md#the-split-criterion-for-arbitrary-cap-cycles) · [Proof limits](ProofAttempts.md#single-uses-on-arbitrary-cap-cycles)

**One finite test controls all path lengths from two onward.**
Keep the same cap cycles and pairs of ports when the paths change length.
If the projections admit tour mixtures at arbitrarily large lengths, one multiplier works at all lengths.
The [Lean proof](UniformTripleTours.lean) permits a different distribution and root at each length in the hypothesis.

For the [mean of two opposite projections](OppositeTours.md), a row can use a doubled edge to connect two components.
The test below concerns one projection.

## A test on the contracted graph

Give each label two ports. A permutation of the ports defines directed cycles, or caps.
Each arc connects ports of different labels. Count parallel edges separately.

The graph on the labels has degree four and minimum cut four.
At each label put the two edges of each port in a pair.

For a positive integer `k`, use `3k` rows. Each row selects a subset of the cap edges.
Ignore direction for degrees and connectivity. Apply the [three conditions](SimpleSplit.lean).

* Each subset is connected, spanning and even. Each edge has multiplicity zero or one in each row.
* Each edge occurs in a maximum of `2k` rows.
* At each label a minimum of `2k` rows use one edge at each port.

A path is **unmarked** in a row if it has one edge at each port. All other paths are **marked**.
The two ports always have the same parity. A marked path can use two edges at one port and none at the other.

Replace each label by a path of the same length `L ≥ 2`. Its two tips are its ports.
Use one triple for each three successive cities on a path.
At each tip use the triple of that tip, its inner neighbor and the next tip on its cap.
The [integral triple system](RailTriples.lean) gives this edge table `3Y`.

| Edge | Copies |
| --- | ---: |
| Each path step | 2 |
| Each skip of one path city | 1 |
| Each direct cap edge from tip to next tip | 1 |
| Each shortcut from inner neighbor to next tip | 1 |

A packing has `3k` tours with sum `3kY`. The same tours give the specified mean for all symmetric costs.

| Hypothesis | Conclusion in Lean |
| --- | --- |
| `k < L` | A packing is [equivalent](SimpleSplitTours.lean) to the row test with **even total on each edge**. |
| The row test holds with even totals | The [same multiplier](SimpleSplitTours.lean) gives a packing for all `L ≥ 2`. |
| The row test holds | [Two copies of each row](UniformTripleTours.lean) give a packing at multiplier `2k` for each length and root. |
| The projection belongs to the tour hull for arbitrarily large `L` | [Some positive multiplier](UniformTripleTours.lean) satisfies the row test. |
| The projection is outside the hull at one length | It is [outside the hull at all sufficiently large lengths](UniformTripleTours.lean) for the same rotation. |

The [walk test](SplitExpansion.lean) permits two copies of an edge in one row.
Does each rotation admit a distribution with the three conditions above? This question remains open.

## Three tours from a tree of cycles

Select one edge at each port. Thus the selected edges alternate with the other edges on each cap.
Suppose the selected edges give a Hamiltonian cycle `A` on the labels.
The other edges give a second factor `B` of degree two.

Contract each cycle of `B`. Remove loops and identify parallel edges in the quotient only.
If the result is a tree, **[three tours give the exact mean](FactorPorts.lean)** at each length `L ≥ 2`.

There is no bound on the number of cycles of `B`.
The tree condition holds automatically for one or two cycles of `B`.
The [three connected even subsets](FactorRows.lean) also give the ordinary parity-cut bound for this graph.
That conclusion holds without a port condition on `A`.

### How to divide the Hamiltonian cycle

Root the tree. Put a child and all its descendants on one side of a cut.
The edges across the cut run between the child and its parent. They all belong to `A`.
There are four or more. Thus `A` makes two or more visits to this side.

Select a Boolean label that distinguishes two visits and is constant along the interior edges of `A`.
Give the vertices on the other side label zero.
The [branch proof](FactorShore.lean) finds an edge with different labels in the child's cycle of `B`.
If none existed, all the visits would have the same label at entry.

Select a set `D` of these edges. Start at the leaves.
At each child, make the number of selected edges across its Boolean cut odd.
The edge in the child's cycle changes this parity. The other choices that remain cannot change it.

The [selection proof](FactorSelection.lean) uses at most one edge of each cycle of `B`.
Thus `B ∖ D` connects the same components as `B`.

Select a subset `X` of `A` with the same degree parities as `D`.
This is possible because `A` is connected.
Each Boolean cut has an odd number of edges from `X` and an odd number from `A ∖ X`.
Thus each connects the child to its parent. Use the three rows below.

1. `A`
2. `X ∪ (B ∖ D)`
3. `(A ∖ X) ∪ (B ∖ D)`

Each row is connected, spanning and even. Each edge occurs zero or two times.
At a port the first row has one edge. The last two rows have opposite parities there.
Thus the [packing theorem](SimpleSplitTours.lean) applies at multiplier one.

The last two rows can omit edges of each factor.
The [four-by-four example](ProofAttempts.md#one-whole-alternating-color-in-each-row) shows why each row cannot always keep all edges of one color.

## A second result for short caps

Require three or more edges in each cap.
Add the values `⌊length/4⌋` of the caps. The [matching proof](CapSeparation.lean) gives the row test if the sum is at most one.
The limit is two if each cut with two or more labels on each side has six or more edges.

After [matching deletion](CapDeletion.lean) each row uses each edge at most once.
Thus the same proof gives [exact tour means](FactorPorts.lean) for all lengths from two onward.
The number of triangles has no limit. This proof gives no bound of three tours.

## Connected parity cuts

**The [Lean equivalence](ParityCutTours.lean) has two open sides.**

1. Each nonempty loopless quartic multigraph of minimum cut four satisfies [CPC at one third](ConnectedParityCut.lean).
2. Use one cap on each simple bipartite core of minimum cut four. Each such rotation gives tour mixtures for arbitrarily large path lengths.

[Kurz, Definition 1.1](https://hexagonmath.org/pdf/2612.07400v1#page=3) requires a distribution on connected spanning even subsets.
Each edge has probability at most two thirds. Apply this bound to each parallel copy.
The condition has no port quotas. Real probabilities and [some positive multiplier](ConnectedParityCut.lean) give equivalent tests.

Each universal assertion implies the [half-integral four-thirds bound](ParityCutTours.lean).
The converse from that bound remains open. The proof can change the graph in each direction.

The [removable cycle theorem](RemovableCycles/README.md) applies to the full class in the first test.
It covers each edge with weight one. Each pair of distinct edges has joint weight at most one third.
For a [cut of size four](RemovableCycles/Basic.lean) the bound is exact on all six pairs.
The total weight can be [unbounded](RemovableCycles/README.md#a-written-obstruction).
The first test requires a distribution on deletion sets and can change the edge totals.

For the universal subset problem one can require [equality at each port](CheaperColor.md#why-exact-quotas-are-available).
The edge probabilities still have [upper bounds](RingCosts.md#one-copy-of-each-edge).
With two uses of an edge available in a row, the exact port test is equivalent to the half-integral metric bound.

The [two-cycle theorem](OrientationTest.lean) gives another equivalent test at **one fixed length**, for example two.
Use one triangle and one other odd cycle. Permit a single successful orientation for each input.
The [proof](TwoOddCycles.md) extracts only the ordinary subset condition on the contracted graph.
For this conclusion the [single uses](CapOrientation.lean) already suffice at a fixed length.

### How the port quotas follow

Use a rotation as in the first test. Replace each label by a path of length `L ≥ 1`.
Give each step [two labelled copies](DoubledPaths.lean). Keep one copy of each cap arc.
The result is quartic with minimum cut four.

Apply the ordinary condition with `3k` rows. Keep the selected cap arcs.
The [projection](DoubledProjection.lean) gives at most `k + 2⌊k/L⌋` marked rows at each label.
For `k < L` this gives the full quota.
If `k` depends on the length, the error in probability is at most `2/(3L)`.
Thus arbitrarily large lengths give the full quota by the [limit argument](SplitLimit.lean).

For the converse, use one copy of each step in a row with odd incidence at the two ports.
Each other row takes two copies. At each label, let `k` odd rows omit the first copy.
Let all other odd rows omit the second. A minimum of `k` rows omit each copy.
The [expansion](DoubledLift.lean) works for each positive length without a change of multiplier.

For this fixed rotation, CPC on arbitrarily long doubled paths is equivalent to tour membership for all lengths from two onward.
This equivalence permits parallel edges and multiple caps.

### Why one cap suffices

Start with a loopless quartic multigraph of minimum cut four.
[Replace each vertex](SimpleCoverLift.lean) by eight vertices of a bipartite graph.
The result is simple. One Euler circuit gives the cap cycle.
Contract each group of eight after the test. Each cut of the initial graph has the same selected edges as its inverse image.
The ordinary cover descends with its row count unchanged.

For each fixed `k ≥ 1`, [the two universal row tests](ParityCutTours.lean) are equivalent at the **same** `k`.
They are the ordinary cover on all graphs above and the port test on the restricted cores.
For the tour packing, a multiplier of `2k` suffices for the edge totals.

Keep the inequalities on the edge probabilities.
The [odd rims with doubled paths](RingCosts.md#one-copy-of-each-edge) exclude equality on all edges, even after a simple bipartite expansion.
That obstruction concerns edge probabilities. The port test remains open.

## Why the single uses connect the labels

[Match each tour edge](TripleRailLoads.lean) to a copy in the table.
For each arc count the direct and shortcut uses together. A tour can use zero, one or two.
Across all rows the total is `2k`. Keep only the single uses.
Each arc has an even total of `2k` or less.

Let a cut of the labels have no single use. Color each path by its label side.
Each used arc across the cut meets its head tip two times. This accounts for all tour incidences there.

Change the color of each such head tip. All tour edges have ends of the same color.
Each path has an interior city with its initial color. The two colors persist.
This contradicts [tour connectivity](OddCapEdges.lean).

[Replace each shortcut](RailShortcutCuts.lean) by the end step and direct arc.
This preserves connectivity and parity. Each step has total load `4k`.
The [path estimate](RailSplitNecessary.lean) bounds the number of marked rows at each label by `k + 2⌊k/L⌋`.
It gives the full quota when `k < L`.

For different multipliers the normalized error is a maximum of `2/(3L)`.
The [finite limit argument](SplitLimit.lean) gives a rational law on the same finite set of possible rows.
The proof uses no bound on the multipliers of the given tour mixtures.

## How the row test gives tours

For each arc of even frequency `a`, use two copies in `(2k−a)/2` rows that omit it.
Select only rows with an unmarked head path. A minimum of `2k−a` rows qualify.
Write `u` for the unmarked indicator, `b` for the new count and `p⁻` for the preceding arc.
The [direct and shortcut indicators](CapRowCounts.lean) satisfy

```text
x(p) + y(p) = b(p)
x(p) − y(p) = u − b(p⁻).
```

Here `u` refers to the tail path. Write its unmarked count as `2k+2t`.
The direct count at each end is `k+t`. The shortcut count is `k−t`.
Use the [end step](CapRowPrice.lean) with indicator `1−y(p)`, interior steps with `u` and skips with `1−u`.
The [degree equations](CapRowDegree.lean) give degree two at each city.

A marked path has two strands. They meet if an end has no single uses.
If each end has single uses, an [exchange at the lower end](CapRowJoin.lean) can connect components.
For the first three path cities `a,b,c` and the next cap tip `q`, replace `bq,ac` by `aq,bc`.
[Select the mergers](CapExchangeTours.lean) before the other exchanges.

In an unmarked path, exchange adjacent cities when all three steps around that pair occur.
Include the next cap tip at each end of the list of cities.
[Disjoint triples of steps](PathExchanges.lean) permit separate choices.
Each [exchange](FreePairExchanges.lean) keeps the middle edge.

Use `t` exchanges at each position. Add one lower exchange for each actual merger.
The [sum of the price changes](PathExchangeTotals.lean) cancels the discrepancies for each symmetric cost.

### Why the two ends fit at length two

Let `m` count the marked rows with single uses at the two ports of this path.
Select `t+m` rows at the lower end and `t` at the other end.
Each selection needs the two end steps and its own direct edge.

In an unmarked row with one outgoing single use, a duplicate on the other outgoing arc can prevent the only exchange.
For each arc, select its duplicates from the other rows first.
A maximum of half of the specified set then receives a duplicate.
Each arc has only one tail. The choice for one arc puts no restriction on the others.

The [two end counts](EndExchanges.lean) give a minimum of `t+m` choices at each end and `2t+m` in their union.
These bounds permit disjoint selections.
When the path has interior positions, [select the end rows first](SpacedExchanges.lean).

A single interior position has a minimum of `3t+m` choices.
With two or more interior positions, each has a minimum of `5t+m` choices.
Exclude the end rows and the previous two positions. [A minimum of t choices remain](ExchangeCapacity.lean).
The [tour construction](SimpleSplitTours.lean) releases excess reservations after the mergers.
