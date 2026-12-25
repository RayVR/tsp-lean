# How many copies of an integral triple system give tours?

[Metric bounds](MetricBounds.md#what-an-integer-decomposition-would-prove) · [Perfect matching covers](PetersenSplit.md#fixed-counts) · [Obstructions](ProofAttempts.md#projection-and-tour-assembly)

**Some projections are the mean of six tours and have no representation as the mean of three.**
The examples have integral triple weights. They can have arbitrarily many cities.
For each threshold, a single example excludes all odd multipliers below it.

## What the multiplier counts

Let `m` be a [feasible system of integral triple weights](TripleCounts.lean) with denominator one.
Each unit of weight on an unordered triple gives one copy of each of its three edges.
The result is the edge table `3y`. Each city has degree six in this table.

A packing at multiplier `k` has `3k` Hamiltonian tours with sum `3ky`.
One tour can use two edges of a triangle. A different tour can use none.
The [tour hull test](ScaledPacking.lean) requires one positive multiplier.

| Question | Answer in Lean |
| --- | --- |
| Must multiplier one work? | [No](TripleMultiplicity.lean). There is a failure at each order of 45 or more. |
| Does some fixed odd multiplier work? | [No](TripleMultiplicity.lean). For each `d ≥ 2` and `n ≥ 15(d+1)`, one system on `n` cities excludes all odd `k < d`. |
| Can this occur in the tour hull? | [Yes](TripleMultiplicity.lean). On `15(L+1)` cities, one system admits all even multipliers and excludes all odd `k < L`. |
| Does multiplier two suffice in the hull? | An affirmative answer would imply the Berge–Fulkerson conjecture for connected bridgeless simple cubic graphs. |
| What replaces the perfect matching test on arbitrary cap cycles? | A [connected even subset test](SplitTours.md) controls all path lengths. The fixed multiplier test also requires even edge totals. |

The order bound of 45 is sufficient for failure. The proof gives no minimum order.
The general question of tour hull membership remains open.

## One orientation per input

For the half-integral bound, seek **one admissible orientation for each input**.
Orient every edge of `2x` once. Require two distinct heads at each tail.
Each vertex must have two incoming arcs. After each vertex deletion the directed graph must stay strongly connected.
The [orientation theorem](QuarticOrientation.lean) gives these conditions.

Each tail and its two heads give a triple.
The [projection theorem](HalfIntegralProjection.lean) gives integral triple counts and a point in the first Chvátal–Gomory closure.
The same point costs at most four thirds of the input for every symmetric metric.
If one such point lies in the tour hull, its mean cost gives the bound.
The stronger claim for **every** integral triple system remains open.

There is a limit to the choice of orientation.
For [one triangle and one other odd cycle](TwoOddCycles.md), fix the path length at two.
One successful orientation for each such input is [equivalent](OrientationTest.lean) to connected parity cuts on all loopless quartic graphs of minimum cut four.
The [metric test](TwoCycleReduction.lean) allows a different tour for each price table.

The multiplier can depend on the input.
The [lower bound for odd multipliers](TripleMultiplicity.lean) concerns exact counts.
It does not rule out membership in the tour hull.

## Why a packing gives walks

Let `x` be a half-integral subtour point.
The [orientation of `2x`](HalfIntegralProjection.lean) gives two arcs out of each city.
Each tail `i` and its two heads `a,b` give one triple. Write `s` for the sum of the edges `ab`.

The [edge identity](TripleWalks.lean) is `3y = 2x + s`.
Start with a packing at multiplier `k`.
For each tail, replace `k` copies of its edge `ab` by the walk `a,i,b`.
The identity supplies all these copies even when different tails have the same pair of heads.
Each replacement keeps the graph connected and adds zero or two crossings to each cut.
The result has `3k` connected even spanning multigraphs of total multiplicity `4kx`.

The [Petersen walk theorem](PetersenWalks.lean) supplies a point at each order `n ≥ 15(d+1)`.
For that point, these walks exist if and only if `k` is even or `k ≥ d`.
Thus one integral tensor excludes all odd `k < d` at all tour roots.
The reverse implication remains open for a general orientation.

## The reverse implication on triangular expansions

Start with a connected bridgeless simple cubic graph `G`. Replace each edge by a path of length `L ≥ 2`.
At each vertex of `G`, connect the three path tips in a triangle. Give the triangle a cyclic order.
Use all triples of three successive cities on each path.
At each tip `a`, add the triple `{a,b,q}` with its path neighbor `b` and its cyclic successor `q`.

[The directed construction](RailTriples.lean) proves feasibility.
Use the two directions on each path and one direction around each triangle.
Each city has a neighbor with arcs in the two directions.

Each shore has two or more exits.
If all exits go to one other city, its two incoming arcs come from the shore.
Its mutual neighbor then lies in the shore. The enlarged shore has at most one exit.
This contradicts cut balance if the enlarged shore omits a city.

[The packing theorem](RailTripleCover.lean) uses these multiplicities.

| Edge | Copies in `3y` |
| --- | ---: |
| Adjacent pair on a path | 2 |
| Pair at distance two along a path | 1 |
| Direct edge `aq` at a tip | 1 |
| Shortcut `bq` at a tip | 1 |

A `k`-fold perfect matching cover has `3k` perfect matchings of `G`.
Each base edge occurs in `k` of them.

* Each such cover gives a packing at multiplier `k`, for all `L ≥ 2`.
* If `k < L`, each packing at multiplier `k` also gives such a cover.
  Apply the walk construction and the [omission bound](RailWalkBudget.lean).
* [Some positive multiplier works](RationalSplitCover.lean) for each such graph.
  Thus these projections belong to the tour hull.

The [cubic graph theorem](TripleMultiplicity.lean) uses one tensor for all these statements and all tour roots.
For `L ≥ 3`, six tours with this specified mean are equivalent to a perfect matching double cover.
The [metric theorem for six fixed tours](SixTours.lean) permits other means and other weights.
It has a different length hypothesis.

## Why the exchanges keep all counts

Select one perfect matching for a row. Put a mark on the path of each of its edges.
Each triangle has one marked tip.
Keep the direct edge into that tip and the shortcut out of it.
Use all adjacent pairs on each unmarked path.
On each marked path, use all pairs at distance two.

The [degree equations](RailPairings.lean) give degree two everywhere.
Each direct edge occurs when its head is marked. Each shortcut occurs when its tail is marked.
The rows have the required totals, but a row can have more than one cycle.

At a marked path, let `a,b,c` be the first three cities and `q` the cyclic successor of `a`.
Exchange `bq,ac` for `aq,bc`.
The two choices together connect the two strands of the path.
After contraction of the paths, the two retained sides connect each triangle.
Thus full access to the exchanges connects the graph.

The [parity argument](SwitchCost.lean) selects one pairing at each site that connects the row.
The [degree and connectivity test](PairingTours.lean) gives a tour with those edge counts.
This includes paths of two steps, where one strand has only one city.

Each path has at most `k` exchanges.
There are `k` other rows with the direct edge `aq`. In those rows the path is unmarked.
For each exchange at this path, select a different row from this set.

Replace `q,a,b,c` by `q,b,a,c` in that row, with reversal if necessary.
The retained edge `ab` keeps the tour connected with each choice.
The [proof](RailTripleSwitch.lean) permits compensation at many paths in one row.
The [sum of the rows](RailTripleCover.lean) cancels each change, for each symmetric cost table.

## What the example separates

For the Petersen graph a [matching cover](PetersenChains.lean) exists if and only if its multiplicity is even.
Set `L = 2`. The 45-city projection is the mean of six tours. It cannot be the mean of three.
Larger `L` exclude longer initial sets of odd multipliers for the same reason.
The result for packings makes no assertion about odd multipliers at or above `L`.

The symmetric tour polytope on these orders also fails the integer decomposition property.
Write `P` for the polytope. The integer edge table `3y` belongs to `3P`.
Each integer point of `P` is a tour because all its vertices have zero or one in each coordinate.
Thus `3y` cannot be the sum of three integer points of `P`.

For a general proof, let the number of copies depend on the tensor.
A bound on the number of tours and a bound on the price of the cheapest tour are different questions.
