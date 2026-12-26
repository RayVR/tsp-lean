# Disjoint paths on four cities

[The full path test](EqualPaths.md) · [The cost theorem](PathDiscount.lean) · [A limit on fractional covers](RailWindows.md)

## The cost theorem

Let `x` be a real subtour point on `4k` cities, where `k ≥ 1`.
There is one probability distribution on partitions into `k` paths of four cities each.
Each city is an endpoint with probability `1/2`.
For **each symmetric metric** `c` the same distribution satisfies

```text
E cost ≤ Σₑ cₑ xₑ (1 − xₑ/4).
```

The sum has one term for each unordered edge.
The partition can use all metric edges.
It visits each city one time in each sample.

If `d x` has integer entries, the factor is at most `1 − 1/(4d)`.
Thus the half-integral bound is `7/8`.
The [Lean proof](PathDiscount.lean) gives the two statements.

For comparison, a tour at factor `4/3` gives the factor `1` for four-city paths.
Select one residue modulo four uniformly. Delete the edges at these positions.
The cost theorem applies without this hypothesis.

## How to select one city from each block

Partition the cities into an even number of blocks.
Put a nonnegative weight `a(v)` at each city. The sum in each block must be one.
Give the initial edges nonnegative capacities `z`.
Add one terminal for each block.
Join it to each city `v` of that block with capacity `2a(v)`.

Let the capacity of each cut with an odd number of terminals on one side be `≥ 2`.
The [selection theorem](PathSelector.lean) gives a random matching of the blocks.
Each block contributes one city to its edge.
The selection probability of `v` is `a(v)`.
For each symmetric metric the mean cost is at most `c·z/2`.

**Proof.** The [parity join theorem](TerminalJoin.lean) gives a random edge list with the terminals as odd vertices.
Its mean edge counts equal half the capacities.
Each terminal has odd degree with mean one. Thus its degree is one in each positive sample.
Remove its single edge. The incident city has the specified probability of selection.

After removal of all terminal edges, the set of selected cities equals the set of odd vertices.
[Metric shortcuts](PathShortcut.lean) pair them without an increase of cost.
Each block has only one such city. Thus each edge joins different blocks.
The list alone determines the shortcuts.

## Prescribed probabilities after the first matching

Start with an **arbitrary** perfect matching `M` and write `m(v)` for the mate of `v`.
Use the pairs as blocks. Remove their edges from `x` to obtain `z`.
For each pair `uv` select

```text
a(u) + a(v) = 1,       x(uv)/2 ≤ a(u), a(v) ≤ 1 − x(uv)/2.
```

The [terminal cut proof](PathPairs.lean) has two cases.

* If the cut splits the initial cities, each removed edge across it costs at most the smaller of its two link capacities.
  One or more of these links cross. The initial cut has weight `≥ 2`.
* If the initial cities lie on one side, a terminal lies on the other side. Its links have total weight two.

Use the new matching for the middle edges.
For each new edge `uv` make the path `m(u), u, v, m(v)`.
The [partition theorem](FourCityPaths.lean) gives endpoint probability `a(m(v))` at `v` and

```text
E[cost | M] ≤ c(M) + (c·x − Σₑ∈M cₑ xₑ)/2.
```

## How to average the saving

Select `M` with edge probabilities `xₑ/2` by the [odd cut theorem](MatchingDecomposition.lean).
Use `a(v) = 1/2` at each city. Each edge weight is at most one by the cut of its two ends.
The probability of exposure is thus one half even after the first matching is known.

The mean cost of `M` is `c·x/2`.
The mean of the sum removed from `c·x` is `Σₑ cₑ xₑ²/2`.
Substitution gives the cost theorem.

## What the next merge must preserve

For a block with a law on paths, set `a(v)` to half its endpoint probability.
After selection of a city, sample the internal path conditional on that city as the selected end.
Use a uniform choice of the end in the initial law.
This procedure keeps the initial path law and leaves the other end with probability `a(v)`.

The endpoints can affect the next pair of blocks.
At the next step one needs the endpoint law **conditional on the new partition**.
There is also a cost constraint. For long paths the sum of the connection costs must fit the remaining allowance.

A cut test on all nonempty proper subsets of initial cities can cost too much.
On the unit metric with `N` cities and `b` blocks, a singleton would give `z(δv) ≥ 2 − 2a(v)`.
These inequalities give `c·z/2 ≥ (N−b)/2` at each step.
Repeated doubling with this test gives no constant budget.
The selection theorem requires only cuts with an odd number of terminals.

The [fractional cover obstruction](RailWindows.md) also applies with uniform endpoint probabilities and exact edge frequencies.
The open problem concerns disjoint paths with a number of components small relative to `N`.
