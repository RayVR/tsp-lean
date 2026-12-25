# Arbitrary circuits on paired edges of a subcubic graph

[Price test](CheaperColor.md) · [Three subsets](PairedPrices.md) · [Limit on the number of subsets](PricedMatchings.md)

**If all exterior edges occur in pairs and the link graph has maximum degree three, the price test holds.**
The graph can have parallel links, cuts of size two and paths of arbitrary length.
Each group can have its own internal connections. The Euler circuit can return on the same pair.

This is a written proof. The [fixed counts for comparisons](TurnLists.lean) and the [law on links](ManyPairs/ParityRates.lean) have Lean proofs.
The result preserves each permitted list length on the link graph.

## Statement

Use a connected quartic graph with a specified Euler circuit.
Partition its vertices into connected groups. Each group has a spanning tree of price zero.
Each edge between different groups is a **wire**. Partition the wires into pairs with the same two end groups.

Make the graph `H` with one vertex for each group and one link for each pair.
Assume `H` is bridgeless, with maximum degree three. Minimum cut four in the quartic graph implies the bridge condition.

There is a finite rational law on even edge sets `X` with these two properties.

* At each vertex the indicator of `X` changes at each of its two visits with probability `2/3`.
* At each link the two wires have different indicators with probability `2/3`.

At a vertex the two change bits agree in each sample, by even degree.
The same law works for all prices with the specified free trees.

**Specified lists.** Let `k ≥ 1`. Give `3k` even sets of links such that each link occurs `2k` times.
There are `3k` even sets `X` with these same sets of split pairs in order.
Each vertex changes in `2k` rows. Conversely, the split pairs of each even set form an even set of links by parity at each group.

For cubic `H` each link list of this kind consists of complements of perfect matchings.
In fact each row has degree at most two, with mean two at each vertex.
Thus a list of three rows is equivalent to a proper three-edge-coloring.
A list of six rows is equivalent to a [perfect matching double cover](CycleCovers.md).

For bipartite cubic links, one cycle double cover can generate each specified list of six split sets if and only if the link graph is planar.
The cover can depend on the list. The [planarity test](MatchingPlanarity.md) uses the [permutation signs](MatchingSigns.md).
The construction here works also for lists that have no such representation.

The same criterion applies after arbitrary subdivisions of the links.
The two incident bits at a vertex of degree two always agree.
The [price inequality alone](PairedPrices.md) can hold with fewer rows. It imposes no condition on the split pairs.

Select `X` or its complement with equal probabilities. If it misses a pair, select one wire there with equal probabilities. Add two copies of that wire.
The result meets each pair. Use doubled edges of the free trees to connect all vertices as necessary.
Each wire has mean multiplicity

```text
1/2 + 2 · (1/3) · (1/2) · (1/2) = 2/3.
```

The three factors after the two account for equal bits, the missed color and the choice of wire.
Internal edges of positive price have mean `1/2`. The cheaper repaired color can only reduce the mean cost.
Thus the [required inequality](CheaperColor.md#the-test) holds.

For `3k` specified rows this proves the price test with the same `3k` change sets.
The random choices of color and repair give an upper bound on each cheaper cost.

## Visits to a group

All bit sums below use arithmetic modulo two.
If there is one group, prescribe change bits of mean `2/3` arbitrarily.
Follow the circuit from one initial color. Each bit occurs two times. Thus the circuit closes.

For more groups a **visit to a group** is the segment from an incoming wire to the next outgoing wire.
It includes all visits to individual vertices between these wires. One visit suffices.
A group at a vertex of degree `r` in `H` has `r` visits.

Make a graph on these visits. For each quartic vertex `i` in the group, join its two visits by an edge.
Let `dᵢ` be its bit. A loop is possible. The graph is connected.
In fact, the internal circuit segments and the identifications at quartic vertices connect the group.

The sum of the two wire bits at a visit must equal the sum of the incident `d` bits. Count loops two times.
This condition suffices. Start each segment at its incoming bit and change by `dᵢ` at each visit to `i`.
The specified outgoing bit results.

A loop can have an independent bit of mean `2/3`.
Replace parallel edges by one edge with bit equal to their sum.
For the inverse operation split an aggregate bit of mean `2/3` in two.

| Aggregate | Two new bits |
| --- | --- |
| Zero | `1,1` |
| One | `1,0` or `0,1` with equal probabilities |

Each new bit has mean `2/3`. Repeat as necessary.
The simple graph on two visits is one edge. On three visits it is a path or a triangle.

If the three wire parities are a uniform nonzero even triple, the `d` bits have a direct solution.
On a path give each edge the parity at its leaf. On a triangle use the path of length two between the two odd visits.
Each edge then has mean `2/3`.

## Passages between links

Select a row `s` from the list of link sets with equal probabilities.
If there is no specified list, the [parity law](ManyPairs/ParityRates.lean) supplies one.
Each nonempty cut has size `≥ 2`. Each link has probability `2/3`.

At degree two the two incident bits agree. At degree three the triple has zero or two ones and mean sum two.
Thus it is uniform on the three nonzero even triples.

The two wire bits of each link `e` must sum to `sₑ`.
A visit that returns on the same link has parity `sₑ`.
The visits put the wire ends in pairs. At degree three this permits three patterns.

| Pattern | Visits |
| --- | --- |
| Three returns | One return on each link |
| One return | One return on `h` and two passages between `e` and `f` |
| Three corners | One visit for each of the three pairs of distinct links |

At degree two there are two returns or two passages between the links.
Continue a link into the next link wherever there are two passages.
This partitions the links into trails. The ends occur at returns or at groups with three corners.

On a trail with two ends, follow the connections of the actual wires. They give two lanes.
In one lane let the wire bits be `a₀,…,aₚ` on the sequence of links `e₀,…,eₚ`.
The other lane has bits `aᵢ + sᵢ`, where `sᵢ = s(eᵢ)`.
At passage `i` prescribe `aᵢ₋₁ + aᵢ` to be `sᵢ₋₁` or `sᵢ`. Make this choice before the selection of `s`.

The other passage has the other value. At a group with one return these two values and `sₕ` form the required triple.
At degree two the two values agree and have mean `2/3`.
This solves all local `d` equations away from the groups with three corners.
One initial bit remains free on each trail.

### A closed trail of passages

If a trail has no ends, its wires form a union of circuits. The single Euler circuit forces them to be all the wires.
There is no return. Hence `H` is a cycle of vertices of degree two and all `sᵢ` have the same value `s`.

After one lap the two lanes exchange. The specified passage parities must sum to `s`.
At odd length use `s` at each group.

At even length select two groups. Use `s` at the other groups. At the two selected groups use `a,b` with `(a,b,s)` a uniform nonzero even triple.
This has the correct marginal for `s`. The sum condition and one initial bit give the wire bits.

## Corners on the same trails

At a group with three corners, each corner uses one wire from each of two ends.
The sum of the three corner parities is zero. Three patterns need special attention.

### One trail with two ends at the same group

The corner between the two ends must use opposite lanes. The same lane would close a circuit that omits the third link.
Its parity is the sum of the chosen passage values plus `sₚ`.
Adjacent terms can cancel, since the two choices share a link. This also holds for the last passage and `sₚ`.

For an odd number of terms keep the first term equal to `s₀` and cancel the rest in adjacent pairs.
For an even number cancel all terms. Then change the choice at one passage of degree three.
Such a passage exists. A trail with only internal vertices of degree two would make the third link at the group a bridge.
The new sum is `sₕ` at the return of that passage.

In each case the corner has one coordinate of the even triple at a specified cubic vertex of `H`.
Use the other two coordinates there as the remaining two corner parities.
Their sum is correct. After the bit of the third trail is known, the free bit of the returning trail realizes them.
This sets no condition at other groups. Apply the direct solution for three visits.

### Three trails between the same two groups

Each wire on these trails continues on one of these trails. Hence they exhaust the Euler circuit.
There are no internal returns. The link bit is constant on each trail.
The three trail values form a uniform nonzero even triple `s`.

Index the corners at each end by the same three pairs of trails. Write `y,y'` for their parity triples.
For fixed `s`, each choice of the three initial bits changes the corner values by their pairwise sums.
These sums give all four even triples. The change at the other end is identical.

Thus `y` is arbitrary and `y' = y + F(s)` for a linear map of the binary plane.
Linearity follows from the passage equations and the lane offsets.

Select `y` as follows. Each of `y,y'` gives a permutation of the three nonzero triples.

* In rank zero use `y = s`.
* In rank two use a cyclic permutation of the three nonzero values of `F(s)`. The sum gives the other cyclic permutation.
* In rank one the values of `F(s)` are `0,b,b`. Use `b` for `y` at zero and the two other nonzero values at the two copies of `b`.

Use the direct solution at each group. Each of the three values for `s` occurs `k` times.

### Two trails between different groups

At each remaining group select a tree on its three visits.
If there is a third edge, give it an independent bit of mean `2/3`. Condition on these bits and on `s`.

The bit on a tree edge equals the parity at its leaf plus the third edge bit there, if applicable.
The middle equation follows from the other two.
Thus each leaf gives a test of equality or inequality of two trail bits. Its target probability is `2/3`. The offsets are fixed.

Suppose two trails `U,V` join the same groups `L,R`. Denote the other trails at `L,R` by `W,Z`.
They are distinct by the result for three trails. The only possible repeated comparison is on `U,V`.

For a triangle select the tree with center the `UV` corner.
Thus a repetition requires a path at each end, with that corner a leaf. No third edge enters these two leaf equations.

For each of `U,V` start the first lane at the wire of the `UV` corner at `L`.
The sum of its two corner wire bits is the sum of the chosen passage values.
Add the last link bit if the corner at `R` uses the other lane.
As before, cancel adjacent terms. For odd length of this sum, keep the first term equal to the first link bit.

Make these choices before the selection of `s`.
The sum of the two `UV` corner parities is identically zero or a specified coordinate of the triple at `L`.
Indeed, the sum of the first two link bits at `L` is the third.

For zero the comparisons coincide. Keep one.
For a specified coordinate give the two corners the two remaining coordinates at `L` in a fixed order.
This gives the correct sum and the two unconditional means.
The equation for the first corner identifies the two trail bits up to a fixed offset given `s`.

The resulting variable occurs in at most two comparisons, one with `W` and one with `Z`.
Such identifications use disjoint pairs of groups. Each of `W,Z` has an end at one of these groups. This excludes further identifications of these trails.
Thus no new repetition occurs.

## The remaining comparisons

Form a graph on the free trail bits with one edge for each remaining comparison.
Delete the identified variables first. Each has degree at most two.
The remaining graph is simple.

In a set of `m` remaining trails, a group with `r` of their ends contributes at most `2r/3` comparisons in the set.
For `r = 0,1,2,3` the bounds on the counts are `0,0,1,2`.
There are at most `2m` ends. Thus the induced graph has at most `4m/3` edges.
Each nonempty induced graph has a vertex of degree at most two.

Each trail bit has at most two ends, with at most two comparisons at each end. The maximum degree is four.
Without a list length limit the [signed comparison lemma](SignedTurns.lean) gives the specified conditional probabilities for all remaining leaves.
It needs only the deletion order.

Represent bits by signs.
In the order opposite to deletion keep the absolute mean product of each distinct pair at most `1/3`.
A new sign needs mean product `1/3` with each of at most two previous signs after the required sign reversals.

For two such signs `X,Y` put `r = E[XY]`.
Give the new sign [conditional mean](SignExtension.lean)

```text
(X + Y) / (3(1 + r)).
```

Its absolute value is at most one. Its mean product with each of `X,Y` is `1/3`.
For each other sign the absolute mean product is at most `(2/3)/(3(1+r)) ≤ 1/3`.
For one neighbor use `X/3`. For none use zero.

All choices are finite and rational. Use the relations between identified bits. Set the bits at returns. Put the parallel edges and loops back.
The visit equations give the required law.

## How to keep the list length

Use the specified `3k` rows together. Replace each bit by its column of values. Each change column must have weight `2k`.
No independence is necessary. Give each loop and each third edge this weight.

When an aggregate bit splits, divide its `2k` one positions equally between the two new columns.
Use the same division for `a,b` in the closed trail with an even number of passages.
All direct solutions use a uniform triple with each value repeated `k` times.

Each remaining comparison has the form

```text
weight(xᵤ + xᵥ + cᵤᵥ) = 2k.
```

Here `xᵤ,xᵥ` are the unknown columns for two trails.
The offset `cᵤᵥ` has even weight. It is a sum of link columns and columns for third edges, each of weight `2k`.
The identifications also add only sums of link columns.

The [fixed count theorem](TurnLists.lean) solves these equations for arbitrary even offsets on the comparison graph.
Use even words and Hamming distance.
Assign the words in the order opposite to deletion. Each new word has at most two assigned neighbors.
Each such neighbor prescribes distance `2k` to one center, its word plus the offset.

When a later vertex will have two assigned neighbors, keep its two centers at distance at most `2k`.
When the second neighbor receives its word, this imposes one upper bound on its distance to a known even word.
There are at most four requirements in total by the degree bound.
If none is an equality, use equality for one upper bound. An isolated vertex needs no condition.

### Positions with two marks

These [selection rules](TurnPositions.lean) apply to two marked subsets of a set of positions.

* Among `2j` positions, select `j`. Select half of the first mark rounded down and half of its complement rounded up.
* Among `2t + 1` positions, select `t`. Round down on each side of the first mark.

On each side select positions of the second mark only when necessary.
The selected count of that mark on the side is at most half with the same direction of rounding.
Thus the first rule selects at most half of each mark rounded up. The second selects at most half rounded down.
For a larger set in the second rule, first restrict to `2t + 1` positions of choice.

### One or two centers

Translate by the complement of the first center. The new word `y` must have weight `k`.
Each upper bound becomes a lower bound of `k` on the distance from `y` to an even word.
Equivalently, `y` selects at most half the positions of that word.

With one center there are at most three such marks. If the first has size `≥ 2k` it gives no restriction.
For a smaller first mark exclude half its positions. This removes at most `k − 1` because the mark has even size.
Apply the second selection rule to the other two marks on the `2k + 1` or more available positions.

With two centers, let `A` be their difference. Its size `2j` is at most `2k` by the previous upper bound.
Select `j` positions in `A` and `t = k − j` in its complement. This gives the two equalities.

Use the first rule in `A` and the second in its complement for the two remaining marks.
The complement has `k + 2t` positions.
Each mark has even size. Thus the total number selected from it is at most half.

This proves the [distance bounds](TurnCenters.lean). Translation back gives an even word.
The visit equations hold in each row of the given list.

## Scope

No cut of size two needs to contain a pair split by the alternate colors.
The [three-subset proof](PairedPrices.md) permits single exterior edges and higher degrees if its cut condition holds.
The general price test allows single edges even without that hypothesis. It remains open.
