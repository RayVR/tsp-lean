# Twelve tours on a network of bipartite blocks

[Tour theorem](Network.lean) · [Expansion](CutProjection.lean) · [Local proof](InternalPrice.lean) · [Half-integral problem](../FourThirds.md)

## Networks of minimum cut six

Use a loopless quartic multigraph. Partition its cities into blocks.
Each block has six links to the other blocks.
The six ends in a block are its ports.

* Each block is bipartite internally. The two classes are local to the block.
* Contract each block to one vertex. This quotient has minimum cut six.
* In each block count only internal edges for the [cut test](Separation.lean) below.

| Cities on the smaller side of the internal cut | 1 | 2 | 3 | 4 | 5 | 6 or more |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Minimum number of internal edges across it | 3 | 5 | 7 | 9 | 11 | 12 |

**[Theorems in Lean](Network.lean).** The full graph has minimum cut four. Each cut of size four isolates a city.
Give each edge copy weight one half. The resulting point `x` meets the subtour constraints.

Select a start city. One list of tours works for all symmetric metrics `c`.

Let `L` be the set of links. Select a set `Z` with at most one internal edge in each block.
Write `c(A)` for the sum of the costs of the edge copies in `A`.

| Number of tours | Upper bound on mean cost |
| --- | --- |
| `12` | `(4/3)c·x − c(L ∪ Z)/6` |
| `12m` | `(4/3 − 1/(3m))c·x − (m−1)c(L)/(6m)` |

Use a positive integer `m` that bounds the number of internal edges in each block.
A block of order `a` has `2a−3` internal edges.
For bounded block orders the second ratio stays below four thirds as the network grows.

The proof uses no order on the ports, no edge coloring of the network and no connected factor in a block.
A vertex of the quotient can have six different neighbors. Parallel links in the quotient are also possible.

## The boundary prescription

Use [three disjoint connected spanning sets](../SpareCover.lean) on the quotient.
Minimum cut six suffices. Correct the parity of the first with edges from the third.
The resulting red set is even and connected. Its blue complement contains the second set and is also even and connected.

Use this same prescription on the links for each of three complementary pairs.
In each pair, each internal edge also has one of the two colors.
The [local theorem](Response.lean) permits all triples of even prescriptions. The three can be different.

### Why the interiors must have a choice

**Written obstruction.** Use a balanced block with three left and three right ports.
Join two copies by six links between opposite classes.
Make the links at two left ports of the first block red. Make the other four links blue.
Each quotient color is even and connected.

If each city has red degree two, the two classes have the same sum of red degrees.
Each internal red edge contributes one on each side.
The two red ports contribute two on the left and zero on the right. This contradicts equality.

Each even extension has a city of red degree zero or four.
Thus one color misses that city. Repetition of the same extension in all three pairs makes that color miss it three times.

Pay only the four edges at that city. The sum of deficits is `D ≥ 3`.
Then `2D ≥ 6 > 4`. The full repair budget cannot pay for this choice.

This argument excludes a single repeated extension for this prescription.
The prescription itself stays available. The [blocks below](#blocks-of-unbounded-order) realize the example.

### How to move the exceptional city

[Direct](PortParity.lean) each red edge from left to right and each blue edge from right to left.
Only internal edges and the ends of the links in this block matter.
Each ordinary city must have two outgoing edges.

The block has an odd number of internal edges. Thus the number of left ports is odd.
An even number of red links gives an odd number of incoming ports.
Exchange the class names if necessary. The number of incoming ports is then three or one.

* With three, prescribe two outgoing edges at each city.
* With one, select an outgoing port. Prescribe four outgoing edges there and two elsewhere.

One color can miss the exceptional city. All other cities have degree two in each color.
Each prescription has three or more eligible outgoing ports.
Their ends are distinct by the singleton cut test. Select a different city for each of the three prescriptions.

**[Hall count](BoundaryHall.lean).** Omit the incoming links. Assign each remaining incident edge to a tail in the block.
Give each city its prescribed number of [slots](Tails.lean). The two totals agree.

For a set `A` of cities let `i` count the incoming ports in it.
Let `b` be one if it contains a city with four slots and zero if it does not.
The number of incident edges before omission is `2|A| + |δ(A)|/2`.
Thus the required inequality is

```text
2i + 4b ≤ |δ(A)|.
```

Here the cut includes the external links. For the full block equality holds.
For a nonempty proper part the internal cut has size three or more. The full cut has even size.

A demand above four requires two or more ports in the part.
Three internal edges and two links give five edges or more. Parity increases the lower bound to six.
The maximum demand is six.

The assignment gives an orientation. Read the two colors from the directions.
The [three extensions](PortParity.lean) agree with all the prescribed link colors.

## One spare edge in each block

Pay for an arbitrary set of internal edges `P`. In each of the six rows add all unpaid internal edges for free.
The deficit is the number of components on the cities of the block minus one.
Let `D` be the sum of these six deficits.

**[Internal price theorem](InternalPrice.lean).** The same three extensions work for each set `P`.
They give

```text
2D ≤ max(0, |P| − 1).
```

Give the components of a row labels. Equalities of labels hold on all edges of the row and all free edges.
Each edge where the label changes belongs to `P`. The two rows of a complementary pair have disjoint sets of changes.

Use a row with two or more labels on its ordinary cities.
For this row the only possible exception is the city with degree zero.
Remove that city from its class. Each class of `k` ordinary cities has internal boundary at most `2k`.
Each ordinary city has at most two incident edges absent from the row.
An edge of the row cannot lead to the isolated exception.

Two such nonempty sets cannot lie on opposite sides of an internal cut below twelve.
The smaller side would have at most five cities.
Each nonempty subset of `k` cities on that side has internal boundary more than `2k`.
Thus each class with an ordinary city has [twelve or more exits](LabelCuts.lean).

Add the class boundaries. Count each changed edge once at each end.
With deficit `d > 0` and no isolated exceptional class, the lower bound is `6d+6` changes.
An isolated exceptional class contributes three or more exits. The lower bound then becomes `6d+2` by integrality.

A row can also isolate only its exceptional city.
It then changes on each internal edge at that city.
For a pair of positive total deficit `d`, the lower bound is `6d+1` changes unless only that single separation occurs.
The [pair count](InternalPrice.lean) uses the six additional changes of the other row if its deficit is positive.

When `|P| ≥ 7`, each pair has `6d ≤ |P|−1`.
Add the three inequalities.

When `|P| ≤ 6`, only single separations are possible.
They occur at different cities. If there are `t > 0` of them, their set has `2t+1` or more internal exits.
Here `t ≤ 3` and the six distinct ports give six or more cities.
Each exit is paid. This proves the internal price theorem.

## The cost on the full graph

For one row, identify all labels in each block.
Each identification loses at most the local deficit.
The [remaining labels](Projection.lean) give a valid test on the quotient.
Thus the [full rank estimate](Lift.lean) for each paid set is

```text
2D_full ≤ 2D_quotient + ∑ blocks max(0, number of paid internal edges − 1).
```

The quotient term is zero for the two connected colors.
The [transfer](Tours.lean) also works with disconnected rows and specified repair capacities on the quotient.
A single city is a [permitted block](Response.lean) with no internal cost.

Use two copies of each row. The [integral repair theorem](../RepairLaw.lean) permits disjoint repairs.
No repair uses a link or a selected edge of `Z`.
Use each repair edge two times. An ordinary edge occurs at most eight times, a protected edge six times.
[Metric shortcuts](../TripleLines/Tours.lean) give the first bound.

For the second bound use `2m` copies of each row.
Use a repair capacity of `m−1` on each internal edge and zero on each link.
For a nonempty internal paid set of size `p ≤ m` the required inequality is `m(p−1) ≤ (m−1)p`.
Each internal edge occurs at most `8m−2` times and each link `6m` times.
This gives the [uniform bound](Tours.lean).

## Expansion and small cuts

For a cut on the full graph use the [majority bit](Majority.lean) of the six ports at each block.
A new change on a link requires a port with a minority bit.
Each split block has at most three such ports and three or more internal changes.
Thus the [quotient cut](CutProjection.lean) has no more edges than the initial cut.

When the full cut has at most four edges, the quotient bit is constant.
A split block has one city on its smaller side by the internal test.
That city has at most one port. Its bit differs from the majority bit.
There is at most one split block. Thus each nonconstant cut this small isolates a city.

Let `K` bound the ratio of smaller side size to cut size on nonconstant quotient cuts.
For block orders at most `a` the [bound](CutProjection.lean) on the full graph is `a(K+1)`.
Split blocks contribute the last term.
This proves a uniform expansion bound for bounded block orders.

## Blocks of unbounded order

**Written proof.** Start with a simple bipartite quartic graph of girth eight or more.
Require cut size sixteen or more when the smaller side has seven or more cities.

Examples exist at all sufficiently large even orders.
Use four independent uniform perfect matchings on two sets of `N` cities.
The [short cycle count](../ThreeLines.md#initial-graphs-of-unbounded-order) applies also to cycles of length six.
A specified cycle fixes permutation entries. Count a parallel pair as a cycle of length two.

For each fixed factorial moment, disjoint cycles give the specified power of the limiting mean.
Each overlap has more edges than vertices in one component. Thus its total contribution tends to zero.
Inclusion and exclusion give a positive limiting probability of no cycles of lengths two, four or six.

Use a smaller shore with `a ≥ b` cities in its two classes. Exchange names if necessary.
A cut of size at most fourteen requires `a−b ≤ 3`.
Put `k = a+b`. This shore requires `2k−7` or more internal edges.

* For `k = 7` this forces a cycle of length at most seven.
* For each fixed `k ≥ 8` the expected number of these shores is `O(N^(7−k))`.
  There are `O(N^k)` choices of cities and only a bounded number of edge patterns on them.
  A compatible pattern of edge colors has probability `O(N^(−(2k−7)))` or less.
* For `a ≥ 60` each matching has at most fourteen images in the complement of the chosen `b` cities.
  Its image is a uniform `a`-set. At most `15N^28` images work.
  For `j ≤ 14` such images, select `j` cities from that complement. Omit `b−a+j ≤ j` of the chosen `b`.
  Since `b ≤ a ≤ N−b`, there are at most `binom(N,a)^2` shores of these sizes.
  For four matchings the union bound is at most `15^4 N^112 / binom(N,a)^2`.
  Here `a ≤ (N+3)/2`. Thus for large `N`, `binom(N,a) ≥ binom(N,60)`.
  The sum over at most `N²` size pairs tends to zero.

Thus the two requirements hold together for some graphs.
Remove three edges at pairwise distance six or more. Bounded degree permits this choice for large orders.
Use their six ends as the ports.

A cut with seven or more cities on each side loses at most three edges.
A smaller side of size `k ≤ 6` induces a forest.
Each tree has at most one port. Two ends from the same removed edge would give a short cycle before removal.
Two ends from different removed edges would be too close.
For `t` trees the internal boundary has lower bound `4k−2(k−t)−t = 2k+t`.
This proves the required cut test.

## Expanders on which every coloring fails the joint test

**Written application.** Fix one block from the preceding construction.
Start with one of the [quartic expanders of unbounded order](../ThreeLines.md#initial-graphs-of-unbounded-order).

Add a Hamiltonian cycle on its cities. Parallel edges are permitted.
The minimum cut becomes six. The same expansion bound `K` applies.

Replace one vertex by two. Give three of its edges to each new vertex. Join them by three parallel edges.
The minimum cut stays six.

* If the new vertices stay together, use the initial cut.
* If the cut splits them and the remaining vertices stay together, six edges cross.
* If the cut splits them and the remaining vertices, each part of those remaining vertices had boundary six or more.
  For `j` edges between the parts, their initial boundaries sum to `6+2j`.
  Thus `j ≥ 3`. These edges and all three new edges cross.

For a cut between the new vertices, put the initial vertex on one of the two sides.
At most three incident edges change their status. The three new edges disappear from the cut.
Thus the cut size cannot increase. Expansion can add at most one vertex to the smaller side.
The expansion parameter is at most `K+1`.

Use one copy of the fixed block at each vertex of this six-regular quotient.
Orient the quotient along an Euler circuit.
Assign the three outgoing links to the left ports and the three incoming links to the right ports.
The result is simple and bipartite. Each port occurs in only one link.
The [expansion estimate](#expansion-and-small-cuts) gives a common bound at all orders.

The two replacement blocks and the union of the other blocks are three nonempty even shores.
Each has boundary six. Thus [no proper coloring](../ThreeLines.md#why-a-choice-of-coloring-cannot-suffice-for-the-cut-test) can meet the two cubic cut conditions.
The [uniform ratio](#networks-of-minimum-cut-six) applies.

## Limits

The [other network theorem](../Complementary.md#root-prices-with-six-ports-at-each-block) proves root price bounds for copies of `K₃,₃`.
An adjacent pair in that block has only four internal exits. The cut test here requires five.
The new proof gives a tour bound. It does not give the root price inequalities.

**Written obstruction for a constant boundary color.**
Give each port of `K₃,₃` the color red in all three pairs.
Blue has even internal degrees, all at most two. It is empty or it forms one cycle of length four or six.

* With at most four edges, blue misses two or more cities.
* With six edges, red has only three internal edges. These give three or more components on six cities.

Pay for all nine internal edges. The sum of the two deficits is two or more in each pair.
Thus `2D ≥ 12 > 9`, even if the three extensions differ.
If each quotient color is connected, each color occurs at each block.
This obstruction permits that possibility.

The [general expander reduction](../ExpanderTours.md) permits arbitrary expansion constants and arbitrary internal structure.
The block hypothesis remains a restriction. Six external edges alone do not give the internal price bound.
