# Twelve tours on a network of six-port blocks

[Tour theorem](Network.lean) · [Exact extension criterion](#exact-extension-criterion) · [Expansion](CutProjection.lean) · [Local proof](InternalPrice.lean) · [Half-integral problem](../FourThirds.md)

## Networks of minimum cut six

Use a loopless quartic multigraph. Partition its cities into blocks.
Each block has six links to the other blocks.
The six ends in a block are its ports.

* There is no bipartition condition. The blocks can contain odd cycles.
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

The [theorem for all turns](../LinkPairs/README.md) uses the internal cut table in a bipartite graph.
It allows more than six ports in a block and a quotient of minimum cut four.
A connected graph on the blocks must have three available links at each selected adjacency and maximum degree twelve.
For a [simple quotient](../LinkCuts/README.md), lower bounds of eight, twelve and sixteen available links also suffice.
The [orientation theorem](../LinkCuts/Balance.lean) applies to an arbitrary partition into connected blocks.
The [order theorem](../LinkOrder/Network.lean) removes the degree limit and permits one of the three links to be protected.
[Six available links](../LinkOrder/Walks.lean) also join regions with internal budgets for all turns.
The [cubic block theorem](../CubicLinks/README.md) permits failure of the internal test on each side.
It includes two copies of $K_{3,3}$ with a perfect matching between them.

[Unequal blocks](../PortStars/README.md) permit unbounded numbers of ports.
The new test uses a separated core and three disjoint reserves.
It also permits the [original six-port test](Response.lean) at selected blocks.
Two complementary closed spanning trails suffice on the quotient, even with four-edge cuts.

**[A different local test](#one-repair-edge-in-each-complementary-pair).** For each two ports of one color, vary the internal assignment to get distinct repair edges.
On the same class of quotients, this gives `5/4` for copies of `K₃,₃` and `7/6` for copies of `K₄,₄` without three disjoint edges.
For the [block on nine cities](../OddRings/README.md#the-graph), the ratio is `11/9`.
These results do not require the table of internal cut bounds.

## The boundary prescription

Use [three disjoint connected spanning sets](../SpareCover.lean) on the quotient.
Minimum cut six suffices. Correct the parity of the first with edges from the third.
The resulting red set is even and connected. Its blue complement contains the second set and is also even and connected.

Use this same prescription on the links for each of three complementary pairs.
In each pair, each internal edge also has one of the two colors.
The [local theorem](Response.lean) permits all triples of even prescriptions. The three can be different.

### Why the interiors must have a choice

**Written obstruction.** Use a balanced bipartite block with three left and three right ports.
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

## Exact extension criterion

Use a loopless quartic multigraph of minimum cut four.
Select a set `S` with six boundary edges. The ends in `S` are the ports.
Require six or more exits in the full graph for each subset of `S` with two or more cities.
This is the [shore condition](OneConflict.lean). It permits repeated ports, parallel edges and odd cycles.

Prescribe a red or blue color on each boundary edge. The number of red edges must be even.
An extension colors each internal edge and keeps the boundary colors.
Count internal and boundary edges in the degrees at cities of `S`.

Assign a preferred color to each city of `S`. Count conflicts with these rules.

* An internal edge has a conflict if its ends prefer the same color.
* A boundary edge has a conflict if its prescribed color differs from the preference of its port.

**[Theorem in Lean](TwoFactor.lean).**
There is an extension with degree two in each color at each city if and only if all preferences give three or more conflicts.

If no such extension exists, some preferences give one conflict.
Use such preferences and let `e` be the edge with the conflict.
For `u ∈ S`, the next two conditions are [equivalent](PortParity.lean).

* An extension has degree two in each color at all other cities.
* The city `u` is not an end of `e`.

The exception then has four edges of its preferred color.
This permits three different exceptions for three even prescriptions if `|S| ≥ 5`.
The prescriptions can coincide. No condition on the internal cuts alone is necessary for the extension.

**Consequence.** If two internal odd cycles have no common edge, all even prescriptions admit degree two at each city.
Each odd cycle must have an edge with equal preferences.
The existence of degree two has no general implication of connectivity.

## The count at the cities

Let `n = |S|`. There are `2n−3` internal edges and `2n+3` edges that touch `S`.
For each internal edge without a conflict one end and only that end prefers its actual color.
The same count holds on each boundary edge without a conflict.
Degree two permits only `2n` such incidences, which proves [necessity](TwoFactor.lean).

The [number of conflicts is odd](Conflicts.lean).
With all preferences blue, this follows from the odd internal edge count and the even red prescription.
A change at one city reverses the status of four edges.

## When no perfect matching exists

The proof uses a version of the [factor construction of Tutte](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/3785657C35F370E32E5AEAFC3D1B84CE/S0008414X00023774a.pdf/short_proof_of_the_factor_theorem_for_finite_graphs.pdf#page=2).
The [matching theorem](Tutte.lean) and the count below have Lean proofs.

### The auxiliary graph

Give each city two seats. Give each internal edge two tips, one at each end.
A red boundary edge has one tip at its port. A blue boundary edge has none.
Each tip can match a local seat or the other tip of its edge.

In a [perfect matching](SeatColors.lean), color an internal edge blue if the matching pairs its two tips.
Give the other edges with tips the color red. Each city then has two red edges.
A degree-two extension also supplies such a matching.

If the matching fails, select disjoint odd sets of auxiliary vertices with no edges between different sets.
Let `k` count the sets and `p` count the vertices that they omit.
The [odd set test](OddSets.lean) gives `k > p`. The auxiliary graph has even order. Thus `k ≥ p+2`.

### Three signs

A vertex of the auxiliary graph has a mark if it is in one of these sets.
Use these signs and tentative preferences.

| Marks at a city | Sign | Preference |
| --- | ---: | --- |
| No marked seat | `−1` | Red |
| A marked seat and no marked tip | `+1` | Blue |
| A marked seat and a marked tip | `0` | Undecided |

At a zero city, all marked local vertices belong to the same odd set.
Group the zero cities by this set. Write `C₁,…,Cₜ` for the nonempty groups.
Let `g` count the conflicts that have no zero end.

The key [cut bound](EdgeCharge.lean) is

```text
2g + Σᵢ (|δ(Cᵢ)| − 2) ≤ 2.
```

### Proof of the cut bound

Give each omitted vertex charge `−2`.
Give a marked vertex charge `2` if no marked vertex is adjacent to it. Give the others charge zero.
Let `Q` be the sum of charges.

Each odd set without a zero city contains a marked vertex with no marked neighbor.
Without such a vertex each seat in the set would have a local tip in the same set.
This would give a zero city. Thus only complete pairs of tips could remain, contrary to odd size.
Thus [`Q + 2t ≥ 2(k−p) ≥ 4`](OddCharge.lean).

At each city with sign `s`, the two seats have [total charge at most `4s`](Signs.lean).
Replace their charges in the upper bound by one copy of `s` on each incident edge.
For an edge let `q` be its tip charges plus the signs at its ends in `S`.
Let `d` count the cuts `δ(Cᵢ)` that it crosses. Set `a = 1` for a conflict in `g` and `a = 0` for each other edge.

| Edge | [Bound](EdgeCharge.lean) |
| --- | --- |
| Internal | `q + d + 2a ≤ 0` |
| Boundary | `q + d + 2a ≤ 1` |

For an internal edge, the signs `−1,−1` and `+1,+1` give `q ≤ −2`.
For `+1,+1` the two tips have no marks. Opposite nonzero signs give `q ≤ 0`.
One zero end and one nonzero end give `q ≤ −1`.
For zero ends in different groups, one or more tips have no marks, which gives `q ≤ −2`.
For two ends in the same group, `d = 0` and `q ≤ 0`.

For a boundary edge with a zero end, `d = 1` and `q ≤ 0`.
At a nonzero end a conflict gives `q ≤ −1`. Without a conflict `q ≤ 1`.
Addition on all edges gives `Q + Σᵢ |δ(Cᵢ)| + 2g ≤ 6`.
The lower bound on `Q` gives the cut bound.

### Completion of the preferences

Each nonempty group has four or more exits. Two or more cities give six or more exits.
Thus there is at most one group. If a group exists, it is a singleton and `g = 0`.

Without a group, the tentative preferences have at most one conflict.
With a singleton, give it the better of the two colors. Its four incident edges give at most two conflicts.
The number of conflicts must be odd. Thus [one conflict](OneConflict.lean) suffices with or without a singleton.

## The exact choice of exception

Omit the edge `e` with the conflict.
The remaining `2n+2` edges must each supply one preferred incidence.
Degree two away from `u` requires all four incidences at `u` to come from these edges.
Thus `u` cannot meet `e`.

Now select `u` away from `e`. Give `u` four slots and each other city two.
Assign each remaining edge to one incident slot.
A set `A ⊆ S` touches `2|A| + |δ(A)|/2` edges before the omission.

* For `u ∉ A`, the cut pays for the omission if `A` is nonempty.
* For `A = {u}`, all four edges remain.
* For `u ∈ A` and `|A| ≥ 2`, six exits suffice for the omission and the two more slots at `u`.

[Hall's theorem](BoundaryHall.lean) gives the assignment.
Give each remaining edge the preferred color at its assigned city.
On `e` use the opposite of the common preference, or retain the prescribed color for a boundary edge.
This [extension](PortParity.lean) keeps all prescriptions and gives the stated degrees.

The network theorem uses three prescriptions and the stronger test on internal cuts.
The internal test [implies the shore condition](Response.lean).
The block has six or more cities, which gives a choice of three different exceptions.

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

**Written proof.** Start with a simple bipartite quartic graph of girth ten or more.
Require cut size eighteen or more when the smaller side has eight or more cities.

Examples exist at all sufficiently large even orders.
Use four independent uniform perfect matchings on two sets of `N` cities.
The [short cycle count](../ThreeLines.md#initial-graphs-of-unbounded-order) applies also to cycles of lengths six and eight.
A specified cycle fixes permutation entries. Count a parallel pair as a cycle of length two.

For each fixed factorial moment, disjoint cycles give the specified power of the limiting mean.
Each overlap has more edges than vertices in one component. Thus its total contribution tends to zero.
Inclusion and exclusion give a positive limiting probability of no cycles of lengths two, four, six or eight.

Use a smaller shore with `a ≥ b` cities in its two classes. Exchange names if necessary.
A cut of size at most sixteen implies `a−b ≤ 4`.
Put `k = a+b`. This shore has `2k−8` or more internal edges.

* For `k = 8` this forces a cycle of length at most eight.
* For each fixed `k ≥ 9` the expected number of these shores is `O(N^(8−k))`.
  There are `O(N^k)` choices of cities and only a bounded number of edge patterns on them.
  A compatible pattern of edge colors has probability `O(N^(−(2k−8)))` or less.
* For `a ≥ 70` each matching has at most sixteen images in the complement of the chosen `b` cities.
  Its image is a uniform `a`-set. At most `17N^32` images work.
  For `j ≤ 16` such images, select `j` cities from that complement. Omit `b−a+j ≤ j` of the chosen `b`.
  Since `b ≤ a ≤ N−b`, there are at most `binom(N,a)^2` shores of these sizes.
  For four matchings the union bound is at most `17^4 N^128 / binom(N,a)^2`.
  Here `a ≤ (N+4)/2`. Thus for large `N`, `binom(N,a) ≥ binom(N,70)`.
  The sum over at most `N²` size pairs tends to zero.

Thus the two requirements hold together for some graphs.
Remove three edges at pairwise distance seven or more. Bounded degree permits this choice for large orders.
Use their six ends as the ports.

A cut with eight or more cities on each side loses at most three edges.
A smaller side of size `k ≤ 7` induces a forest.
Each tree has at most one port. Two ends from the same removed edge would give a short cycle before removal.
Two ends from different removed edges would be too close.
For `t` trees the internal boundary has lower bound `4k−2(k−t)−t = 2k+t`.
This proves the required cut test.

**Blocks with odd cycles.** Remove five edges at pairwise distance seven or more.
The same argument gives the cut test before addition of new edges.
The large cuts retain thirteen or more edges. Each small tree has at most one end of a removed edge.
Thus the graph stays connected.

Keep the ends of three removed edges as ports.
For the other two edges, join the two left ends to each other. Join the two right ends to each other.

The block is simple and has the required degrees. The new edges cannot decrease a cut.
The earlier connected bipartite interior has an even path between the two left ends.
That path and the new edge give an odd cycle.
Thus the theorem without a bipartition applies to blocks of unbounded order.

## Expanders on which every coloring fails the joint test

**Written application.** Use one of the bipartite blocks from the preceding construction.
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

### Why two boundary colors do not suffice

**Written obstruction to the local rank bound.**
Let `S` have three left cities and four right cities.
Start with `K₃,₄` and omit one edge `aX`, with `a` on the left and `X` on the right.
Write `Y,Z,W` for the other right cities.
Use a second copy with opposite classes and primed names.
Join the copies by these six links.

```text
a—a′    X—Y′    X—Z′    Y—X′    Z—X′    W—W′
```

The result is simple, bipartite and quartic. Each link has weight one half, like each internal edge.
The quotient has two vertices and six parallel links.

**Cuts.** A set of `k` cities in one copy induces at most `2k−3` edges for `2 ≤ k ≤ 7`.
For `2 ≤ k ≤ 6` use the bipartite bound `⌊k²/4⌋`. For `k = 7` the copy has eleven edges.
If only one copy splits, use the side that omits the other copy.
For two or more cities on this side, the cut has size six or more.

For a split inside one copy, the smaller side has at most three cities.
The minimum internal degree is two, attained only at `X`.
Two cities have three or more internal exits and three cities have four or more.
Thus only isolation of `X` gives an internal cut of size two.

If the two copies split, a cut of size four would have to isolate `X` and `X′` in their copies.
If the other six cities of each copy have the same bit across copies, the links at `X` cross.
If those two bits differ, `a—a′` crosses. Thus the full graph has no nonsingleton four-edge cut.

**The prescription.** Color the two links at `X` red and all other links blue in each pair.
Each quotient color is even and connected.
The [local coloring theorem](#exact-extension-criterion) applies.

Pay for the eleven internal edges of `S`.
In each pair the internal red degrees are even. A nonempty internal red graph must contain a cycle.
Thus the combined forest rank of red and blue is at most ten.
For an empty red graph the combined rank is at most six.

Each color requires rank six for connectivity on `S`.
The sum of the two deficits is two or more in each pair.
Thus `2D ≥ 12 > 11`, even if the three interiors differ.

The obstruction uses one fixed choice of two links with a common end.
It permits changes to the boundary prescription and connections supplied by the exterior.
It does not exclude four thirds.
The [new city theorem](#the-block-on-seven-cities) applies to these same two blocks with three different boundary assignments.

The [general expander reduction](../ExpanderTours.md) permits arbitrary expansion constants and arbitrary internal structure.
The block hypothesis remains a restriction. Six external edges alone do not give the internal price bound.

## One repair edge in each complementary pair

[General theorem](Lists.lean) · [Repair choices](Choices.lean) · [Different blocks](#different-blocks-and-repeated-insertions) · [Balanced cuts](../OddRings/README.md)

### A fixed list for all link orders

Use a loopless six-regular multigraph of minimum cut six with two or more vertices.
Replace each vertex with a copy of the same block.
Put its six incident edge ends at the six ports in an arbitrary order.
A link is an edge between two blocks. Write `L` for the set of links.

**[Theorems in Lean](Lists.lean).** Each row below gives a feasible point `x` with weight one half on each edge.
At each start, one list works for all symmetric metrics `c`.
Write `c(L)` for the sum of link costs. The table gives upper bounds on the mean cost.

| Block | Internal edges | Tours | Mean cost |
| --- | ---: | ---: | --- |
| [Complete bipartite graph on three plus three cities](SixCities.lean) | 9 | 16 | `(5/4)c·x − c(L)/8` |
| [Complete bipartite graph on four plus four cities without three disjoint edges](EightCities.lean) | 13 | 24 | `(7/6)c·x − c(L)/12` |
| [Block on five plus four cities](../OddRings/Network.lean) | 15 | 18 | `(11/9)c·x − c(L)/9` |

In each block the six cities of degree three are the ports.
For the last row, [delete five edges](../OddRings/README.md#the-graph) from the complete bipartite graph.
Each other city has degree four.

The full graph can have odd cycles. No coloring of its edges is necessary as input.
The last row includes [expanders with conflicts](../OddRings/Family.lean).
Each proper four-edge-coloring has a linear number of conflicts on balanced cuts.

### The local condition

Use a loopless block. Count the ports in its degrees. Require degree four at each city.
For each assignment of red to two ports and blue to four, find `k` choices as follows.

1. Give each internal edge one of the two colors.
2. Include the port ends in the count. Each color must have even degree at each city.
3. Select one internal edge. For the connectivity test, add it to the other color.
   Each color must then connect all cities of the block.
4. Use distinct selected edges for the `k` choices for this assignment.

The [internal coloring](Choices.lean) can change with the selected edge.
That freedom matters even on [a balanced block](#why-the-interiors-must-have-a-choice).
Exchange the color names to cover four red ports.

**[Network theorem](Lists.lean).** For `k ≥ 3` the subtour point is feasible.
There are `2k` tours with mean cost at most

`(1 + 2/k)c·x − c(L)/k`.

Thus six choices suffice for four thirds. Seven or more give a strict improvement in the ratio.

### How the distinct edges pay for the repairs

On the quotient, choose [three disjoint connected spanning sets](../SpareCover.lean).
Use edges of the third to correct parity in the first.
The result and its complement are [connected and even](Wiring.lean).
Each uses a positive even number of ends at each vertex. The two numbers must be two and four.

Keep these colors on the links for all `k` pairs.
At each block use its `j`-th choice in pair `j`.
For each color use **two** copies of the selected edge if that color lacks it.
This preserves parity. The internal connections and the quotient connections give a connected spanning walk.

Each edge occurs in one color of each pair before repair.
A link thus has `k` copies in all. Each internal edge has at most `k+2` copies.
[Metric shortcuts](Repaired.lean) give the stated bound.

The same counts give [minimum cut four](Regular.lean).
All cuts have even size. Each nonconstant cut needs two or more traversals in each walk.
A cut of size two or less supplies at most `2k+4` copies. This is less than `4k`.

### How to check the local data

The [test](TestPairs.lean) uses all fifteen pairs of ports.
Each entry has a repair edge, an integer for the color bits and two integers for heights.
The lowest bit gives the color of edge zero. The units digit gives the height of city zero.
Each other city has an edge to a city of lower height in the specified color or on the repair edge.

This proves connectivity. An incidence sum checks degree parity.

Lean checks the [eight](SixCities.lean), [twelve](EightCities.lean) and [nine](../OddRings/Nine.lean) choices for each pair.
No upper bound on the possible number of choices is necessary.

### Which small blocks occur

**Written classification.** Use a simple bipartite interior, six distinct port cities and degree four with ports.
The three blocks in the table exhaust the possibilities up to nine cities and a change of names.

Let `p,q` count the ports in classes of orders `a ≥ b`.
Then `p+q = 6` and `p−q = 4(a−b)`, by the two counts of internal edges.
Thus `a−b` is zero or one.

* If `a=b`, each class has three ports. Order six forces the complete graph between the classes.
  At order eight each port misses one neighbor and each other city misses none.
* If `a=b+1`, the larger class has five ports. Thus the order is nine in this range.
  Each city in the larger class misses one neighbor. In the smaller class one city misses two neighbors.
  The other three miss one each. This determines the five missing edges.

This classification applies to individual blocks. The next theorem permits different blocks in one network.

## Different blocks and repeated insertions

**[Theorem in Lean](Lists.lean).** The quotient can use a different block at each vertex.
Keep the hypotheses on degree and ports from the [local condition](#the-local-condition).
Let each block `B` have `k(B)` choices.
Select a common number `h ≥ 3` with `h ≤ k(B)` for each block.

Mark at most `k(B) − h` internal edges of each block. Include all links in the marked set `R`.
For each start, [one list](Repaired.lean) of `2h` tours has mean cost at most

`(1 + 2/h)c·x − c(R)/h`

for all symmetric metrics `c`.

For example, use the six-, eight- and nine-city blocks in arbitrary proportions and orders.
With `h = 8` the ratio is `5/4`. Each eight-city block can save on four specified internal edges.
Each nine-city block can save on one. All links retain their savings.
For blocks with only eight or nine cities use `h = 9` to get `11/9`.

### Different port colors in each pair

The [proof on the quotient](Varied.lean) also accepts a list of `h` complementary pairs.
Require two ends of one color and four of the other at each vertex in each pair.
Each row must connect the vertices of the quotient after repairs.
Each link can occur in at most one repair set across the `2h` rows.

Each port request has `k(B)` choices with distinct repair edges.
After exclusion of the marked internal edges, each request has `h` or more available edges.
Thus each nonempty set of requests has sufficient edges for a distinct choice for each request.
[Hall's theorem](Choices.lean) supplies the choices. The block can use a different internal coloring with each choice.

Each link keeps its colors and its repair count.
For this version, include only links with no repair in the savings on `R`.
The minimum cut six on the quotient suffices for a list without link repairs.
A supplied list needs no such cut bound.

### Replace three edges in arbitrary order

**[Insertion theorem in Lean](Insertion.lean).** Use a loopless quartic graph with `h` complementary pairs of even rows.
Each row must connect all cities after repairs. No edge can occur in two repair sets.
Select three edges. Each pair must use the two colors on the triple.

Remove the three edges. Insert a block with `k ≥ h` choices.
Match the six exposed ends to its ports in an arbitrary order.
Give each new link the color of its initial edge in each pair.
This gives two ports of one color and four of the other.

* Keep the repairs on all unchanged edges.
* For a repair on a selected edge, use its two new links.
* In the new block, use one different repair edge in each pair. Avoid at most `k−h` prescribed internal edges.

The two links and the connected block replace each use of a selected edge for connectivity.
Each color has access to the block because the triple is mixed.
The [incidence sums](Pins.lean) give degree four and even degrees in each row.
The [cut count](Regular.lean) gives feasibility for `h ≥ 3`.

### Why the rule can repeat

The three links at the first ends form a mixed triple in each pair.
The three at the other ends do also.
A spare selected edge leaves two spare links. A repaired edge leaves two links with the same repair count.

The tables supply more triples. Each entry gives the two colors on each specified triple.
The triples in one block have disjoint edge sets.

| Block | New internal triples | Internal edges in the triples |
| --- | ---: | ---: |
| [Six cities](SixCities.lean) | 3 | 9 of 9 |
| [Eight cities](EightCities.lean) | 4 | 12 of 13 |
| [Nine cities](../OddRings/Nine.lean) | 5 | 15 of 15 |

Each new insertion can use one of these triples or a triple of links.
All other disjoint triples keep their colors.
Thus the list length, the ratio and the savings rule persist for an arbitrary number of insertions.
This argument uses the [edge correspondence](Repaired.lean) and the [single insertion](Insertion.lean) at each application.
It makes no assertion about arbitrary triples in the new graph.

## Two outgoing links through one new city

**[Tour theorem in Lean](JunctionTours.lean).** Start with a loopless six-regular quotient of minimum cut six on two or more vertices.
Give each vertex three outgoing links and three incoming links.
Select an arbitrary set of vertices. At each selected vertex, mark two outgoing links before the choice of colors.

Replace each vertex by a [block with distinct repairs](#the-local-condition).
The blocks can differ. Each block `B` must have `k(B) ≥ 6` choices for each port request.
Use its six ports in an arbitrary order.

At each selected vertex, put one new city on the two marked links.
Thus the two links become four edges incident with that city.
The [construction](Junctions.lean) gives a loopless quartic multigraph.
Give each edge copy weight one half for a feasible point `x`.

Let `R` contain all unchanged links. Include at most `k(B) − 6` specified internal edges of each initial block.
For each start, one list of **twelve tours** gives

`mean cost ≤ (4/3)c·x − c(R)/6`

for each symmetric metric `c`.
All [specified mixed triples](#why-the-rule-can-repeat) of the initial blocks retain the two colors in each pair.
This permits more insertions.

### Why three assignments suffice

1. Each nonconstant cut has as many outgoing as incoming links. Thus each side has [three or more exits](ThreeExits.lean).
2. Select [three disjoint connected sets](Branchings.lean) with one outgoing link at each vertex in each set.
   This uses the [disjoint branchings theorem](https://www.lamsade.dauphine.fr/~cornaz/Enseignement/M2_MODO/DATA/B5.PDF#page=52) with reversed directions.
   At a fixed root, add one different outgoing link to each tree.
   The [cut proof](Exits.lean) keeps sufficient exits for the other trees.
3. Give two sets opposite colors. Use the third set for the [parity correction](../SpareCover.lean).
   Each color is connected and even. Thus one uses two ports and the other uses four at each vertex.
4. Use the [three cyclic orders](Differences.lean). Each two distinct outgoing links occur in different sets.
   Thus one or more of the three orders give those links different colors.
   Use each order two times. This gives six complementary pairs.
5. In each block, assign [six different repair edges](Choices.lean) to the six requests.
   The [assembly](Varied.lean) keeps the colors of all links. All links are free of repairs at this stage.

The separation holds simultaneously for **all** pairs of outgoing links at **all** vertices.
For the tour construction, each link can occur in at most one marked pair.

### The four edges pay for the new city

Each half of a marked link keeps its color.
The [degree computation](Pinch.lean) preserves parity. Each initial path extends to a walk of its color.
If the two colors differ, the new city has two edges of each color.
If the colors agree, repair only the opposite row there.

The links agree in at most four pairs. Assign a different incident edge to each row that misses the city.
Use the edge two times in that row. This gives [disjoint repairs](HalfEdges.lean) at all new cities together.
Each edge occurs six times before repairs and at most eight times after repairs.
Edges in `R` occur six times. The [tour estimate](Repaired.lean) follows by metric shortcuts.

The same [local rule](HalfEdges.lean) permits previous repairs on a selected edge.
Copy each previous repair to the two halves. Count only rows that miss the city.
Each such row must use a different half without a previous repair.

### The block on seven cities

Start with `K₃,₃`. Put two of the outgoing links at the two left cities other than `a`.
After subdivision, the new city `X` has these two neighbors in the block.
The result is `K₃,₄` without `aX`. Two links have the same port city `X`.

This includes the [obstruction on fourteen cities](#why-two-boundary-colors-do-not-suffice).
Orient the two links at `X` out of the first block and the two at `X′` out of the second.
Give the other two links opposite directions.
The fixed prescription in the obstruction would miss one city in six rows.
The new proof changes the prescription and can use internal edges and links for repairs.

The identification with the example is a written deduction from the general theorem.
The orientation must give three exits at each vertex and must orient the two marked links outwards.
The [longer list](#arbitrary-pairs-of-links) also works without a common orientation.

## Arbitrary pairs of links

**[Theorem in Lean](PairTours.lean).** Start with a loopless six-regular quotient on two or more vertices with minimum cut six.
Use a [block with distinct repairs](#the-local-condition) at each vertex.
Each block must have eight or more choices for each minority pair.
This includes all mixtures of the blocks on six, eight and nine cities.

Select disjoint pairs of links. A link can occur in at most one pair.
The two links of a pair can be arbitrarily far apart.
Put one vertex on each link of the pair. Identify the two new vertices to give one new city.
Use a different new city for each pair.

Give each edge copy of the result weight one half. This gives a feasible subtour point `x`.
Let `I` be the internal edges of the blocks. Let `D` be the unchanged links.
Let `N` count the binary cycles of the quotient. Count the empty set.
For each start, **one list of `48N` tours** has

`mean cost ≤ (4/3)c·x − c(I)/96 − c(D)/12`

for each symmetric metric `c`. Each cost on an edge set is the sum on its edge copies.

The list can have exponential length.
The [twelve-tour construction](#two-outgoing-links-through-one-new-city) needs only six choices in each block and retains the specified mixed triples.

### The two repair estimates

Use each binary cycle on the links and its complement.
Each cycle gives a pair of rows. Use each pair 24 times.
Each edge has a color and occurs in one row of its pair before repairs.

Each repair adds two copies to one row. The mean edge use must stay at or below `2/3`.
Thus each edge can supply repairs in at most `1/12` of the rows.

* **Links.** Select a set `P` of links and make the rest free.
  At a cut of size `2k` the minimum cut gives `k ≥ 3`. Thus `2/2^k ≤ k/12`.
  The [cycle estimate](../CycleMixtures/Levels.lean) bounds the mean component count minus one by `|P|/24`.
  This holds for all `P`. The [integral repair theorem](../RepairLaw.lean) gives [at most `2N` repairs on each link](LinkRepairs.lean).
* **Ports.** Removal of five arbitrary links leaves the quotient connected.
  The [probability](LinkCycles.lean) that a given color misses all links of a specified set of size `s ≤ 5` is `2^(−s)`.
  Thus all six ports agree in [at most one cycle in sixteen](LinkCounts.lean).
  If the ports differ, their degrees give a split of two and four.
  Use eight choices with distinct repair edges. In these eight pairs each edge supplies at most one repair.
* **Constant request.** Give all internal edges the port color.
  The other row needs a connected set of internal edges.
  Take four complementary pairs for a fixed split of two and four.
  After their repairs, these give [eight connected sets](ConstantPorts.lean).
  Each edge occurs four times before repairs and at most five times after repairs.
  Use the eight sets in turn for the empty row.

Use the eight choices three times in each cycle.
The [internal repair count](NetworkCycles.lean) on each edge is at most `3(N + 4N/16) = 15N/4`.
The mean use of an internal edge is at most `1/2 + 2(15N/4)/(48N) = 21/32`.
This saves `1/96` relative to `2/3`. An unchanged link saves `1/12`.

### How to pay for the new cities

The two halves of each selected link keep its color.
A row misses the new city if and only if it misses the two initial links.
This occurs in [one quarter of the rows](LinkCounts.lean), even for distant links.

**[General repair rule](PinchPrice.lean).** Let `a` bound the repairs on each selected link.
Let `m` bound the number of rows that miss each new city.
Each new edge can have budget `b` if

`a ≤ b` and `2a + m ≤ 4b`.

To prove this, select a set of paid edges in the new graph.
Charge an initial link if one or two halves have prices.
Give the vertices constant labels on the active and free edges of a row.
The labels on the initial vertices satisfy the initial rank test.

A new city can have [a new label](PinchRank.lean) only if all four incident edges have prices and the row misses the city.

If one or more halves are free, each charged link has one or two paid halves to cover its budget.
If all four have prices, pay for two link budgets and the new labels together.
The integral repair theorem then gives one assignment for all rows.
This argument can change the initial repairs.

The [application](PairCycles.lean) uses `a = 2N`, `m = 12N` and `b = 4N`.
The second inequality holds with equality. The repair frequency on each new edge is at most `1/12`.
There is no separation condition on the positions of different pairs.
The proof uses distinct links. Two new cities on the same link would have one edge in common.

## Independent external cities

**[Theorem in Lean](Independent.lean).** Use a loopless quartic graph with two or more disjoint blocks.
Each block has six ports and [eight or more choices](#the-local-condition) for each minority pair.
A city is external if it is in none of these blocks. The external cities form an independent set.
Each cut with two or more cities on each side has six or more edges.

No quotient with a cut guarantee is necessary as input.
For each start, one list of tours has

`mean cost ≤ (4/3)c·x − c(I)/96 − c(D)/12`

for all symmetric metrics. Here `x` gives weight one half to each edge copy.
The set `I` contains the internal edges of the blocks. The set `D` contains the direct links between blocks.
The [three small blocks](#which-small-blocks-occur) can occur together.

### How to select the pairs

Contract each block to a terminal. The other cities have degree four.
At each such city, partition the four incident ends into two groups of two.
Use only pairs with one end in each group.
This leaves two possible pairings. Thus the groups can exclude a specified pairing at each city.

Select a cut of the terminals. Its [minimum width](TurnLinks.lean) counts the direct links across it.
For each external city, add the smaller number of ends on one side.
Each city can select its side independently. The minimum width is even.
The [cut hypothesis](Terminals.lean) gives six or more edges because each terminal contains two or more cities.

At one city replace the four edges by two links.
The [local count](Gate.lean) can decrease only at a split of two ends on each side.
It decreases by two if the pairing keeps the ends on their own sides.
Thus only a cut of width six can prevent a choice.

Suppose two cuts of width six prevent the two different choices.
The four ends then occupy the four different regions of the two cuts.
The intersection and union each have terminals on the two sides.
The two initial widths count four exits at this city. The intersection and union count only two.

All other contributions satisfy submodularity.
Thus the intersection and union have [total width at most ten](TurnCuts.lean).
Their total width must be twelve or more. This contradiction gives [a choice at each city](TurnChoice.lean) that keeps all widths at six or more.
The cut sizes stay even.

The result is a loopless six-regular quotient of minimum cut six.
Use the [theorem on arbitrary pairs](#arbitrary-pairs-of-links) to add all external cities.
The [change of edge indices](Independent.lean) preserves the subtour point and the two savings.
The number of tours is `48N` for `N` binary cycles of this quotient.

The [source comparison](../research/Literature.md#three-lines-and-the-six-factor-deficits) distinguishes this cut argument from the tour estimate.
Independence is necessary for the proof of the estimate.
With two adjacent external cities, the repairs at the two cities can use the same edge.

The [path theorem](../LinkPaths/README.md) uses a different repair assignment at adjacent cities.
Three connected classes of links and six choices in each block suffice for twelve tours under its local class test.
The [extension theorem](../LinkPaths/README.md#connected-classes-with-prescribed-colors) only needs the classes on the links with new cities as input.

The [local test](../BlockCovers/README.md) finds the blocks from one witness per edge.
In particular, the three small graphs above can occur as ordinary subgraphs.
Under the size and cut bounds, each copy is induced.
Different witnesses have equal or disjoint city sets.
