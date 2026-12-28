# The cheaper color on one Euler circuit

[Two odd cycles](TwoOddCycles.md) · [Two colors](Complementary.md#two-colors-from-an-euler-circuit) · [Limit of independence](ProofAttempts.md#independent-changes-on-one-euler-circuit)

**The [half-integral four-thirds conjecture](EulerChangeBound.lean) is equivalent to a price test on subsets of vertices.**
The distribution can depend on the price table.
Use the cheaper color after the addition of the minimum connection cost to each color.

**[Lean proof for small sides](TurnMix/README.md).** Suppose cuts of size four, six and eight isolate at most one, two and three vertices, in that order.
One [list of changes](TurnMix/Changes.lean) works for all prices.
The mean is at most `799/1200` times the total price.
For several circuits the [same proof](TurnMix/Rotation.lean) gives the exact quota on each turn.

**[Lean proof for a tree of pieces](TurnJoins/README.md).** The same coefficient holds after repeated four-edge joins of these graphs.
Align the four states at each join. The [cost estimate after root deletion](TurnJoins/Law.lean) pays for all internal repairs.
The [list of changes](TurnJoins/Tours.lean) still works for all prices.
One [balanced cut](BalancedTurns/README.md) can precede these vertex joins.
Two temporary edges replace the four links on each shore. One remote comparison aligns the samples.

**[Twelve sets of changes](LinkPairs/Rotation.lean).** On a [network of blocks](LinkPairs/README.md), the same twelve sets work for all prices.
Each vertex occurs in eight sets. The mean cost is at most two thirds of the total price less one sixth of the protected price.
The [simple quotient theorem](LinkCuts/README.md) gives the same conclusion with an internal cut test and three lower bounds on available links.
The [order theorem](LinkOrder/README.md) permits nested cuts when each new block can select a pair to the current region.
The [joint repair theorem](CubicLinks/README.md) allows exterior paths to pay for internal deficits in cubic blocks.

## The test

Use a nonempty simple bipartite quartic graph `G = (V,E)` with minimum cut four.
Select an Euler circuit. Write the vertices in cyclic order. Each vertex occurs two times.
Give the edges nonnegative prices `w`.

For a subset `D ⊆ V`, change color at the two visits to each vertex of `D` and nowhere else.
The number of changes is even. The rule gives two complementary edge sets `A,B`.
Each has even degree at each vertex.

For each color `X`, let `fee(X)` be the minimum price of a set that connects its components.
Include isolated vertices. A minimum spanning tree after contraction gives this price.

```text
g(D) = min{w(A) + 2 fee(A), w(B) + 2 fee(B)}.
```

For each circuit and each price table, find a distribution with

```text
Pr[v ∈ D] = 2/3     for each vertex v
E g(D)   ≤ 2 w(E) / 3.
```

A finite list of `3k` equal weights with `k > 0` suffices. A subset can occur more than one time.
The [signed price test](CheaperColor.lean) uses only one subset at a time.
For each real vertex price table `z`, find one `D` such that

```text
g(D) + z(D) ≤ 2 (w(E) + z(V)) / 3.
```

For example, a negative price reduces the cost of a change at a specified vertex.
A counterexample must violate the inequality for all subsets with the same two price tables.
[Independent choices can cost too much](ProofAttempts.md#independent-changes-on-one-euler-circuit) on an infinite family of simple bipartite graphs.

**[Lean proof with three sets of changes](FactorBridges/Tours.lean).** On a quartic atom, select alternate edges of the circuit.
If they form at most three cycles, [two doubled connectors](FactorBridges/README.md#why-two-connectors-suffice) suffice for the first walk.
The remaining two walks give the exact quotas and mean edge use of two thirds.

The [same three-set bound](StableTrees/Tours.lean) holds for each fixed expansion bound at sufficiently large girth.
The two alternating factors can have unbounded cycle counts.
The [cut theorem](StableTrees/README.md#squares-through-each-vertex) also permits a square through each vertex.
The [same quota without an expansion bound](SparseCuts/Tours.lean) permits a cut of size sixteen between large shores.
It requires [wide cuts](SparseCuts/README.md) where the first factor has no edge.

The [weighted switches](SquareSwitch/README.md) give a common list for all turns on two even factors under weighted cut bounds.
For two square factors on an atom, width eight on the fixed rows suffices.
[The exact switch polytope](SquareSwitch/Hull.md) controls the marginals of connected rows. Joint turn frequencies need a separate argument.
The [sets of changes](SquareSwitch/Tours.lean) save one sixth of the price on four specified edges.

## Why the choice of color is sufficient

A row is a connected spanning walk with even degrees. Each edge has multiplicity zero, one or two.
A port consists of the two incident edges at a visit.
The [port bit](PortQuotas.lean) is the parity of the sum of their multiplicities.
Even degree gives the same bit at the two visits to a vertex.

For a row, put the vertices with bit one in `D`.
The edges of odd multiplicity change status at each visit to `D` and at no other visit.
On a single circuit the initial status determines all the others.
Thus the set of single edges is one of the two colors.
The [binary columns](EulerColumns.lean) record the change at each vertex.

The edges of multiplicity two must connect the components of the selected color.
In the other direction, keep one color and add two copies of each connector from a minimum set in the other color.
This gives the same port bits. The [two inequalities](EulerSwitchPrice.lean) give the exact minimum `g(D)`.

## Why exact quotas are available

For one fixed exterior, [replacement of regions of triangles](TriangleTerminals.md#consequences) gives a related result for walks.
All simultaneous substitutions on specified unit edges are possible if and only if one law uses each such edge once or twice.
Here the probability of one use must be `2/3` at each specified edge.
The proof uses the sharp interval for each finite region and a limit over lengths.

The [split criterion](SplitSuffices.lean) tests walks with a mean edge load of at most two thirds.
It also requires odd incidence at each port with probability two thirds or more.
The [exact quota theorem](ExactPortQuotas.lean) gives equality at all ports at the same time in the universal problem.

| Maximum uses of one edge in one row | Universal assertion equivalent to the exact quotas with the edge budgets |
| --- | --- |
| Two | The half-integral metric four-thirds bound |
| One | [Connected parity cuts](SplitTours.md#connected-parity-cuts) at one third |

These statements apply to all nonempty loopless quartic multigraphs of minimum cut four and all port rotations.
A construction can change the graph in the proof.
The [upper bounds on the edges](RingCosts.md#one-copy-of-each-edge) must stay inequalities.

### Equality at one label

Use the [insertion](TriangleInsertion.lean) at a visit to `r`.
Replace that visit by `u,v` with one new edge `a = uv`.
Use the vacant ports for the triangle `r,u,v`, with a second edge `b = uv`.
The [cut estimate](InsertionCuts.lean) keeps the minimum cut at four.

The three triangle ports have even total degree. At most two can have odd incidence.
The three quotas force equality at each of them and two odd ports in each row.
The [contraction](QuotaContraction.lean) keeps each initial port total because one visit at each initial label is unchanged.

For the reverse implication, start with equality at `r`. Make two copies of each row.
Keep all initial edge counts. Let `x,y` be the counts on the incoming and outgoing edges of the replaced visit.
Select `u` in one copy and `v` in the other.

| Condition | Triangle edges to add |
| --- | --- |
| `x + y` is even | `ru,rv` |
| `x + y` is odd | `b` and the edge from `r` to the selected label |

Add `a` if the external count at the other new label is even.
The [row proof](QuotaExtension.lean) gives connectivity and even degrees.
Each triangle edge occurs in two thirds of the new rows.
Edge `a` occurs at most two times in the two copies of an even visit and one time in the two copies of an odd visit.
Its mean is thus at most two thirds.

The [insertion equivalence](QuotaInsertion.lean) applies to one fixed rotation.
A law on the enlarged graph exists if and only if the initial rotation has a law with equality at `r`.
It applies to subsets and to walks. Contraction keeps the multiplier. Extension can double it.

### All labels at the same time

Prescribe equality at a finite set of labels.
Add a triangle at one of them. On the enlarged graph require equality at the remaining labels by induction.
Contract the triangle. The inserted label attains equality and the other totals stay unchanged.
The [induction](ExactPortQuotas.lean) keeps each restriction on the multiplier that holds for all rotations.

## From one price table to one law

For a fixed rotation, give the edges nonnegative prices and the port bits arbitrary signed prices.
The [finite price test](PortPrices.lean) converts a row for each price table into a single list.
It uses the [integral load theorem](IntegralLoads.lean) on three groups of coordinates.

| Coordinate in a row | Mean upper bound |
| --- | ---: |
| Edge multiplicity | 2/3 |
| Port bit | 2/3 |
| One minus the port bit | 1/3 |

The last two bounds force equality. The difference of the two nonnegative prices gives each signed price.
For a fixed edge price table the law on subsets in the first test satisfies the signed inequality in expectation.
Thus one row suffices for each signed table.
In reverse, start with a list with the correct edge and port totals.
The cheaper color gives the required distribution on subsets.

For necessity, use the exact quota theorem on each circuit.
For sufficiency, the [reduction to simple bipartite graphs](SplitSuffices.lean) only needs the walk budgets on one circuit at a time.
These implications give the [equivalence in Lean](EulerChangeBound.lean).
No bound on `k` independent of the graph is assumed.

## Three subsets without pairs

Suppose that contraction of a set `K` leaves three disjoint spanning trees.
One choice of `D` gives a [mean cheaper cost](UnpairedPrices.lean) for `V,D,V ∖ D` of at most
`(11w(E) + 16w(K))/18`. Minimum cut six after contraction suffices.
Each vertex occurs in two of the three sets.
The [eighteen fixed tours](UnpairedPrices.md) use the same changes for all metrics.

For general prices, one even set `X` gives another sufficient condition.
Let `C` be the minimum spanning tree cost. Write `B(X) = fee(X) + fee(E ∖ X)`.
If `2C + 4B(X) ≤ w(E)`, take `D` to be the changes of `X`.
The [repair triangle](ChangeTriangle.lean) gives the bound.

## Three subsets for paired edges

**[Three subsets suffice](PairedPrices.md) if selected pairs connect the free groups with minimum cut three.**
Count each pair as one link. Other edges are permitted.
The [proof](SelectedPairs.lean) also permits cuts of size two if the alternate colors split a pair on each such cut.
It selects a different connection for each subset. It needs no condition on local circuits.

[Long paths](PricedMatchings.md) give a limit. A single price table can make six subsets necessary.
Even a mixture of triples of the form `V, D, V ∖ D` can fail.

### Arbitrary lists of split pairs

If all exterior edges occur in pairs, consider the [link graph](SubcubicPrices.md) with one link for each pair.
Assume it is bridgeless and has maximum degree three.
Give a list of even link sets with each link in two thirds of the sets.
The written proof gives the same number of change sets for each circuit, with those precise split pairs in each row.

The [parity law](ManyPairs/ParityRates.lean) supplies such a list.
The [fixed comparison theorem](TurnLists.lean) keeps the list length.
For cubic links, six rows with the split counts are equivalent to a perfect matching double cover.

### A fixed family of connections

For fixed prices, select disjoint pairs of edges.
Assume that each choice of one edge from each pair connects all vertices with the edges of price zero.
Use the alternating coloring of the Euler circuit.
Assume that an even edge set `X` separates each monochromatic pair of this coloring.

Let `D` be the set of changes of `X`.
Use the three subsets `V, D, V ∖ D` with equal weights. Each vertex occurs in two subsets.
The colorings are the alternating one, the division by `X` and their sum modulo two.
The color names can change.
Each pair has different colors in two of the three divisions.

The [mean of the two repaired color costs](PairConnectionPrice.lean) gives an upper bound for the cheaper total.
The single uses contribute `w(E)/2`.
In the one division with a monochromatic pair, add two copies of its cheaper edge to the other color.
Each color meets each pair and can use the free edges for connectivity.
The [added mean cost](PairRowPrices.lean) is at most one third of the sum of the pair minima. This is at most `w(E)/6`.

For example, contract the components of the free edges.

Assume that the quotient has a connected spanning even subgraph with a distinct spare parallel copy for each of its edges.
Pair each edge of this subgraph with its spare copy.

To lift the subgraph to an even set, pair the vertices of odd degree in each free component.
Connect each such pair by a free path and add the paths modulo two.
This proves the test for those prices. It includes [a doubled cycle after contraction](ProofAttempts.md#independent-changes-on-one-euler-circuit).

The test for arbitrary prices remains open.
Different subsets can have different cheaper colors.
