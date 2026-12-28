# A higher ratio from each finite instance above one

## The theorem

Use a symmetric metric on `n ≥ 2` cities and a feasible subtour point of positive cost.

Write `R` for the minimum tour cost divided by this cost.
Suppose `R > 1`. Select an integer `k ≥ 2` with `k(R − 1) > 1`.

The [increase theorem](Increase.lean) constructs a metric and a point on at most `3kn + 2` cities with a **higher ratio**.
The new point has cost one. A tour attains the new minimum.
For half-integral input the construction can keep half integrality.
In each case distinct cities can have distance zero.

Use `k = 4` for `R ≥ 4/3`.
A [bound of four thirds](Tours.lean) through `12n + 2` cities gives a strict bound through `n` cities at each positive fractional cost.

Thus a finite maximum at or above four thirds is impossible for the two domains.
The argument leaves the supremum open. The increases may have a finite sum.

## The price of one deletion

Write `G` for a lower bound on the tour cost and `L` for the cost of the fractional point.
[Remove a duplicate](Increase.lean) if two cities have distance zero. The fractional cost cannot increase.
A tour extends to the duplicate at no cost. Two cities alone cannot give a ratio above one.

[Select a point](Gain.lean) of at most the same cost and one pair `s,t` of mass `p ≥ 2/3`.
Use `L` for the cost after this selection and `b > 0` for the distance between the two cities.

* For real weights select a vertex of the subtour polytope.
  Use a [laminar family](../TightSpan.lean) that spans the tight equations on the support.
  Select a smallest nonsingleton member `S`. Include the full set as a candidate.
  The family cuts the inside of `S` only at singletons.
  The [rank bound](../SupportRank.lean) allows at most `|S|` positive internal pairs.
  The internal mass is `≥ |S| − 1`.
  A two-city set gives a unit pair. For larger sets the [average](Heavy.lean) is `≥ 2/3`.
* For half-integral weights the [midpoint theorem](../CycleMidpoint/Dyadic.lean) gives a unit pair.
  Its deletion keeps each doubled cut even. Deletion of a half edge can change this parity.

[Remove](Removal.lean) the mass of the selected pair.
Each cut between the terminals has weight `≥ 1`. Each other nonconstant cut has weight `≥ 2`.
The residual cost is `L − pb`.

| State of a spanning walk in one copy | [Lower bound](Amplify.lean) | How to close it |
| --- | --- | --- |
| Connected and even | `G` | Use shortcuts. |
| Connected with odd ends at the terminals | `G − b` | Add one copy of the pair. |
| Even and connected after identification of the terminals | `G − 2b` | Add two copies of the pair. |

## Three branches

Make [three chains](Multiply.lean) of `k` copies each.
Use a free [link](Bridge.lean) of mass one at each internal join.
Connect their ends to [two common cities](Parallel.lean) with free links of mass two.
Each nonconstant cut has mass `≥ 2`.
The [metric construction](Metric.lean) reduces the degrees and keeps the cost and parity bounds.

Each chain has the same parity at all its links.
An odd chain must connect all its copies.
On an even chain at most one copy can have disconnected ends.
Two separations would [isolate the part between them](Series.lean).
At each common city [zero or two](Parity.lean) chains have odd parity.

Thus an even chain loses at most `2b` and an odd one loses at most `kb`.
Since `k ≥ 2`, the total loss is at most `2(k+1)b`.
The new fractional cost and the new tour cost satisfy

```
L' ≤ 3k(L − pb)
G' ≥ 3kG − 2(k+1)b
G' − R L' ≥ 2(k(R−1) − 1)b > 0     if G ≥ R L.
```

For `R = 4/3` and `k = 4` the lower bound on the gain is `2b/3`.
The [normalization](../MetricMaximum.lean) selects a metric of fractional cost one on the new point.

## One closed walk and two open walks

The construction also works for arbitrary [weighted graphs with two distinct terminals](Segment.lean).
A fractional edge vector of cost `L` must have cut weight `≥ 1` between the terminals.
The other nonconstant cuts must have weight `≥ 2`.
There are no degree equations.
Use real weights, or use half-integral weights with even doubled cuts.
Edge costs must be nonnegative.

Let `A` be the minimum cost of a connected even spanning walk.
Let `B` be the minimum cost of a spanning walk from one terminal to the other.
The [two equivalences](Tours.lean) give the same target in the two domains.

```
A + 2B ≤ 4L
```

For necessity give each internal link the price `C = max(0, B − A)`.
Each connected even passage has link cost `≥ 2C`. Each odd passage has link cost `≥ C`.
In the limit for one copy, the even price `A + 2C` dominates the odd price `B + C`.
The possible loss from a split stays bounded as the chain grows.
A universal four-thirds bound [implies](Multiply.lean)

```
A + 2B + 4C ≤ 4(L + C).
```

The price cancels. [The minimum argument](Joint.lean) uses Dickson's lemma, even for real edge costs with zeros.
For sufficiency use the deleted pair on the initial cities.
The closed walk gives a tour. Add one copy of the pair to each open walk.
The three tours together cost at most `4(L − pb) + 2b ≤ 4L`.

## Why the two constants do not suffice

Suppose constants `a,b` give `A ≤ aL` and `B ≤ bL` on all these graphs.
On a path of unit edges with mass one, each edge must occur two or more times in a closed walk.
Thus `a ≥ 2`.

Use a cycle of `2k` unit edges with mass one and opposite terminals.
Each arc of length `k` has constant parity in an open walk.
One arc is odd. The even arc can omit at most one edge by connectivity.

Thus `B ≥ k + 2(k−1)`. Equality follows by a single traversal of one arc and a doubled return excursion on the other.
Thus `b ≥ 3/2` and `a + 2b ≥ 5`.
The target sum has coefficient four. The path has equality in the sum. The cycles approach equality.

The open problem is to bound the **two costs on the same weighted instance**.
A proof must show that the excess is nonpositive at all orders. Strict growth alone gives no such exclusion.

## Eliminate the prices of two links

Take two disjoint finite graphs. Put one terminal on each side.
Connect ports of equal index by two links of mass one half.
The two ports on a side can coincide.
On each [side](Sides.lean), use these lower bounds for nonconstant internal cuts.

| Position of the marks | Required mass |
|---|---:|
| The ports and terminal stay together. | 2 |
| The ports stay together apart from the terminal. | 1 |
| The cut separates the ports. | 3/2 |

Put the opposite side in one block. This gives the necessary bounds.
The bounds also suffice for the cut bounds in the joint test.
For half-integral data, add a half edge between distinct ports.
Each doubled cut must then be even.
This gives even doubled cuts on the full graph.

Let the four minimum costs for connected spanning walks on the left be

| Cost | Ends |
|---|---|
| `D₀` | Closed |
| `D₁` | Between the two ports |
| `Pᵢ` | From the terminal to port `i` |

Use `K₀,K₁,Qᵢ` on the right. Equal ends mean a closed walk.
Let `L,R` be four times the two fractional costs **inside** the two sides.
Let `c₀,c₁` be nonnegative prices of the links.

**Exact test.** Test this bound for all choices of the two prices.
The full graph must satisfy `A + 2B ≤ L + R + 2(c₀ + c₁)`.
[Lean proves](FourCosts.lean) that this holds if and only if

```
min(D₀ + K₀ + 2 minᵢ(Pᵢ + Qᵢ),
    D₁ + K₁ + P₀ + Q₀ + P₁ + Q₁) ≤ L + R.
```

The test itself needs only nonnegative prices and a nonnegative total allowance.
It uses no fractional cut hypothesis.

* For necessity, set the price of each link to the combined open cost at the other port.
  Add a [large common price](Mirror.lean). This forces two crossings for the closed walk and one for the open walk.
  The open cost is `≥ P₀ + P₁ + Q₀ + Q₁` plus the common price.
  Each [restriction to a side](Crossings.lean) stays connected.
  Two copies of a single link give a closed walk on each side.
  One copy of each link leaves a walk between the ports on each side.
* For sufficiency, [join](Joining.lean) the walks.
  In the first term, use the cheaper port for the two open walks.
  Use two copies of the other link for the closed walk.
  In the second term, the closed walk uses the two links.
  For the open walk select the cheaper choice after addition of the prices.
  Two times this cost is at most the sum of the two choices.

A [single new terminal](Orders.lean) on the right has all costs zero.
This gives three tests for an endpoint with two half edges.
One of `D₀ + 2P₀`, `D₀ + 2P₁`, `D₁ + P₀ + P₁` must be at most `L`.

## What two different sides must share

With a [reversed copy](Mirror.lean) on the right, the exact test gives

```
min(D₀,D₁) + P₀ + P₁ ≤ L.
```

Thus each conjecture in its domain would give one open walk to **each** port.
Numerical tables show a limitation of this result.

For example, use `(D₀,D₁,P₀,P₁) = (11,10,10,10)` and `(K₀,K₁,Q₀,Q₁) = (10,11,10,10)`.
Use `L = R = 30`. Each table passes with equality.
Together they need 61, above 60.
This arithmetic example makes no claim that feasible weighted graphs realize the tables.

Write `Eⱼ = Dⱼ + P₀ + P₁ − L` and `r = |P₀ − P₁|`.
Use `Fⱼ,q` on the right. [The two orders](Orders.lean) of the ports work if and only if

```
E₁ + F₁ ≤ 0    or    E₀ + F₀ ≤ |r − q|.
```

Thus a common `p ∈ [0,1]` with `pE₀ + (1−p)E₁ ≤ 0` and `pF₀ + (1−p)F₁ ≤ 0` suffices.
The [proof](Orders.lean) needs no relation between the walks in each table.

The unresolved step is a bound on costs that actual weighted graphs can realize.
The test includes arbitrary fractional paths when the two ports coincide at one end.
Then the two closed choices agree and the two open choices agree.

## One closed walk and one open walk

Let `M` denote the minimum cost of a connected spanning set of edges.
The [pair theorem](PairBound.lean) gives

```
A + B ≤ 2M + L ≤ 3L.
```

The result holds for real weights with no degree equations.
A path with mass one on each edge has equality in each bound.
The [exact target](Tours.lean) needs a saving of `B − L` from the bound `3L` when `B > L`.

The difficulty remains for two terminal leaves at distance zero from the same city.
Attach the leaves by edges of mass one to a tour instance.
Then `A` and `B` equal the initial tour cost. The pair theorem gives the factor `3/2`.

## A common vector for all destinations

Start with a multigraph `b` on a finite loopless graph.
Select one root and a list of destinations that includes the root.
Use probabilities `pᵢ` of sum one. Cities can repeat in the list.

In state `i`, add traversals to give the parity of a path from the root to destination `i`.
For the root itself the required degrees are even.
Write `τᵢ` for the minimum cost of the added traversals. This step has no connectivity requirement.

For a cut `C`, let `d(C)` be the probability that the initial cut parity differs from the required parity.
For positive probabilities and a feasible right side the [minimum theorem](Minimum.lean) gives

```
∑ᵢ pᵢ τᵢ = min { w · y | y ≥ 0, y(C) ≥ d(C) for each cut C }.
```

Each set of integral choices gives a feasible mean vector.
For the converse, [add a new vertex](Destinations.lean) with one edge to each destination.
Put one copy of its edge to the root in the initial multigraph.

Give the new edges fractional weights `pᵢ`. Keep `y` on the old edges.
On each odd cut of the new initial multigraph the new edges contribute `1 − d(C)`.
Thus the total weight is `≥ 1`.

Give the new edges prices `H − τᵢ` with `H ≥ 2 maxᵢ τᵢ`.
An [integral parity correction](ParityCost.lean) must use an odd number of new edges.
With one new edge to destination `i`, the cost on the old edges is `≥ τᵢ`.
With three or more, the new edges alone cost `≥ H`.

Thus `H ≤ w · y + ∑ᵢ pᵢ (H − τᵢ)`. Cancel `H`.
The [lower bound proof](Destinations.lean) can use finite lower bounds for the added costs, even before feasibility is known.

Give the graph capacities `x` of cost `L`.
For each nonconstant cut put `x(C) ≥ 2p(S)` for each side `S`.
A partition into `k ≥ 2` parts then has total capacity `≥ k − 1` between its parts.
Add the bounds from the complements of the parts and divide by two.
Thus [a spanning tree](Start.lean) costs at most `L`.

Use such a tree of minimum cost as `b`. On each cut, `d(C)` is the mass of one side.
The choice `y = x/2` gives a mean walk cost at most `M + L/2`.
With equal probabilities at the two terminals the capacity conditions coincide with the fractional path conditions.
This proves the pair theorem.

The common initial parity and the single variable end matter.
In [the wheel example](../ProofAttempts.md#why-cut-bounds-can-fail-to-pay-for-a-join), the full initial parity can vary.
The cut demands fit one sixth of each edge. The minimum mean cost of the added traversals is `10/7 > 8/6`.

## A cut formula for connected walks

Use a graph with nonnegative edge costs. Split each city into one base vertex and zero or more new copies.
Assign each end of each edge to one of the vertices of its city. The split graph must have no loops.
Use the same edge costs before and after the split.

Select a root and a finite list of destinations that includes the root.
For each destination, each new copy must have odd degree.
After identification of copies, the result must have [the parity of a walk](Visits.lean) from the root to the destination.

For each cut of the split graph, count the new copies apart from their base vertices.
Write `b` for this count modulo two.
The cut has odd demand if and only if `b` differs from the indicator for separation of the two base ends.

[The connectivity criterion](Force.lean) is exact for each destination.
All integral choices with these parities connect the cities if and only if this test holds.

> Each nonconstant cut of the cities contains the edges of some required odd cut of the split graph.

For necessity, let a city cut fail. Give its edges price one and the other edges price zero.
Put weight one on the free edges and zero elsewhere. This covers each required odd cut.
The odd cut theorem gives an integral choice of cost zero. It misses the city cut.

For sufficiency, each required odd cut uses one or more edges.

Give the destinations positive probabilities of sum one. The test must hold for each destination.
Let `d(C)` be the probability of odd demand on a split cut `C`.
If the constraints below are feasible, the [minimum mean cost](Spanning.lean) for these visits equals

```
min { w · y | y ≥ 0, y(C) ≥ d(C) for each split cut C }.
```

The proof uses one initial edge from each new copy to its base vertex.
Give these edges zero capacity and a sufficiently high price to exclude them from the new traversals.
Apply the [single destination law](Minimum.lean). Remove the initial edges and identify the copies.
The visits force connectivity. The proof selects no common tree.

For [one closed and two open walks](Spanning.lean) multiply the vector by three.
The table gives the required total cut weights.

| Base terminals | Even count of copies apart | Odd count of copies apart |
| --- | ---: | ---: |
| Same side | 0 | 3 |
| Opposite sides | 2 | 1 |

A split that forces connectivity in the two states and a feasible vector of cost `≤ 4L` suffice.
The equality for each split leaves the choice of split open.

## Three possible neighbors

Keep the base graph and the fractional path vector `x` of cost `L`.
Specify lists of three incident edges. The center of a list is their common city. Edges and centers can repeat.

* Each selection of one edge from each list must connect all cities.
  [Equivalently](Parents.lean), each nonconstant cut separates some center from all three neighbors on its list.
  For example, order the cities. Each city after the first can have a list of edges to its predecessors.
* Test only nonconstant cuts that keep each triple of neighbors together.
  Each selection has the same number of edges across such a cut.
  For terminals together and cut weight below three, the number must be even.
  For terminals apart and cut weight below two, the number must be odd.

With these assumptions the [joint bound](Choices.lean) gives

```
A + 2B ≤ L + total cost of the listed edges, with repetitions.
```

Each list gets a new copy of its center. Connect it to the three base neighbors with unit weights.
The isolated copy gives the required odd cut for connectivity.
For a cut nonconstant on the base vertices, [one new edge](Threshold.lean) suffices for the largest quota.
Without such an edge, the test gives the parity for the smaller quota on each cut below the threshold.
If the cut is constant on the base vertices, a copy on the other side contributes three edges.

## Why the lists can cost more than three times the fractional path

This written argument applies to complete positive metrics and half-integral inputs.

Start with a loopless quartic multigraph on `k` vertices of minimum cut four.
Select two parallel edges between vertices `a,b`.
Assume their deletion leaves no Hamiltonian path from `a` to `b`.

For example, double each spoke of the [Petersen graph](../RootDivisions.md#a-forced-division) and select one doubled spoke.
A cut that splits the two pentagons has size `≥ 4`.
A cut that splits one pentagon also cuts a doubled spoke.
A cut between the pentagons has ten edges.
Add one spoke to such a path. This gives an impossible Hamiltonian cycle in the Petersen graph.

Replace the chosen pair by three doubled links in series through new cities `s,t`, in that order.
Each cut that splits the initial vertices keeps or increases its size.
Each cut that isolates only new cities cuts two or more doubled links.

Replace each initial vertex by a complete graph on four cities. Give each city one of its four initial incidences.
Each cut that splits a complete graph has three or more internal edges. Its size is even, hence `≥ 4`.

Delete the middle doubled link from `s` to `t`. Give each residual edge weight one half.
The resulting fractional path has even doubled cuts.
Form one group for each initial vertex. Include `s` in the group of `a` and `t` in the group of `b`.
Each city has at most one edge to a different group.

Give internal edges cost one and edges between groups cost two. Use shortest path distances on all pairs.
Give absent pairs weight zero. A group of size `m` contains weight `m−1`.
The weight between groups is `k−1`. With `N` cities the fractional cost is

```
L = (N−k) + 2(k−1) = N+k−2.
```

Assume lists satisfy the two tests and cost at most `3L`.
Each selection needs `≥ N−1` edges and `≥ k−1` edges between groups. Thus each costs `≥ L`.
Each selection can form the first column after independent permutations of the lists.
All three columns must cost `L`. Thus each selection has equality.

Each selection is a tree with `k−1` edges between groups.
It uses only edges of the construction. Each absent pair costs more than the lower bound for its type.
All groups are internally connected by the edge count.

Change one choice at a time. Its cost cannot change.
Thus each list stays inside one group or repeats the unique external edge of its center.

Each group cut needs a parity test.
The two end groups have weight one across the cut. All other groups have weight two.
Contract the groups of a selection. The tree on the groups has even degree at all vertices other than the two ends.
Only the ends can be leaves. Thus the tree gives the excluded Hamiltonian path.

The obstruction uses the allocation of `L` to the base edges and `3L` to independent lists.
The [full cut formula](#a-cut-formula-for-connected-walks) allows a different allocation of all `4L`.
