# Three Eulerian multigraphs can fail on a core of order fifteen

**Result.** A simple 4-regular, 4-edge-connected graph on 15 vertices has a split with no uniform three-member cover.
Even disconnected multigraphs with unlimited edge use fail.
Six connected members suffice.

This answers [Conjecture 10 in the first version](https://zenodo.org/records/24960563/files/tsp43_halfint_np10.pdf#page=10)
and [Conjecture 13(i) in the third version](https://zenodo.org/records/24971816/files/tsp43_bounded_excess_v3.pdf#page=13)
of the preprint deposited by Matteo Fischetti.
The deposit describes the manuscript as unverified.
The finite results through order ten and the third-integral question have different hypotheses.

The metric TSP conjecture at `4/3` remains open.

## The split and the claim

In a 4-regular graph, a split divides the four incident edges at each vertex into two pairs.
For a positive integer `q`, consider `3q` connected spanning multigraphs on the same edges.
Each member has even degrees and uses each edge at most two times.
The conditions are as follows.

- Each edge has total multiplicity at most `2q`.
- At each vertex, `2q` or more members have odd total multiplicity on the first pair.

The second pair has the same parity as the first.
For `q = 1`, these are the conditions of [Definition 5 in the third version](https://zenodo.org/records/24971816/files/tsp43_bounded_excess_v3.pdf#page=5).

Use a connected bridgeless simple cubic graph `G`.
The core is its line graph. Its vertices are the edges of `G`.
At each vertex of `G`, the three incident edges give a triangle in the core.
Each core vertex belongs to two such triangles.
Split its four incident edges by triangle.

**Matching criterion.** The split has a cover if and only if `G` has `3q` perfect matchings that cover each edge `q` times.
Repetitions are permitted. See [the Lean equivalence](LineCore.lean) and its [application to simple cubic graphs](CubicTours.lean).

The core has degree four and no loops.
Each nonconstant coloring of the edges of `G` with two colors gives two or more mixed vertices.
Connectivity gives one mixed vertex.

A single mixed vertex would have a unique incident edge of the minority color.
A cycle through that edge must change color at a second vertex.
Bridgelessness supplies such a cycle.
Each mixed vertex contributes two core edges to the cut.

The [cubic cut proof](CubicCuts.lean) uses the majority color at each vertex.

## Proof of the criterion

For each member, mark the edges of `G` with even incidence on their first pair.
Even total degree makes the mark independent of the endpoint.
At each core triangle, the three local incidence counts sum to two times the total multiplicity on that triangle.
The three counts cannot all be odd.
Thus each member marks one or more edges at each vertex of `G`.

Each edge receives at most `q` marks by the odd incidence condition.
The three edges at a vertex can receive at most `3q` marks.
There are `3q` members. Thus equality holds.

Each member marks one edge there. Each edge receives `q` marks.
These marks give the required perfect matchings.
This argument uses only even degree and the odd incidence condition.

Start with the perfect matchings. In each triangle keep the path of length two through the matched label.
The path connects all three vertices. Its degrees are two at the matched label and one at each other label.
The union of the paths is connected and has even degrees.

Each path omits the edge opposite the matched label.
Thus each edge occurs in `2q` members, and each incidence pair has odd sum in `2q` members.

## The Petersen example

The [indexed graph and split](PetersenSplits.lean) have 15 vertices and 30 distinct unordered edges.
Lean checks each hypothesis. Each nonempty proper cut has four or more edges.

Each [Petersen perfect matching](PetersenFactors.lean) has one or five spokes.
Let `a` of the `3q` matchings have five spokes.
The five spokes require `5q` uses. Hence `3q + 4a = 5q`.
Thus `q` is even.

Six explicit perfect matchings cover each edge two times.
Repetition gives each even `q`.

No three even multigraphs meet the odd incidence condition.
This obstruction gives no metric with tour cost above four thirds of the subtour optimum.

## Relation to the walk and tour results

[Wang, Proposition 7.3](https://zenodo.org/records/24630526/files/Wang-Fixed-Terminal-Metric-TSP.pdf#page=15)
gives the matching criterion for support walks on sufficiently long triangle expansions.
It includes the Petersen example and the link with the Berge–Fulkerson conjecture.
For `3q` walks, Wang uses paths with more than `3q` edges.
The core argument above needs no subdivisions.

Replace each Petersen edge by a path of `L` unit edges.
Use different endpoints on the ten triangles and give each triangle edge weight one half.
There are `n = 15(L + 1)` cities and `15L + 30 = n + 15` positive edges.

## The split criterion for arbitrary cap cycles

The [general equivalence](SplitExpansion.lean) does not require triangles.
Start with a finite nonempty set of labels.
Give each label a path of positive length and each path step weight one.
The two ends of each path are its ports.
A permutation of the ports gives disjoint cap cycles, with weight one half on each edge.

- Each cap cycle has two or more ports. A cycle of length two gives two parallel edges.
- Each cap edge connects different labels.
- Each proper nonempty cut of the labels crosses four or more cap edges.

These data give a [subtour point](VariableRails.lean) `x`.
Contract the paths. Keep the four incident edges at each label in two pairs, one pair for each port.

For the universal question, [equality of all port totals](ExactPortQuotas.lean) suffices at the same multiplier restriction.
For a fixed rotation, [one triangle insertion](CheaperColor.md#equality-at-one-label) tests equality at one specified label.

**Theorem.** Let `q ≥ 1`. Let each path have more than `q` steps.
The following conditions are equivalent.

1. The specified split has a cover with `3q` members.
2. On the cities, `3q` connected spanning even multigraphs have total multiplicity at most `4q x` on each edge.

The paths can have different lengths.
A walk here is a connected spanning even multigraph. It can repeat edges.
The edge bound is the same for every metric.

For equal lengths of at least two, the [integral triple projection](SplitTours.md) specifies an exact mean for tours.
Its test at `q` below the length forbids repeated cap edges within each row and requires even totals across the rows.
For variable multiplicity the condition on totals disappears. The restriction within each row remains.

With [two labels on each path step](DoubledPaths.lean), impose a separate bound of `2q` on each copy.
Forbid repetitions of each copy and each cap edge in a row.
At `q` below the common length this gives the [same subset test without the condition on totals](DoubledLift.lean).
The [universal result](SplitTours.md#connected-parity-cuts) needs only one cap on each simple bipartite core.

### From the core to the cities

Use [the path expansion](RailMatchingWalk.lean).
If the cap incidence of a member is odd at a port, use one copy of its path.
Otherwise, use the path two times. The two ports have the same parity.

The odd quota gives at most `4q` copies of each path step.
Each member contains all paths. Thus connectivity follows from the core.

[The multiplicity proof](RailMultiplicity.lean) checks each cut, the parity and each edge budget.
This implication holds for all positive path lengths.
The local parity rule also appears in [the third version of the bounded-excess preprint](https://zenodo.org/records/24971816/files/tsp43_bounded_excess_v3.pdf#page=5).

### From the cities to the core

[Keep the two ports](RailPortCuts.lean) and the minimum step count of each path in each member.
Contract the paths to labels. The resulting support stays connected.

Write `z` for the number of members with minimum count zero on a specified path.
Each member has even degree at each port before contraction.
Thus the two counts of incident cap edges have the same parity.

Each member has two or more cap incidences at the label.
A zero minimum disconnects the two ports along the path.
Then each port needs two or more cap incidences.
The total budget of the four cap edges gives `6q + 2z ≤ 8q`. Thus `z ≤ q`.

Write `o` for the number of members with odd cap incidence at the first port.
The sum in the port test below satisfies `F ≥ 6q − o`.
The [quota bound](RailSplitNecessary.lean) follows directly.

```text
6q − o ≤ F ≤ 4q + 2⌊z/L⌋ ≤ 4q + 2⌊q/L⌋
o ≥ 2q − 2⌊q/L⌋.
```

This holds at each label with its own path length `L`.
For `L > q`, the full quota `2q` follows.
Remove cap copies in pairs until each positive multiplicity is one or two.
This preserves connectivity and parity.

For a cap cycle of length two, the cost table has one edge of weight one.
[Give each use](ParallelLoads.lean) to one of the two cap edges, each with capacity `2q`.
The assignment preserves all cut counts of each member.
Thus the same argument applies to parallel edges.

## An exact test for every path length

The [port test](RailPortCuts.lean) permits different positive path lengths in the same expansion.
It keeps the two ports of each path.
The number of edges in the test depends on the core, even if a path has many internal cities.

For each of the `3q` members, give each cap edge a nonnegative integer count.
Give each path one nonnegative integer count `a` between its ports.
In each member the positive counts must connect the ports and give even degrees.
Each cap edge has total count at most `2q`.

For each path of length `L`, calculate two numbers.

- `z` is the number of members with `a = 0`.
- `F` is the sum of the counts after replacement of each zero by two.

**Criterion.** The walk budget on the cities is feasible if and only if such counts exist with
`F ≤ 4q + 2⌊z/L⌋` on each path.

Lean uses the equivalent integer conditions `Lt ≤ z` and `F ≤ 4q + 2t` for some `t ≥ 0`.

### From walks to counts

Select a step of minimum multiplicity in each path of each walk. Use that minimum as `a`.
Contract all other steps on that path.
A cut of the ports extends to a cut of the cities with the same multiplicity.
Thus each member is connected and has even degrees.

The [cut of an internal interval](RailCutTest.lean) shows that two distinct steps have counts of equal parity with sum two or more.
A member with minimum zero omits one step. It uses each other step two or more times.
Some step has at most `⌊z/L⌋` of the `z` omissions.
Its total count lies between `F − 2⌊z/L⌋` and `4q`, inclusive.

### From counts to walks

For a positive count, use that count on each step.
For a zero count, use two copies of each step, with at most one exception.
[Assign](RailSlots.lean) `t` omissions to each step. Use a different member for each omission on this path.
This is possible because `Lt ≤ z`. Each step has count `F − 2t ≤ 4q`.

All parity equations hold. A break leaves two pieces, each attached to a port.
Paths with positive counts connect their two ports.
Thus the [expanded multigraph](RailMultiplicity.lean) is connected, even if two or more paths have breaks in the same member.

The criterion removes internal cities from the feasibility test.
The proof gives no polynomial bound on the search for the counts.

## The half-integral conjecture and variable multiplicity

The [Lean equivalences](SplitSuffices.lean) relate three universal statements.
Each label has two ports. A rotation is a permutation of these ports.
Each arc joins different labels. Each nonempty proper cut of the labels has four or more arcs across it.
Each port supplies a pair of incidences at its label, one incoming and one outgoing.

1. For each half-integral subtour point `x` and each symmetric metric `c`, some Hamiltonian tour costs at most `4(c·x)/3`.
2. For each such rotation, some positive integer `q` gives a split cover with `3q` members.
3. Test only rotations with one cycle and a simple bipartite graph on the labels.
   For each rotation, some positive `q` gives `3q` connected spanning even multigraphs.
   Each edge has total multiplicity at most `2q`. There is no odd incidence condition here.

In the [unordered form](UnorderedSplit.lean) of statement 2, each edge specifies one port at each end.
Each port has degree two. A [choice of orientations](PortOrientation.lean) gives a rotation with the same incidence pairs.
This preserves every fixed count.

One [sufficient condition](HamiltonianComplement.lean) is a partition into two connected factors with one edge per port in each factor.
The three members are the full graph and the two factors.

The second statement implies the third by omission of conditions.
The proof from the third statement to the second changes the graph.
It gives no such implication for one fixed graph.

### From the metric bound to one cover

Select a rotation. Give all paths a common length `L`.
The resulting point is half-integral.
The [walk criterion](MetricWalkBudget.lean) converts the metric bound to a list of `3q` walks.
The list and `q` can change with `L`.
Thus there is no guarantee that `L > q`.

Use the [quota bound](RailSplitNecessary.lean).
At each label, charge one for odd incidence and two for even incidence.
The total charge is at most `4q + 2⌊q/L⌋`. Each cap edge has total multiplicity at most `2q`.

After removal of redundant pairs, each member has zero, one or two copies of each cap edge.
This gives a finite set of possible members for the fixed rotation.
The [limit argument](SplitLimit.lean) gives one finite list that satisfies all quotas.

If the exact bounds fail, a nonnegative price vector gives a strict gap for the cheapest member.
For large `L`, the error in the average price is smaller than this gap.
The cheapest member costs at most the average, a contradiction.
[Finite separation and rational weights](IntegralLoads.lean) then give a common denominator.

Thus [arbitrarily large common lengths](SplitMetric.lean) suffice.
The resulting cover works for **all** positive path lengths, even if they differ.
This argument uses the same principle of long subdivisions as
[Wang, Theorem 4.2](https://zenodo.org/records/24630526/files/Wang-Fixed-Terminal-Metric-TSP.pdf#page=7).
That theorem treats marked cores and a joint path and tour inequality.

### From a single cycle to the metric bound

For a direct metric reduction, [two odd cycles](TwoOddCycles.md) and one fixed positive path length also suffice.
At length one, a zero-cost matching and a triangle leave one long odd cycle.
The earlier construction below preserves all feasible counts on a simple bipartite core.

Start with a half-integral point on three or more cities.
The [eight-vertex expansion](CompactExact.lean) gives a bipartite subtour point with all positive entries equal to one half.
It preserves [all feasible counts](BipartiteWalks.md) at the four-thirds budget in both directions.

Each vertex has degree four.
An [Euler circuit](SingleRotation.lean) gives one cyclic word in which each label occurs two times.
The [objective identity](RotationSupport.lean) identifies the graph of the word with the simple bipartite support.
A [cover on its edges](CoreWalkBudget.lean) gives a walk list for the expanded point.
Contract the list. Take metric shortcuts and select a cheapest tour in the list.

### Fixed counts

Select a positive integer `q` in statements 2 and 3.
Replace the metric bound in statement 1 with a condition on the walks.
There must be `3q` connected spanning even multigraphs with total use at most `4q x` on each edge.
The [fixed-count equivalences](SplitSuffices.lean) hold for this version.
For the implication from walks to split covers, use the common length `q + 1`.

The Petersen example rules out all fixed odd values of `q`.
By the matching criterion, `q = 2` would imply the Berge–Fulkerson conjecture for connected bridgeless simple cubic graphs.

The existence of covers with variable multiplicity remains open.

The [integral triple construction](TriplePackings.md) specifies a single mean edge table for the tours.
For paths of length `L ≥ 2`, it belongs to the tour hull on all triangular expansions above.
For `q < L`, a sum of `3q` tours with this mean exists if and only if the matching cover exists.
In particular, the [Petersen tensor](TripleMultiplicity.lean) has a six-tour representation and no three-tour representation.

## A sharp threshold for three walks

The [Petersen theorem](PetersenWalks.lean) gives the full answer for `3q` walks on this family.
Let `d` be the **shortest** of the 15 paths, in steps. Their lengths can differ.

**For each positive integer `q`, the budget `4q x` permits `3q` walks if and only if `q` is even or `d ≤ q`.**

In particular, three walks suffice if and only if some path has one step.
Six walks always suffice.
The [shortcut proof](WalkBudgetTours.lean) converts feasible walks to Hamiltonian tours of equal weight.
A failure for walks alone does not exclude fixed tours.

### The same city set and the same number of positive edges

For each `n ≥ 15(d + 1)` and each `d ≥ 1`, the proof constructs a point on a specified set of `n` cities.
Give each path length `d` and put all extra steps on the first path.
Each point is a half-integral extreme point outside the cycle-cut class.
The [edge count](CapSupport.lean) is `n + 15`. Lean counts each undirected edge in two orders.

| Cities | Path lengths in steps | Positive edges | Three walks | Six walks |
| --- | --- | --- | --- | --- |
| 30 | All 15 have length 1 | 45 | Yes | Yes |
| 45 | Fourteen have length 1 and one has length 16 | 60 | Yes | Yes |
| 45 | All 15 have length 2 | 60 | No | Yes |

Thus each city set of size 45 or more admits the two answers with the same core and split.
For odd `q`, this also proves sharpness of the general length condition `L > q`.
A single path of length `q` suffices to change the answer on the Petersen core.

### Construction for an odd multiplicity

[Move label zero to a shortest path](PetersenRotation.lean) by a symmetry of the Petersen graph.
Use the [two tables of port counts](PetersenShort.lean).
A zero on a path permits a break. Each group satisfies the even degree and connectivity tests.

| Group | Counts on the selected path | Full sum on it | Full sum on each other path | Cap sum per edge |
| --- | --- | --- | --- | --- |
| Three members | `2,0,2` | 6 | 4 | 2 |
| Six members | `0,0,1,1,1,1` | 8 | 8 | 4 |

Take one group of three and [add](RailRepeat.lean) `(q − 1)/2` groups of six.
The selected path has `z = q` and `F = 4q + 2`.
If `d ≤ q`, put one omission on each step. Use a distinct member for each omission.
No other path needs an omission.
The [port criterion for lists](ListPortBudget.lean) gives the walks.

### Necessity when all paths are long

The common step argument applies to the cap cycles of the general theorem.
Suppose `3q` connected spanning even multigraphs have total use at most `4q x`.
Use the [cut around a full path](RailOmission.lean).
The four cap edges give it weight two and a total budget of `8q`.

Each member must cross this cut two or more times.
If it omits a path edge, the two resulting pieces have no support edge between them in that member.
Each piece requires two crossings to the exterior.
The [budget](RailWalkBudget.lean) gives `6q + 2m ≤ 8q`, where `m` counts members with an omission.
Thus `m ≤ q`.

A member cannot omit two steps on the same path.
The [interval between the two steps](RailCutTest.lean) would have no exit.
If `L > q`, there is a [step on each path](SharedRailStep.lean) that all members use.
With `z` even counts on such a step, the budget gives `3q + z ≤ 4q`.
Thus `z ≤ q`. Even degrees propagate the parity to the endpoint pair.

The marks of the criterion give `3q` perfect matchings with multiplicity `q`.
For odd `q`, the Petersen spoke count excludes this cover.
The bound applies to a uniform list of walks with a common edge budget.
Six support walks suffice at each positive length. Six fixed Hamiltonian tours give the metric bound on the same points.
The [same Lean theorem](PetersenWalks.lean) excludes the cycle-cut condition by the simple quotient on 15 labels.

## Scope of the obstruction

[Wang, Theorem 7.7](https://zenodo.org/records/24630526/files/Wang-Fixed-Terminal-Metric-TSP.pdf#page=21)
reports a uniform three-walk theorem through `n + 11`.
If that result holds, the first excess for failure lies between 12 and 15.
This does not identify the minimum excess.

[Villa, Vercesi, Barta and Mastrolilli](https://optimization-online.org/wp-content/uploads/2026/08/n_plus_8.pdf)
give the metric bound when an optimal subtour solution has at most `n + 8` positive edges.
Their result extends the [earlier bound of `n + 6`](https://arxiv.org/abs/2507.07003).
It gives a tour cost bound without a specified number of walks.

[Fixed Hamiltonian tours](MetricBounds.md#six-tours-and-perfect-matchings) give a different necessity question.
All edges of the complete graph are available.
The paths that realize the shortcuts of a tour in the support can change with the metric.
The Lean argument tests different metrics on the same tours.
On long expansions, six fixed tours of arbitrary weights suffice if and only if the double-cover condition holds.
