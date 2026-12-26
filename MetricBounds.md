# Metric bounds for stronger subtour relaxations

[Proof guide](README.md) · [Results by question](Results.md) · [Quartic graphs](Complementary.md)

| Question | Result and scope |
| --- | --- |
| Which Lean types express the conjectures? | [The two statements](FourThirds.md) include all finite orders from two. The metric can give distance zero to different cities. |
| Can a reduction restrict both the metric and the output? | [Integer boxes](BoxCovers.md) suffice. The open walks can have different lengths and common vertices. The [equivalences](GridTargets.lean) use the maximum norm. |
| Can local assignments suffice? | [Yes](AssignmentTargets.lean). The [test](NetCovers.md) permits many components. It sets a minimum cycle length. The long support edges form an induced matching. |
| Can unit distances suffice in the test? | The [integer heights](CyclicLabels.md) change by at most one at unit distance. The [two equivalences](LabelTargets.lean) need one map to cyclic labels for all heights. |
| Can one group supply the metric? | [Signed digits](ShiftTours.md) give one cyclic group with a fixed list of shifts. The [test](DigitTargets.lean) has no additive allowance. The [plane version](PlaneTargets.lean) charges graph distance between collinear marks. |
| Can local parity equations replace a tour? | The [equivalent test](JoinTests.lean) needs one join for each prescribed class and one for all vertices. [Three uses cost one copy](ClassJoins.md). |
| When can a metric extension keep the subtour cost? | [One unit on shortest paths](MetricEmbedding.md) at a single optimum suffices for one new city and is necessary. A unique half-integral optimum needs a common endpoint. |
| Does the same projection work for stronger relaxations? | [Sharp factors](#which-worst-case-factors-survive-the-degree-equations) concern the listed inequalities. They do not imply a tour. |
| Can the projection satisfy the full first closure? | [Yes for each half-integral input](#integral-triples-for-half-integral-inputs). A choice of directions gives integral triple weights. |
| What input family suffices at denominator two? | [One triangle, one other odd cycle and a matching of cost zero](TwoOddCycles.md) suffice for any metric ratio. |
| Does a Hamiltonian support suffice? | [Yes, with a complement of squares](SquareComplement.md). Only one eighth of the support edges can have positive cost. The [walk version](PrescribedCycle.lean) gives the cost of each prescribed copy of that cycle. |
| When can three walks include the given Hamiltonian cycle? | For a complement of cycles of length at most five, [contract those cycles](ShortCycleQuotient.md). The quotient must split into two connected spanning even sets. Three disjoint spanning trees suffice. |
| What is equivalent to a metric tour bound at fixed `x`? | [Shortcut weights](#a-tour-bound-equivalent-to-the-existence-of-shortcut-weights) can depend on the point. |
| What changes if `x` minimizes the metric cost? | [Walks at an optimum](#walks-at-a-fixed-subtour-optimum) need a bound only on the tight cuts. |
| How far can the input class shrink? | [Uniform bipartite points](#a-single-positive-edge-weight-on-a-bipartite-graph) and [unequal squares](#a-common-light-weight-on-all-squares) give two reductions. |
| Where does the projection proof stop? | [Rank-three reassembly](#reassembly-across-a-boundary-of-rank-three) uses conditions on boundary shares and a tour decomposition on two markers. |

For direct constructions, see [tight chains](#tight-chains-and-quotients), [cycles](#cycles-and-expansions) and [squares](#squares-and-matching-covers).
The [finite tests](#finite-checks-on-shortcut-weights) compare four conditions on shortcut weights.

Let `x` be a nonnegative symmetric edge table with a zero diagonal.
Each vertex has degree two. Each nonempty proper cut has a minimum weight of two.
These are the [subtour constraints](FractionalCuts.lean).

The objective `c·x` uses one term for each unordered edge.
A factor `α` means that some feasible point of the stronger relaxation costs at most `α(c·x)`.
A sharp factor is the minimum such uniform constant.

## Which worst-case factors survive the degree equations?

[Goemans, Section 6](https://math.mit.edu/~goemans/PAPERS/Goemans-1995-WorstCaseComparisonOfValidInequalitiesForTheTSP.pdf#page=14)
asks about the effect of the degree equations and the triangle inequality on worst-case improvements.
The table gives sharp results for the specified families.
Each result keeps the degree equations. Each lower bound uses symmetric metric costs.

| Added constraints | Sharp factor | Lower bound |
| --- | --- | --- |
| [Combs](MetricCombs.lean) with `m` or more teeth, odd `m ≥ 3` | `1 + 1/(3m)` | Two rows of `m` cities |
| [Clique trees](MetricCliqueTrees.lean) with at most `h ≥ 1` handles | `(8h + 2)/(7h + 2)` | [A chain of handles](SharpCliqueTrees.lean) |
| All clique trees | `8/7` | The limit of the chain ratios |
| [Path inequalities](MetricPaths.lean) with `k` or more columns, odd `k ≥ 3` | `1 + 1/k` | [Equal columns](SharpPaths.lean) in the limit |
| [Crown inequalities](MetricCrowns.lean) with `4k` or more cells, `k ≥ 2` | `1 + (k − 1)/(k(6k − 7))` | [A crown metric](SharpCrowns.lean) |
| [Graph inequalities](MetricGraphs.lean) with ten or more groups | `11/10` | [The Petersen graph](SharpGraphs.lean) |
| [All half-integral cuts](HalfStrength.lean) | `10/9` | A comb with three teeth |
| [The convex hull of simple two-factors](FactorOptimum.lean) alone | `10/9` | The same comb |

The graph class requires a graph without a Hamiltonian cycle.
Each triangle must be in one group. This includes triangle-free graphs with ten or more vertices.
The result for hypohamiltonian graphs is restricted to the specified group condition.
The bounds compare worst cases. They do not prove that the degree equations keep the same optimum on each individual instance.

For the [joint system](SharpIntersection.lean), use all clique trees, crowns, graph inequalities with ten or more groups, and paths with `k` or more columns.
The sharp factor for odd `k ≥ 3` is `1 + max(1/7, 1/k)`.

The last row gives the ratio in the [proof of the Boyd–Carr conjecture by Schalekamp, Williamson and van Zuylen](https://www.fransschalekamp.com/research/pubs/SchalekampWvZ12.pdf).
The [decomposition](HalfFactors.lean) also gives one mixture of simple two-factors with the same mean cost bound for each symmetric metric.
One mixture works for each fixed `x` and all metrics.

## A projection with a sharp factor of four thirds

For three or more cities, [`projected_metric`](SharpProjection.lean) constructs a single point `y` from `x`.
For each symmetric metric `c`, it satisfies `c·y ≤ (4/3)(c·x)`.
This point satisfies all these conditions.

- The subtour constraints, all combs, all clique trees, all path inequalities and all crown inequalities.
- The graph inequalities with three or more groups.
- All cuts with multiplier denominators two through seven in the system below.
- Membership in the convex hull of simple two-factors.

[`projected_sharp`](SharpProjection.lean) proves that no smaller factor suffices for this intersection.
The regular path metrics give the lower bound.

### The construction

A turn has two incident edges at one center.
[Balance the turns](BalancedTurns.lean).
Each edge must have the correct marginal. Each proper set must satisfy the internal mass bound.
The proof minimizes the largest defect and then the number of sets at that defect.
A local change and supermodularity rule out a positive minimum.

[Average the three choices of center](TripleProjection.lean) on each unordered triple.
Write `λ(T) = 3U(a,b,c)` for a triple `T = {a,b,c}` of distinct cities.
The symmetric array `U` is zero if two indices are equal.
The [triple conditions](TripleWeights.lean) and the projected edge weights have this form.

```text
λ(T) ≥ 0
Σ_{T containing v} λ(T) = 3
Σ_{T ⊆ S} λ(T) ≤ |S| − 2       for 2 ≤ |S| < n
y(a,b) = (1/3) Σ_{T containing a,b} λ(T)    for a ≠ b
```

Each cut with two or more cities on each side has [weight ≥ 8/3](TripleStrength.lean).
For `n ≥ 4`, each [edge has weight at most 2/3](TripleFactors.lean).
If removal of `s` vertices leaves `q ≥ 2` components in the support, then [`s ≥ 2q`](TripleToughness.lean).

**The missing implication is connectivity in a decomposition.**
A simple two-factor can contain more than one cycle.
A convex decomposition of each such `y` into Hamiltonian cycles would imply the four-thirds conjecture.
The results above do not supply that decomposition.

### Integral triples for half-integral inputs

Let `x` be a half-integral subtour point on three or more cities.
[One choice of integral triple weights](HalfIntegralProjection.lean) gives a projection `y` in the full first Chvátal–Gomory closure.
The same `y` satisfies `c·y ≤ (4/3)(c·x)` for each symmetric metric.
The result includes points with no unit edges and points with many tight cuts.
The construction selects the triples from `x`. A given fractional tensor can have different triple weights.

**The orientation.** Give each edge `ij` a multiplicity of `2x(i,j)`.
The [multigraph](PairBase.lean) has degree four. Each nontrivial cut has four or more edges.
The [orientation](QuarticOrientation.lean) gives each city two incoming and two outgoing arcs.
After each single city deletion, each remaining city has a directed path to each other city.

[Berg's theorem for Eulerian graphs](https://doi.org/10.1002/jgt.20158) gives such an orientation.
For a partition `A,B` of the cities other than `v` into two nonempty parts, add the two cut sizes.
Their sum is `4 + 2e(A,B) ≥ 8`. Thus two or more edges connect the parts after the deletion.
The Lean proof uses a direct argument for degree four.

1. At each city `v`, consider shores that exclude `v` and have four boundary edges, two of them at `v`.
   Nested shores give the same pair at `v`.
   If two incomparable shores share an edge at `v`, [their two differences](EvenPairing.lean) have total boundary size below eight.
   Each difference needs four or more edges. Thus the pairs coincide or are disjoint.
2. Divide the four edges at each city into two pairs. Keep each pair from a tight shore.
   If there is no such pair, all three partitions are possible.
   Each edge belongs to two pairs, one at each end.
   [Two perfect matchings](DoubleChoice.lean) assign one tail and one head to each pair and to each edge.
3. Let `S` be a nonempty proper set of the other cities with no exit after the deletion of `v`.
   Before deletion, cut balance gives two or more exits from `S`.
   All exits enter `v`, which has only two incoming arcs. Thus the boundary of `S` has size four.
   The cut at `S ∪ {v}` permits at most two edges between `v` and `S`.
   These two edges are a pair at `v`. One must point from `v` to `S`, a contradiction.

**The projection.** Each city and its two successors give [one triple](DirectedTriples.lean).
The successors differ because a single deletion cannot remove the two exits of a surviving city.
Each city occurs in one triple as a tail and in two triples as a head.

Each proper set of two or more cities has two or more different exit tails.
If only one city has exits, its deletion removes all exits from the rest of the set.
This contradicts the orientation property and proves the internal triple bound.

Let `s` count the edges that connect the two successors of each city.
The arm counts are `2x`. The triangle inequality gives

```text
3y = 2x + s
c·s ≤ 2(c·x)
```

The [integer triple theorem](#all-first-round-cuts-for-integral-triple-weights) gives the full first closure.
The [three-column metrics](SharpPaths.lean) have half-integral subtour optima.
For each factor below four thirds, [one such metric](HalfIntegralProjection.lean) excludes all triple projections at that factor, even with real weights.
This lower bound concerns triple projections. Sharpness for the first closure alone does not follow.

**The open step.** A tour decomposition of each integral triple projection implies the [half-integral tour bound](HalfIntegralProjection.lean).
For each input the proof can use a tour decomposition for a single orientation.
Even this choice implies the [full connected parity-cut condition](OrientationTest.lean).
It suffices to test [two odd cycles](TwoOddCycles.md) and paths of length two for this implication.
At length one, the [metric bound alone](TwoCycleReduction.lean) on the same family gives the general half-integral bound.

At four thirds an [equivalent price test](CheaperColor.md) uses subsets of the vertices on one Euler circuit.
Each vertex must occur in two thirds of the subsets. The choice of subsets can depend on the prices.
Use the cheaper color with its minimum set of doubled connectors.
The [obstruction to independence](ProofAttempts.md#independent-changes-on-one-euler-circuit) concerns their joint distribution.
[Three trees after contraction](UnpairedPrices.md) give three fixed subsets without an edge pair hypothesis.
The [same eighteen tours](TreeCapTours.lean) have mean cost at most `(4/3)(R + W/2) − (W − 16L)/18`.
Here `R` is the sum of the path costs. The cap costs total `W`, with `L` on the contracted set.
For [selected pairs](PairedPrices.md) of minimum cut three between free groups, three subsets suffice.
With all exterior edges paired, a [subcubic link graph](SubcubicPrices.md) permits each list length of its even link sets.
The split pairs can be specified in each row. The [fixed comparison lemma](TurnLists.lean) preserves the number of rows.
[One price table](PricedMatchings.md) on long doubled paths can make six subsets necessary.

For the [mean of two opposite projections](OppositeTours.md) the same cost bound holds.
At length four or more, [doubled connectors](OppositeProjections.lean) can give this mean under explicit count conditions.
These conditions remain open in general.

The mean of three tours can fail. [A family in the tour hull](TriplePackings.md) admits six tours at the first possible multiplier.
For arbitrary cap cycles, a [finite test](SplitTours.md) characterizes tour membership at all common path lengths of at least two.
The test uses connected even subsets with a quota at each pair of ports.
On all such cores, this is [equivalent](ParityCutTours.lean) to the universal [connected parity-cut condition](SplitTours.md#connected-parity-cuts) at one third.
The equivalence can change the graph. Both assertions remain open.
The [two-deletion argument](ProofAttempts.md#two-specified-deletions) concerns a different question about fixed triple marginals.

### Tour hull tests on six to ten cities

**Each real triple projection on six to nine cities belongs to the tour hull.**
This result uses [Heidelberg's symmetric TSP catalog](https://comopt.ifi.uni-heidelberg.de/software/SMAPO/tsp/tsp.html).
The catalog gives one representative for each class of facets related by permutations of cities.
It reports complete descriptions through nine cities. Completeness at ten cities remains a conjecture in this catalog.

For each row `a·x ≥ b`, [minimize](experiments/triple_hull.py) `a·y − b` subject to the full triple system above.
The input cost of a triple is the sum of its three edge coefficients. Divide the objective by three.
One linear program covers all real weights for that row.
The calculation gives rational primal and dual solutions. Integer arithmetic checks all constraints and equality of their objective values.

| Cities | Classes | Negative minima | Zero minima | Smallest positive minimum |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 4 | 0 | 1 | 2/3 |
| 7 | 6 | 0 | 1 | 2/3 |
| 8 | 24 | 0 | 1 | 2/3 |
| 9 | 192 | 0 | 1 | 2/3 |
| 10 | 15,379 | 0 | 1 | 2/3 |

Only edge nonnegativity has zero minimum. The slack values use the scale in the source files.
The degree equations hold by construction.

For six to nine cities, [the script](experiments/facets.py) writes 226 Lean theorems.
Each [integer dual certificate](FacetCertificate.lean) proves a lower bound for [each permutation](FacetRelabel.lean) of the row.
Lean checks the inequalities. The source files and the completeness of the lists are external inputs.
For ten cities, Python checks only the catalog inequalities with exact arithmetic.

An [independent test](experiments/separate.py) uses no catalog.
It compares the exact triple minimum with the cost of the cheapest tour on six to ten cities.
Each family has 256 trials for each size. The first uses random integer costs from −9 through 9.
The other two add a penalty of 24 to one or two edges from each exterior city to `S = {0,1,2}`.

- The second family adds 64 to each edge across the cut.
- The third adjusts the cut price until the best tour with two crossings ties the best tour with more crossings.
  Multiplication by a common denominator gives integer costs.

| Costs | Trials | Tight triple at S | Tight triple with sparse boundary | Strict separations |
| --- | ---: | ---: | ---: | ---: |
| Random | 1,280 | 224 | 223 | 0 |
| High cut price | 1,280 | 1,280 | 1,280 | 0 |
| Equal tour minima | 1,280 | 1,120 | 1,120 | 0 |

The sparse column counts rank-three boundaries with a share below `1/4` that fail a [share condition](#reassembly-across-a-boundary-of-rank-three).
Each count refers to one optimal triple solution for each trial. Points can repeat.

All 3,840 selected projections have rational tour mixtures.
The test checks each edge weight and the sum of the mixture weights with integers.
The number of tours can vary. These results apply only to the selected solutions.

Use these commands from the project root.
The downloads and the Lean proofs stay in a temporary directory.
The test checks the SHA-256 digest of each input table.

```sh
(
  set -e
  lake build FacetRelabel
  root="$PWD"
  data=$(mktemp -d)
  cd "$data"
  base=https://comopt.ifi.uni-heidelberg.de/software/SMAPO/tsp
  curl -fsSLO "$base/tsp_[6-9].txt"
  curl -fsSLO "$base/tsp_10.txt.gz"
  gzip -d tsp_10.txt.gz
  uv run --no-project --with numpy==2.5.5 --with scipy==1.18.1 python "$root/experiments/facets.py" > Catalog.lean
  cd "$root"
  lake env lean -DwarningAsError=true "$data/Catalog.lean"
  uv run --no-project --with numpy==2.5.5 --with scipy==1.18.1 --with sympy==1.14.0 python experiments/separate.py
)
```

### A cost test at one tight shore

A [tight shore](MinimalShore.lean) of the triple system has `λ[S] = |S| − 2`.
Write `b = y(δ(S))`. If each side has two or more cities, then `8/3 ≤ b ≤ 4`.
The upper bound follows from `y(E(S)) ≥ λ[S]` and the degree equations.

[One test for tour hull inclusion](ShoreTie.lean) uses signed integer costs.
For five or more cities, select a smallest tight shore for each extreme triple system.
Require three or more cities on that shore and two or more on the other side.

It suffices to test costs with two optimal tours that have different counts at that shore.
One tour must have two crossings. The other must have four or more.
The test requires `c·y` to equal or exceed the common minimum.

To see why, suppose `c·y` is strictly below all tour costs.
An [integer cost](TourSeparator.lean) suffices.
Let `u` be a cheapest tour with two crossings.
For each tour `v` with `r ≥ 4` crossings, calculate

```text
(c·u − c·v) / (r − 2).
```

[Each type of tour exists](TourCutParity.lean). Let `t` be the maximum.
[Add](CutTie.lean) `t` to each cost across the cut.
The tours `u` and a maximizer `v` have equal minimum cost.

For `t ≥ 0`, use `b ≤ r` to compare the new cost of `y` with that of `v`.
For `t ≤ 0`, use `b ≥ 2` and compare with `u`.
The strict gap persists. Multiplication by the denominator gives a signed integer separator.

There is a second exact test when `S` has three cities and the two shores are tight.
Then [`b = 8/3`](MarkerTours.lean).
The projection belongs to the tour hull if and only if each symmetric real cost admits one of these pairs.

| Crossings of tour u | Crossings of tour v | Required cost bound |
| ---: | ---: | --- |
| 2 | 4 | `2(c·u) + c·v ≤ 3(c·y)` |
| 2 | 6 | `5(c·u) + c·v ≤ 6(c·y)` |

The two ratios give the required mean cut weight.
The tours can change with the cost. The test does not require equality of individual edge weights.
The existence of such pairs for arbitrary sizes remains open.

## Metric costs and shortcut weights

### Positive tight triangular metrics

A direct [reduction of the four-thirds conjecture](PositiveMetrics.lean) applies for each upper bound `n` on the number of cities.
It suffices to test three to `n` cities with strictly positive distances between distinct cities.
For each `v`, two distinct vertices `a,b` other than `v` must satisfy `c(v,a) + c(v,b) = c(a,b)`.
This is the [tight triangular condition of the metric cone](https://arxiv.org/pdf/0712.1269#page=9).
The reduction uses real costs and real subtour points. A decomposition of `y` is not necessary.

For each city, set `p(v)` to half the minimum of `c(v,a) + c(v,b) − c(a,b)` for distinct `a,b` different from `v`.
[Subtract](TightTriangle.lean) `p(i) + p(j)` on each edge between distinct cities.
The result is a pseudometric with a tight triangle at each city.
The cost of each tour and each subtour point decreases by the same nonnegative amount `2Σ p(v)`.
A strict violation stays strict.

[Goemans and Bertsimas, Theorem 5](https://www.mit.edu/~dbertsim/papers/ApproximationAlgorithms/Survivable%20networks%2C%20LP%20relaxations%20and%20the%20parsimonious%20property.pdf#page=8) show that vertex removal cannot increase the Held–Karp bound.
The [Lean proof](SplitPoint.lean) starts with one feasible point `x`.
Remove a city. Set `z(i,j) ≥ x(i,j)` on the other cities and limit each row sum of `z` to two.

Keep the inequalities `z(E(S)) ≤ |S| − 1` for each nonempty proper subset `S`.
[Increase each pair once](SplitMaximum.lean) to its limit under these bounds.
Each tight constraint stays tight. Thus each pair of deficient rows has a common tight shore at the end.
[The cut inequalities for unions and differences](SplitPair.lean) give equality in all row bounds.
The same subtour point works for all symmetric metrics. Its cost is at most `c·x` by the triangle inequality.
The [projection to any subset](SubtourSubset.lean) of two or more cities also keeps each denominator valid.
The [converse test](MetricEmbedding.md#the-exact-test-for-one-new-city) gives the exact condition for insertion at zero cost.

If two distinct cities have zero distance, remove one of them and apply the bound for the smaller set.
[Add the city adjacent to its match](InsertDuplicate.lean) at zero cost.

The smaller set can have strict triangle inequalities at a vertex. Induction permits a new normalization at each size.
For two cities, the tour and the subtour point have equal cost.
The bound for positive tight triangular metrics is open.

### A tour bound equivalent to the existence of shortcut weights

Let `x` be one real subtour point on three or more cities. Let `t` be a real number.
[The two statements below are equivalent](MetricDetours.lean).

1. For each symmetric pseudometric `c`, some Hamiltonian tour costs at most `t(c·x)`.
2. There is one nonnegative array `T(v,a,b) = T(v,b,a)` with the properties below.
   The same array works for all costs.

A turn of weight `T(v,a,b)` replaces the two edges at `v` by the edge `ab`.
The weight is zero when two indices coincide.
Set `U(v,a) = Σ_b T(v,a,b)` and `J(a,b) = Σ_v T(v,a,b)`.
The [residual](TurnWeights.lean) must satisfy

```text
μ(a,b) = t x(a,b) − U(a,b) − U(b,a) + J(a,b)
μ ∈ conv(tours).
```

The degree equations give `Σ_a U(v,a) = 2(t − 1)` at each city.
This sum counts the two orders of each turn. At four thirds, the mass of unordered turns at each center is one third.
The equations give the total change in each edge weight. They require no sequence of shortcuts.

For the forward implication, [a finite alternative](MixedFarkas.lean) combines the tour tests with the triangle inequalities.
It gives nonnegative weights on tours and turns. The tour weights sum to one.
In the other direction, [the slack identity](ResidualSlack.lean) gives

```text
t(c·x) − c·μ = (1/2) Σ_{v,a,b} T(v,a,b) [c(v,a) + c(v,b) − c(a,b)] ≥ 0.
```

One tour costs at most the mean.
The [balanced pairing](BalancedTurns.lean) `P` gives the candidate `T = (t − 1)P`.
For this choice, `U = (t − 1)x` and `μ = (2 − t)x + (t − 1) joined(P)`.
At `t = 4/3`, this is the triple projection `y`.
The equivalence permits other values of `U`. If the specified projection fails, another array can still give the metric bound.

### Support edges as arms

Set the conditions `x(v,a) > 0` and `x(v,b) > 0` for each positive turn `T(v,a,b)`.
[The equivalent cost test](MetricDetours.lean) then uses all symmetric signed costs subject only to

```text
c(a,b) ≤ c(v,a) + c(v,b)   if a ≠ b and x(v,a) > 0 and x(v,b) > 0.
```

The ends must be distinct. There is no nonnegativity constraint.
In the finite alternative, keep only the rows for two support edges at the center.
In the other direction, each positive term of the array multiplies a nonnegative triangle slack.

If two cities have a common support neighbor, the cost bound applies even when the edge has zero input weight.
[The tour mixture](SupportTours.lean) uses only support edges and pairs of cities with such a neighbor.

### A common factor on a face

For a fixed real factor, [the support test on extreme points suffices](SupportExtreme.lean).
Use an input `x` and a signed cost `c` with the support triangles of `x`.
Minimize `t(c·z)` on the face that keeps all zero entries and all tight cuts of `x`.
An extreme minimum `z` on this face is an extreme point of the full subtour polytope.

Each positive entry of `z` is positive in `x`.
Thus the cost meets all support triangles of `z`.
The test at `z` gives a tour of cost at most `t(c·z) ≤ t(c·x)`.

The [balanced test](BalancedExtreme.lean) also extends from extreme points to all real inputs.
At a fixed factor the equations for the point and the array are linear.
The arrays lie in a compact box. The set of feasible inputs is closed and convex.

The common factor matters. A signed cost can have `c·x < 0`.
An upper bound at a smaller factor does not by itself give the bound at a larger one.

For one input, let two balanced residuals belong to the tour hull at factors `1 + s` and `1 + u`.
All factors between them then work.
For weights `a,b ≥ 0` with `a + b = 1`, mix the arrays as `as P + bu Q`.
If `as + bu > 0`, division by this sum gives a balanced pairing at the new factor.
The two initial pairings can differ.

The metric reductions by deletion and by a shift to a tight triangle use the full triangle inequality.
They do not give the same reductions for signed costs with support triangles.

### A reduction to two Hamiltonian cycles

[Carr and Vempala, Section 3.1](https://digital.library.unt.edu/ark:/67531/metadc725045/m2/1/high_res_d/7891.pdf#page=8)
reduce the metric problem to cubic extreme points with a unit matching and a Hamiltonian cycle of fractional edges.

[Wang, Theorem 7.5](https://zenodo.org/records/24630526/files/Wang-Fixed-Terminal-Metric-TSP.pdf#page=17) also gives a reduction with two specified Hamiltonian cycles.
See the [comparison of hypotheses](research/Literature.md#chiaowei-wang-on-two-hamiltonian-cycles) for the roles of girth, denominators and squares.

[The Lean equivalence](FundamentalReduction.lean) uses a subclass with two specified Hamiltonian cycles.
Let `t` be a real factor and `b` a natural number.
Consider the metric bound with factor `t` for all real subtour points on three or more cities.
This bound holds if and only if free turn arrays exist at that factor on all tables of this form.

- Use three disjoint perfect matchings `M,H,L` on the same vertices.
- Give them weights `1, 1 − a, a`, where `a = 1/(4q)` and `q > b` is an integer.
- `M ∪ L` and `H ∪ L` must be Hamiltonian cycles. The table must be an extreme subtour point.

The array must have a residual in the tour hull.
At four thirds it gives total weight one third to the unordered turns at each center.
It can use arms that belong to none of the three matchings.
The threshold `b` can be as large as required.

[Haddadan and Newman](https://arxiv.org/pdf/1907.02120#page=3)
study cubic supports with the same three positive weights, with `θ = a`.
Here the table must also have two Hamiltonian cycles and an arbitrarily small reciprocal weight.

#### Construction

For a cost `c`, [select an extreme point](SupportExtreme.lean) that minimizes `t(c·x)` on the input face.
[The denominator proof](SubtourDenominator.lean) gives an integer denominator `d`.
Select a multiple `q` of `d` above the threshold.

For each edge `ij`, make `4q x(i,j)` copies.
The [incidences](FundamentalCopies.lean) of these edges give `8q` nodes at each city.
Each copy connects its two incidences by an edge of `L`.
[The initial matchings](FundamentalStart.lean) connect the nodes at each city in one circle.

The [switch proof](MatchSwitch.lean) uses Boolean colors to detect components.
Suppose `M ∪ L` has more than one component.
A nonconstant coloring that respects these two matchings must change on some edge of `H`.
A switch of the two incident `M` edges preserves the city circle.
The switch removes this coloring and adds no new invariant colorings for `M ∪ L`.

[Minimization of the number of colorings](MatchJoin.lean) gives a connected pair.
The same argument changes `H` while it keeps `M` fixed.
[Each connected pair](MatchTour.lean) gives a tour.

[Feasibility](FundamentalFeasible.lean) follows by three cases.
A cut of complete circles has the same weight as the cut of the initial cities.
Two divided circles supply [one unit each](FundamentalInside.lean).
For one divided circle, first suppose all other circles lie on one shore.
The external matching supplies the deficit of the internal edges of the divided circle.

If the other circles lie on two different shores, [put the divided circle on each shore in turn](FundamentalOutside.lean).
The two cut weights have sum four or more. The edges incident to the circle supply two of these units.
Thus the external edges between the two groups of other cities supply one unit or more in the initial cut.

For [extremality](FundamentalExtreme.lean), a convex decomposition fixes all zero edges and all unit edges.
The degree equations leave one alternating change on the cycle `H ∪ L`.
A tight cut around a city circle makes that change zero.

[The expanded table](FundamentalLift.lean) has the same cost as the initial point when all copies of a city have distance zero.
A tour on the expansion gives a closed walk on the initial cities.
[Metric shortcuts](ProjectTour.lean) give one visit for each city without a cost increase.
This last step uses the full triangle inequality.
Contraction alone gives no such conclusion for the signed support bound.

The [expansion at a given denominator](HalfFaces.md#a-larger-graph-retains-the-denominator) uses only `2d` ports per city if `dx` is integral and `d ≥ 2`.
It gives a light weight of `1/d`. For an LP optimum, it preserves optimality.
Each strict violation persists for a [strict metric with a unique optimum](FixedLift/Strict.lean).
The [two specified tours](ProofAttempts.md#what-changes-on-a-larger-graph) can both exceed the budget.
[Zero-distance copies](HalfFaces.md#exact-ratios-and-copies-of-cities) can preserve the least denominator of an optimum even at ratios arbitrarily close to four thirds.

#### One turn at each node

For support arrays on this expansion, an external edge cannot be a shortcut.
Its endpoints have no common support neighbor.
At a node `p`, the weight of the internal turn plus the weight on the external arm is `t − 1`.
Nonnegativity of the external residual bounds the latter by `ta`.
This gives [the lower bound `t − 1 − ta` for the internal turn](CircleTurn.lean).

At `t = 4/3` and `a < 1/4`, this weight is positive.
If a support array uses one unordered turn at each node, it must use the pair `M,H` at each node.
The equivalence above permits more general choices.
The existence of free arrays at four thirds remains open.

### A common light weight on all squares

[Boyd and Sebő](https://arxiv.org/pdf/1705.02385#page=4) describe the fundamental class of Boyd–Carr points with fractional edges on disjoint squares.
The [half-weight theorem](SquarePoints.md) applies when all fractional weights equal one half.
The reduction below uses equal light weights and equal lengths of the city circles.
The expanded point must be feasible. It need not be extreme.
The [unequal square theorem](SquarePoints.md#unequal-squares) gives four thirds for real light weights in `[4/9,1/2]` between different heavy circles.
The [bounds by connectivity](SquarePoints.md#bounds-by-connectivity) reach smaller weights.
The [two-edge connectivity criterion](SquarePoints.md#two-edge-connectivity-and-half-square-choices) permits a full interchange of opposite pairs in a square.
It characterizes the convex hull of feasible choices with light weights zero, one half or one inside the initial weight box.

Write `n` for the number of circles and `k = 4q` for the degree of the quotient.
The [common interval](SquareConnectivity.lean) starts at `(5 − 4/n)/(4k)`. It contains `1/k` for `n ≤ 4`.
The reduction needs `1/k`. The ratio of the lower endpoint to this target tends to `5/4`.
[Parity correction](SquarePoints.md#switches-and-parity-correction) gives the interval.

A [condition on two sets of edges](SquarePoints.md#cuts-at-the-feasibility-threshold) permits a minimum cut sum of one for nonuniform weights.
The [tree marginal](SquareTreeHull.lean) at `(2 − 2/n)/k` gives exact membership in the tour hull.

[Connected edge sets](SquarePoints.md#connections-with-even-degrees) give four thirds at `1/k` for some regular quotients of arbitrary order.
Each edge must have probability at most `2/k`. All degrees must be even with probability at least `1 − 2/n`.
A Hamiltonian decomposition suffices. This condition cannot hold for a non-Hamiltonian quotient with more than four vertices.

[Pairs of colors](SquarePoints.md#a-pair-of-colors-at-the-reciprocal-degree) give the full interval `[1/k,1/2]` under a different cut condition.
Let the quotient have degree and edge connectivity `k ≥ 4`, with a proper edge coloring in `k` colors.
Each cut of size less than `6(k − 2)` between nonempty sides must use `k − 1` or `k` colors.
A pair of colors can give arbitrarily many disjoint cycles.

[Two independent perfect matchings](SquarePoints.md#two-independent-perfect-matchings) also give `[1/k,1/2]` for a quotient of even order.
Let its degree and edge connectivity equal `k ≥ 4`.
Each cut with a cycle on each side must have size `6k + 12/(k − 3)` or more.
No edge coloring is necessary. The same section gives a ring of parallel edges where the independent partition bound fails.

The [two matching obstruction](SquarePoints.md#a-limit-of-the-two-matching-construction) permits arbitrary edge frequencies and dependence.
On a positive metric with 50 cities, the tour and subtour optima equal 17,650.
Each symmetric difference with a double connector costs 23,600 or more before shortcuts.
The four-thirds budget is 23,533⅓.

**Theorem.** Let `ρ` be a real factor and `b` a natural number.
The metric bound with factor `ρ` holds for all subtour points if and only if it holds for all feasible tables of this type.

- Take three disjoint perfect matchings `M,H,L`. Give them weights `1, 1 − a, a` with `a = 1/(4q)` for some integer `q > b`.
- The partner maps of `H` and `L` commute. Thus their union is a set of disjoint squares.
- The edges of `M ∪ L` give a Hamiltonian cycle.
- Each cycle of `M ∪ H` has `8q` vertices. Each edge of `L` joins distinct cycles of `M ∪ H`.

The [Lean equivalence](UniformSquares.lean) applies to symmetric metrics on three or more cities. It permits zero distances.
The threshold can be arbitrarily large. The test must hold for all `q` above it.

**Proof.** Use the same [expansion](FundamentalLift.lean) as in the two-cycle reduction.
Keep the initial heavy matching `H`, which exchanges two copies at the same end of an edge.
The light matching `L` exchanges the ends and preserves the copy.
Thus each vertex `p` lies on the square `p, H p, L (H p), L p`. The matching conditions make its four vertices distinct.

[Change only the unit matching](MatchJoin.lean) until its union with the light matching is a Hamiltonian cycle.
Each change preserves the circle at each city.
The [cut proof](FundamentalFeasible.lean) gives feasibility.
The new table has the same objective for all costs that depend only on the initial city labels.
[Metric shortcuts](ProjectTour.lean) give the bound on the initial cities.

This result gives a target for the four-thirds conjecture.
The known Hamiltonian cycle can have high cost because it uses each light edge.
A bound for this class at factor `4/3` remains open.

### One parameter for the turn weights

Let `M` be a perfect matching of unit edges.
Use a nonnegative matrix `A` with zero entries on the diagonal and on `M`.
Each row and each column of `A` must have sum one.
Write `M` also for its zero-one matrix. The input and the turns at four thirds are

```text
x = M + (A + Aᵀ)/2
T(v, Mv, j) = T(v, j, Mv) = A(v,j)/3
```

All other turns have weight zero.
Thus the turns use only support arms.
The sum of the arm weights at the two ends of edge `ij` is `2x(i,j)/3`.
The individual arm weights can differ.

[The exact cost identity](PairTurnCost.lean) holds for each symmetric cost `c`.
For the residual `y`, it gives

```text
4 c·x − 3 c·y = Σᵥ Σⱼ A(v,j) [c(v,Mv) + c(v,j) − c(Mv,j)].
```

#### Relation to the triple constraints

Each directed entry `A(v,j)` gives this weight to the unordered triple `{v,Mv,j}`.
[The cyclic mean](SymmetricTriples.lean) puts one third of its weight on each of its three edges.
[The result](PairTurns.lean) is `y`. The triples satisfy the triple constraints if and only if `x` satisfies the subtour constraints.

The proof needs only [sets of complete pairs](PairOrientation.lean).
For a proper set `S` of size two or more, let `B` contain all complete pairs in `S`.
The internal triple weight is `A(B,S)`, the sum from `B` to `S`.
If `B` is empty, this sum is zero.
For nonempty `B`, the cut at `B` gives `A(B,B) ≤ |B| − 2`.
The column sums give `A(B,S ∖ B) ≤ |S ∖ B|`.

For the reverse implication, the internal triple bound on each set of complete pairs gives the cut bound there.
The row sums then give the cut bound on all sets.

#### The extreme choices on one fractional cycle

Let the feasible input have weights `1, 1 − a, a` on `M,H,L`, with `0 < a ≤ 1/2`.
Let `F` give one orientation of the Hamiltonian cycle `H ∪ L`.
Use the matrix of the successor map for `F`.

[All compatible matrices](FlowInterval.lean) lie on the segment with endpoints

```text
A₊ = (1 − 2a) H + 2a F
A₋ = (1 − 2a) H + 2a F⁻¹.
```

The midpoint gives the balanced turns.
At [each endpoint](CycleFlow.lean), each light edge supplies weight at only one of its ends.
For `a < 1/2`, one half of the vertices use one turn each and the other half use two each.

[The reverse implication](PairTotals.lean) starts with arbitrary nonnegative turns with distinct arms and mass one third at each center.
Let the total use of each edge `ij` be `2x(i,j)/3`.
Each end of a unit edge must supply one third.
Thus each turn contains the unit edge at its center. The second arms give a matrix on this segment.
The free array equivalence imposes no such totals.

#### Comparison with local tour patterns

[Haddadan and Newman, Observation 3.1](https://arxiv.org/pdf/1907.02120#page=13)
study eight patterns of incident edges at a vertex of a cubic graph.
Their tours are connected spanning Eulerian multigraphs.
Hold the mean edge counts and the probabilities of two copies constant.
At each vertex, the probability of two copies of the unit edge alone then determines the other seven probabilities.

One parameter gives the directed turns for the **full fractional cycle** here.
Each point of the segment gives a turn array with the required edge totals.
These totals specify how much use the shortcuts remove from an edge.
They do not prescribe the probability of two copies in a walk.
Membership of the residual in the tour hull remains open.

#### Half-integral points

When `a = 1/2`, the forward choice uses only the unit edge and the successor at each vertex.
[The cut criterion](HalfPointFeasible.lean) needs four cycle edges across each proper nonempty union of matching pairs.
[The residual](OrientedTurn.lean) has integer triple counts with denominator one.
It satisfies the full first Chvátal–Gomory closure by [the integer triple theorem](UnitClosure.lean).

In undirected edge counts, `3y = 2M + F + (F ∘ M)`.
A permutation contributes one undirected edge for each arrow.
The last permutation can have more than one cycle.
The existence of a tour mixture with these edge weights remains open.

### Two choices at eight cities

The [half-integral extreme point](LadderSuccess.lean) has unit edges
`03, 15, 24, 67` and half edges on the cycle `0 1 6 4 3 5 7 2 0`.
At each city select the unit edge and one half edge. Give the turn weight `1/3`.

- Select one of the two perfect matchings of the cycle. Use it at the two ends of each selected edge.
  [Each choice](LadderChoice.lean) gives weight `2/3` on each edge of an [eight-city Möbius ladder](LadderEight.lean).
  Each tour on the ladder uses at most two of the four opposite edges.
  Their total weight in this table is `8/3`. This excludes the two tables from the tour hull.
- Select the successor at all cities, or select the predecessor at all cities.
  [The same three tours](LadderSuccess.lean) with equal weights give the two residuals.

```text
0 1 7 6 5 3 2 4 0
0 2 4 6 7 5 1 3 0
0 3 4 7 2 6 1 5 0
```

Only the second rule uses each half edge at one end.
The first rule violates the specified edge totals.

### A sharp tour mixture on three paths

The three rails are disjoint paths that cover the cities.
Each rail `i` has `ℓᵢ ≥ 1` edges of weight one.
Give each edge of the triangle of first vertices weight one half.
Do the same for the three last vertices.
Let `x` be [this subtour point](RailPoint.lean).

```text
B = 3 + 2 Σᵢ 1/ℓᵢ
s = 1/B.
```

[Zhong, Lemma 6.2](https://arxiv.org/pdf/2102.04765#page=20) gives the metric upper bound `1 + s` by a mixture of walks.
The [tour construction](RailTour.lean) gives a specified edge table in the Hamiltonian tour hull.
For each full pairing `T` of `x`, that table is

```text
(1 − s)x + s joined(T).
```

Select rail `i` and a split of its vertex list into a prefix and a suffix.
An empty part is permitted. Each of the `ℓᵢ + 2` splits has mass `s/ℓᵢ`.
The total mass is one.
Traverse the two other rails in opposite directions.
Use the prefix to connect their first vertices and the reversed suffix to connect their last vertices.

For each connector, visit the even positions from the start, then the odd positions in order from the end. Positions start at zero.
Use this [order](ZigzagConnector.lean) or the opposite order with equal probability for each part independently.
An empty connector gives a direct edge.

The [average cost](RailAverage.lean) has a rail term and a term for pairs at distance two.
The [unit edges](ForcedPairing.lean) force these [shortcut costs](RailJump.lean) for each full pairing.
The inequality for all signed symmetric costs proves [tour membership](RailHull.lean) by separation.

The [metric for the lower bound](RailLower.lean) assigns heights from zero to one in steps of `1/ℓᵢ` on each rail.
Distance is the absolute height difference. Between distinct rails `i` and `j`, add `1/ℓᵢ + 1/ℓⱼ`.

The vertex price on rail `i` is `1/ℓᵢ`.
For distinct vertices, the distance is below the sum of their prices only on consecutive pairs.
Each such edge has capacity one and gets a refund of `1/ℓᵢ`.
Two times the total vertex price minus the refunds gives the subtour lower bound `B`.

The [sharpness theorem](RailSharp.lean) gives an LP optimum of `B` and a tour optimum of `B + 1` for the same metric.
Thus the factor `1 + s` is exact for these rail lengths, even with free turns.
The limit is four thirds when all three lengths go to infinity.
The [ring formula](RingCosts.md#the-formula) gives a written extension to any number of paths in one cyclic order.

### A unit chain in an arbitrary exterior

A chain has `ℓ ≥ 1` edges of weight one and `ℓ + 1` cities.
A through traversal has probability `t`.
A split after the first `q` cities has probability `μ(q)`.
Write `a = μ(0)` and `b = μ(ℓ + 1)`. These are the probabilities of an empty prefix and an empty suffix.

Before shortcuts, each return uses two copies of each edge in its part.
Only the split at `q = i + 1` omits edge `i`, with indices from zero.
The mean number of uses is `2 − t − 2μ(i+1)`.
For fixed nonnegative `t, a, b`, the [necessary and sufficient conditions](RailLaw.lean) for means at most `1 + s` are

```text
t + a + b ≤ 1
ℓ(1 − s − t) ≤ 2(1 − t − a − b).
```

Give each interior split mass `(1 − t − a − b)/ℓ`.
At four thirds, `t ≥ 2/3` suffices for each length.
If the same through probability must work for arbitrarily long chains, this lower bound is necessary.

The [exterior test](RailLaw.lean) uses a symmetric metric and compatible paths.
A through traversal or a return from one end needs one path on the exterior cities.
An interior split needs two disjoint paths that cover those cities.
An exterior cost includes the contacts with the chain.

Take lower bounds on the exterior costs in this order. Use the through traversal, the empty prefix, the empty suffix and the interior split.
Give them weights `t, a, b, 1 − t − a − b` in that order.
Let `Z` be the full cost and `C` the sum of chain edge costs.
If each weighted sum is at most `(1 + s)(Z − C)`, the tour minimum is at most `(1 + s)Z`.
The [construction](RailTour.lean) closes the paths by zigzags. The two empty parts can use different exterior paths.

For the specified weights after shortcuts, count the contribution of each chain position independently.
An adjacent pair survives on a through traversal and on splits `i, i + 2`.
Only splits `i, i + 1` omit the link across center `i`.
At the ends this link goes to an exterior city.
To give each adjacent pair weight `1 − s` and each center total link weight `s`, the only possible masses are

```text
μ(q) = s/ℓ   for every q
t = 1 − (ℓ + 2)s/ℓ.
```

This uniqueness applies to the contributions by position in the zigzag rule.
Other tour mixtures can have the same edge totals.
The local tests leave the existence of compatible paths open.

## Walk budgets and optimal costs

### Integral walk counts and a common denominator

Select a subtour point `x` on three or more cities.
Let `d` be a positive integer with `d x` integral.
The [exact walk criterion](MetricWalkBudget.lean) gives an equivalence.

- For each symmetric metric `c`, some tour has cost at most `4(c·x)/3`.
- For some positive integer `q`, `3dq` connected spanning even multigraphs have total edge counts `4dq x`.

The walk list works for all costs.
A walk can repeat edges and vertices.
This criterion gives no edge counts for the Hamiltonian tours after shortcuts.

[Carr and Vempala, Theorem 3](https://digital.library.unt.edu/ark:/67531/metadc725045/m2/1/high_res_d/7891.pdf)
give the convex combination criterion with upper bounds on the mean edge counts.
The [integer step](IntegralLoads.lean) uses a rational solution of the finite system and clears its denominators.
Each vertex of the full budget has degree `8dq`.
The [remainder](WalkExact.lean) thus has even degrees.
Add it to one member to get equality on each edge.

For half-integral points, the [split cover equivalence](PetersenSplit.md#the-half-integral-conjecture-and-variable-multiplicity)
removes the metric from the test. The multiplicity can change with the core.

### The sharp metric factor and the period of the walk budgets

Keep one rational subtour point `x` and an integer `d ≥ 1` with `d x` integral.
Write `P(m,b)` if `m` connected spanning even multigraphs have total edge counts at most `b x`.
Use integers `m,b ≥ 0`. Let `B(m)` be the least feasible `b`.

The [period theorem](WalkPeriods.lean) gives integers `q > 0` and `p ≥ 0` with four properties.

1. `P(q,p)` holds. Each feasible pair satisfies `p m ≤ q b`.
2. A fixed list of `q` Hamiltonian tours has mean cost at most `(p/q)(c·x)` for each symmetric metric `c`.
3. One metric has `c·x = 1` and minimum tour cost `p/q`. Each tour of the list has this cost.
4. For all sufficiently large `m`, `B(m+q) = B(m) + p`.

Thus `p/q` is the exact metric factor at `x`.
The fraction need not be in lowest terms. Its denominator is a feasible list length.
The proof gives no small upper bound on this length.

The [finite system](WalkRows.lean) uses only edge counts zero, one and two.
Replace each larger count by one or two to retain its parity.
This preserves all positive edges and all cut parities.
Record the number of copies of each row, the budget and the slack on each edge.
After multiplication by `d`, the record satisfies integer equations.

[Dickson's lemma](OptimalLoad.lean) gives finitely many minimal records of positive length.
Subtract a smaller record to split a nonminimal record.
A part of positive length has ratio at most the original ratio.
For the [period](LoadPeriod.lean), consider the nonnegative integer `q B(m) − p m`.
It cannot increase when the list length increases by `q`.
It thus becomes constant in each residue class.

The [metric lower bound](SharpWalks.lean) uses the convex combination criterion and rational approximation.
A smaller maximum metric factor would give a rational bound strictly between the two factors.
This rational bound would give a better list.

At equality, [each walk](WalkSaturation.lean) has minimum tour cost.
Each edge of positive cost uses its full budget.
If its weight has reduced denominator `a`, then `a` divides the total integer budget.

The [four-thirds test](WalkThreshold.lean) uses lists of length `3k` with budget `4k`.

| Sharp factor at this point | Feasible multipliers |
| --- | --- |
| Less than `4/3` | Each `k ≥ d q²` works. |
| Equal to `4/3` | `q` works. For all sufficiently large `k`, feasibility repeats with period `q`. |
| Greater than `4/3` | No positive `k` works. |

In the first case, repeat the optimal list and fill the remainder with copies of `d x`.
A failed test at one multiplier does not exclude a strict metric bound.
The theorem does not determine which case holds for a general point.

### A joint test for disconnected even subgraphs

[Carr and Vempala, Theorem 3 in the report](https://digital.library.unt.edu/ark:/67531/metadc725045/m2/1/high_res_d/7891.pdf)
give the criterion by convex combinations of spanning Eulerian multigraphs.
[Wang, Theorem 5.1](https://zenodo.org/records/24630526/files/Wang-Fixed-Terminal-Metric-TSP.pdf#page=9)
gives the partition criterion for a prescribed law of odd edges.
It also permits compulsory edges and a prescribed mixture of open and closed walks.
The closed case with no compulsory edges gives the same partition test below at budget `4x/3`.

Use a finite connected undirected multigraph on two or more vertices.
Each edge has its own budget `b(e) ≥ 0`. Give each edge the distance between its ends in a symmetric metric `c`.
The [metric criterion](ParityCharacter.lean) tests this assertion.

```
For every c there is a tour of cost at most Σ_e b(e) c(e).
```

Select a random edge subset `S` with even degree at each vertex. Isolated vertices count as components.
For each edge set `P`, let `k(S,P)` count the components of the graph with edges `S ∪ (E ∖ P)`.
The assertion holds if and only if one distribution on even subsets satisfies

```
E[ |S ∩ P| + 2 (k(S,P) − 1) ] ≤ Σ_{e in P} b(e)      for every P.
```

The [Lean statement](ParityBudget.lean) counts the components with vertex labels.
Give each vertex a label. The ends of each free edge must have the same label.
The maximum number of distinct labels is the number of components.
Different states can use different labels. The set `P` is common to all states.

For a quartic graph, [complementary even subgraphs](Complementary.md) give mean initial use one half for each edge.
A [common connector price](ComplementaryPrice.lean) of one sixth suffices for the remaining cost.
This gives [twelve tours](QuarticWide.lean) under the cut width condition and a [sharp bound on cubic inflations](InflationSharp.lean).

A separate [construction with three tours](Complementary.md#three-tours-with-a-prescribed-first-tour) can retain a specified first tour `y`.
For a half-integral point `x`, take `y` in the support of `x`.
At most three marked vertices must meet each shore of each tight cut that `y` crosses four times.
The [integer version](FirstTour.lean) uses the cuts of `4x − y` directly.

It suffices to check the [individual edge budgets and vertex partitions](ParityQuotient.lean).
For a partition, take `P` to be all edges between blocks. In each state, join blocks along the selected edges.
The number of remaining blocks gives `k(S,P)`.
For arbitrary labels, their common refinement gives one partition. The other edges of `P` have nonnegative budgets after subtraction of their mean use.

#### Why one distribution suffices

Let the remaining budget for repairs on edge `e` be `(b(e) − Pr[e ∈ S])/2`.
The [joint completion theorem](JointRankLaw.lean) applies to a finite family of states.
Each state can have its own free edges and even its own endpoints for each repair edge.
A [rank bound](JoinRank.lean) counts how many edges a completion needs between labels.
The resulting partition inequalities suffice for a distribution of completions with the required mean edge counts.

To see sufficiency, give the edges arbitrary nonnegative prices.
[Subtract the minimum positive price](JointFee.lean) from each positive price.
In each state, contract the free edges and the edges of price zero.
A tree on `k` components uses `k − 1` edges.
The partition inequality pays for this number of edges on average.
Induction on the number of positive prices gives the total cost bound.

A finite alternative gives one distribution for all edge budgets.

Use one copy of each selected edge and two copies of each repair edge.
The graph is connected and even. A shortcut of each Euler walk gives
[one mixture of tours for all metrics](ParityMixture.lean).

#### Why the test is necessary

Give the edges arbitrary nonnegative prices.
[Minimum binary chains](ParityMetric.lean) give a distance on the vertices.
This distance can be zero between distinct vertices.
Each tour edge expands to a chain with the same cost.

[Keep one copy of each odd edge and two of each positive even edge](ParityCompression.lean).
The graph stays connected.
The edges of odd multiplicity give the even subset, and the other edges give a completion.
A finite alternative gives the required distribution.

For a subtour point `x`, give each of the two orders of a pair the budget `(2/3)x(i,j)`.
The total budget cost equals four thirds of the subtour cost.

For a half-integral point, use the multigraph with multiplicities `2x` and budget `2/3` for each copy.
The missing step is a distribution that satisfies the joint inequalities for each subtour point.

### An exact limit for cycle covers

A [restricted rule](PooledRounding.lean) starts with a random permutation of the cities.
Each arc gives one undirected edge. A cycle of length two gives two copies of the same edge.
Let `y(i,j)` be the mean number of copies between `i` and `j`.
The price for a repair edge in one direction is

```
b(i,j) = (α x(i,j) − y(i,j)) / 4.
```

Both directions contribute to the budget. Each repair uses two copies.
The joint test requires nonnegative prices, **including the diagonal**.
Thus a permutation with positive probability cannot have a fixed point.
The rule permits arbitrary edge averages. The choice `y = x` at `α = 4/3` gives `b = x/12`.

Take [two rings of n columns](PrismBase.lean). Each column contains two cities and one rung between them.
Each row has one edge across each gap between consecutive columns, with indices modulo `n`.
Each rung has weight `a`. Each horizontal edge has weight `1 − a/2`.
All other entries are zero. These weights give a [subtour point](PrismBarrierRows.lean) for `n ≥ 3` and `2/n ≤ a ≤ 1`.

For **odd** `n`, the [exact threshold](PrismObstruction.lean) for the rule with free marginals is

```
α ≥ (2n − 2) / (n(2 − a)).
```

To see the lower bound, fix a permutation of positive probability.
Let `dᵢ` be the difference between the two horizontal multiplicities across gap `i`.
The two cities in each column have degree two and share the same rung.
Thus `dᵢ + dᵢ₊₁ = 0`. The odd period forces [each difference to be zero](OddBalance.lean).

If the cover uses `m` gaps, it pays for at least `2m` horizontal copies.
Give each column one label and [identify labels across the used gaps](MergeLabels.lean).
At least `n − m` labels remain. The joint test on all pairs between distinct columns requires two copies for each remaining merge.
The [total horizontal budget](PrismBudget.lean) must be at least `2n − 2`, even with asymmetric repair prices.

For equality, [omit a uniformly chosen gap](PrismTraverse.lean).
Traverse each row along the other gaps. Use the rungs at both ends.
Each horizontal edge occurs with probability `(n − 1)/n`. Each rung occurs with probability `2/n`.

- Unit rungs give the threshold `2 − 2/n`. Both rules fail at four thirds for odd `n ≥ 5`.
- At `a = 2/3`, each positive weight is `2/3`. The rule fails at four thirds for odd `n ≥ 11`.

### A tour with one possible second rung

The [tour bound](RingBound.lean) applies to a wider class.
Use a subtour point with unit rungs on `n ≥ 3` columns. Edges between columns can join only adjacent columns.
The four weights across a gap can differ. The number of columns can be even or odd.

Each column has boundary weight two. Two adjacent columns together have boundary weight two or more.
Thus the total weight across each gap is at most one. The two totals at a column sum to two.
This [forces both totals to equal one](RingWeight.lean).

Open the ring at a column with minimum rung cost. At each other column, enter one city and leave through its partner.
The [degree equations](RingData.lean) give conservation of the flow between these states.
An [open path](RingFlow.lean) through the states costs no more than the fractional edges between columns.
Use one copy of each rung. If both ends meet the same city, use the first rung twice.
This [connected even walk](RingParity.lean) gives a tour after metric shortcuts.

The second copy costs at most one nth of the total rung cost.
Thus the tour costs at most `(1 + 1/n)c·x`.
For unit rungs, the [sharp ring bound](RingCosts.md) is `1+(n−2)/(n(2n−3))` by a written proof.
For a specified point, the [exact formula](RingCosts.md#the-exact-factor-for-one-point) uses the total weight outside one set of slot matchings.
The [hull test](RailRing/Contract.lean) and [integer decomposition](RailRing/Integral.lean) hold for paths of arbitrary positive lengths.
One tie between the two slot matchings suffices for a [tour at the point value or less](RingCosts.md#a-bound-from-each-slot).
On the same odd prisms with unit rungs, this upper bound tends to one, while the cycle cover threshold tends to two.
The restriction on fixed points causes the obstruction. The general test for even subsets permits isolated vertices.
The general four-thirds conjecture remains open.

### A laminar family of prices at a metric optimum

Fix a symmetric metric `c` and a subtour optimum `x`. Select a root city `r`.
There is [one laminar family](LaminarRepair.lean) of tight shores that exclude `r`.
Two shores in this family are disjoint or one contains the other.
Each shore `S` has a positive price `p(S)`. For each signed symmetric table `y` with support in `x`,

```
c·y = Σ_S p(S) y(δ(S)),       c·x = 2 Σ_S p(S).
```

The prices can depend on `x` and `c`. The identity on the support holds for all these tables `y` at the same time.

The [split theorem](MetricSplit.lean) starts with a symmetric nonnegative table with zero diagonal and all proper cut weights at least two.
A split replaces two edges at a vertex of excess degree by an edge between their other ends.
The split preserves the cut bounds and cannot increase a metric cost.
A minimum of the total weight on a compact set gives a table of degree two.
One such table works for all symmetric metrics.

Thus `x` also minimizes the cost without the degree equations.
If `y(δ(S)) ≤ 2α` on all tight cuts, the [perturbation](TightPrice.lean) `((t+α)x − y)/t` satisfies the cut bounds for sufficiently large `t`.
Optimality gives `c·y ≤ α c·x`.
At `α = 0`, a [finite alternative](TightDualPrices.lean) gives nonnegative cut prices for the cost on the support.

For two tight shores that cross, their [two differences](TightSpan.lean) are tight.
The sum of the two cut indicators stays the same on the support.
The [price proof](LaminarPrices.lean) minimizes the sum of shore sizes times their prices.
A transfer from two shores that cross to their differences would decrease this sum.

The [repair theorem](TightPooled.lean) permits fixed points.
For a permutation marginal `y` and ordered repair prices `b`, give a distinct pair `i,j` the weight

```
y(i,j) + 2 (b(i,j) + b(j,i)).
```

Set the diagonal to zero. The joint test still applies to the repair prices.
The distribution can depend on the laminar family.
If the resulting table has support in `x` and weight at most `8/3` on each cut in that family, a tour costs at most `(4/3)c·x`.
This implication does not give the distributions for arbitrary families.

### Integer group sums for connected repairs

The [rounding theorem](RankRounding.lean) uses an integer supermodular lower bound `r` on sets of edges.
Suppose `0 ≤ x ≤ 1` and `x(A) ≥ r(A)` for each edge set `A`.
Fix a partition into groups with integer sums of `x`. Give the edges arbitrary signed prices.

There is a zero-one vector with the same group sums and all the lower bounds.
Its cost is no higher than the cost of `x`.
For [connected repairs](GroupedRepair.lean), each cut with no free edge must have three or more paid edges.
Group the paid edges in arbitrary triples.
A connected choice with two edges from each triple costs at most two thirds of the total paid edge price.
This gives the [joint choice of switches and bridges](SquarePoints.md#the-three-possible-omissions) on pentagon expansions.

### Forests for cycles that omit cities

Let `x` be a feasible real subtour point on `n ≥ 2` cities.
Use a finite distribution of single nonempty cycles. Each cycle can omit cities.
Each omitted city is a fixed point of the permutation. A cycle of length two gives two copies of one edge.
Write `M` for the mean edge counts off the diagonal.

**Exact forest theorem.** Suppose that each city belongs to the cycle with probability `a`.
Then the [forest theorem](CycleForest.lean) gives a distribution of completions with these properties.

- The distribution of the initial cycles stays the same.
- After contraction of the cycle, each completion is a tree.
- For each undirected edge `ij`, the mean forest count is `(1 − a)xᵢⱼ`.

The choice of forest can change with the cycle. The result permits independent choices of the cycle distribution and `x`.
A cycle can use an edge of zero subtour weight.

**Proof.** For each nonempty proper set `A`, the probability of a miss is at most `1 − a`.
Half the forest budget on the cut is `(1 − a)x(δA)/2 ≥ 1 − a`.

The cycle connects all parts of a partition that it meets.
Thus the number of missed parts is the number of necessary connections.
The [partition argument](MissedBudget.lean) sums the cut bounds. Each edge between parts occurs in two cuts.

The [completion theorem](PartialCycles.lean) first gives upper bounds.
The mean tree size is `n(1 − a)`, the sum of all the edge budgets.
Thus [all the upper bounds hold with equality](SaturatedForest.lean).
The Lean statement gives each direction half the undirected budget.

**Tour bound.** Use two copies of each forest edge. The result has mean edge counts

```text
M + 2(1 − a)x.
```

If `M = ax`, the [metric tour](PartialCycles.lean) has cost at most `(2 − a)c·x`.
Thus `a ≥ 2/3` suffices for four thirds.
The requirement implies a cycle of length `2n/3` or more in the support.

**Only a lower bound on visits.** If each city has visit probability `≥ a`, the same forest budgets suffice as upper bounds.
Suppose that `x` minimizes the subtour LP for the metric and that the cycles use only support edges.
If `M(δA) ≤ 2t` on each tight cut, the [bound](PartialCycles.lean) is `(t + 2(1 − a))c·x`.

For an [atomic optimum](AtomicCycles.lean), each tight cut has a side of size one.
Equal visit probabilities `a` give `t = a`, even if the edge counts differ from `ax`.
If the support graph is vertex-transitive, one cycle of length `L` gives the factor `2 − L/n`.
The proof gives equal weight to each element of a transitive group and applies it to the cycle.
The group must preserve the support. The weights can change.

**A test with variable budgets.** For a target factor `ρ`, put `R = ρx − M` off the diagonal.
The [residual test](CycleResidual.lean) requires `R ≥ 0` and

```text
4 Pr(the cycle misses A) ≤ R(δA)
```

for each nonempty proper set `A`.
Use `R/2` for the undirected forest budgets. The visit probabilities can differ.

### Pairs on the same cycle

A [second theorem](PairFactors.lean) permits many cycles in each permutation.
Use a connected graph on the cities. A pair can have zero subtour weight.
For each such pair, the probability of two different permutation cycles must be at most `t`.
A fixed city gives a singleton component.

Then the undirected forest budgets `tx` suffice.
For each partition into `k ≥ 2` parts, select `k − 1` pairs that give a tree between parts.
The expected number of pairs on different cycles is at most `t(k − 1)`.
This bounds the expected number of necessary connections after contraction.

The total budget between parts is `≥ kt` by the subtour inequalities.
The [rank proof](ReliableRank.lean) applies this argument to the partition from the edges that are not in the test set.

For `M = ax`, the factor is `a + 2t`.
For two-factors with mean `x`, four thirds follows if each selected pair lies on one cycle with probability `≥ 5/6`.
For an optimum, support inclusion and `M(δA) ≤ 2u` on tight cuts give the [factor](ProportionalRepair.lean) `u + 2t`.
These conditions do not give a construction for arbitrary subtour points.

### A component with a price for each omitted city

Let `x` be a real subtour point. Select a random even subgraph `S` and a set of cities `M`.
One component of `S` must contain each city in the complement of `M`.
This component can change with the sample. A common root is not necessary.

The edges of `S` are ordered pairs. Each direction gives one possible copy of an undirected edge.

The [tour theorem](PrizeTours.lean) gives a distribution of tours with mean cost at most

```
c · E[S] + 2t (c · x)
```

for each symmetric metric `c` if each city is in `M` with probability at most `t ≥ 0`.
Here `E[S]` counts copies in the two directions.
Thus `E[S] ≤ x` on each edge and `t = 1/6` give four thirds.

**Proof.** Identify the cities of each part of a partition into `k` parts.
The [component count](ExceptRank.lean) minus one is at most the number of parts contained in `M`.
Select one city in each part. The mean of the count minus one is at most `kt`.

For `k ≥ 2`, the [subtour cuts](FirstReal.lean) give weight `≥ k` across the partition.
Thus the connection budget `tx` suffices. Each repair edge costs two copies.

**Price test.** Give each city a nonnegative penalty `w(v)`.
Give each edge a nonnegative symmetric price `c(u,v)`. No triangle inequality is necessary for these prices.
For each choice of prices, it suffices to find one pair `S,M` as above with

```
c(S) + w(M) ≤ c · x + w(V)/6.
```

The [finite alternative](JointRankLaw.lean) gives a distribution with the two required mean bounds.
The same tour distribution then works for all symmetric metrics.
The proof does not supply these pairs for arbitrary `x`.

#### The limit of a uniform bound on omissions

The proof below uses a family of half-integral points. It does not use Lean.
For each integer `m ≥ 3`, use a ring of `m` blocks. Each block has two triangles.
Two disjoint paths of length `m + 2` join the two triangles.
These paths are the rails.

A link of length two joins the third vertex of the second triangle to the third vertex of the first triangle in the next block.
All paths have disjoint interiors.

Give each triangle edge weight one half and all path edges weight one in `x`.
The degree is two. A split triangle gives one unit of cut weight, as does each path edge across the cut.

The ring of triangles with two rails in each block stays connected after deletion of one path or one triangle.
Thus one path cannot cross alone. If only one triangle splits, all its vertices must have the side of the other triangles.
This proves the subtour inequalities.

Use these edge prices and city penalties.

| Item | Edge price | Interior city penalty |
| --- | ---: | ---: |
| Rail | 1 | 2 |
| Link | `(m + 2)/2` | 4 |
| Triangle | 0 | 0 for each vertex |

Other edges cost more than the total penalty. Then `c · x = 3m(m + 2)` and `w(V) = 4m(m + 2)`.

**Score bound.** The score of a connected even subgraph is its total penalty on visited cities minus its edge cost.
The maximum score is `2m`.
If a sample has more components, use only the specified component. Other components cannot decrease its cost.
A component in one path has score at most four. Each of its edges has even multiplicity.
A rail section with `d` distinct edges thus has score at most `2(d + 1) − 2d`.

For a component that meets a triangle, the multiplicities on each path have the same parity.
Each used section of the path must contain an end of the path.
An odd rail gives score at most `2(m + 1) − (m + 2) = m`.
On an even rail the number of visited interior cities is at most the number of distinct used edges.
Thus an even rail gives score at most zero.

An odd link gives score at most `2 − m`.
An even link gives score at most zero, and at most `−2m` if the component uses the full link.

* Each triangle has an even number of incident odd paths. If one link is odd, all links are odd with one odd rail in each block.
  The total score is at most `m(m + 2 − m) = 2m`.
* If all links are even, let `a` count the blocks with two odd rails and `b` count the full links.
  Connectivity gives `a ≤ b + 1`. The score is at most `2m(a − b) ≤ 2m`.
  The cycle on the two rails of one block and the two triangle edges between their ends gives equality.

Thus a distribution with edge means at most `x` and visit probability `p` or more at each city satisfies

```
4m(m + 2)p − 3m(m + 2) ≤ 2m,     p ≤ 3/4 + 1/(2(m + 2)).
```

For `m ≥ 5` this excludes `p = 5/6`. No constant above `3/4` works for all these points.

**The value `3/4` is possible.** Give the two rails and the link three different indices at each triangle.
Use the same index at the two ends of a path.
For each index, use two copies of each path with that index. Use one copy of each other path.
At each triangle use the two edges incident to the port of that index.

Each of the three graphs is connected, even and spans all cities.
Their sum is `4x`. Thus they give the four-thirds bound on this family.
Give each graph probability one quarter. Give the empty graph the last quarter and specify one city as its component.
The mean is `x`, and each city has visit probability `3/4` or more.

### Walks at a fixed subtour optimum

Fix any real subtour point `x` on two or more cities.
Test only symmetric metrics for which `x` minimizes the subtour LP.
The following two statements are [equivalent](TightWalkEquivalence.lean).

- For every such metric `c`, a tour costs at most `(4/3)c·x`.
- For some positive integer `q`, there are `3q` connected even spanning multigraphs on the support of `x`.
  Across the list, each tight cut of `x` has at most `8q` crossings, with multiplicity.

The list can repeat a multigraph. It must work on all tight cuts at once.
It need not meet individual edge budgets. The entries of `x` need no common denominator.

For sufficiency, apply the [mean cut bound](TightWalkTour.lean) to the uniform distribution on the list.
Nonnegative prices on the tight cuts give the cost bound.
Select one multigraph of at most the mean cost and take shortcuts on an Euler walk.

For necessity, give the tight cuts any nonnegative prices.
Their sum, with each price on the associated cut indicator, defines a pseudometric `d`.
The point `x` minimizes this cost because each priced cut has weight two.
Add a penalty above the full budget to each edge outside the support.
The [support proof](TightSupportCosts.lean) takes the maximum of `d` and a pseudometric from the penalized prices.
This maximum equals `d` on the support and dominates `d` everywhere. Thus `x` stays optimal.
Expansion of a tour within budget gives a connected even multigraph that cannot use a penalized edge.
The [finite alternative](IntegralLoads.lean) gives one list for all tight cuts.

If every tight cut has a side of size one, the [vertex prices](AtomicPrices.lean) satisfy

```text
p(u) ≥ 0,    c(u,v) = p(u) + p(v) on the support,    c·x = 2 Σ p(u).
```

Here each tight cut counts the degree of one vertex.
A mean degree of at most `8/3` at each vertex suffices.
The equivalence leaves the construction of the list open.

## Tight chains and quotients

A [change to unit paths](UnitPaths.md) preserves a strict violation at any factor on the same cities.
[Lean checks](RailFold/Chain.lean) this change, including [preservation of an LP optimum](UnitPaths.md#the-change-preserves-an-lp-optimum) with the same LP value.
The written proof also preserves tour hull membership in both directions.
For a [ring of chains](UnitPaths.md#sharp-bounds-for-chains-on-a-ring) of two or more cities each, the written proof gives a sharp bound for each port table.

[Four thirds for a sequence of tight chains](Spine.md) permits arbitrary real weights and edges that skip blocks.
Each nonempty suffix within a block and each proper nonempty prefix of whole blocks must be tight.
The [choice of the second list](Spine.md#a-second-choice-at-each-source) depends on the arrivals of the first.
[Lean checks](Spine/Theorem.lean) a list of `3q` walks on grid `q` and a common law for real weights.
The law saves at least `2/3` of an edge in total before shortcuts.
The [obstructions](ProofAttempts.md#what-the-three-walks-must-share) explain why a fixed outer cycle and a separate assignment can fail.

### Exact tour mixtures on a chain

Order the cities. Suppose each nonempty proper prefix of this order has cut weight two.
For three or more cities the [tour mixture](PrefixHull.lean) has exactly the given edge weights.
Each tour in the mixture crosses each prefix cut twice.

Orient the edges from smaller to larger cities. Differences of consecutive cut equations give one unit in each direction at each interior city.
The first city supplies two units and the last city receives two.
The [assignment proof](PrefixAssignment.lean) gives two copies to the source and the destination.
A doubly stochastic matrix gives a distribution of permutations between the two lists.
Each matched source precedes its destination. The two paths from the first to the last city cover all cities.
The [cost proof](PrefixParity.lean) applies to all signed symmetric costs. Cost separation gives the hull result.

### Four thirds on three tight chains

Partition the cities into three nonempty ordered blocks.
Each nonempty suffix of each block, including the full block, must have cut weight two.
The [three-chain theorem](LegBound.lean) permits real subtour weights and arbitrary support.
Let `I` be the fractional cost inside the blocks and `C` the fractional cost between blocks.
For each symmetric metric and each root, a tour has cost at most

```
(4/3) I + C = (4/3)(I + C) − C/3.
```

The inequality against four thirds is strict if distinct cities have positive distance.
For [a ring of n blocks](LegRing.lean) with `n ≥ 3`, require each positive edge between blocks to join neighbors on the ring.
The [bound](LegCost.lean) then takes the form `(1 + 1/n) I + C`.
For three blocks every pair is adjacent.

#### How the construction connects the blocks

Each block sends [one unit of weight](LegTotals.lean) to each neighbor.
The [suffix equations](LegCuts.lean) give one unit from each city except the last to higher cities in its block.
The [assignment matrix](LegAssignment.lean) uses two more rows for the two neighbors and two columns for the last city.
Each permutation of positive weight gives [connected paths](LegEnds.lean) to the last city.
The [local distribution](LegStates.lean) also selects an edge to the next block.
It preserves the two endpoint distributions and the fractional costs.

Choose a block with minimum expected internal cost.
Open the ring at this block and charge its internal cost twice.
A [flow on endpoint labels](RingStates.lean) selects compatible states along the open ring within this budget.
The [cycle proof](CycleStateLaw.lean) permits one mismatch at the selected block.
A [path inside this block](RetargetPath.lean) connects the two ends of the mismatch.
An extra copy of its edges gives a [connected even graph](RepairRing.lean).
A metric shortcut gives a tour.

There is also [one finite distribution](LegBudget.lean) of connected even spanning multigraphs for all metrics.
Before shortcuts, the expected use of each internal edge is at most `(1 + 1/n) x(e)`.
The bound for every edge between blocks is `x(e)`.
These bounds sum the two orientations. A shortcut can introduce an edge outside the support.

[Jin, Klein and Williamson](https://arxiv.org/abs/2211.04639) prove four thirds for half-integral cycle-cut instances.
The result here assumes tight suffixes and a ring of blocks.
Four blocks can have positive weights between all six pairs, even when the union of two blocks is tight.
The ring argument does not cover that case.

### Two contractions in the tour hull

Fix a cut with shores `U,V`. Contract `V` to one city and sum its incident weights.
Also form the other contraction, which replaces `U` with one city.
Suppose each contracted point belongs to the Hamiltonian tour hull on its own city set.
Write `C` for the fractional cost across the cut, with each edge counted once.
The [contraction theorem](ContractedHulls.lean) gives a tour of cost at most

```
(4/3) c·x − C/3
```

for every symmetric metric and every root.
Thus a strict counterexample must fail one or both hull tests at each cut.
The two smaller points must have exact tour mixtures. A four-thirds cost bound on each smaller instance alone does not suffice for this proof.

#### One distribution for all edge bounds

The [edge theorem](HullBudget.lean) gives a single finite distribution of connected even spanning multigraphs.
It uses the same two hull assumptions and requires no choice of a metric.
For an unordered pair `uv`, the mean number of copies is

- exactly `x(u,v)` across the cut,
- at most `(4/3)x(u,v)` within either shore.

Each graph of positive probability crosses the cut exactly twice, with multiplicity.
The proof first uses the [metric criterion](ParityCharacter.lean) to get upper bounds for every edge.
Each graph must cross at least twice by connectivity and parity.
The cross bounds sum to two, so each graph of positive probability attains two.
Each cross edge must also attain its own bound in the mean.

These counts apply before metric shortcuts.
A second application at a different cut can charge an internal edge twice.
The theorem does not give simultaneous equalities at several cuts.

#### How three choices share the cost

Remove the contracted city from each tour in its mixture.
The [remaining edges](HullShore.lean) connect all cities of the shore.
Their two ends have the required total incidence at each boundary city.
The [proof](ShoreGluing.lean) also permits any connected spanning multigraph with the same endpoint parity.

Use endpoints `a₁,a₂` on the first shore and `b₁,b₂` on the second.
Take three edges across the cut

```
e₁ = a₁b₀,     e₂ = a₂b₁,     e₃ = a₃b₂.
```

The cities `a₃,b₀` can be anywhere on their respective shores.
Split the first graph into an edge subset `R` with odd ends `a₁,a₃` and its complement.
The complement has odd ends `a₂,a₃`.
Split the second graph into `S` with odd ends `b₂,b₀` and its complement with odd ends `b₁,b₀`.
Equal ends cancel in each parity equation.

Each [choice](ShoreTriple.lean) starts with the two full graphs and adds the indicated edges.

| Cross edges | Additional copies on the first shore | Additional copies on the second shore |
|---|---|---|
| `e₁,e₂` | None | `S` |
| `e₂,e₃` | `R` | None |
| `e₁,e₃` | Complement of `R` | Complement of `S` |

All three graphs are connected and even.
Across the three choices, each internal edge occurs four times and each cross edge occurs twice.
A metric shortcut gives a tour.

The [average](ShoreAverage.lean) uses the row and column sums of the cross table.
For the middle edge, use half the cross weights as probabilities.
For each incident endpoint, use its distribution of shore states with the other end free.
At that free end a cheapest edge to the opposite shore costs at most the conditional mean.
Thus each of the three cross edges has mean cost at most `C/2`.
The resulting bound charges `C` for all cross edges and four thirds of the mean internal cost.
No rank or density condition applies to the cross table.

There is a [different bound](PathLawGlue.lean) when each cross weight is at least `3/8` times its row sum times its column sum.
Independent states and the cheaper of two endpoint matchings then permit internal costs up to four thirds on each shore.

#### Four blocks with a tight union

Partition the cities into nonempty ordered blocks `A,B,C,D`.
Assume each nonempty suffix of each block has cut weight two.
If the union of `A,B` also has cut weight two, the [four-block construction](FourChains.lean) gives the bound above.
Here `C` in the cost formula denotes the cross cost between the two pairs of blocks.
All six pairs of blocks can have positive weights.

On each [shore](TwoLegShore.lean) the two blocks have total weight one between them.
Each block supplies a path distribution with one endpoint for the other block and one for the opposite shore.
Couple the two paths by the edge weights between their blocks. The resulting graph has the required two ends.
Its mean internal cost equals the fractional cost of the shore.

### Four thirds on four tight chains

Partition the cities into four nonempty ordered blocks of any sizes.
Suppose each nonempty suffix of each block has cut weight two in the subtour point `x`.
This includes each whole block. The weights can be real.
No pair of blocks needs a tight union.

Let `δ` be the least distance between distinct cities.
For each symmetric metric and each root, [the tour theorem](FourFree.lean) gives a tour of cost at most

```
(4/3) c·x − (2/3) δ.
```

The bound is strict below four thirds if all distances between distinct cities are positive.
The proof can change the point and the pair of blocks for each cost.

For each city below the top of a block, the [suffix equations](ArmOrder.lean) give weight one to higher cities in that block.
[Split each city into two ports](PortSplitWeight.lean) of weight one each.
At a city below the top, reserve one port for the edges to higher cities in the block.
At the top, divide each incident weight equally.
The matrix on the ports is doubly stochastic.

[Choose a permutation](PortHalfRound.lean) of cost at most the mean.
Average it with its transpose and combine the ports at each city.
The result `y` has half-integral weights and the same suffix equations.
Other cut bounds can fail at `y`.

The weights from the first block to the three others sum to two.
At least one of these [three sums](FourLegCuts.lean) is at least one in `y`.
In `x` each sum is at most one.
[Interpolate](FourInterpolate.lean) until a sum equals one.
The two blocks then have a tight union, and the cost has not increased.

[All cuts](FourFeasible.lean) at this point have weight at least two for nonempty proper sets.
Within one block, remove the least city of a set and use its weight to higher cities.
Within a pair, the total weight between its two blocks is one.
For a cut that splits both pairs, use cut submodularity with a tight pair.
[Relabel the blocks](FourChainLabels.lean) and apply the result for two pairs above.
The cut between the pairs costs at least `2δ`, which gives the stated deduction.

### Tight unions or a four-regular quotient

Fix four or more nonempty ordered blocks.
Assume that each nonempty suffix in each block has weight two across its cut.
The [reduction](ChainCore.lean) applies to any real subtour point `x` and any linear cost.
It gives an extreme point `y` of no greater cost.
All tight cuts of `x` stay tight, and each edge of positive weight in `y` had positive weight in `x`.

There are two cases at `y`.

1. Some tight cut separates two groups of full blocks with two or more blocks on each side.
2. All such cuts have weight above two. In this case `y` is half-integral on all edges.
   Each block has two or more cities.
   After contraction, each block has four different neighbors with weight `1/2` to each.
   Each [cut between groups](StrictCuts.lean) with two or more blocks on each side contains six or more quotient edges.
   With five blocks the quotient is the complete graph.

#### Why the second case has this form

The [cut lemma](UnionCuts.lean) reduces feasibility to the suffix equations and the cuts between groups of blocks.
It also requires symmetry, nonnegativity, a zero diagonal and degree two.
Each nonempty subset of a block has cut weight two or more.
If a cut splits one block, add the rest of that block to one side.
Submodularity shows that the cut weight cannot increase.
If this addition covers all cities, the other side was a subset of one block.

Thus strict inequalities on the groups give [uniqueness on the support](UnionRigid.lean) at an extreme point.
Any different solution of the same support, degree and suffix equations would give a nonzero direction.
Small moves in both directions would preserve all the inequalities.
The [permutation construction](PortHalfRound.lean) above gives a half-integral solution of these equations on the support.
It must equal `y`.

For different blocks `i,j`, the weight of the cut of their union is four minus twice the weight between them.
Hence the [weight between blocks](StrictBundles.lean) is zero or one half.
Each block sends weight two in total, so it has four neighbors.
Each quotient cut has even size by the degree sum.
A strict cut has more than four edges, so it has six or more.

At each city, separate the higher neighbors of its block from all other neighbors.
Each of the two groups has an integer sum.
If it contains one edge of weight one half, it contains two or more.
The [rank bound](SlotRank.lean) gives the opposite inequality.
The map from weights on those edges to sums in the groups that use them is injective by uniqueness.
The number of edges thus cannot exceed the number of groups that use them.
Each edge contributes to two groups, so each such [group](HalfSlots.lean) has exactly two of these edges.

At the top all edges belong to one group of total weight two.
They cannot all have weight one half or zero.
An edge of weight one or more must stay in the block.
This excludes a block of one city.

The strict case applies at the selected extreme point.
Strict cuts at the initial point can become tight there.
The reduction alone gives no tour for an arbitrary four-regular quotient.

#### A tight suffix can have one external edge

In the strict case a block has four external edges of weight one half.
The [exterior weights](PortPathPrice.lean) sum to one at the bottom city and one on the other cities together.
Thus two of the four edges meet the bottom city. The four edges can meet at most three cities.
A proper suffix excludes the bottom city. It can have zero, one or two external edges.

The [example on 20 cities](OddChainSuffix.lean) has one such edge.
Use five blocks with indices modulo five. Order the four cities of block `i` as `aᵢ,bᵢ,cᵢ,dᵢ`.
Use the weights in the table and zero on all other pairs.

| Undirected edges | Weight |
| --- | ---: |
| `aᵢ bᵢ`, `aᵢ dᵢ` | 1/2 |
| `bᵢ cᵢ`, `cᵢ dᵢ` | 1 |
| `aᵢ aᵢ₊₂`, `bᵢ dᵢ₊₁` | 1/2 |

Each suffix cut has weight two. Each group cut with two or more blocks on each side has weight three.
The quotient is the complete graph on five labels.
The suffix `{cᵢ,dᵢ}` has just one external edge, `bᵢ₋₁ dᵢ`.
The two internal edges of its cut have weights one and one half.

**Extremality.** Keep the zeros and the suffix equations.
The two edges from `aᵢ` to higher cities have total weight one.
The higher neighbor equations at `bᵢ,cᵢ` fix the two unit edges.
The degree equations give total weight one on the two external contacts at `aᵢ`.
They also give total weight one on the other two external contacts.

Each of these two systems is a cycle of length five.
Successive weights sum to one, so all external weights equal one half.
The degree equations now fix the other weights.
Thus the [extreme point on the same face](SupportExtreme.lean) equals this point.

This refutes the assertion that each proper suffix has an even number of external contacts.
The example alone gives no obstruction to a split cover or to its extension through a block.

#### Two paths for each block

Each block has two or more cities. All suffix cuts are tight.
Write each edge of weight one as two copies of weight one half.

The bottom city has two external contacts.
The other cities have two in total. These form the upper pair.
They can occur at the same city.

**Internal copies.** The [two paths](TwoLegPaths.lean) start at the bottom.
Each path ends at the city of one upper contact.
The two paths partition the internal copies.

The leg assignment gives a permutation with the first endpoint.
Subtract its steps from the copies.
The residual rows have sum one below the top.
Their column sums give the second endpoint.
The second assignment uses all the residual copies.

**Allocation.** A list of `3q` rows uses each upper contact at most `2q` times.
In `2q` or more rows, the total on this pair is odd.
The [allocation](PathSlots.lean) preserves the parity of the contacts at their cities, with the bottom as the common start.

| Odd contacts in a row | Internal edges |
| --- | --- |
| One | Use the path to that contact. |
| Two | Use the two paths. |
| Zero | Use one path and a subset of a second path to make each internal degree even. |

First, assign a path to each odd contact.
The last row type can use two free slots, even two slots on the same path.
At most `q` rows have an even total. Thus the demand is at most `3q + q` slots.

Each path has `2q` slots.
A parity correction uses only edges of its own slot.
If the two slots use the same edge, count two uses.

**Cuts and degrees.** For a connected even list with edge loads at most `4q x`,
[each tight cut](TightWalkLoads.lean) has at most `8q` crossings.
Each row has two or more. Only `q` more pairs are available.
At most `q` rows can have four or more crossings.

This applies to each tight suffix and each singleton. The rows can differ from cut to cut.
A tight set of `s` cities has at most `8q(s − 1)` internal incidences.
In the four-city example, the six internal copies allow at most `12q` undirected uses in total.

#### Lift a split cover through all blocks

Let `x` be half-integral and subtour feasible. Each block has two or more cities and tight suffix cuts.
Use one port for the bottom city and one for the other cities of each block.
The [external copies](ChainRotation.lean) give degree two at each port.
Orient the cycles. The successor permutation `R` satisfies

```
2 portWeight(p,s) = [R(p) = s] + [R(s) = p].
```

**Theorem.** Each [split cover](LineCore.lean) of `R` with `3q` members gives
[a list of 3q walks](ChainSplitLift.lean) on the cities of the blocks.
Their total use of each edge `e` is at most `4q x(e)` before shortcuts.
The result holds for each orientation, including blocks of two cities.
For positive `q`, the same list gives [equal weights on 3q tours](WalkBudgetTours.lean) for all symmetric metrics.

**Proof.** Keep the quotient edges of each row at their actual cities.
Even quotient degree gives the same parity on the lower and upper pairs.
Thus the split cover gives the odd quota for the upper pair.
Use the two paths in each block as above.

The [degree proof](ChainWalks.lean) adds the endpoints of the internal paths modulo two.
Each odd upper contact cancels at its city and adds one at the bottom.
The parity at the bottom equals the parity of the quotient degree.
Each row connects each block, and the quotient connects the blocks.

Add the edge bounds for all copies of the same edge.
Each copy has at most `2q` uses, and the number of copies of `e` is `2x(e)`.
This uses no lower bound on the number of external contacts on a suffix.

**Triangle ports.** If all cycles of `R` have length three, the [perfect matching construction](RationalSplitCover.lean)
supplies a cover at some positive scale.
Thus [the tour bound](ChainGap.lean) holds for these chains.
The upper contacts can occur at different cities.

**Check on the 20-city point.** Three quotient cycles give a [split cover and three tours](OddSuffixWalks.lean).
Close each sequence at its first label.
The cycles are `0 1 3 4 2`, `0 1 4 2 3` and `0 2 1 4 3`.

In each block write `P = a b c d` and `Q = a d c b`.
An odd contact at `d` alone uses `P`. An odd contact at `b` alone uses `Q`.
There are three rows across the five blocks with no upper contact.
The table gives one valid allocation for these rows.

| Block | Row, from one | Internal edges in this row | Crossings of the cut of `{c,d}` |
| ---: | ---: | --- | ---: |
| 0 | 3 | Two copies of `P` | 2 |
| 2 | 1 | `P` and `ad` | 2 |
| 4 | 2 | Two copies of `Q` | 4 |

The [local counts](OddSuffixWalks.lean) give two crossings in all other rows for this suffix.
The three walks use `12, 9, 10, 9, 12` internal edges in blocks zero to four.
In each block the counts on `ab, ad, bc, cd` are at most `2, 2, 4, 4`.
This allocation shows that an even total on the upper pair does not force four crossings of the suffix.

#### Odd cycles at a strict extreme point

Use four or more blocks. Consider an extreme point where each cut between groups of two or more blocks has weight above two.
The [simple quotient](ChainCore.lean) has four edges at each label and six or more across each such cut.
The [new restriction](OddChainCore.lean) is that each cycle on the ports has odd length.

**Proof.** Two opposite arcs on the same two ports would give parallel edges in the quotient.
On a longer even cycle, change consecutive edge weights by +1, −1, +1, −1 and repeat.
This signed change preserves symmetry, all zero entries and the port sums.
No tight cut separates two groups of two or more blocks each.
Thus the change contradicts [uniqueness of the signed port table](PortRigid.lean).

**Consequence for real points.** Consider a metric that gives a strict gap above four thirds on the initial point.
Select a minimum extreme point on its face.
The [gap theorem](ChainGap.lean) gives the alternatives below.

- The selected point has a tight union with two or more blocks on each side.
- Its port permutation has only odd cycles and has no split cover of positive size.

In the second alternative, keep the same permutation.
Replace each block with a rail of the same length `n`.
For all sufficiently large `n`, the [rail test](SplitMetric.lean) gives a metric with a strict gap.
Each [rail point](RailOdd.lean) is half-integral and extreme. The metric can change with `n`.

The first alternative and the existence of split covers for general odd port cycles remain open.
The lift is independent of the marked law and its rank bound.

#### Matchings on the port cycles

The [matching construction](CapDeletion.lean) applies to all cycles of length three or more.
Each cycle edge must join different labels.
Each nonempty proper label cut must have four or more edges.

Make a cubic graph on the ports. Add a rail between the two ports of each label.
Select a perfect matching. Delete only its cycle edges.
Put the remaining cycle edges in a set `F`. Contract the rails.

- A matched rail leaves two edges at each of its ports.
- Each other rail leaves one edge at each port.
- Thus `F` has degree two or four at each label.
  The two port counts of the label are equal.

For signed prices on the cycle edges, the [fractional matching at one third](ThirdsPoint.lean) gives a useful mean.
Some matching leaves at most two thirds of the total price.
The set `F` can have more than one component.

**Price test.** For each nonnegative price vector, require a connected choice of `F` that meets this price bound.
Then one list of `3q` connected choices uses each edge at most `2q` times.

At one port, the sum of the two edge counts is at most `4q`.
Each row uses one or two of these edges.
Thus at most `q` rows use the two edges.
This gives the odd quota and hence a split cover.
The test uses only the prices of cycle edges.

**A cut restriction.** If a retained set is disconnected, color one component differently from the others.
The [cut calculation](CapSeparation.lean) gives three restrictions.

- No two consecutive cycle edges cross the cut. Each port keeps one or two edges.
- Each odd cycle contains a label with all four neighbors on the same side of the cut as that label.
  If no rail on this cycle were in the matching, the matched pairs would cover an odd number of ports.
- A cycle of length `L` contributes at most `2 floor(L/4)` cut edges.
  The number of changes is even, and each change needs two distinct ports.

In the strict alternative of [the gap theorem](ChainGap.lean), six or more edges must cross this cut.
Each side has two or more labels because each label has a retained neighbor.
Thus a strict gap needs one cut with all three properties and six or more edges.

**A sufficient bound.** Use four or more blocks, each with two or more cities.
Let the half-integral point have tight suffix cuts.
Require six or more edges across each quotient cut with two or more labels on each side.
If the cycle lengths satisfy `Σ floor(L/4) ≤ 2`, all the retained sets are connected.

The [tour theorem](ChainGap.lean) gives one list of walks with load at most `4q x` before shortcuts.
It gives a tour mixture for all metrics.
For example, the test permits two cycles of length five or seven, or one cycle of length eleven.
The number of triangles has no limit.

The retained sets give [tour mixtures with the exact triple mean](SplitTours.md#a-second-result-for-short-caps) on equal paths of length at least two.
At minimum cut four, a sum of at most one also suffices if each cap has length at least three.

**Limit of arbitrary matching choice.** The [eight-label example](CapChoice.lean) has port cycles of lengths five and eleven.
Their label sequences are `(4,7,0,3,1)` and `(3,6,5,0,2,1,7,6,4,5,2)`.
It has six or more edges across each cut with two or more labels on each side.
One matching deletes all six edges of the cut at `{0,2,3}`.

Thus the length bound above is sharp for connectivity of all choices.
On the same graph, three other choices are connected and use each edge two times in total.
The example refutes automatic connectivity and has a split cover.

#### Repair a matching by cycle changes

The [repair](CapRepair.lean) puts no upper bound on the number or length of the cycles.
Use the same cubic graph on ports. Select a union `K` of full port cycles.
For each retained set `F`, use `X = F △ K`.
At a port on a selected cycle, the new degree is two minus the initial degree.

This change keeps the parity at each port.
Two copies of a connector edge also keep these parities.
Each matching of positive mass in the fractional decomposition removes one edge from each triangle.
The maximum loss is one edge, and the mean loss is one edge.

**Partition test.** Use each set `F` from a matching that removes one edge from each triangle.
Put the ends of each edge of `X` in the same part.
For each such partition with `m` parts, require `4(m − 1)` or more edges of `K ∩ F` between parts.
Then a list of connected rows gives a split cover.

Give the initial rows prices `u` and the new rows nonnegative prices `w`.
Use the [matching price theorem](CapDeletion.lean) with the price `u − w/2` on `K` and `u + w` elsewhere.
The [partition bound](JointFee.lean) gives a connector of price at most `w(K ∩ F)/4`.
Use two copies of its edges. The total price of the two rows is at most

```text
u(F) + w(F ∖ K) + w(K ∖ F) + w(K ∩ F)/2
= w(K) + (u − w/2)(F ∩ K) + (u + w)(F ∖ K)
≤ (2/3) (u(E) + w(E)).
```

Here `E` is the set of all cycle edges.
The [integer load theorem](IntegralLoads.lean) controls the two lists at the same time.
The initial list gives the odd quotas. The new list gives connectivity and the edge bounds.

**Cut test.** Keep the triangles and change all other cycles.
A label is exposed if the two neighbors of one port are on the other side of the cut.
[Assign nonnegative integer charges](CapTriangleCuts.lean) to the labels with total at most eight.
Test each nonempty proper side of a cut with these two properties.

- No triangle crosses the cut.
- Each triangle has at most one exposed label.

The cut size plus the sum of the charges on that side must be eight or more.

A cut with no edge in `X` keeps the two remaining edges of each triangle on one side.
Each edge across the cut belongs to `K ∩ F`.
An exposed label thus had two edges of `F` at each port.
Two such labels on one triangle would keep all three edges.
Thus the test applies to the cut.

Add the inequalities for the parts of a partition with `m ≥ 2`.
The [count](PartitionCharge.lean) gives `8m ≤ 2e + 8` for the number `e` of edges between parts.

**When each label belongs to a triangle.** Let each cut with two or more labels on each side have size six or more.
It suffices to [test triangle unions](CapTriangleShores.lean) with four or more labels on each side.

A smaller side that keeps the triangles together has three labels.
Its six or more cut edges must use the two other edges at each of the three labels.
All three labels are exposed. Thus the cut has an edge of `X`.

**Example with unbounded lengths and counts.** Let `s = ab`, with odd integers `a, b ≥ 5`.
Use a ring of `s` triangles. Number the three labels at each position from one to three.

Connect labels of the same number by steps around the ring.
Use step one for the first number, two for the second and `a` for the third.
This gives two cycles of length `s` and `a` cycles of length `b` in addition to the triangles.

A cut of size below six can divide at most two cycles, with triangles included in this count.
If it divides one triangle, one cycle of length `s` is constant.
This fixes the value on all other triangles.
Only one label can have a different value. Changes in two numbers would divide two more cycles.

If the cut divides two triangles, the two cycles of length `s` must each be constant.
They agree at all other triangles.
A difference on the third number then divides `b` or more triangles, a contradiction.

For a union of triangles, each of the two cycles of length `s` contributes two or more cut edges.
One triangle has a cut of size six.

Let each side contain two or more triangles.
If step one contributes only two, the union is an interval and step two contributes four.
Thus the two cycles together contribute six or more.

If step `a` contributes zero, the values repeat with period `a`. Thus step one contributes `2b` or more.
Thus a cut between these larger sides has eight or more edges. Zero charges suffice.

The [lift to tight chains](ChainGap.lean) gives the edge bounds before shortcuts and a tour mixture for all symmetric metrics.
A strict counterexample from the reduction above cannot satisfy the cut test.
The existence of a split cover for general port cycles remains open.

### Five chains with no tight pair at an extreme point

Consider an extreme subtour point on five nonempty ordered blocks with tight suffix cuts.
Suppose no two blocks have a tight union.
The [five-block theorem](PentagonExtreme.lean) gives a tour from any root for each symmetric metric.
Write `I` for the cost of all edges internal to blocks in `x`.
The bound is

```
cost(tour) ≤ c·x + I/3.
```

One side of each proper group cut has two blocks.
Thus the [four-regular case](#tight-unions-or-a-four-regular-quotient) applies.
All five blocks have two or more cities.
Each pair of blocks has one edge of weight one half.
The proof also works directly at a half-integral point with these block sizes and pair totals.

#### How the price at a port works

Use two ports for a block. The first is its least city.
The second represents all other cities of that block.
Each port sends weight one to the other blocks.
For each possible second endpoint, [choose a path](PortPathPrice.lean) to the least city.
Its price is at most the conditional mean for that endpoint.
The mean price is at most the internal cost of the block.

Let `mᵢ` be the [least price](PortFloor.lean) in block `i` for the second port.
For each edge between blocks, add the two endpoint prices to the cost.
Use zero for the first port. Deduct `mᵢ` at each second port.
For each positive pair of ports, [keep the least cost](PortCompression.lean) of this form.
Denote the resulting cost table by `D` and the port weights by `b`.
The [price inequalities](LegPortReduction.lean) are

```
D·b + Σᵢ mᵢ ≤ c·x,     Σᵢ mᵢ ≤ I.
```

A connected even graph on the blocks uses a port at each end of each edge.
[Attach the paths](PortLift.lean) from the second ports to the least cities.
If a block has no such incidence, use two copies of a cheapest path in that block.
For `kᵢ` incidences at the second port, the charge above the graph cost at prices `D` is

```
Σᵢ mᵢ (kᵢ + 2 · 1[kᵢ = 0]).
```

This construction applies to all block counts when each block has two or more cities.

#### Average on five blocks

The two ports in each block have [two neighbors each](PentagonPorts.lean).
Consider the [twelve undirected cycles](PentagonCycles.lean) on all five blocks.
Each edge occurs six times.
Each block has each of the six possible pairs of neighbors in two cycles.
Thus the mean of `kᵢ` is one, and `kᵢ = 0` in two cycles.
The [mean bound](PentagonMean.lean) is `D·b + (4/3)Σᵢ mᵢ ≤ c·x + I/3`.

A strict failure at real weights would give an extreme point with a tight pair.
For a tight pair, the three weights between the other three blocks sum to two.
At half-integral weights, [one of these three weights must equal one](FivePairs.lean).
This gives a second disjoint tight pair.

### Three blocks with one prescribed endpoint law

[Three blocks](TriangleGluing.lean) can share a tour bound even when two blocks have no prescribed order for their ends.
Use a symmetric metric and three nonempty blocks `A, B, C`.
Each block has a finite probability distribution on connected spanning multigraphs with two marked ends.
Only the ends have odd degree. If the ends coincide, all degrees are even.

Let `X, Y, Z` give nonnegative weights on the edges of `AC, AB, BC`, respectively.
Each table has total weight one.

- At each city in `A` or `B`, the expected number of ends equals the total incident weight in the two tables.
- In `C`, the first end has the column distribution of `X`. The second has that of `Z`.

Then a tour costs at most four thirds of the sum of the three expected internal costs and the three table costs.
This conclusion gives a cost bound. It does not prescribe the edge frequencies of the tour.

#### Three graphs for each choice of ends

[The parity lemma](TripleParityJoin.lean) takes two connected graphs `H, G` on one block.
Specify three even sets of vertices. Each vertex must occur in zero or two sets.
One set must be the odd vertices of `H`.
Use `H` for that set.
Take the symmetric difference of the second set and the odd vertices of `G`.
Select edges of `H` with this odd set. Add them to one copy of `G`.
Add the remaining edges of `H` to a second copy of `G`.
The total cost equals twice the sum of the costs of `H` and `G`.

[Four choices of cross edges](TriangleCrossEdges.lean) supply these sets to [three connected graphs](TriangleTemplate.lean).
In each block the internal parity cancels the external parity.
A shortcut of the cheapest graph gives a tour.

#### Prices for the two blocks without a prescribed order

For a city `u` in `A`, let `a(u)` and `b(u)` be the cheapest links to `C` and `B`.
Let `m` be the least cost of a state of positive probability in `A`.
Let `d` be the cheapest link between `A` and `B`.
For a state of cost `P` with ends `u,w`, the two available prices at `u` are

```
2P + b(w),     P + m + d + a(w) − a(u).
```

Take the least such price `φ(u)` over states of positive probability at `u`.
Set `ψ(u) = max(φ(u) − m − d, m + d − b(u))`.
The four comparisons give `ψ(u) + ψ(w) ≤ 2P` for every state of positive probability.
[The price bound](SidePrice.lean) follows by expectation.
The constants cancel because `X` and `Y` have equal total weight.
The mean price under the row weights of `X` is at most twice the expected internal cost plus the cost of `Y`.
Apply the same argument to `B`.
[Average the three-graph bound](TriangleAverage.lean) at the designated ends of `C` to obtain the result.

#### Five chains with two disjoint tight pairs

Suppose five ordered blocks have tight suffix cuts.
Assume that two disjoint pairs have tight unions.
[Group each pair](FiveChainTriangle.lean) into one block.
The remaining chain supplies the two designated ends.
[The three cross tables](BlockTriangle.lean) each have total weight one.
Thus [four thirds holds](FiveChainLabels.lean) for arbitrary real subtour weights in this case.
For half-integral weights, a single tight pair suffices because it forces a second disjoint pair.

### Four thirds for five half-integral chains

[The five-chain theorem](FiveChainHalf.lean) applies to five nonempty ordered blocks of arbitrary sizes.
Every suffix in each block must have cut weight two in a half-integral subtour point `x`.
For every symmetric metric, a tour costs at most `(4/3)c·x`.
The theorem allows singleton blocks. It does not require an extreme point.

#### What a failure would require for real weights

A strict failure gives an extreme point `y` on the support of `x` with a tight pair.
The proof above rules out two disjoint tight pairs.
[Two pairs with one block in common](FiveUnique.lean) would give a tight union of three blocks by submodularity.
Its complement would then be a disjoint tight pair.
Thus only the pair and its complement can be tight among unions with at least two blocks on each side.

Suppose all positive edges between the two blocks meet a single city `a`.
Their weights sum to one.
At `a`, [split off these edges](StarRounding.lean) in place of the edges to higher cities in its own block.
If the latter group exists, its weight is also one.
The two groups then account for the full degree at `a`.
The half-integral matrix from the permutation construction preserves both sums because it preserves every zero entry.
It therefore preserves the tight pair as well as the suffix equations.

[Uniqueness on the support](UnionRigid.lean) applies because these equations also preserve all tight unions.
Thus `y` itself is half-integral, which forces a second disjoint tight pair.
Consequently a failure requires at least two distinct endpoints on **each** side of the unique tight pair.

#### Why half-integrality suffices

If `x` has a tight pair, the three-block proof applies.
Otherwise each pair of blocks has total weight one half by the [five-block count](StrictBundles.lean).
Half-integrality leaves exactly one positive edge between each pair.
No extreme point on that support can meet the endpoint requirement.

### Port compression preserves denominators

Let `x` be an extreme subtour point on `k` nonempty chains with all suffix cuts tight.
Give the first city of each chain one port and all remaining cities a second port.
Let `p` count the occupied ports. A singleton contributes one, so `p ≤ 2k`.
For each pair of ports in different chains, add the weights between them to obtain the port table `b`.
Use zero inside each chain.

Select `t` unions of blocks that cover all tight unions with two or more blocks on each side, up to complements.
The following bounds hold for arbitrary chain lengths.

- [Rigidity](PortRigid.lean) holds on the ports. The zero entries, row sums and tight union equations fix `b` among symmetric signed tables.
- [Each occupied pair of ports](ExternalCount.lean) represents only one positive external edge. Its weight equals the port entry.
- There are [at most `p + t` external edges](PortRank.lean). Each undirected edge contributes one variable. The row sums and selected cut sums give at most `p + t` independent equations.
- For each positive integer `q`, the entries of `q·x` are integers if and only if the entries of `q·b` are integers. This includes all edges inside the chains.

#### Why the compression is exact at an extreme point

[Lift a signed port table](PortChange.lean) to external edges in proportion to their original weights.
The row sum at the first city stays fixed. The exterior weights on the whole chain still sum to two.
[Change the internal assignment](LegChange.lean) to match the new exterior weights.
For each possible second end, select one permutation from the original support and give it the new weight.
All the degree and suffix equations still hold.
The resulting matrix also preserves all tight block unions.
[Uniqueness on the support](UnionRigid.lean) gives the original matrix.

A transfer between two distinct edges with the same ports would preserve the port table.
The same argument excludes this transfer.
Thus a common denominator of the port entries applies to all external edges.
The permutation construction uses only sums of the new endpoint weights and integer constants.
The same denominator therefore applies to the internal edges.

#### A single tight pair and its complement

Suppose one pair is tight and all tight unions with two or more blocks on each side are this pair or its complement.
There is no bound on the number of blocks.
[Two half-integral tables](BundleDenominator.lean) then give `x` as their mean or as a mixture with weights one third and two thirds.
They preserve the zero entries, degrees and tight suffixes. They need not satisfy all subtour cuts.

To obtain the tables, use opposite objectives on the edges of the pair.
The two masses between the blocks bracket one and belong to `{0, 1/2, 1, 3/2, 2}`.
Interpolation to one preserves the tight split, so it gives `x` by rigidity.
The whole table has a common denominator of four or six.

For [five tight chains](FiveChainHalf.lean), a strict failure at real weights would persist at such an extreme point.
It would have at most eleven external edges, because `p ≤ 10` and `t = 1`.
These restrictions do not supply the missing tour.

### A reduction by disjoint pairs

Partition the cities into `n ≥ 2` pairs. Call the edge in pair `i` its rung.
Let `rᵢ` be its cost and `λᵢ` its subtour weight.
For each other pair `j`, compare the two total weights from the ends of `i` to `j`.
Write `βᵢ` for half the sum of the absolute differences.

The [quotient distance](PairTransportBound.lean) between two pairs is half the cheaper of the two perfect matching costs.
This distance is a metric. Let `X` sum the weights between each two distinct pairs, with zero diagonal.
The [cut reduction](PairCutReduction.lean) gives one smaller subtour point `z` for all metrics.
It can differ from `X` when some rung weights are below one.
For the quotient distance `d`,

```
d·z ≤ d·X ≤ c·x − Σᵢ (λᵢ − βᵢ) rᵢ.
```

Start a quotient tour at a cheapest rung. The [two-state program](PairMeanDP.lean) selects the order of the two cities in each pair.
The resulting tour costs at most the quotient tour cost plus `Σᵢ rᵢ + minᵢ rᵢ`.
Thus a four-thirds tour for `d,z` [gives four thirds](PairContractionStep.lean) for `c,x` if

```
Σᵢ (4λᵢ − 3 − 4βᵢ) rᵢ ≥ 3 minᵢ rᵢ.
```

It suffices that `4λᵢ ≥ 3 + 4βᵢ + 3/n` for every pair.
In particular, unit rungs and equal totals from the two ends of each pair suffice for `n ≥ 3`.
Then `X` itself is a subtour point.
The proof requires a four-thirds tour on the smaller instance. It gives no such tour for an arbitrary quotient.

#### A matching that leaves at least one city single

For a [partial matching](PairPartial.lean), count each single city as one block in each sum for `βᵢ`.
Replace each such city with [two copies](PairPadding.lean) at distance zero.
They share the external weights equally and have a unit rung.
A cut that separates the copies costs at least two by symmetry. All other cuts keep their weights.
The minimum rung cost is now zero. A shortcut removes the copies after the lift.

The sufficient condition becomes `Σᵢ (4λᵢ − 3 − 4βᵢ) rᵢ ≥ 0` on the actual pairs.
For one pair `u,v`, it suffices that

```
x(u,v) ≥ 3/4 + (1/2) Σ_{w ≠ u,v} |x(u,w) − x(v,w)|.
```

This step assumes four thirds for the smaller size.
Thus every edge of a smallest counterexample must satisfy the opposite strict inequality.

### Integral repairs on a fixed list of states

Give each copy of an even subset its own position in a list `S₁,…,Sₙ`.
Let `u(e)` count the positions that contain edge `e`.
The integral budget `b(e)` counts all permitted uses of an edge across the list.
For a set `P` of edges, put `rᵢ(P) = k(Sᵢ,P) − 1`.

The [integral test](RepairTours.lean) for connected repairs on this list is

```
u(e) ≤ b(e)                                           for each e,
Σᵢ rᵢ(P) ≤ Σ_{e in P} floor((b(e) − u(e))/2)          for each P.
```

With a budget of two, a repair must use an edge with `u(e) = 0`.
The test gives one connected even graph for each position.
A shortcut gives one fixed tour for each graph, with the total cost bound for all symmetric metrics.

#### Why a factor of two suffices

The [fractional test](RepairTwice.lean) on the same list has no floor.
If all residual capacities are even, the two tests agree.
For odd residual capacities, use two copies of the list. Double the budgets.
The ranks and the capacities double. The new residual capacities are even.
Thus the fractional test gives `2n` tours for the doubled budgets.

The factor of two can be necessary for the specified states.
Use one empty state on two vertices with two parallel edges of budget one each.
A fractional repair can select each edge with probability one half.
Each edge has insufficient capacity for a direct repair.
The doubled list uses two copies of the first edge in one state and two copies of the second edge in the other.

This example applies only to the specified parity.

#### How to assign one edge

The [integer completion theorem](RepairLaw.lean) permits different graphs for the states.
Let `a(e)` be the integral number of permitted repairs on edge `e`.
A set `P` is tight when the total rank on `P` equals `Σ_{e in P} a(e)`.

Each [rank function](RepairRank.lean) is supermodular.
Thus the intersection of two tight sets is tight.
For an edge `e` of positive capacity, use the [smallest tight set](RepairSpend.lean) that contains it.
Deletion of `e` from this set must decrease the rank of some state.
Supermodularity gives the same strict decrease for this state on all tight sets that contain `e`.

Make the edge free in this state. Decrease its capacity by one.
If no tight set contains the edge, use an arbitrary state.
The integral slack preserves the rank inequalities in each case.
[Induction on total capacity](RepairPack.lean) gives the repairs.

The test uses a fixed list of parity states.
It does not give integral turns or a decomposition of a specified edge table into tours.

### Lower and upper limits on minimum repairs

Each state has a fixed set of free edges. The graphs can differ, with one common set of edge names.
Write `r(P)` for the sum of the repair ranks of the states on `P`.
Thus `r(E)` is the minimum total number of repairs for the full edge set `E`.

For each edge `e`, specify an integer interval `0 ≤ b(e) ≤ u(e)` for its number of uses.
Each state must use the minimum number of repairs.
The [interval theorem](RepairInterval.lean) gives an exact test for simultaneous repairs.

```
r(P) ≤ u(P)                     for each P ⊆ E
r(P) + b(E ∖ P) ≤ r(E)          for each P ⊆ E
```

Necessity follows by counting repairs in the two parts of the edge set.
For sufficiency, select [integer capacities](CapacityInterval.lean) `x` between the limits.
Minimize their sum subject to `r(P) ≤ x(P)` for each set.

If `x(e) > b(e)`, some tight set contains `e`. If no tight set contains `e`, its capacity can decrease by one.
Supermodularity makes the union `A` of the tight sets tight.
All capacities in its complement are at their lower limits. Thus

```
r(E) ≤ x(E) = r(A) + b(E ∖ A) ≤ r(E).
```

The upper limit theorem gives repairs with capacities `x`.
At equality, each state uses a minimum number of repairs.
The states use the full capacity of each edge. Thus the repairs meet the lower limits.

## Bipartite graphs and boundary laws

### Substitution at all vertices

A region can have more than four ports. The [substitution theorem](JoinClosure.lean) uses the same number `k ≥ 1` of port labels at each vertex.
Each vertex can have a different internal graph and a different port map.

Start with a connected multigraph and a nonnegative budget for each edge.
The metric bound gives a tour for each symmetric metric. Its cost is at most the total budget cost.
Replace each vertex with a nonempty region. Each base edge joins two specified ports.
Some edges can use the same port.

Each region has its own budget for internal edges.
For each even subset of the port labels and each metric, the region must have a connected graph with two properties.

- The odd vertices are the cities with an odd number of selected labels.
- The cost is at most the internal budget cost.

The [local graphs](JoinLift.lean) can use copies of an edge.
If all regions satisfy this condition, the metric bound on the base graph is equivalent to the bound on the expanded graph.
For the other implication, set each internal distance to zero.
[Project the tour](DirectedProjection.lean) and use metric shortcuts.

#### Why the forward implication uses the parity test

The distance between the two ends of each external edge gives a price on the base graph.
The triangle inequality is optional for these prices. Parallel edges can have different prices.

Apply the [price bound](ParityCharacter.lean) to get a connected even graph of external edge copies.
Use the base port of each copy. At each vertex, count the incidences at each port modulo two.
The [set of odd ports](JoinIncidence.lean) has even size. It can be empty.

Select a local graph for this set in each region. Each internal odd degree cancels an external odd degree.
Each region is connected, and the external copies connect the regions.
An Euler walk and metric shortcuts give the [required tour](JoinSubstitution.lean).
This construction uses no specified law for the external crossings.

#### Complete bipartite regions

Give a region `k` ports and `h` centers, where `1 ≤ h ≤ k`.
Use all edges from a center to a port.
The local budget `2/h` on each edge suffices for all even sets of odd ports.

For each port, add its costs to the centers.
[Divide the specified odd ports into two sets of equal size](PortCycle.lean).
Make the set with higher total cost the leaves.
Connect each leaf to a different port of the other set.
Connect all the ports that are not leaves in one cycle.
This cycle can be a loop or a pair of parallel edges.

The port graph has `k` edges. The leaves have degree one and their partners have degree three.
The other ports have degree two. Thus the sum of port costs with these degrees is at most two times the sum of port costs.

[Subdivide each edge](PortCenters.lean) with a center. Use all centers.
A cyclic shift of the center labels preserves this condition.
In the list of `h` shifts, each end of each edge uses each center one time.
Thus the minimum cost is at most `2/h` times the sum of all internal edge costs.

For `k ≥ 2` and `h = k − 1`, give the base edges and all internal edges weight `2/k`.
For each factor `ρ ≥ k/(k − 1)`, the budget `ρ(2/k)` covers the local requirement.
The [equivalence](BipartiteExpansion.lean) thus includes four thirds for all `k ≥ 4`.
The bound on general base graphs remains open.

### A single positive edge weight on a bipartite graph

[Carr and Vempala, Section 3.1](https://digital.library.unt.edu/ark:/67531/metadc725045/m2/1/high_res_d/7891.pdf#page=8)
use integral scaling to obtain a regular multigraph with edge connectivity equal to its degree.
The construction below also gives simplicity and a bipartition at the same denominator.

Select a positive integer `h` and a real factor `ρ`.
The [fixed denominator theorem](UniformBound.lean) gives an equivalence between these two metric tour bounds.

1. The factor `ρ` holds for each subtour point `x` with integral `h x`.
2. The factor `ρ` holds for each subtour point with bipartite support and entries in `{0, 1/h}`.

The base point can have entries larger than `1/h`.
The second class has a simple support graph.
Each vertex has degree `2h`. The minimum cut size is `2h`.

For `h = 2`, this gives the half-integral problem on simple four-regular bipartite graphs.
The general construction uses `14 n` cities in this case.
A [second construction](BipartiteWalks.md) uses `8 n` cities and preserves all walk counts `3q` at the four-thirds budget.
It gives a simple bipartite graph on 360 vertices where three walks fail and six suffice.
The equivalence leaves the four-thirds bound on this class to prove.

#### The construction

An [integral scale](GraphRepresentation.lean) gives a multigraph with `h x(i,j)` copies of each edge.
Set `k = 2h`. The degree and the minimum [cut size](GraphBoundary.lean) are `k`.

Use a [balanced orientation](BalancedRegular.lean).
Replace each city by [two vertices](RegularTwins.lean).
One has the tails of the outgoing edges. The other has the heads of the incoming edges.
Connect the two by `h` parallel edges.
The two types of vertices give the colors of a bipartite graph.

For a specified cut, use the cut labels on the tail vertices.
If they give a nonconstant cut, use the base cut bound.
Each base edge that crosses the cut has a path of length two between the tail vertices.
The path uses the external edge and one of the parallel edges at its head.
The paths can use different copies because each city has `h` incoming edges.
If all tail vertices have one label, a head vertex with the other label has `k` edges across the cut.

Next replace each vertex by a complete bipartite graph with `k` ports and `k − 1` centers.
[Give each external incidence a different port](JoinExpandedGraph.lean) at that vertex.
The [degree equation and cut bound](RegularRegion.lean) in one region imply the [global cut bound](JoinExpandedCut.lean).
The new graph is [simple](ExpansionSimple.lean).
Each port has the color of the vertex that it replaces.
Each center has the other color.

Give each edge weight `1/h`.
The [scaled graph](RegularGraphPoint.lean) gives a [bipartite subtour point](ColoredExpansion.lean).
The [full construction](UniformLift.lean) has `2(4h − 1)n` cities.

#### Objective and projection

For each symmetric base cost with zero diagonal, use the cost between the base cities of the two endpoints.
All edges in a base city have zero cost.
The two objectives are equal.
The triangle inequality is optional for this identity.

For metric costs, project a tour to the base cities and take shortcuts.
The new tour visits each base city one time and costs no more than the expanded tour.
For the other implication, the second class is a subset of the first.

The [second theorem](UniformBound.lean) removes the fixed denominator.
For each natural number `b`, it suffices to prove the bound for the second class for all `h > b`.
A linear objective has an [extreme minimizer on the base face](SupportExtreme.lean).
Each such point has a [positive integral denominator](SubtourDenominator.lean).
Select a multiple of that denominator larger than `b`.
This argument uses unbounded denominators.

#### An exact bound from approximate path costs

At the same denominator, [open paths on square orders](EqualPaths.md) give another equivalent test.
For each `q ≥ 2` select a positive multiple `p` of `q` before the graph and metric.
Use `p²` cities and integer distances from `1` to `p+1` between distinct cities.
The goal is `p` disjoint paths of `p` cities each at total cost at most `ρ c·x + p²`.

A [cyclic copy construction](CyclicLift.lean) moves edges of total weight one to the next root.
A [sum of projected distances](LayerMetric.lean) repeats a strict cost gap in each layer.
This absorbs the error from integer distances, the path allowance and the [cost of closure](PathPieces.lean).
See the [periodic test](SparseMetric.lean) and the [path test](EqualPaths.lean).
The test is open at four thirds, also for denominator two.

### Gluing across two or four cut crossings

Use a fixed list of two or four cut edges. Count each occurrence as a different contact.
The same vertex can occur at different contacts.
On each shore, a state gives the internal edge copies.
The [local conditions](JoinCuts.lean) are these.

- Each vertex has even degree when the count includes the contacts.
- Each component meets a contact.

A component has an even number of contacts.
Two contacts thus give a connected shore.
With four contacts, a disconnected shore has two components with two contacts each.
The two pairs give a partition of the contact list.
A connected shore has no partition.

Two states give a connected spanning Eulerian multigraph if and only if they have no common partition.
For example, `12|34` on the two shores leaves two components.
The combination of `12|34` and `13|24` connects all four contacts.

[Haddadan and Newman, Observation 3.3](https://arxiv.org/pdf/1907.02120#page=14)
join compatible tour mixtures across a critical cut of three support edges.
Their hypotheses include equal pattern profiles at the two contracted vertices.
[Wang, Section 7.5](https://zenodo.org/records/24630526/files/Wang-Fixed-Terminal-Metric-TSP.pdf#page=21)
uses a finite set of boundary patterns for three walks on recursively joined blocks.

The test below uses four **occurrences** of cut edges. Some can be copies of the same edge.
Both distributions must be available before the test.

Give each shore a probability distribution on its states.
For each partition `P`, let `p(P)` and `q(P)` be its probabilities on the left and right shores.
These three tests are necessary and sufficient for a [joint distribution](JoinTours.lean) on connected walks with the specified marginals.

```
p(12|34) + q(12|34) ≤ 1
p(13|24) + q(13|24) ≤ 1
p(14|23) + q(14|23) ≤ 1
```

The [mass proof](JoinMass.lean) uses a finite linear alternative.
Give each state a price. The two prices must have a nonnegative sum for each compatible pair.

If the two minimum prices have a negative sum, the two states have the same partition.
Each state without this partition can occur with the opposite minimum.
Thus the negative of the opposite minimum is a lower bound on its price.
The test for this partition then gives a nonnegative sum of the mean prices.

For two lists of the same positive size `N`, replace probabilities by counts and the right side by `N`.
[Hall's theorem](JoinPacking.lean) gives a bijection between the lists. The number of copies stays the same.
A set of left states with a missing neighbor on the right must have a common partition.
The missing neighbors must have that partition. The count test gives Hall's inequality.

A [test with boundary types](TypedJoinPacking.lean) also preserves a specified label on each state.
Use the same two or four cut contacts in both lists.
For each label, the lists must have the same number of states with this label.
Apply the count test to these states alone, with their number in place of `N`.
These conditions are necessary and sufficient for a connected pairing that preserves all labels.

The shortcuts give Hamiltonian tours independent of the metric.
Their mean cost is at most the sum of the two internal mean costs and the cost of the cut edges.

Apply the test independently for each list of cut edges.
The choice of lists with equal probabilities on the two shores remains open in general.

### The exact boundary test for two rails

Use two disjoint paths of arbitrary lengths. The ends are `a,b` and `c,d`.
Add two edges, called rungs, from `a` to `c` and from `b` to `d`.
One external edge occurs at each of the four contacts.
The path steps have weight one. The rungs and external edges have weight one half.

Use a finite exterior distribution with the local conditions above.
Each state uses a pair of contacts or all four. Each contact has probability `2/3`.
These [marginals](RailContactMass.lean) are equivalent to two conditions.

- Each pair has the same mass as its complementary pair.
- The states with four contacts have total mass `1/3`.

Let `q` be the mass of the pair `ab` alone. The pair `cd` alone also has mass `q`.
Let `z` be the mass of states with all four contacts and exterior partition `ab|cd`.
The two masses are unconditional.

The [test](RailPatchLaw.lean) for a connected lift with the specified exterior is

```
q + z ≤ 1/3.
```

This inequality is necessary and sufficient for the local edge budgets.
The mean use of each rail step must be at most `4/3`.
The mean use of each rung must be at most `2/3`.
An edge can occur more than one time. It applies before metric shortcuts.

#### Necessity

Give each edge between the rails a price of one. Give the other edges a price of zero.
The [minimum number of edges between the rails](RailCharge.lean) depends on the contacts.

| Contacts | Lower bound | Reason |
| --- | ---: | --- |
| Two on one rail | 2 | The other rail needs a connection. Parity makes the count even. |
| One on each rail | 1 | Parity makes the count odd. |
| All four with exterior partition `ab|cd` | 2 | The same partition on the two shores prevents a connected join. Parity makes the count even. |

The [mean price](RailPrice.lean) thus has lower bound `2(2q) + (2/3 − 2q) + 2z`.
The two rung budgets give an upper bound of `4/3`. This proves the test.
The argument includes all finite mixtures of local graphs.

#### Sufficiency

Use the two alternatives in the [table of edge counts](RailPatterns.lean) with equal weights.

| Contacts | Copies of the rails | Rungs |
| --- | --- | --- |
| Two on one rail | One on that rail, two on the other | Two copies of one rung |
| Same end of the two rails | One on each | One copy of the opposite rung |
| Opposite corners | Two on the rail with a contact at the selected rung, one on the other | One copy of the selected rung |
| All four with exterior partition `ab|cd` | One on each | Two copies of one rung |
| Other states with all four contacts | One on each | None |

When the table gives a choice of rung, use each rung in one alternative.
The [joined graph](RailPatch.lean) is connected and has even degrees.
The [mean counts](RailPatternMass.lean) on each rail step and each rung meet the [budget](RailPatchCost.lean).

In the [construction](RailPatchTours.lean), each rail can be a connected graph with the parity of a path.
For [two paths](RailPathJoin.lean), the two tours for each exterior state work for all symmetric metrics.
Their mean cost is at most the mean exterior cost plus four thirds of the local and external edge value.
The exterior must supply its own cost bound.

#### Feasible subtour points

A [doubled path](JoinPathRegion.lean) has two ports at each end.
It can replace each vertex of a loopless four-regular multigraph with minimum cut size four.
Use each port one time. Give each edge copy weight one half.
The [subtour objective](JoinPathPoint.lean) counts each path step one time and each external edge with coefficient one half.

The test applies to these points when two of the paths have the two rungs and the four external contacts.
The existence of such a distribution for a general exterior remains open.

### The exact rung budgets for two shores

Use two rails on each shore. Each external edge joins equal corner labels.
Thus the partition `ab|cd` is the same on each shore.
Prescribe the seven pattern masses. Each contact has probability `2/3`.
Let `q` be the mass of the pair `ab` alone.

Keep a budget of `4/3` on each rail step.
Use a budget of `β` on each left rung and `γ` on each right rung.
The [necessary and sufficient conditions](RailPairBudget.lean) for a connected joint distribution are

```
β ≥ 1/3 + q
γ ≥ 1/3 + q
β + γ ≥ 1 + 2q.
```

On each shore, the states with two contacts contribute a minimum of `2/3 + 2q` to the mean count between rails.
In a state with four contacts, one shore or the other must have two or more edges between its rails.
Without these edges, the two shores have the partition `ab|cd` and the join is disconnected.
The [lower bound](RailPairPrice.lean) counts this pair only one time.

For the construction, [give the left shore](RailPairMass.lean) repair mass `max(0, 2/3 + q − γ)`.
Give the right shore the rest of the four-contact mass.
On each side, use the two alternatives from the table with equal weights.
The mean use of each rung is `1/3 + q` plus the repair mass on its shore.

The [minimum common budget](RailPairTours.lean) is `1/2 + q`.
Thus a budget of `2/3` on each rung suffices if and only if `q ≤ 1/6`.

For example, give mass `1/3` to the pattern with four contacts.
Give the remaining mass to two complementary pairs with equal weights.
The choice `ab,cd` fails. The choice `ac,bd` passes.
The two choices have the same four contact probabilities.

For [four paths of arbitrary lengths](RailSquarePoint.lean), the two ends have square caps in the same order.
Each law that passes gives [fixed tours](RailSquareTours.lean) of mean cost at most four thirds of the subtour objective for each symmetric metric.
The law prescribes contacts before shortcuts. If the test fails, this law is not possible with these budgets.
The test gives no lower bound on the cost of a tour.

### Other cycles at the ends of the paths

The [subtour construction](RailPoint.lean) permits two cyclic orders on the same set of rails.
The [lower metric](RailLower.lean) works for each odd number `k ≥ 3` of rails.
Use `B = k + 2 Σᵢ 1/ℓᵢ`.
The subtour optimum is `B` and the tour minimum is `B + 1` or more.
The two examples below test if the lower factor `1 + 1/B` is attainable for all symmetric metrics.

#### Five rails of length one

Use the order of a pentagon at one end and the order of a pentagram at the other.
The support is the Petersen graph. Give each support edge cost one and each other pair of distinct cities cost two.
[The LP optimum is ten and the tour optimum is eleven](FiveRails.lean).
Thus the formula `1 + 1/B = 16/15` fails for this point.

[Twenty tours](FiveRailMix.lean) give the exact upper bound `11/10` for this point.
Each rail occurs 18 times and each cap edge occurs nine times.
Each pair in different rows and on different rails occurs one time.
Each such pair has a path of two support edges, one on a rail and one on a cap.
The triangle inequalities on these paths give the cost bound.

#### Eleven rails of arbitrary positive lengths

Number the rails modulo 11. Use step one on the first cycle and step three on the last cycle.
Select a split rail `i`. The entries below are offsets from `i`.
Each [exterior path](ElevenPaths.lean) uses positions one, three and five in the forward direction.

Read positions two and four in the opposite direction.

| Split | First path | Second path |
| --- | --- | --- |
| Two nonempty parts | 1 4 5 2 3 | 10 7 6 9 8 |
| Empty prefix | 5 2 1 4 3 | 6 9 10 7 8 |
| Empty suffix | 1 9 8 5 4 | 10 2 3 6 7 |

In the second row the edge from 5 to 6 replaces the first connector.
In the third row the edge from 4 to 7 replaces the last connector.
The remaining connector has the same contacts as in the first row.

Each split position of rail `i` gets mass `1/(Bℓᵢ)`.
The [sum of the cap costs](ElevenAverage.lean) and the [connector bound](RailTour.lean) give the specified table
`(1 − 1/B)x + joined(T)/B` for each full pairing `T`.
The [sharpness theorem](ElevenSharp.lean) proves tour membership and the exact factor `1 + 1/B`.
No smaller coefficient on this line gives a point in the tour hull.

## Cycles and expansions

### Four thirds for two cycles in arbitrary orders

Let `k ≥ 3`. Take two disjoint cycles of length `k` as the caps.
Use an arbitrary perfect matching between them. Replace each matching edge with a path of one or more edges.
The paths, or rails, are disjoint and cover all cities.
Give each rail edge weight one and each cycle edge weight one half.

For this subtour point `x`, the [tour bound](TwoCapBound.lean) uses

```
s = max{1/k, k/(3k + 2)}.
```

One mixture of tours has cost at most `(1 + s)c·x` for **all** symmetric metrics `c`.
The factor is at most four thirds. It is strictly smaller for each fixed `k > 3`.
The factor compares a tour with this point.
It bounds the ratio to the subtour optimum when the point is optimal.

[Klodt and van Zuylen, page 152](https://ris.utwente.nl/ws/files/5296686/CTW2013_Proceedings.pdf#page=152)
described the four-thirds question for two equal odd cycles with paths between them in 2013.
They reported an open question for odd `k > 5` at that time.

#### How to connect the paths

Let `R` be the rail cost and `C` the full cap cost. Let `m` be the tour minimum.
Then `c·x = R + C/2`.

1. Use one copy of each rail. For odd `k`, add a copy of a minimum-cost rail. The added cost `D` satisfies `kD ≤ R`.
2. Select a subset of the edges of each cap. Its odd-degree vertices must be exactly the ends of the single-copy rails.
   [Complementary choices](CapAlternation.lean) give the same parity. Each has at most `n = ⌊(k + 1)/2⌋` edges.
3. Combine one choice from each cap. This gives four graphs with even degrees.
   Contract each rail to a vertex. Use a set `S` of cap edges at zero cost. Let `τ(S)` be the minimum cost to connect these vertices.
4. Add two copies of each edge of a minimum completion. This preserves parity.
   [An Euler circuit and metric shortcuts](CapWalk.lean) give a tour on all cities.

The [exchange inequality](BridgeExchange.lean) holds for `X ⊆ Y` and each set `Z`.

```
τ(X ∪ Z) + τ(Y) ≤ τ(X) + τ(Y ∪ Z).
```

Select a set `P` on one cap. Let `U,V` be the complementary choices on the other cap.
Apply the inequality to `X = P`, `Y = P ∪ U` and `Z = V`.
The set `P ∪ U ∪ V` contains a full cap. Its completion costs zero.
Thus `τ(P ∪ U) + τ(P ∪ V) ≤ τ(P)`.

Each missing cap edge can be the one edge to omit from a complete cycle.
The average cost of these completions bounds `τ(P)` by `(n − 1)/n` times the missing cost.
If no edge is missing, the cost is zero.
Add the bounds for the two choices on each cap.
Each of the four completion costs has coefficient two. Each cap edge has coefficient one before the factor `(n − 1)/n`.
Thus the [sum of the four completion costs](BridgeAverage.lean) `F` satisfies `2nF ≤ (n − 1)C`.

Each cap edge occurs in two of the four graphs before completion.
A second construction doubles all rails and uses one full cap.
The [two averages](CapPatterns.lean) give

```
m ≤ R + C/2 + D + F/2
m ≤ 2R + C/2.
```

For `k = 3` the first inequality suffices.
For `k ≥ 4`, give the first inequality weight `2k(k + 1)/((3k + 2)(k − 1))` and the second the remaining weight.
Use `2(k + 1)F ≤ (k − 1)C` to get [the stated factor](CapCost.lean).
The [shortcut equivalence](MetricDetours.lean) then gives the single mixture.
It does not prescribe the proportions of the turns.

[Wang, Section 7.5](https://zenodo.org/records/24630526/files/Wang-Fixed-Terminal-Metric-TSP.pdf#page=20)
gives odd rims for which the expected number of rails with even multiplicity must increase without bound at factor four thirds.
The second construction above permits all rails to have even multiplicity in the same walk.

### Two Hamiltonian cycles after contraction

The [switch theorem](SwitchPoint.lean) allows the two cycles to use the same end of a rail.
Contract each rail to a label. The cap edges must split into two Hamiltonian cycles on the `k ≥ 3` labels.
Count parallel edges as distinct copies.
Before contraction, each end of a rail has two cap incidences.

There are two possibilities at a label.

- At a straight rail, one cycle uses the first end and the other cycle uses the last end.
- At a switch, each cycle uses one edge at each end.

The [point](RailPoint.lean) with unit rail weights and half cap weights satisfies the subtour constraints.
One mixture of tours has cost at most four thirds of its cost for all symmetric metrics.
With no switches, orient the rails to put the first cycle at the first ends and apply the previous theorem.

#### Six choices with switches

Let `W` be the set of switches. Select all labels for `T` if `k` is even.
If `k` is odd, omit one switch from `T`.
On each cycle select an edge set with boundary `T`, as in the previous proof.
Write `P, P′` and `Q, Q′` for the two complementary pairs.

Each mixed choice, for example `P ∪ Q`, gives equal degree parity at the two ends of each rail.
At a straight rail the two parities are odd.
At a switch the total degree is even because the two cycles have the same boundary.
The [parity calculation](SwitchParity.lean) uses addition modulo two.

Use one copy of a rail for odd endpoint parity and two for even parity.
A change from one choice to its complement on one cycle changes the two parities at each switch.
It preserves the parities at each straight rail.
Thus each switch gets a second copy in two of the four mixed choices.
Each full cycle uses a second copy only at straight rails.

The [six choices](SwitchOptions.lean) use each rail eight times in total.
They use each cap edge three times before completion.
Each full cycle connects all labels. The four mixed choices have the same bound on completion costs as before.
With `n = ⌊(k + 1)/2⌋`, the [tour cost](SwitchBound.lean) thus satisfies

```
6m ≤ 8R + 3C + 2F ≤ 8R + (4 − 1/n)C.
```

This gives a strict improvement of `C/(6n)` below four thirds of `R + C/2` if `C > 0`.
The cost estimate applies to each metric independently. The common mixture has the four-thirds guarantee.
The two Hamiltonian cycles after contraction are a hypothesis of the proof.
It gives no such decomposition of an arbitrary four-regular graph.

### Arbitrary port orders on cubic line graphs

Assume the cap graph after contraction is the line graph of a connected bridgeless loopless cubic multigraph.
Count one cap for each pair of edges at each cubic vertex.
Each label can have a different port order and a different positive path length.
The [written proof](CubicLineGraphs.md) gives one list of tours for all symmetric metrics with factor `4/3 − 2/(3n)` on `n` cities.

The [four disjoint repairs](FourTriangleRepairs.lean) omit two specified triangles in the three-edge-connected construction.
With [parallel pairs](ParallelLineGraphs.md), the order of the ports can affect the law.
For the port order that preserves the triangles, compare the [bound by the largest path length](StrictTriangles.lean) under its cut hypothesis.

### Three fixed tours from disjoint repairs

The [three-tour theorem](ThreeTours.lean) chooses three tours before the metric.
For each symmetric metric, the sum of their costs is at most `4(c·x)`.
Their uniform mixture thus gives four thirds.
Different metrics can give different cheapest tours.

Contract the unit paths as before. Let `A` be a Hamiltonian cycle on the labels.
Let `B` be a union of disjoint cycles that cover all labels.
The edges of `A` and `B` have weight one half.
Each rail end has two cap incidences. Orient the cycles.

These two cases suffice.

- If `B` is one cycle, the number of labels is even or there is a switch.
- If `B` has two cycles, each odd cycle contains a switch.
  Two distinct switches belong to one cycle of `B`. Their outgoing `A` edges go to the other cycle.
  Three cross edges from switches guarantee such a pair by the pigeonhole principle.

For two cycles in `B`, four or more edges of `A` between them ensure subtour feasibility.
Each nontrivial cut of labels then has four or more edges.
If a cut divides a cycle of `B`, it has two or more edges each from `A` and `B`.
If the cycles are on different shores, the four cross edges suffice.

The [point proof](RailPoint.lean) also checks cuts that divide paths.
The cost bound itself needs no fourth cross edge. The paths can also share vertices.

#### How to split the reserve

There is also a [three-tour result for a tree of cycles](SplitTours.md#three-tours-from-a-tree-of-cycles).
It requires a switch at each label. There can be arbitrarily many cycles of `B`.
For the integral triples on equal paths the result gives the exact mean before any choice of metric.

Select an [even set on each cycle](EvenExtension.lean) of `B` that contains all straight labels on that cycle.
Their union `T` has even size. Select subsets `P ⊆ A` and `Q ⊆ B` with boundary `T`.
Write `P′ = A ∖ P`.

With two reserve cycles, put one specified cross edge in each of `P` and `P′`.
Put the second edge in `P′`.
If the first edge is also in `P′`, [change membership](ToggleBoundary.lean) along the arc between the two switches in each cycle.
The boundary changes at the same two labels in the two sets. It continues to contain all straight labels.

The [partition theorem](CapRepairs.lean) gives `B = F ⊔ F′` such that `P ∪ F` and `P′ ∪ F′` are connected.
The proof uses a result for general graphs.

1. Fix `Z ⊆ B`. Write `f(Z)` for the minimum number of edges necessary to connect `P ∪ Z`.
   Define `g(Z)` in the same way for `P′ ∪ Z`. Use all graph edges as candidates.
   The exchange inequality gives supermodularity.
2. At `Z = B`, the two numbers are zero. For `Z ≠ B`, choose `b ∈ B ∖ Z`.
   One edge can connect `B ∖ {b}`. Use a cross edge for two cycles.
   Since `P ∪ P′` is connected, supermodularity bounds `f(Z) + g(Z)` by the number of edges necessary to connect `Z`.
   This is at most `|B ∖ Z|`.
3. [Assign one edge at a time](DeficitPartition.lean).
   If the two assignments of an edge fail, each failure gives a subset that violates a bound.
   Supermodularity at their intersection and union contradicts the bounds before the assignment.
   Thus [the two parts suffice](DisjointCompletions.lean).

#### The three walks

Use these cap edges in the [three walks](ThreeWalks.lean).

| Walk | Single copies | Double copies |
|---|---|---|
| First | `A` | None |
| Second | `P ∪ Q` | `F ∖ Q` |
| Third | `P′ ∪ Q` | `F′ ∖ Q` |

Each walk connects the labels. The three walks use two copies of each cap edge in total.
At a rail, use one copy for odd endpoint parity and two for even parity.
A straight rail has even parity only in the first walk.
A switch has odd parity in the first walk and in one of the other two walks.
Thus each rail occurs four times in total.

The [fixed Euler circuits and shortcuts](CapWalk.lean) give the stated bound for all metrics.
The common set `Q` can also help connect the second and third walks.
Only the repairs with two copies must be disjoint.

### Four thirds from cuts between cycles

The [cycle expansion theorem](SquarePoints.md#expansions-by-longer-cycles) permits mixtures of triangles, squares and longer cycles under girth and separator conditions.
The [choice of doubled paths](ReserveFactors.lean) excludes the cut around one pentagon from the repair estimate.
This cut would fail the test below.

The [cut theorem](CyclicTour.lean) has no Hamiltonian cycle hypothesis on the labels.
Use disjoint unit paths that cover all cities, with one or more edges on each path.
The remaining positive edges have weight one half and give cycles on the path ends.
Orient those cycles. Each path end is a port.

Contract the paths to labels. Each cap edge must connect distinct labels.
Count parallel edges with their multiplicities. The resulting graph has degree four.

For the four-thirds bound, use these two conditions on each nontrivial label cut of size `d`.

- The cut has `d ≥ 4`.
- If `d < 12`, some shore has size below `d/2`.

The second condition has a simple graph interpretation.
A shore of `n` labels has `2n − d/2` internal edges.
Thus on one shore of each small cut, the number of internal edges must be below the number of labels.
A partition of a 2-factor into two nonempty sets of cycles gives a cut of size 12 or more.

The [subtour point](PermutationPoint.lean) uses the first condition only.
[Hall's theorem on the ports](PortPermutations.lean) splits the cap edges into two permutations of the labels.
The proof above for label cuts then applies even if each permutation has many cycles.
For the cost bound, the proof uses a different partition of the cap edges.

#### How to select double rails

Use an auxiliary cubic graph on ports. Keep the two cap edges at each port.
Connect the two ports of each rail.
Give each rail its full path cost. Give the cap edges zero cost in this auxiliary calculation.

The [fractional perfect matching](ThirdsPoint.lean) gives each edge weight one third.
Lean scales these weights by two because the matching theorem uses degree two.
An odd cut divides an odd number of rails. If it divides only one, it must also divide a cap cycle.
If no cap cycle were divided, one choice of side for the split rail would give a label cut of size at most two.
This contradicts the first cut condition.

Let `R` be the total rail cost.
The [matching decomposition](MatchingDecomposition.lean) thus gives a [perfect matching](CheapRails.lean) with rail cost at most `R/3`.
On each cap cycle the number of ports without a matched rail is even.
Keep a minimal subset `D` of the matched rails with this property.
The total cost of `D` is also at most `R/3`.

#### Two factors with the same double rails

On each cap cycle, select edges with odd degree at the ports of the rails not in `D`.
At a rail in `D`, each end has degree zero or two.
The proof must put degree two at one end and zero at the other.

The [independence lemma](RailForest.lean) gives this choice for all rails of `D`.
One bit for each cap cycle controls the choice of the set or its complement.
A nonzero dependence between the rail equations would give a nonempty subset of `D` with even incidence on each cap cycle.
Deletion of that subset would contradict minimality.

Two selected edges meet each label.
The [selected edges and their complement](FactorBits.lean) thus give two spanning 2-factors.
For each factor, use two copies of each rail in `D`.
Use one copy of each other rail.

#### How much connectivity costs

Let `C` be the total cap cost at unit weight.
Replace 12 by a positive integer `k` in the second cut condition.
A cut that respects one factor can use [only edges of its complement](FactorCuts.lean).
The complement has degree two at each label.
The second condition gives a minimum size of `k` for this cut.

The [weighted completion lemma](CutFee.lean) bounds the cost to connect one factor by `2/k` times the cost of its complement.
Use two copies of each repair edge. The average of the two [tour bounds](ComplementaryTour.lean) gives

```
minimum tour cost ≤ R + cost(D) + (1/2 + 2/k) C.
```

At `k = 12` the right side is at most `(4/3)(R + C/2)`.
The turn equivalence gives a single mixture for all symmetric metrics.
The proof does not include all cuts of size below 12.

### Triangles in a system of cap cycles

The [triangle theorem](CyclicTour.lean) removes one class of small cuts from the second condition.
Apply the size test at 12 only to cuts that keep each cap triangle on one shore.
The lower bound of four applies to each nontrivial label cut.
There is no limit on the number of triangle caps.

If all caps are triangles, the second condition disappears.
For the classical bound on half-triangle points, see
[Boyd and Carr](https://doi.org/10.1016/j.disopt.2011.05.002).
The same argument applies to a mixture of triangles and other cycles if the cuts satisfy the two conditions.

#### A strict bound for each finite triangle expansion

Use a connected loopless cubic multigraph without bridges.
Replace each vertex with a triangle of half edges.
Replace each edge `i` with a rail of `Lᵢ ≥ 1` unit edges.
Use distinct ports at each triangle. The rails have disjoint city sets.
The [cut equivalence](TriangleCuts.lean) converts the cubic cut bound of two to the label cut bound of four.

The [edge test for arbitrary lengths](TriangleArms.md) gives the exact metric criterion at each rational factor.
The [Lean equivalence](TriangleArmTours.lean) permits an omitted step on a rail or at either end.
It gives one list of tours for all metrics. The list length is free.
The [four-vertex formula](TriangleArms.md#the-cost-of-mandatory-visits) shows why a walk must have the option to omit a triangle center.

At `4/3` a [region with two terminals](TriangleTerminals.md) has an exact replacement by two triangles.
For a three-edge-connected closure and internal path lengths at most four, one path suffices.
The test allows zero uses of the replacement edge. It can change the number of walks.
This is a written proof with Lean lemmas on [edge probabilities](ParityInterval.lean) and [connectivity](TerminalCuts.lean).
The [test for chains of triangles and squares](SquareTerminals.md) includes a [price for adjacent port pairs](SquareTerminalBound.lean).
With a nonterminal vertex in each internal piece, at most two triangles and one square suffice for the replacement.
For [squares with shared paths](SquareRuns.md), apply the price test to each interval.
No fixed number of squares suffices for an equivalent chain. Both results are written theorems.

The [strict bound](StrictTriangles.lean) uses one integer `k > 0` for each cubic graph.
It gives a fixed list of `3kN` Hamiltonian tours.
For each symmetric metric, the mean tour cost is at most

```text
(4/3 − 2/(3N)) (c·x).
```

The [walk construction](StrictPacking.lean) precedes the metric shortcuts.
The total count on each edge is at most `(4kN − 2k)xₑ`.
The same matching cover works for all positive rail lengths.

| Condition on the cubic graph | Choice of N | Factor |
| --- | --- | --- |
| No bridges | `Σᵢ Lᵢ` | `4/3 − 2/(3 Σᵢ Lᵢ)` |
| Edge connectivity three and all `Lᵢ ≤ M` | `2(M + 2)` | `4/3 − 1/(3(M + 2))` |
| Edge connectivity three and all `Lᵢ = 1` | `6` | `11/9` |

Use the smaller applicable value of `N`.
The last two bounds are independent of the number of triangles.
The first bound gives `10/9` for the triangular prism.
The [three-path result](#a-sharp-tour-mixture-on-three-paths) gives a sharper bound for unequal lengths on that graph.

**The local changes.** Use an [exact cover](RationalSplitCover.lean) of `3k` perfect matchings with each edge in `k` of them.
For one matching, double its rails. Use the other rails one time each.
In each triangle use the path of two edges through the matched port.

Give this walk `N` copies.
Each matched rail has one [event](StrictEventSchedule.lean) for each step and one for each end.

- At a step event, omit the two copies of the step.
- At an end event, replace the two cap edges through that port with the opposite edge.

The [local proof](MultiEvent.lean) keeps even degrees at all ports.
For connectivity, delete the changed rails from the cubic graph.
If the graph stays connected, the walk also stays connected.
After a step omission each part of the rail has one attached end.
After an end change the doubled rail keeps its other attachment.

**The counts.** Each rail step loses two copies in each matching that selects its rail.
The [total](StrictEventLoads.lean) is `4kN − 2k`.

Each cap edge is opposite the matched port in `k` matchings.
Each such matching uses that edge in one copy only.
The other `2k` matchings use this cap edge in all but one copy.
The total count is `k + 2k(N − 1) = 2kN − k`.

**The schedules.** With no bridge, change one rail in each copy or keep the copy unchanged.
A matching of size `d` selects one third of the rails.
The matched rails have one event for each of their steps and `2d` end events.
The `2d` other rails have a total of `2d` or more steps.
Thus `Σᵢ Lᵢ` copies suffice.

Assume edge connectivity three. Select a cut of three edges.
Each perfect matching uses an odd number of these edges.
The sum for the cover is `3k`. Thus [each matching uses one](MatchedCutFour.lean).

Contract the cycles of the unmatched rails.
Each cut that remains has size four or more.

The [two disjoint sets](DoubleRepair.lean) each connect these contracted cycles.
Color the matched rails with two colors with this property.
Use [two blocks of copies](TriangleSchedules.lean), one for each color.
Keep one color unchanged while the other color uses its events.
Each path has at most `M + 2` events. Thus `M + 2` copies suffice for each block.

**Other list sizes.** The [remainder bound](TriangleLists.lean) gives total edge counts at most `((4m − 2)/3)x` for each `m ≥ 3kN`.
Start with the strict list. Add as many unmodified lists of length `3k` as possible.
Fill the remaining positions with the connected even multigraph `2x`.
At most `3k − 1` positions remain. Their excess above four thirds is at most `2k − 2/3`.

#### The sharp factor for equal rail lengths

Let each rail have `ℓ ≥ 1` unit edges.
Let `x` be the half-integral subtour point of this expansion.
Define `ρ(x)` as the minimum factor that bounds the cheapest tour by `ρ(x)(c·x)` for each symmetric metric.

The [sharp factor theorem](TriangleSharp.lean) gives

```text
ρ(x) ≥ (4ℓ + 6)/(3ℓ + 6) = 4/3 − 2/(3(ℓ + 2)).
```

Equality is equivalent to a [cover](TriangleHamiltonian.lean) of the cubic base.
There are `3k` perfect matchings, with repetitions, for some positive integer `k`.
Each edge belongs to `k` matchings. The complement of each matching is connected.

Thus each complement is a Hamiltonian cycle. This includes a cycle of two parallel edges.
A uniform choice from the complementary cycles uses each edge with probability `2/3`.
The condition depends only on the cubic graph.
Equality at one positive length implies equality at each positive length.

The theorem supplies a metric with `c·x = 1` and a list of tours that all cost `ρ(x)` on this metric.
For each symmetric metric, the same list has mean cost at most `ρ(x)(c·x)`.
The comparison uses this `x`. Subtour optimality of `x` on the first metric is a different question.

**The price of a walk.** Charge one for each rail step and two for each cap edge, with multiplicity.
At each end of a rail, count the two incident cap edges with multiplicity.
Add these two end counts to the `ℓ` step counts.
Each cap edge contributes at its two ends.

Each nonconstant cut has positive even weight.
The [cuts along the path](TriangleWalkBound.lean) give all `ℓ + 2` counts the same parity.
At most one count can vanish. Two zeros would isolate the intervening segment.
The lower bounds are `ℓ + 2` for an odd rail and `2(ℓ + 1)` for an even rail.
An even rail with all counts positive costs [two more](TriangleRailCost.lean).

A triangle has one or three even rails, by [parity](TriangleParity.lean).
For a base with `3d` edges, the number of even rails is `≥ d`.
The lower bound on price is `d(4ℓ + 6)`, against `3d(ℓ + 2)` for `x`.

At equality, the even rails give a perfect matching.
All triangles then have odd rails.
A [disconnected complement](TriangleFullConnector.lean) forces all counts to be positive on one even rail.

**The exact count.** Consider `m` connected spanning even walks with total edge loads at most `m(4ℓ + 6)x/(3ℓ + 6)`.
For each rail, the load permits at most `m/3` even occurrences.
[Count the incidences](TriangleIncidence.lean) by walks and by rails.
The two bounds must be equalities.

Thus `m = 3k`, and each rail is even `k` times.
Each cap edge has total load `2k − k/(ℓ + 2)`, an integer.
Consequently `ℓ + 2` divides `k`.

For sufficiency, use a cover at this `k` with `k` divisible by `ℓ + 2`.
For each rail, [apply each change](TriangleBalancedSchedule.lean) to `k/(ℓ + 2)` of its matched occurrences.
The complementary cycle remains connected for each choice.
The [count equivalence](TriangleExactCount.lean) follows.
The divisibility condition concerns walks on the support. The metric shortcuts can change the edge counts.

**Without a Hamiltonian cycle.** The lower bound on each walk increases by `min(ℓ, 2)`.
One more even rail adds `ℓ` to the lower bound. A full connector adds two.

For `ℓ ≥ 2`, this bound is sharp if the base has a uniform matching cover with one more property.
In each matching, each single matching edge must connect the complement.
[Retain one edge](TriangleRetain.lean) in turn and change the other matched rails.

The [projection](TriangleProjection.lean) retains more information when the even rails do not give a matching.
Let `D` be the even rails. Let `F` be the even rails with all counts positive.
A triangle is active if the walk uses a cap edge there.

The [pattern](TrianglePatterns.lean) has no two adjacent inactive triangles.
The odd rails and the rails in `F` connect the active triangles.
The lower bound is `3d(ℓ + 2) + ℓ|D| + 2|F|`.

#### An exact metric formula on a cubic base

Give each rail step length one and each cap edge length two.
Use the [shortest-path metric](TriangleDistance.lean) on the expansion.
All distances between different cities are positive.

The point `x` is optimal for the subtour LP on this metric.
The degree equations give total edge weight `3d(ℓ + 1)` for each feasible point.
Edges between different rails cost `≥ 2`.
The subtour cuts for the `3d` rails give total weight `≥ 3d` on those edges.
The result is the lower bound `3d(ℓ + 2)`. The point `x` gives equality.

**Tour optimum.** Use the [patterns](TrianglePatterns.lean) on the cubic base.
Each vertex has one or three incident edges in `D`.
Select a set of active vertices. Each edge must have an active end.
Each edge in the complement of `D` must have two active ends.

Select a subset `F` of `D` with two active ends on each selected edge.
The edges in `F` and those in the complement of `D` must connect the active vertices.

The [exact formula](TriangleMetricOptimum.lean) is

```text
LP   = 3d(ℓ + 2)
tour = LP + min { ℓ|D| + 2|F| over all patterns }.
```

For the lower bound, replace each tour edge by a shortest path.
The [projection](TriangleProjection.lean) gives a pattern with price at most the cost of the walk.
For the upper bound, [lift a pattern](TrianglePatternLift.lean) to a walk, then use metric shortcuts.

- At active triangles, use the [cap edges](TrianglePatternPorts.lean) incident with edges of `D`.
  At inactive triangles, use no cap edges.
- For each rail in the complement of `D`, use one copy of each step.
- For each rail of `F` or with one inactive end, use two copies of each step.
- For each other rail of `D`, give the first step count zero and each other step count two.

The [step counts](TrianglePatternSteps.lean) give the stated price.
The connectivity condition permits the breaks. The port degrees are even.
The [tour construction](RailMultiplicity.lean) applies to each metric with these edge lengths.
The formula uses a minimum on the base graph. It gives no polynomial time bound for that minimum.

**Dependence on length.** Define `t` as the [minimum number of connectors](TrianglePatternMinimum.lean) in a pattern where `D` is a perfect matching.
All vertices are active in such a pattern.
The complement of the matching is a union of cycles. Use `F` to connect the cycles.
A bridgeless base permits all but one edge of the matching as connectors. Thus `t ≤ d − 1`.

The [correction to the linear cost](TriangleGapSequence.lean) satisfies

```text
tour = d(4ℓ + 6) + e(ℓ)
min(ℓ, 2t) ≤ e(ℓ) ≤ 2t.
```

The integer sequence `e` is concave, with `e(ℓ) ≤ e(ℓ + 1)`.
It is the minimum of affine functions `(|D| − d)ℓ + 2|F|` with nonnegative integer slopes.
A positive slope adds a minimum of `ℓ`. The minimum constant term for functions of slope zero is `2t`.
Thus the correction is `2t` for all `ℓ ≥ 2t`.

**Two different equality tests.** For this metric, equality at `d(4ℓ + 6)` holds if and only if the base has a Hamiltonian cycle.
This is equivalent to `t = 0`.
For the worst metric at `x`, equality in the factor bound is equivalent to a uniform cover with Hamiltonian complements.
Such a cover [implies three-edge connectivity](TriangleCoverCuts.lean).
At a cut of three edges, each complementary cycle uses two.

#### The exact load on uniform Petersen expansions

For the Petersen base, `d = 5`. Each edge occurs in two of the [six perfect matchings](PetersenRestored.lean).
Each complement has [two cycles](PetersenMatchingSplit.lean). Each matching edge joins them.
The [minimum mean load factor](PetersenMetricPacking.lean) for connected spanning even walks is

```text
(20ℓ + 30 + min(ℓ, 2)) / (15(ℓ + 2)).
```

For `ℓ ≥ 2`, the construction uses `30(ℓ + 2)` walks.
For `ℓ = 1`, the factor is `17/15`.
The [thirty walks](PetersenSeventeen.lean) each use 17 rail edges and 17 cap edges with multiplicity.
Each rail has total load 34. Each cap edge has total load 17.

By [saturation](TriangleLowerLoad.lean), each list at this factor gives each cap edge load `17m/30`.
Thus a list of positive size `m` is possible if and only if `30` divides `m`.
This concerns the sharp factor. The [four-thirds count](PetersenWalks.lean) has a different threshold.

The [sharp Petersen metric](PetersenOptimal.lean) realizes the same factor as an LP gap.
The specified point is a half-integral extreme point that fails the strict cycle-cut condition.
For this positive metric, the point is optimal for the subtour LP.
All tours from the walk list are optimal for this metric.
The same list gives the upper bound for all symmetric metrics at this point.

| Rail length | Cities | Subtour optimum | Tour optimum | Ratio |
| --- | ---: | ---: | ---: | ---: |
| 1 | 30 | 45 | 51 | 17/15 |
| 2 | 45 | 60 | 72 | 6/5 |
| 3 | 60 | 75 | 92 | 92/75 |
| `ℓ ≥ 2` | `15(ℓ + 1)` | `15(ℓ + 2)` | `20ℓ + 32` | `4/3 − 8/(15(ℓ + 2))` |

#### One double rail on each triangle

Let `T` be the set of edges on the triangle caps.
Let `w` give the cost of a cap edge, and let `Rᵢ` be the cost of rail `i`.
An edge of a triangle has one opposite port. Charge the rail of that port.
The [price](TrianglePrice.lean) of a rail is

```
price(i) = Rᵢ + Σ (K − w(e))     over edges e in T opposite rail i
K = 1 + Σ Rᵢ + 3 w(T).
```

The proof uses these nonnegative prices to select the set `D` of double rails and the two factors.
Let `U` contain the edges in `T` opposite a rail of `D`.

Each triangle has an even number of ports of odd degree in each factor.
Thus each triangle meets one or three double rails.
The [count](TriangleCount.lean) gives `3|U| ≥ |T|`.
The price bound `3 price(D) ≤ Σ price(i)` rules out a strict inequality because of the choice of `K`.
Equality gives a unique double rail on each triangle.
The constant terms cancel and leave

```
3 cost(D) − 3 w(U) ≤ R − w(T).
```

#### The same two edges in each walk

In each factor, replace its edges in `T` by `T ∖ U`.
The [two remaining edges](TriangleChoice.lean) of each triangle connect all three labels.
They give degree two at the double rail and degree one at the other two ports.
Thus the replacement preserves parity at each port.

For each factor, the [repair bound](ComplementaryTour.lean) treats all edges of `T` as free connections.
The bound includes one copy of `T ∖ U`. Let `W` be the cost of the other cap cycles.
The average bound on the two walks is

```
R + cost(D) + w(T) − w(U) + (2/3) W ≤ (4/3) R + (2/3) (w(T) + W).
```

This proves four thirds for the stated class.
The size condition can fail at a small cut with no divided triangle.

### Two partitions with different repair costs

The [partition theorem](PartitionTour.lean) allows different coefficients for the two walks.
It uses the same double rails and the same triangle paths as the preceding theorem.

For each pair of complementary 2-factors, partition the labels in two ways.
The first partition keeps the ends of each edge of the first factor in one block.
The second partition does this for the other factor.
Each partition must also keep each cap triangle in one block.

For a partition with `p` blocks and `e` edges between blocks,
use the [ratio](PartitionDensity.lean) `(p − 1)/e`.
Use zero for the partition with one block.
Let `u` and `v` be the two ratios.
These tests suffice for four thirds if they hold for all such pairs of partitions and factors.

```
4u ≤ 1,     4v ≤ 1,     (2 − 6u)(2 − 6v) ≥ 1.
```

#### Why the tests suffice

For fixed free edges, the [connection lemma](CutFee.lean) selects a partition of maximum ratio.
The cost to connect the free graph is at most this ratio times the total cost of the other edges.

To see the bound, subtract the smallest positive cost from all positive costs.
Repeat until the costs are zero.
At each stage the zero-cost edges give a partition into components.
A tree on `p` components uses at most `p − 1` positive edges.
All `e` edges between the blocks have positive cost.
Thus the ratio bounds the share of each cost increment necessary for the tree.

Let `a` and `b` be the costs of the two factors after removal of the triangle edges.
Remove the common rail and triangle costs from the minimum tour cost.

The [remaining cost](ComplementaryTour.lean) has two upper bounds after the repairs.

```
a + 2ub      and      b + 2va.
```

The [weights](PairedCost.lean) have ratio `(1 − 2v) : (1 − 2u)` in that order.
The three tests give an upper bound of `2(a + b)/3`.

#### A budget of twelve on the labels

A simpler [cut test](CyclicTour.lean) assigns nonnegative integers to the labels with total at most twelve.
Use the same cuts as in the triangle theorem.
For each shore, the size of its cut plus the sum on that shore must be twelve or more.

For a partition with two or more blocks, [sum these inequalities](PartitionCharge.lean) for all its blocks.
Each edge between blocks contributes two. The sum includes each label one time.
The inequality `12p ≤ 2e + 12` gives a ratio of at most `1/6`.
The [factor degree bound](FactorCharge.lean) justifies the use of the cut test for each block.
Zero charges give the previous cut condition.

#### Two components after the triangle paths

Let the triangle edges alone give at most two connected components on the labels.
Count isolated labels as components.
Each nonconstant partition then gives the same cut, with four or more edges.
The crossing edges must be in the opposite factor.

Thus [at most one partition](PartitionPair.lean) can be nonconstant.
The two ratios are at most `1/4` and one is zero. This satisfies all three tests.

For example, the [tour bound](CyclicTour.lean) applies when at most five cap edges belong to other cycles.
With `p ≥ 3` components, the cut bounds would give `4p ≤ 2 · 5`, a contradiction.
This includes one square or pentagon with an arbitrary number of triangles.
The lower bound of four on label cuts remains necessary.

The [three-cap result](ThreeCaps.md) uses a different condition on the blocks after contraction of triangles.
It permits up to three squares or pentagons in each block, or at most three labels.
The proof uses [integral connector counts](RepairLaw.lean) and an [exact test on cyclic words](experiments/three_caps.py).
The [triangulation argument](CapContractions.md) expands the second alternative to five labels with a choice of path parities.
It also permits contractions on longer words. The [partition test for representative sides](CapRepresentatives.lean) is exact for six selections in pairs.

### Successive connections of cap cycles

Start with the triangle edges `T`. Let `A` contain all edges that the proof can use for connectivity.
The [local rule](CoveredCaps.lean) adds a set `X` of full cap cycles disjoint from `A`.

Select four edges of `X`. Use each cut that keeps the ends of each edge of `A` together.
If one edge of `X` crosses the cut, all four selected edges must cross it.
Thus each selected edge gives all the new connections of `X`.

#### The price of the connection

Let `P` be the current choice of edges on `X`.
The [complement](CapReplace.lean) of `P` in `X` preserves the degree modulo two at each port.
If the two choices each contain a selected edge, use the cheaper choice.

If one choice contains all four selected edges, let its cost be `a` and the other cost `b`.
The second choice can add two copies of the cheapest selected edge at a cost of at most `a/2`.
The [local bound](LocalFee.lean) follows from

```
min(a, b + a/2) ≤ (1/3) a + (2/3) (b + a/2) = (2/3) w(X).
```

The proof makes these choices in the opposite order.
Each step can use all connections of the preceding steps.
The bound includes the cost of two copies of each edge necessary for connectivity.
Thus the [tour proof](ComplementaryTour.lean) can use `A ∪ X` for the next test.

#### Cycles between two components

Contract each connected component of the triangle edges on the labels.
Keep each isolated label as one component.
The test requires that each cap cycle stay in one component or visit two components in strict alternation.
Exclude cycles of length one or two. Keep the lower bound of four on each nontrivial label cut.

Each cycle between two components has four or more edges.
Each edge gives the same connection. The rule can thus connect all the components.
The [tour theorem](AlternatingCaps.lean) gives four thirds with no limit on the number of such cycles.

### One square for each edge of a connected graph

Start with a finite connected graph with one or more edges.
Put two marks on each end of each edge.
Give the marks at each vertex a [cyclic order](ClusterOrder.lean) `R`.
On each edge, let `P` visit its four marks in a cycle that changes ends at each step.

For each mark `i`, make two rails with labels `aᵢ` and `bᵢ`.
Use these [cap cycles](ClusterCaps.lean).

- For each mark `i`, use a triangle on `aᵢ, a_{R i}, bᵢ`.
- For each edge, use a square on its four labels `bᵢ` in the order `P`.

Each label occurs two times. Use a different end of its rail each time.
This gives eight rails, four triangles and one square for each edge.
The triangles connect all labels of the same vertex.
Thus the squares meet the condition for successive connections.

#### The cut count

Give each label a Boolean value for its shore.
Write `a(i)` and `b(i)` for these values.
The number of cap edges across the cut is

```
2 |{i : a(i) ≠ a(R i) or a(i) ≠ b(i)}| + |{i : b(i) ≠ b(P i)}|.
```

The [lower bound of four](ClusterChanges.lean) holds for each nonconstant cut.

- A change along `R` gives two or more divided triangles.
- If there is only one divided triangle, the two rows differ at one mark.
  The values of `a` agree at opposite marks of the square.
  Thus the values of `b` must change on that square. This gives two more edges.
- If no triangle is divided, connectivity of the initial graph forces a divided square.
  All four edges of that square cross the cut.

The [construction](GraphSquares.lean) gives a subtour point and one tour mixture at four thirds for all symmetric metrics.
The order at each vertex is independent of the rail lengths.

The [two-row theorem](ClusterTour.lean) also permits longer cycles for `P`.
Two steps of `P` must keep each mark in the same orbit of `R`.
The orders together must connect all marks.
Each cycle of `R` needs two or more marks. Each cycle of `P` needs three or more.

## Squares and matching covers

### Four thirds for all square points

Let the fractional edges be vertex-disjoint four-cycles, with weight one half on each edge.
Unit paths can have any length.
The [four-thirds theorem](SquareFourThirds.lean) gives one finite list of tours for all symmetric metrics.
For each metric `c`, their mean cost is at most `(4/3)c·x`.
Before shortcuts, the [construction](SquarePoints.md) gives an exact decomposition of `4k·x` into `3k` connected even spanning multigraphs for some positive integer `k`.
The [donut family of Boyd and Sebő](https://arxiv.org/pdf/1705.02385#page=12) gives the same limit from below.

### An exact test for extreme square points

A [square point](SquarePoints.md) is extreme exactly when each square has two distinct partners on tight cuts.
Every point with `m` squares is an equal-weight average of `2^m` extreme square points.
Each member preserves all original zero and unit edges.
A [unique choice of rows](SquareSeries.lean) gives series classes of size at least three at each extreme square point.

### Comparison with the cycle-cut condition

The [cycle-cut test and examples](CycleCuts.md) distinguish the square families below.
[Boyd and Sebő, Theorem 8](https://arxiv.org/pdf/1705.02385#page=11) give a bound of `10/7` for square points.
[Jin, Klein and Williamson, Theorem 1](https://arxiv.org/pdf/2211.04639#page=4) give four thirds on half-integral cycle-cut instances.

A simple base graph of minimum degree three gives a [simple quotient](SimpleCaps.lean) for each choice of twists.
These points fail the cycle-cut test. Parallel edges in the base can change the answer.

### Square caps from a cubic graph

All cap cycles in this family have length four.
Use one mark at each end of each edge of a cubic graph.
Let `R` be a cyclic order of the three marks at each vertex.
The three marks must refer to different edges.
For each partition of the edges into two nonempty parts, two or more vertices must have incident edges in each part.

Give each mark a rail of one or more unit edges. Each city occurs one time in this family of rails.
On the rail labels at each vertex, make a triangle.
The side opposite a mark is its internal edge.

For each graph edge, use the two internal edges of its marks as opposite sides of a [square](SquarePorts.lean).
Connect these sides by two cross edges. Each side has two possible orders.
Use a different end of a rail at each of its two occurrences.
The triangle exists only on the labels after rail contraction.

The square edges have weight one half. Each nontrivial cut of the labels has [four or more square edges](SquareCapCuts.lean).
The [point and tour theorem](SquareMixture.lean) gives a subtour point and one tour distribution for all symmetric metrics.

#### Eight walks for one perfect matching

Use a [distribution of perfect matchings](TriangleMixture.lean) with probability one third on each graph edge.
For each matching, use two copies of the rails at its marks. Use one copy of each other rail.
Each triangle of labels has a base between its two single rails and two legs to its double rail.

- On a matched square, use the two cross edges.
- On each other square, use one cross edge.
  Use a leg if and only if the selected cross edge meets that leg at the double rail.

This gives [even degrees](SquareBits.lean).
Give the vertices two colors. Use opposite colors at matched ends.
The [choice of colors](TwinOrientation.lean) ensures that each component of the other graph edges has the two colors.

Select one color for protection. On each unmatched square, a change of cross edge reverses the choice of a leg at each end.
Thus the [parity equations](TwinParity.lean) can give a single leg at each protected vertex.
The other color permits a free parity in each component.
A simultaneous change on all unmatched squares preserves the condition.

For a matched pair, let `x` have protection and let `y` be the other vertex.
Select an index `k` of one of the two legs at `y`.

- If leg `k` is missing, add two copies of the base at `x`.
- If the other leg is missing, add two copies of that leg at `y`.

Each vertex has a leg. The pair has the base at `x` or the two legs at `y`.
The two cross edges thus [connect the pair](SquareLinks.lean). Each other square also has a cross edge.

Three binary choices give [eight walks](SquareEight.lean) for this matching.
They select the protected color, the simultaneous change and the index `k`.
The table gives the [counts](SquareUsage.lean) before shortcuts for each mark.

| Edge | Total if matched | Total if unmatched | Expected count in one walk |
| --- | ---: | ---: | ---: |
| Unit edge of its rail | 16 | 8 | 4/3 |
| Internal edge | 4 | 6 | 2/3 |
| Cross edge | 8 | 4 | 2/3 |

The [mean](SquareAverage.lean) is four thirds of the subtour point.
Shortcuts give tours without an increase in metric cost.
The theorem applies to square points with this triangle pattern on the rail labels.

### Chains of squares between triangles

The [same theorem](SquareMixture.lean) applies to graphs with degrees two and three.
This includes arbitrary subdivisions of the cubic graph.
Each vertex has a cyclic order on its incident edges.
At a vertex of degree two, each of the two row edges joins the same two rail labels.
The two edges use different ports. Each row has two possible port orders.

The input graph has no loops.
Color the edges with two colors. Use each color one or more times.
The hypothesis is that each such coloring gives four or more changes of color in the cyclic orders.
Thus two or more vertices have edges of each color.

If a triangle occurs, [compress](PairCompress.lean) each chain to one edge.
The two involutions exchange the ends of a square and the marks of a vertex of degree two.
The second involution fixes the triangle marks.
[Apply the two involutions in sequence](PairOrbits.lean) until the first terminal.
The cut condition excludes a component without a terminal.
The [compressed graph](PairRotation.lean) is cubic and has the [same cut bound](PairCut.lean).

Use the distribution of perfect matchings on this graph.
Each chain has the status of its compressed edge.
The eight choices on the triangles extend to all chains at the same time.

- On a matched chain, each square uses the two cross edges.
  Each internal rail has one copy. Assign one color to each component.
  If the two colors at one end are equal, the two colors at the [other end](PairTransport.lean) are equal.
- On an unmatched chain, each square uses one cross edge.
  At each internal vertex, [double one rail](PairBits.lean). This choice gives a row edge between the two rails.
  The second choice of sign exchanges the double and single rails.
- The [connection proof](PairWalk.lean) first connects all triangle labels at each vertex.
  The paired cross edges then connect the internal rails on matched chains. No more repairs are necessary.

The table gives the [bounds for internal marks](PairUsage.lean) before shortcuts.

| Edge | Total if matched | Total if unmatched | Mean upper bound |
| --- | ---: | ---: | ---: |
| Unit edge of its rail | 8 | 12 | 4/3 |
| Row edge | 0 | 8 | 2/3 |
| Cross edge | 8 | 4 | 2/3 |

The [mixture](MixedSquares.lean) uses the same eight choices for each matching for all chain lengths.
If all vertices have degree two, [three fixed tours](DigonTours.lean) suffice.
One walk uses all cross edges and two copies of one row edge.
The other two walks omit that row edge. They use complementary choices of cross edges and double rails.

The theorem has no upper limit on the chain lengths.
A [different construction](#square-chains-with-no-degree-bound) treats higher degrees with a common chain length of three or more.

#### One tour for each perfect matching

Let each chain have two or more squares.
Then a square has at most one end at a triangle.
[Select that end](PairPriority.lean) if it exists. If the square has no triangle end, select one fixed end.

The selected end determines three labels from a vertex of the compressed graph.
One label is the edge of the chain. Give the cross edges the other two labels in port order.

Use a cross edge if and only if the matching omits its label.
A matched chain uses the two cross edges at each square. An unmatched chain uses one.
At each triangle this choice [connects the three rail labels](SoloSquare.lean) without a repair.
At each internal vertex of an unmatched chain, one of the two rails has two copies.

For each rail, a [fixed label](PairShare.lean) specifies its multiplicity.
A second copy occurs if and only if the matching contains that label.
A row or cross edge has at most one copy. If the walk uses this edge, the matching omits its label.
Thus the mean multiplicity is four thirds for a rail and at most two thirds for each row or cross edge.
The [tour construction](SoloMixture.lean) keeps the weights of the perfect matchings.

#### When the number of tours determines a cover

Use a simple cubic graph with `m` edges and the cut condition above.
Replace each edge by a [chain of n squares](SquareChain.lean), with `n ≥ 2`.
The [cut condition persists](SquareChainCut.lean). The unit paths can have different lengths.

[Map each unit path](ChainProjection.lean) to a single position on the subdivided edge.
At a vertex, the three terminal positions have pairwise distance zero in the test costs.
Each square has two cross edges of weight one half across one step.
The [total step cost](SquareChainPrice.lean) satisfies the same bound as on the initial rails.

[Map the tours](DirectedProjection.lean) to the same positions. Keep only one occurrence of each position in a fixed order.
The triangle inequality gives the [matching probability bound](FixedMetrics.lean) for these tours.

The [equivalences](ChainTours.lean) hold for one and the same point.
Each tour distribution must work for all symmetric metrics. The list can include repetitions or zero weights.

| Length of each chain | Tour distribution | Equivalent condition on perfect matchings |
| --- | --- | --- |
| `n ≥ (8m + 2)k + 3`, `k ≥ 1` | `3k` tours of equal weight | `3k` matchings cover each edge `k` times |
| `n ≥ 40m + 13` | At most five tours | Three disjoint perfect matchings |
| `n ≥ 40m + 13` | At most six tours | Six matchings cover each edge two times |
| `n ≥ C(J)(m + 1)` | Tours with index set `J` | Matchings with index set `J` and each edge probability one third |

The last line permits a change of weights in the converse.
The proof gives no numerical value for the constant `C(J)`.

#### Extreme points from intervals of squares

For three or more squares in each chain, the point is [half-integral and extreme](ChainExtreme.lean).
The paths can have any positive number of unit edges. The port orders are arbitrary.

In a strict convex decomposition into two subtour points, each term agrees on all zero and unit edges.
By the degree equations, [changes on adjacent edges](RailOdd.lean) of each square sum to zero.
Thus the changes on its two cross edges have the same value. Write `dᵢ` for that value on square `i`.

Select all paths strictly between squares `i` and `j` on one chain.
The cut has four cross edges, two at each end. Each has weight one half.
Each term in the decomposition must give this [tight cut](TightCapDirection.lean) weight two.
Thus `2dᵢ + 2dⱼ = 0`.

The [interval equations](SquareChainIntervals.lean) hold for each pair.
For three squares the only solution is zero on all three.
Thus no change is possible on a cross edge or a row edge.

Apply the result to the [Petersen graph](PetersenChains.lean).
For `n ≥ 613` squares on each edge, six fixed tours suffice and five do not, even with arbitrary weights.
For `k ≥ 1` and `n ≥ 122k + 3`, a list of `3k` equal weights works if and only if `k` is even.
With one unit edge on each path there are `60n` cities.
The same distribution must meet the bound for all metrics.
The lower bound permits a different metric for each proposed distribution.

### Square chains with no degree bound

Let a finite nonempty base graph have a cyclic order of the edge ends at each vertex.
Write `B` for its edges. Each edge has two marks, one for each end.
The permutation `R` sends a mark to the next mark at its vertex.

- Consecutive marks must have different edge labels.
- Color the edges with two colors. Use each color one or more times.
  Each such assignment must give four or more changes of color in the cyclic orders.

Replace each edge by a chain of `n ≥ 3` squares.
Use the same `n` for all edges. Use the [row and cross pairs](#independent-choices-of-the-cross-pair) at each square.
Select the port orders independently. The disjoint paths of unit edges must include all cities.
Each path can have a different positive length.

The [square-chain theorem](SquareChainBound.lean) gives a half-integral extreme subtour point and **`6k` equally weighted Hamiltonian tours**.
Their mean cost is at most `4(c·x)/3` for all symmetric metrics `c`.
One positive integer `k` works for the base rotation.
This same `k` works for all values of `n`, all port orders and all path lengths.

For example, use two vertices with `d ≥ 3` parallel edges in arbitrary cyclic orders.
Each order has two or more color changes.
If all base degrees are three or more, the [quotient](ChainCycleCuts.lean) is simple.
The [cycle-cut test](CycleCuts.md) then fails.
There is no upper limit on the degrees.
The uniform choice of `k` here uses the chain structure. The general square theorem allows `k` to depend on the point.

#### A perfect matching on the marks

The [auxiliary cubic graph](RotationMixture.lean) has one vertex for each mark.
Connect the two marks of each base edge. Add the edges of each cyclic order.
A cyclic order of length two gives two parallel edges.

Assume that at most one vertex has incident edges of different colors.
Then the colors on the base edges change at most two times.
Thus the base edges all have the same color.
Each cyclic edge has an end where all three edges have the same color.
Thus all edges have the same color. This gives the cut condition for the cubic matching theorem.

The [integer cover](RationalSplitCover.lean) has `3k` perfect matchings.
Each edge occurs `k` times.
The proof uses the minimum cost matching inequality and [finite separation](IntegralLoads.lean).
Different base graphs can use different values of `k`.

#### Two tours for each matching

A chain is matched if its two terminal marks are paired in the matching.
Use the [two choices](ChainChoice.lean) with equal weights.

- A matched chain uses all cross edges. Double one row edge at the first or second internal vertex.
  This row connects the two paths there. The pairs of cross edges [connect the other rows](SquareChainLinks.lean) along the chain.
- An unmatched chain uses one cross edge at each square.
  The [terminal rows](SquareChainRows.lean) and one row at each internal vertex give the necessary connections.
  Exchange the cross edges at the second square between the two choices.
  This [reverses the selection](ChainFlip.lean) of a specified row at each of the first two internal vertices.

At each specified row, the sum of the two counts is two on a matched chain and one on an unmatched chain.
The overall mean is `(1/3)·1 + (2/3)·(1/2) = 2/3`.
The [complete calculation](SquareChainAverage.lean) gives mean use at most two thirds on each square edge and four thirds on each unit edge.

The [cut proof](RotationCuts.lean) uses the fact that each square has an end at an internal vertex of degree two.
The [walk proof](SquareChainConnected.lean) gives connectivity before shortcuts.
The [tour proof](SquareChainMixture.lean) applies to each matching cover of the auxiliary graph.

### Three tours for a bipartite system of squares

Start with a finite nonempty directed multigraph. Use these conditions.

- Each vertex has two incoming arcs and two outgoing arcs.
- Each nonempty proper set of vertices has two or more arcs to its complement.
- The graph is bipartite. Each arc joins different classes.

For example, on an even cycle put one arc in each direction on each edge.
Two directed Hamiltonian cycles can use different orders on the same vertices.
If each cycle alternates between the same two classes, the union satisfies the conditions.

Use one disjoint path of positive length for each arc. Its first city is the tail and its last city is the head.
At each vertex, connect the two outgoing tails to the two incoming heads in all four ways.
These four edges give a square. Give the path steps weight one and the square edges weight one half.

The [theorem](BipartiteSquares.lean) gives a feasible subtour point `x` and three tours, all independent of the metric.

For each symmetric metric `c`, the sum of the three tour costs is at most `4(c·x)`.
The number of squares and the path lengths have no upper bound.

#### Two choices of outgoing arcs

Color one outgoing arc red and the other blue at each vertex.
The [choice theorem](TwoSelections.lean) makes each color connected after removal of the directions.
This specializes [Edmonds' theorem on disjoint branchings](https://www.lamsade.dauphine.fr/~cornaz/Enseignement/M2_MODO/DATA/B5.PDF#page=52) with the directions reversed.

Extend a red tree towards one root. For blue, keep a free exit from each nonempty set that does not contain the root.
A [minimum obstruction](TwoExits.lean) to a red extension would have only one free exit.
Its unreached vertices have two exits in the full graph.
Thus one arc from an unreached vertex can enter the reached part of the obstruction.
If that arc has an obstruction, the intersection gives a smaller one.

#### The two pairings at each square

Use one [Euler circuit](SquareOrder.lean) to pair outgoing arcs with their predecessors.
These square edges give one cycle `A` on the rail labels.
Bipartiteness gives even length to each cycle of the complementary edges `B`.

The [cut proof](SquareBoundary.lean) gives four or more square edges across each nontrivial cut of the labels.
If the cut divides a cycle of `B`, it has two or more edges of each pairing.
If the cut has no edge of `B`, the two exits force two squares with different colors on their outgoing labels.
Two edges of `A` cross the cut at each such square.
The [objective](SquareObjective.lean) is independent of the Euler circuit.

#### Construction of the three walks

Let `P` be the set of edges in `A` at red outgoing tails.
Select each second edge on each cycle of `B`.
At a red outgoing tail, remove the edge of `B` if selected. If not, add it.
The [set](SquarePhase.lean) `Q` from this rule has the same odd boundary on the labels as `P`.

| Walk | Single square edges | Double square edges |
| --- | --- | --- |
| First | All of `A` | None |
| Second | `P` and `Q` | Edges of `B ∖ Q` at red outgoing tails |
| Third | `A ∖ P` and `Q` | Edges of `B ∖ Q` at blue outgoing tails |

The second walk connects the red tail at each square to the two incoming heads.
Connectivity of the red arcs gives [connectivity of all rail labels](SquareFans.lean).
The blue arcs give the same property for the third walk.
Use a rail one time for odd endpoint parity and two times for even parity.
Each rail has four copies in total. Each square edge has two.

The [three tours](SquareCircuit.lean) follow by Euler circuits and metric shortcuts.
The construction also applies without bipartiteness if one Euler circuit gives even cycles in `B`.
The proof does not give this condition in general.

#### Two odd cycles at one square

Fix an Euler circuit and a square `z`.
On each cycle of `B`, count the outgoing labels at squares other than `z`.
Assume that each count is even.
This includes two odd cycles through `z` if all other cycles are even.

The [transfer theorem](SquareTransfer.lean) gives the same three-tour bound.
Give the red edge of `A` at `z` to the third walk.
Keep the allocation of the double edges by color.

- **Parity.** On each cycle of `B`, count the ends of the remaining red edges of `A`.
  At each square other than `z`, the two ends lie on the cycles of the two outgoing labels, with multiplicity.
  The [counts are even](ExceptSquares.lean).
  Thus a [set of edges](OrbitParity.lean) `Q ⊆ B` has the required odd boundary.
  Its complement in `B` has the same boundary.
- **Connectivity.** The third walk gains an edge.
  The second walk has at most two components.
  All of `B` can [connect them](SquareRepair.lean).
  If this fails, some cut has no edge of `B` and no remaining red edge of `A`.
  Only `z` can then have outgoing labels on different sides, contrary to the two-square cut property.
  Thus [one of the two choices](OneRepair.lean) of the common correction suffices.

A condition on the directed graph suffices for each Euler circuit.
Color the vertices with two colors. Exclude loops.
The two arcs into one specified vertex must keep the color.
All other arcs must change color.
[Color changes](OrbitChanges.lean) on each cycle of `B` have even count.

For example, double each arc of an odd directed cycle of length three or more.
Change color at each vertex after the first. The last vertex has the same color as the first.

The argument does not apply to arbitrary sets of odd cycles.

### Three tours from cyclic orders on a graph

Use a finite multigraph `R` with one or more edges.
Give its vertices three colors. Adjacent vertices must have different colors.
Each nontrivial cut must have three or more edges.
Parallel edges are permitted.

Select a cyclic order of the edge ends at each vertex. Use one rail for each edge end.
Write `A i` for the next end after `i` at its vertex.
For each edge of `R` with ends `i,j`, make one square.

- The direct pair joins the tail of rail `i` to the head of rail `A i`, and likewise for `j`.
- The cross pair joins the same two tails to the opposite heads.

The rails are disjoint paths of positive length and contain all cities.
The [theorem](RotationSquares.lean) gives a feasible subtour point `x` with weight one on each rail step and one half on each square edge.
It gives **three fixed tours** with total cost at most `4(c·x)` for all symmetric metrics `c`.
The proof can use different cyclic orders at different vertices.

For example, use two vertices with parallel edges.
The two orders give [two directed Hamiltonian cycles](OrderSquares.lean) on the squares.
They can have different orders. This example works with two or more squares, of even or odd order.

#### How to select the pairs

The [packing lemma](SquarePacking.lean) gives three connected sets of edges `W₀,W₁,W₂` on all vertices of `R`.
Each edge belongs to at most two sets.
These sets suffice even if the minimum cut is smaller.
For example, two distinct edges suffice for the graph on two vertices.

For each set `P` of edges, let `r(P)` be the number of components of `R − P` minus one.
For a connected graph, `3r(P) ≤ 2|P|` for all `P` suffices by the integral repair theorem.
A minimum cut of three gives this bound. Add the cut sizes of all components when there is more than one component.

Use one walk for each color `t`.
Start with the direct pairs. A switch replaces a direct pair with the cross pair.
For each walk, [switches in a subset](SquareConnect.lean) of `Wₜ` give one cycle on all rail labels.
The proof identifies the two outgoing labels at each permitted square and takes an Euler circuit.
Thus no square has switches in all three walks.

#### How to keep the connections

At each square, give the direct pair to one walk without a switch there.
Give the cross pair to the other two walks.
In addition, each walk receives all direct edges of its own color.

The [choice rule](SquareColors.lean) gives priority to the color missing at the two ends of the edge of `R`.
If that color has a switch, select a different walk without a switch.
Thus a walk that must replace its direct pair with the cross pair has one more direct edge.
This edge and the cross pair [connect all four labels](SquareSchedule.lean).
Each walk keeps the connections of its cycle.

Use each rail one time in each walk. Add a second copy in the walk of its color.
The [parity argument](ColorWalk.lean) uses a full permutation and the cycles of that color.
Each square edge has two copies in total. Each rail has four.
[Euler circuits and shortcuts](ColorTours.lean) give the tours.

#### The cut count on the rail labels

If a cut divides cycles of each pair, each pair contributes two or more edges.
If no cross edge crosses the cut, a divided square gives direct edges in two different color classes.
[Each class supplies two or more edges](SquareCutPair.lean).

If no direct edge crosses the cut, connectivity requires a divided square.
One switch set omits this square and remains connected. Thus a second square must also divide.
Each of the two squares gives two cross edges.

The [subtour proof](SquareColorPoint.lean) uses this lower bound of four.
The three colors belong to vertices of `R`, independent of the lengths of the cycles on the rail labels.
These cycles can have odd length.

### Independent choices of the cross pair

The [tree theorem](TwistTours.lean) permits two options for the cross pair at each square.
The choice at one square is independent of the other squares.

Use a loopless multigraph with three spanning trees.
Each edge occurs in at most two trees.
Give each vertex one of three colors.
Each edge **outside the union of the trees** must have ends of different colors.
There is no color restriction on the other edges.

Use a cyclic order `a` of the marks at each vertex.
Each mark has its own rail. The direct edge at mark `p` joins successive rails `a p` and `a (a p)`.
The port orders at the two marks of an edge specify its cross pair.
Each rail has positive length. Each city occurs on exactly one rail.

The point has weight one on rail steps and one half on square edges.
[Each nontrivial cut of the rail labels](TwistCuts.lean) has four or more square edges.
The point is subtour feasible. Three fixed tours have total cost at most four times its cost for each symmetric metric.

#### Connectivity after the switches

Start with direct pairs. Switch to the cross pair on a spanning tree.
This [connects the labels](TwistTree.lean) for all choices of the cross pairs.

The [parity lemma](SquareTree.lean) requires that each label occurs at two corners.
Select a minimal set of switches that connects all labels if all direct edges also remain available.
Suppose that the selected pairs alone miss a cut.
Some omitted direct edge crosses this cut. Remove the switch at its square.

Minimality gives a second cut. It puts the two direct edges on different sides and crosses no other available pair.
Without this switch, the selected pairs cross the intersection of the two shores exactly one time.
Each label has degree two, which precludes one crossing.

#### When the two ends have the same color

Suppose that only one tree uses the edge and the two ends have its color.
Give that walk **two copies of each cross edge**.
Give each other walk the direct pair. This keeps all three choices of the trees.

In all other cases, give the direct pair to one walk and the cross pair to the other two.
Add the direct edge at each mark to the walk of its color.
The [choice rule](TwistColors.lean) ensures that a walk which must change its pair also has a direct edge.
The [three edges connect the four labels](TwistLinks.lean).

Give each walk one copy of each rail and a second copy of each rail of its color.
The [degree and cost calculation](TwistWalk.lean) gives even degrees, four copies of each rail step and two copies of each square edge.
These counts apply before the shortcuts.

For a proper coloring, three connected edge sets with the same multiplicity limit suffice.
Select a minimal connected subset of each set. This gives the tree condition.

### Degree bounds for three tours

The [degree theorem](DegreeSquares.lean) gives three fixed tours for each of two classes of base graphs.
Use the same squares, arbitrary twists and disjoint rails as above.
The base graph must have no loops. Each nontrivial cut must have three or more edges.

- For a simple base graph, maximum degree **17** suffices.
- For a multigraph, use an order in which each vertex has at most **11** edges to lower vertices.
  Count parallel edges independently. There is no limit on the maximum degree.

A proper coloring with three colors is not necessary.
The degree and cut conditions apply to the base graph. Its edges specify the squares of the subtour point.

#### Which edges can the trees cover?

Let `H` be a set of required edges in a connected graph `R`.
Write `H[S]` for the edges of `H` with the two ends in `S`.
Let `r(P)` be the number of components of `R − P` minus one.
The [tree test](TreeCoverage.lean) is necessary and sufficient for three spanning trees with these properties.

- Each edge occurs in at most two trees.
- Each edge in `H` occurs in one or more trees.

The test uses two inequalities.

```
3r(P) ≤ 2|P|                     for each set P of edges
|H[S]| ≤ 3(|S| − 1)              for each nonempty set S of vertices
```

Use three states with no free edges in the [interval theorem](RepairInterval.lean).
The upper limit is two. The lower limit is one on `H` and zero elsewhere.
The first inequality is the upper limit test.
To get the [lower limit test](TreeShore.lean), add the second inequality for the components of `R − P`.
For the converse, keep only `H[S]` and apply the lower limit test to the deleted edges.
All vertices external to `S` are then isolated.

#### How to select the colors

The cut condition implies the first inequality.
Give each vertex one of three colors. Use all monochromatic edges as `H`.
The second inequality suffices to apply the tree theorem.

For a simple graph, [minimize the number of monochromatic edges](DescentDegree.lean).
For each vertex, count the adjacent vertices of each color.
The count for its own color must be a minimum.
At degree 17 or less, at most five incident edges are monochromatic.

On a set of size `s`, the [internal monochromatic degree](TreeDegree.lean) is at most `min(5, s − 1)`.
The degree sum is at most `6(s − 1)` for all positive `s`.
This gives the second inequality.

For the order condition, [select the colors in order](DescentColors.lean).
At most eleven incident edges go to lower vertices.
For one color, at most three of these edges go to a vertex of that color.
Use this color.

[Count each internal edge at its higher end](TreeDescent.lean).
The first vertex in a set has no such edge. This gives the same inequality.

#### A limit of the test

These two thresholds are sharp for this tree and color criterion.
A [clique with edge multiplicity](TreeClique.lean) `m` has `m s(s − 1)/2` or more edges in each color class of size `s`.
For `s ≥ 2`, the second inequality implies `m s ≤ 6`.

- The complete graph on 19 vertices has degree 18. Some color class has seven or more vertices.
- The complete graph on four vertices with four copies of each edge has degree 12.
  The last vertex has twelve edges to lower vertices. Two vertices must have the same color.

In each example the tree and color test fails for all three-color assignments.
This gives no lower bound on the cost of tours.

### Six tours and perfect matchings

The matching double cover is equivalent to a [distance test on two cycle double covers](CycleCovers.md).
The proof uses [eight even classes for a specified binary flow](EightClasses.lean).
The choice of the two covers together remains open.

[Wang, Proposition 7.3](https://zenodo.org/records/24630526/files/Wang-Fixed-Terminal-Metric-TSP.pdf#page=15)
proves the matching criterion for walks on the support.
This includes the Petersen example and the relation with Berge–Fulkerson.
The [core proof](PetersenSplit.md) gives the criterion directly on the line graph.
The [split criterion](PetersenSplit.md#the-split-criterion-for-arbitrary-cap-cycles) applies to paths of different lengths and cap cycles of length two or more.
The [exact test on the ports](PetersenSplit.md#an-exact-test-for-every-path-length) also permits paths of at most `q` steps.
For `3k` walks, it suffices that each path has more than `k` steps.
The results below also give necessary conditions for fixed Hamiltonian tours with unrestricted shortcuts.

Use a simple cubic graph with `m` edges. Give its three edge ends at each vertex a cyclic order `R`.
Each partition of the edges into two nonempty classes must split the incident edges at two or more vertices.
Make one triangle of weight one half at each vertex. Replace each graph edge with a rail of `L` unit edges.
The [subtour point](SubdivisionPoint.lean) has `m(L + 1)` cities, with a different city for each rail end.

These points are [half-integral extreme points](RailOdd.lean) of the subtour relaxation.
For three or more cities, it suffices that all strictly fractional edges lie on vertex-disjoint odd cycles.
In a strict convex combination, the two terms must agree on each edge of weight zero or one.
The degree equations force differences on consecutive cycle edges to have opposite signs and the same magnitude.
An odd cycle forces each difference to be zero.

On a rail expansion, the edge-indicator test gives an integer for each entry of `2x`.
A strictly fractional edge thus has value one half and must occur on a cap.
The extreme point proof applies when all cap cycles have odd length.

A [fixed mixture](FixedMetrics.lean) selects the Hamiltonian tours and their weights before the choice of a metric.
Its expected cost must be at most four thirds of the cost of the point for all symmetric metrics.
All edges of the complete graph are available.
It suffices to test positive metrics. Add a small positive constant to all off-diagonal costs to prove this.

| Tour condition | Equivalent matching condition | Sufficient rail length |
| --- | --- | --- |
| [At most five tours](SixTours.lean), arbitrary weights | Three disjoint perfect matchings | `L ≥ 40m + 13` |
| [At most six tours](SixTours.lean), arbitrary weights | Six perfect matchings that cover each edge two times | `L ≥ 40m + 13` |
| [3k tours of equal weight](MatchedTours.lean), `k ≥ 1` | 3k perfect matchings that cover each edge k times | `L ≥ (8m + 2)k + 3` |

The second row gives the condition in the [Berge–Fulkerson conjecture, Conjecture 1.2](https://math.gsu.edu/gchen/files/2022/Tokar22.pdf#page=2).
The theorem relates two existence statements. It does not give a double cover for a general cubic graph.
The four-thirds conjecture permits the choice of a single tour after the choice of metric.

The [cubic graph theorem](CubicTours.lean) applies to each finite, simple, connected, bridgeless cubic graph.
It gives a [dart](CubicDarts.lean) to each end and proves the three equivalences on the same point.
To check the [partition condition](CubicCuts.lean), give each vertex the majority color of its three edges.
A single minority end would give a bridge.
The [matching theorem](CubicMatching.lean) uses perfect matchings in the cubic graph.

#### From perfect matchings to tours

Use two copies of each matched rail and one copy of each other rail.
On each triangle, omit the side opposite the matched end. The two other sides connect the three ends.
This gives a connected Eulerian walk.

Let the matching probability of each edge be one third.
The mean count is four thirds on each unit edge and two thirds on each triangle edge.
The [shortcut proof](TriangleCoverTours.lean) preserves the number of choices and their weights. It applies to arbitrary positive rail lengths.

#### From tours to perfect matchings

Use one metric for each graph edge `i`.
Give each step of rail `i` price five, each other step price four and all triangle edges price zero.
A [bit vector](RailRoutes.lean) records the unit edges of a path modulo two.
A test on an interval of a rail and tests on unions of triangles specify its boundary.
The [minimum price](RailPrices.lean) for each pair of cities gives a symmetric pseudometric by addition modulo two.

For a tour, select one such vector on each arc. Let `T` be the total number of unit steps.
All steps of a rail have the same parity. Let `D` be the rails with even parity.
The [cut counts](RouteCounts.lean) give these bounds.

- A rail of odd parity needs `L` or more steps. A rail of even parity needs `2(L − 1)` or more.
  Two missing steps would isolate an interval.
- Each triangle has an even number of incident odd rails. Thus `3|D| ≥ m`.
  Equality makes `D` a perfect matching.
- The [total count](RailBudget.lean) satisfies
  `T ≥ mL + |D|(L − 2) ≥ B`, where `B = (4mL − 2m)/3`.

Suppose `L ≥ 8m + 4`. If all choices have `T ≥ B + (L − 2)/4`, use an arbitrary perfect matching.
The excess in the base cost is then `L − 2` or more.
If a choice has a smaller total, select it. Its even rails give a perfect matching.

For this smaller total, the [step count for each arc](ShortRoute.lean) is strictly below `11L/8`.
After removal of one arc, the other arcs must use all but at most one step of each rail.
Otherwise no arc crosses the interval between two missing steps, since the two steps have equal parity.
Thus the removed arc uses at most one step on each odd rail plus its excess above `L`.
The sum of the excesses is below `(L − 2)/4`.

On each odd rail, select a step that the arc does not use.
On each even rail that the arc uses, select one step of the arc.
These cuts assign the two ends of the arc to two vertex triangles, possibly the same one.
Each selected step of the arc on a matched rail needs an end in each of its triangles by parity.
Matched rails have disjoint ends. Thus the arc uses [at most one matched rail](RailVertices.lean).

This gives the bound `L + m + (L − 2)/4 < 11L/8`.
Two distinct choices for the same arc differ on [three or more complete rails](RouteSeparation.lean) by simplicity.
Thus the short choice remains optimal if one rail has price five.

One matching `D` thus works for all price tests.
The [cost of the tour](RailTilt.lean) for test `i` has the lower bound

```
4B + L + (L − 2) 1[i ∈ D].
```

The cost of the subtour point is at most `4mL + L`.
Thus in the [resulting distribution of matchings](MatchingMasses.lean) each edge has probability at most

```
(L + 8m) / (3(L − 2)).
```

#### Consequences of the probability bound

At the stated length for equal weights, the bound is strictly below `(k + 1)/(3k)`.
Thus the count on each edge is at most `k`. The three counts at each vertex sum to `3k`, which forces equality.

For `L ≥ 40m + 13` the probability bound is strictly below `2/5`.
The [strict bound](RailRigidity.lean) suffices for six or fewer sets of edges.
Each set only needs odd degree at each cubic vertex.

If two sets are disjoint, each has degree one at each vertex. The remaining edges give a third perfect matching.
If all pairs intersect, each pair of weights sums to less than `2/5`.
Thus five sets cannot suffice. With six sets, no edge occurs in three sets.
Those three weights would sum to less than `2/5`.
The other three would sum to less than `3/5` by addition of the three pair bounds.

At each vertex the six sets give six or more incidences. Each of the three edges has at most two.
Thus each set gives a perfect matching and each edge occurs two times.
The strict inequality is necessary for the conclusion about five sets.
Delete one of the [six Petersen matchings](PetersenTours.lean). The other five with equal weights give edge probabilities at most `2/5`.
The Petersen graph has no three disjoint perfect matchings.

The [support theorem](TourSupportLimit.lean) applies to each finite index set `J`.
One length `L ≥ C(J)(m + 1)` suffices.
For that length, the tours exist if and only if perfect matchings on the same index set give each edge probability one third.
The weights can change.

For a [uniform tolerance](MatchingLimit.lean), use one subset of indices for each edge.
This subset contains the indices of all matchings that include the edge.
Each subset gives an upper bound of one third on its total weight.
Only finitely many systems of these inequalities occur for a fixed `J`.
For each infeasible system the total positive excess has a positive minimum on the simplex.

Thus a sufficiently small excess in each row implies feasibility after a change of weights.
At each vertex the three probabilities sum to one. Thus all three equal one third.

With [fixed counts on the unit steps](RailWalkCover.lean) the shorter length `L ≥ k + 3` suffices.
If `3k` walks use each step at most `4k` times in total, [at most k walks](LongRail.lean) can have even parity on a rail.
The proof needs only the cuts of rail intervals and the parity at each triangle.
This count hypothesis does not permit changes of path when prices change.

For [full edge budgets](RailWalkBudget.lean), `L > k` suffices.
The cut of a whole rail has weight two. Each walk crosses it two or more times.
A walk that omits a step must cross it four or more times.
The total budget of `8k` limits the number of such walks to `k`.
The [proof](PetersenSplit.md#a-sharp-threshold-for-three-walks) gives a common step on each rail.

#### A test on the Petersen graph

The [Petersen expansion](PetersenRotor.lean) has 15 rails and 10 triangles.
Each [perfect matching](PetersenFactors.lean) uses one or five spokes.
In a cover by `3k` matchings, let `a` be the number with five spokes.
The total spoke count gives `3k + 4a = 5k`. Thus `k` must be even.
Six explicit matchings give a double cover.

The [line graph split](PetersenSplits.lean) on 15 vertices has no uniform cover by three Eulerian multigraphs.
The proof needs only even degrees and the odd incidence condition.
The [proof and scope](PetersenSplit.md) give the relation to the conjecture in the preprint on bounded excess.

The [tour and walk bounds](PetersenTours.lean) have these consequences.

| Constraint | Sufficient length | Result |
| --- | --- | --- |
| [`3k` connected spanning Eulerian walks](PetersenWalks.lean) with total use at most `4k x` | All positive lengths, possibly different | Possible if and only if `k` is even or the shortest rail has at most `k` steps |
| Three connected spanning Eulerian walks on the support with at most four uses of each unit edge in total | `L ≥ 4` | No such walks, including at 75 cities |
| `3k` fixed tours of equal weight for all metrics, odd `k` | `L ≥ 122k + 3` | No such tours, even with arbitrary shortcuts |
| Fixed tours of arbitrary weights for all metrics | `L ≥ 613` | Six are necessary and sufficient |

The first row gives the [exact threshold](PetersenSplit.md#a-sharp-threshold-for-three-walks) on this family.
The other rows use equal lengths. Those lengths need not be minimal.
The last row gives an example on 9,210 cities.
In that example, the six tours can have equal weights.

At length four, the [three-color condition](PetersenComplements.lean) also fails.
Give each unit edge two copies and each cap edge one copy.
Three connected even complements give three walks with four uses of each unit edge in total.
This contradicts the first row of the table.

The [edge count theorem](PetersenCounts.lean) applies to each representation of `2x` by edge copies.
Labels and endpoint orders can be arbitrary.
The six matchings give the bound of four thirds on the same point.

### A fixed proportion can increase the factor

[The nine-city example](NineTurnData.lean) uses the fifteenth data row of the
[Bonn tables of Cook, Hougardy and Petrich](https://bonndata.uni-bonn.de/dataset.xhtml?persistentId=doi:10.60507/FK2/JK95PC), version 3.
The city labels here start at zero.
Lean checks [subtour feasibility and the metric](NineTurnFeasible.lean) directly from the tables.

| Condition on the array | [Minimum factor](NineTurnSeparation.lean) |
| --- | ---: |
| Shortcut equations only | 12/11 |
| Two arms in the support | 12/11 |
| `U = (t − 1)x` | 23/21 |
| `T = (t − 1)P` with a balanced pairing | 23/21 |

The metric gives `c·x = 44/3`. [Each tour costs 16 or more](NineTourMinimum.lean).
Let `r` count crossings of `{0,1,2,3}`. Let `m` count tour edges in the matching `{05,14,27,38}`.
Let `b` count tour edges in `{01,13,45,48,57,78}`.
The tour cost is `18 + r − 2m + 2b`.

Since `r` is even and `m ≤ min(4,r)`, a cost below 16 implies `r = m = 4` and `b = 0`.
The degree equations then permit connections between `{0,3,5,8}` and `{1,2,4,7}` only through city 6.
The two subtour inequalities imply a minimum degree of four there.

Each turn at city 7 with an arm to city 0 saves two or more units for each unit of weight.
[An arm price](TurnArmPrice.lean) gives the inequality

```text
16 + 2 U(7,0) ≤ (44/3)t.
```

Thus each optimal array has `U(7,0) = 0`, although `x(7,0) = 1/3`.
The fixed proportion gives `U(7,0) = (t − 1)/3`, which implies `t ≥ 23/21`.

[Two explicit mixtures](NineTurnMixtures.lean) give the lower bounds.
The first uses eleven tours with multiplicity and one pair of neighbors at each center.
The second uses 63 tours with multiplicity and satisfies all the subset bounds.
The difference is `1/231`. The two factors are below four thirds.

## Finite checks on shortcut weights

### Minimum shortcut factors on six to eleven cities

The [Bonn tables, version 3](https://bonndata.uni-bonn.de/dataset.xhtml?persistentId=doi:10.60507/FK2/JK95PC)
give one representative for each class of extreme points.
Two points share a class if their weighted support graphs are isomorphic.
Each size includes one tour. The tests are invariant to permutations of the cities.
Row numbers count data rows from one.
The unrestricted maxima agree with [Cook, Hougardy and Petrich, Table 4](https://arxiv.org/pdf/2603.12995v5#page=5).
Their fifth version reports the general maximum through 16 cities and the half-integral maximum through 18.
Those computations give the unrestricted ratio. The four tests below compare restrictions on the turns.

The [factor test](experiments/turn_factors.py) minimizes `t` with four conditions.
The first permits all turns. The second uses only support arms.
The third fixes the arm weights to `U = (t − 1)x`.
The fourth also imposes all subset bounds on the pairing.
The last test fixes `t = 4/3` with all subset bounds.

| Cities | Classes | Maximum in all four tests | Row at maximum | Increase from fixed proportions | Largest increase | Balanced at 4/3 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 2 | 10/9 | 2 | 0 | 0 | 2 |
| 7 | 3 | 9/8 | 3 | 0 | 0 | 3 |
| 8 | 13 | 8/7 | 3 | 0 | 0 | 13 |
| 9 | 56 | 7/6 | 4 | 3 | 1/231 | 56 |
| 10 | 462 | 20/17 | 294 | 76 | 1/110 | 462 |
| 11 | 4,973 | 19/16 | 489 | 1,470 | 4/323 | 4,973 |

The support restriction did not increase the minimum on these 5,509 inputs.
Fixed arm proportions increased it on 1,549 inputs.
The subset bounds did not change the result.
At each size one representative gave the maximum for all four tests.

**For each of these sizes, the table gives the sharp uniform factor for all four conditions.**
For each extreme point, interpolate between its balanced minimum and four thirds.
This gives one common interval from the maximum in the table to four thirds.
[The extension from extreme points](#a-common-factor-on-a-face) then applies to each factor in this interval.
At the lower endpoint, the unrestricted test on the row at the maximum excludes each smaller uniform factor.

For each real input, at least one balanced pairing gives this bound.
It does not imply that each balanced pairing works. It does not prove equality of the four minima for each real input.
Lean checks the general extension. The list of extreme points and the numerical certificates are external inputs.

Set `s = t − 1`. The program uses turn weights `T`, with subset bounds scaled by `s` in the balanced tests.
At `s = 0`, the residual equals the input and [a balanced pairing exists](BalancedTurns.lean).
The program adds tour columns as necessary.
The checks use integer arithmetic for all primal equations, inequalities, dual bounds and equality of the two objective values.

A tour with positive weight can use only input edges and possible shortcuts.
The dual check covers all such tours. The temporary variables in the initial program must have zero weight.

Run from the project root. The test checks the SHA-256 digest of each input file.

```sh
(
  set -e
  root="$PWD"
  data=$(mktemp -d)
  cd "$data"
  base=https://bonndata.uni-bonn.de/api/access/datafile
  curl -fsSL "$base/16109" -o vertices6.txt
  curl -fsSL "$base/16118" -o vertices7.txt
  curl -fsSL "$base/16117" -o vertices8.txt
  curl -fsSL "$base/16108" -o vertices9.txt
  curl -fsSL "$base/16112" -o vertices10.txt
  curl -fsSL "$base/16106" -o vertices11.txt
  uv run --no-project --with numpy==2.5.5 --with scipy==1.18.1 python "$root/experiments/turn_factors.py"
  uv run --no-project --with numpy==2.5.5 --with scipy==1.18.1 python "$root/experiments/turn_arms.py"
  cmp zero_arms.csv "$root/experiments/zero_arms.csv"
  echo "$data/turn_arms.csv"
)
```

### One cost identifies all possible turns

A positive turn must have zero slack for **each** cost that attains the bound.
A tour on three cities with distances on a line shows why the opposite implication needs a special cost.
The minimum factor is one. All turn weights are zero, but the middle city gives a tight triangle.

[Strict complementarity](StrictAlternative.lean) gives one cost and one array with a stronger property.
At the minimum factor, the cost has positive value on the input.
A triangle on three distinct cities is tight for this cost if and only if its turn has positive weight in this array.
Thus the array uses all turns that can occur in an optimum.
Different optima can give different weights.

[The proof](MetricDetours.lean) applies to free turns and to support turns.
The support version tests only allowed triangles.
One cost identifies all forced zero arms.
An arm has weight zero in all feasible arrays at this factor if and only if all its allowed turns have positive slack.

For the proof, put the triangle inequalities and the tour lower bounds in one finite system.
Select a cost with positive slack on each row that can have positive slack.
The sum of individual witnesses has this property.
For each other row, the finite alternative gives a nonnegative dependence with positive weight on that row.
Add these dependences. Divide by the total coefficient of the tours.

At a minimum factor, add one row for the input.
A positive coefficient on that row would give the bound at a smaller factor.
Thus this coefficient is zero, and the cost has positive value on the input.
At other feasible factors the support result identifies forced zeros, but the input value can be zero.

### Forced zero arms and tight cuts

The [arm table](experiments/zero_arms.csv) covers all 536 representatives on six to ten cities.
An entry `v>a` means that `x(v,a)>0` and **each** optimal array has `U(v,a)=0`.
City numbers start at zero.
The columns `zeros` and `support_zeros` give the unrestricted and support results.
Each row shows all tight cuts with two or more cities on each side.
The list gives the shore without city zero.

The [arm test](experiments/turn_arms.py) finds one array and one cost for each minimum.
It checks the tour bound and all allowed triangles with integer arithmetic.
Each positive turn has zero slack. The check also requires positive weight on each allowed turn with zero slack.
Thus each zero turn in this array has positive slack and has weight zero in all optimal arrays.

The five tour inputs have factor one. All their 80 arms have zero turn weight.
On the other 531 inputs the two tests give the same 61 forced zeros in 16,656 positive arms.
There are three on two nine-city inputs and 58 on 44 ten-city inputs.

- The edge weight was the minimum positive weight of the input in all 61 cases.
  It was one third in 56 cases and one quarter in five.
- Each affected city had one forced zero. The opposite arm always had positive weight in the test array.
- One nontrivial tight cut separated the ends in two cases.
  Three cuts separated them in six cases, four in 40 cases and five in 13 cases.

Fixed proportions increased the factor on all 46 affected inputs.
They also increased it on 33 other inputs where a single optimal array could use each support arm.

The commands above also produce `turn_arms.csv` with one row for each positive arm.
The columns give the arm weight, minimum triangle slack for that arm, and the tight shores that contain its center.
Each cost has minimum tour cost one. A positive slack identifies a forced zero.
Different optimal arrays can give different positive arm weights.

### The structure at a maximum ratio

[Cook, Hougardy and Petrich, Section 2](https://arxiv.org/pdf/2603.12995#page=4) normalize the minimum tour cost to one in their gap program.
The [compactness proof](MetricMaximum.lean) uses the reciprocal normalization `c·x = 1`.
Each distance is at most one half by the subtour constraints and triangle inequalities.

If a metric gives a strict gap for `x`, a normalized metric attains a maximum ratio `t` above that bound.
At this ratio, the [residual belongs to the convex hull of optimal tours](TightTurns.lean).
The slack identity gives `c(v,a) + c(v,b) = c(a,b)` for each positive turn.
If `t > 1`, the turn mass is positive at each center.

In a [smallest violation](PositiveObstruction.lean) of four thirds, the maximum metric has positive distances between distinct cities.
Each positive turn then has a [shortest path through two support edges](SupportGeodesics.lean).
For each center `v`, there are cities `u,i,j,w` with these properties.

- `x(v,i) > 0` and `x(v,j) > 0`,
- an optimal tour uses `uw`, and
- `c(u,i) + c(i,v) + c(v,j) + c(j,w) = c(u,w)`.

The two end segments can have length zero.
A [descent to shorter edges](TightNeighbor.lean) gives the two neighbors.
An [extension to longer edges](OuterTightEdge.lean) gives an edge of positive weight in the optimal mixture.
The same metric works at each city. The optimal tour can change with the city.
The exclusion of such a configuration for `t > 4/3` remains open.

### Fractional paths with fixed ends

A graph is two-tough if the removal of `s` vertices leaves `q ≥ 2` components only when `s ≥ 2q`.
[Chen and Tang](https://arxiv.org/abs/2612.16583) report fractional Hamiltonicity for two-tough graphs with three or more vertices.
The [path theorem](FractionalEndpoints.lean) permits each pair of distinct endpoints in such a graph.
The endpoints can be nonadjacent.

The path table has degree one at each end and degree two elsewhere. All entries are nonnegative.
It uses only graph edges. The addition of one edge between the ends gives a subtour point.

The proof uses [one new vertex](EndCycle.lean) adjacent only to the two ends.
The removal of `s` vertices leaves at most `1 + floor(s/2)` components in this graph.
If the new vertex is isolated, the separator contains the two ends.
The [fractional cycle theorem](SupportCycles.lean) applies.
The two edges at the new vertex each have weight one. Its removal gives the path.

For **real triple weights**, [the same path result](ForcedPrice.lean) survives the removal of edges of total `y`-weight below `1/3`.
The [separator inequality](RobustTripleCuts.lean) bounds the loss by three times the removed weight.
A loss below one preserves the integer separator bound.
Each edge of positive weight in `y` can have weight one in a subtour point on the same support.
The point can change with the selected edge.

This gives a [necessary condition](ObstructionPrices.lean) for a violation of the first closure.
Let `c` be a symmetric integer cost. Suppose `c·y < M` and `c·z > M − 1` for all subtour points `z`, with `M` an integer.
Use signed integer prices `p` with `Σ p(i) = M`.
Let `F` contain the edges with `2c(i,j) > p(i) + p(j)`.

- If the prices have common parity, `y(F) ≥ 1/3`.
  If `y(F) < 1/3`, a path without edges in `F` can close on an edge with a discount of one or more.
- If some prices are even and others are odd, `y(F) ≥ 1`.
  If `y(F) < 1`, a [subtour point](SupportCycles.lean) uses no edges in `F`.
  Each edge across the parity cut saves a minimum of one half. The cut has weight two or more.

## Triple projections and tour mixtures

### Two edges of a positive triple

The [separator bound](TripleToughness.lean) includes the internal triple mass of the separator.
If the support has `q ≥ 2` components after the removal of `S`, then

```text
2q + Σ_{T ⊆ S} λ(T) ≤ |S|.
```

For a triple `{a,v,b}` of positive weight, [one subtour point](SupportedTurn.lean) on the support has `x(v,a) = x(v,b) = 1`.
Keep only the two specified edges at `v`.
If a separator isolates `v`, it contains `a` and `b`.

Add `v` to that separator. The internal triple mass is positive.
For a separator of size `s` before this addition, the bound gives `2q < s + 1`. Thus `2q ≤ s`.
This permits the isolated vertex in the fractional cycle theorem.

Let `p(i) + p(j) ≥ c(i,j)` on the support.
Write `d(i,j) = p(i) + p(j) − c(i,j)`.
The point has cost at most `2Σ p(i) − d(v,a) − d(v,b)`.
This result applies to arbitrary real triple weights. The point can change with the specified turn.

### All first-round cuts for integral triple weights

Assume each unordered weight `λ(T)` is an integer.
For each symmetric integer cost `c`, [the rounding theorem](UnitClosure.lean) gives a point `z` with these properties.

- It satisfies all subtour constraints and uses only edges with `y(a,b) > 0`.
- Each `2z(a,b)` is an integer.
- `c·z ≤ floor(c·y)`.

Thus `y` belongs to the [first Chvátal–Gomory closure](FirstClosure.lean) for **all multiplier denominators**.
The point `z` can change with the cost. It need not be a tour.
The hypothesis concerns `λ`. The initial subtour point `x` can be real.
The theorem leaves the case of fractional triple weights open.

To prove the bound, use one row for each copy of a triple.
An assignment pairs each row with one of its vertices. Each vertex occurs in one pair.
The [price of a pair](OppositeCost.lean) is the cost of the edge opposite that vertex.
The sum `P` of all incidence prices equals `3(c·y)`.

Two assignments can agree in one row.
[The mean of their edge tables](OmittedPairs.lean) satisfies the subtour constraints if all other rows differ.
For each cut, use the side that excludes the common vertex.
The internal triple bound on that side gives the cut inequality.

Suppose all such means cost more than `M − 1`, for an integer `M`.
Each assignment has [two disjoint complements](DoubleChoice.lean).
Their total cost is an integer greater than `2(M − 1)`.
Thus each assignment costs at most `P − 2M + 1`.
The incidence table splits into three assignments, so `P ≤ 3(P − 2M + 1)`.
This gives `P ≥ 3M − 1`.

At equality, each assignment costs at most `M`.
[Some incidence](AssignmentDefect.lean) occurs in no assignment of cost `M`.
Otherwise, sum one such assignment for each incidence and subtract the full incidence table.
The residual regular table would have total cost above the bound for its number of assignments.
[Hall's theorem](DoubleChoice.lean) gives two assignments that agree only at this incidence.
Both cost at most `M − 1`, a contradiction. Thus `P ≥ 3M`.
Set `M = floor(c·y) + 1` to prove the result.

### What an integer decomposition would prove

Use a positive integer `q` and [integer counts](TripleCounts.lean) `m(T) = qλ(T)`.
The triangle of each triple gives `m(T)` copies of each of its three edges.
The resulting multigraph has multiplicity `3q y(a,b)` at the edge `{a,b}`.

[The exact packing assertion](AllDenominators.lean) requires **`3q` tours** that use all these edge copies.
**This assertion is false.** For each order of 45 or more, an [integral example](TripleMultiplicity.lean) has no such packing at `q = 1`.
The [Petersen family](TriplePackings.md) admits all even multipliers and excludes all odd multipliers below the path length.
Thus a failure at one denominator can occur in the tour hull.

The weaker assertion permits a positive multiplier `t`. The sum of `3qt` tours must equal `3qty`.
The proof of the metric bound from this assertion has three parts.

1. The [extreme points are rational](ExtremeDenominator.lean).
   The [active equations](TightExtreme.lean) have a trivial kernel, with integer coefficients of absolute value at most one.
   Cramer's rule gives a denominator `q ≤ (n³)!` for the triple weights.
2. At an extreme point, divide the sum of the tours by `3qt`.
   This gives the projected table in the tour hull.
   [Compactness, convexity and linearity](ExtremeHull.lean) extend the inclusion to real tensors.
3. [One tour costs at most the average](PackingBound.lean). The metric bound on the projection gives the result.

For a fixed vertex set, the two assertions have different bounds.

- The exact assertion needs only [finitely many indecomposable systems](IndecomposableTriples.lean).
  Record the denominator, the triple counts and the slacks of the subset inequalities.
  Subtraction of a smaller record in the coordinate order gives a feasible system.
  [Carathéodory's theorem](TripleCaratheodory.lean) gives a convex combination of at most `n³ + 1` extreme points.
  For `q > (n³ + 1)!`, the scaled combination contains one full integer summand from an extreme point.
  [Subtraction of this summand](PackingDenominator.lean) gives a smaller feasible integer system.
  Thus the bound `q ≤ (n³ + 1)!` suffices for the exact assertion.
- [Tour hull inclusion](AllDenominators.lean) is equivalent to a weaker assertion.
  There exists one positive integer `t` such that `t` copies of each system split into `3qt` tours.
  Write `F = (n² + 1)!`.
  A [minor of the tour matrix](IntegralColumns.lean) gives a [multiplier](ScaledPacking.lean) of at most `F` for each system in the hull.
  The same bound applies to all `q`.
  The factorial of `F` works for all denominators on the same vertex set.
  If each system can have its own multiplier, the test only needs `q ≤ (n³)!` and `t ≤ F`.

These factorial bounds do not make enumeration practical.
Tour hull inclusion remains open in general.
[For three and four cities](PackingBase.lean), the exact assertion holds for each positive `q`.

A [separation theorem](TourSeparator.lean) gives a different finite test for the tour hull.
For a nonnegative integer `k`, put `M = 2(k + 1)F + 1`.
It suffices to test integer metrics with all off-diagonal entries in `[M, M + 2F]`.
The ratio of the largest distance to the smallest can be arbitrarily close to one.
The constant shift preserves the gap between a projection and a tour.
Such a separation concerns only the tour hull. The constant shift changes cost ratios.

### An exact family for all denominators

Choose `q` circular orders on the cities. For each order, add one triple for each group of three consecutive cities.
[The sum](WindowPacking.lean) satisfies all the integer conditions. Its edges split into `3q` tours.

For one order `P`, the [edge counts](CycleWindow.lean) give two copies of `P` and one of `P²`.
At odd order, all three permutations are cycles.
At even order, `P²` has two orbits.
[An exchange](CycleSquare.lean) connects them. A transposition of adjacent cities in one copy of `P` restores the edge counts.

A heavy edge has weight `2/3`.
For `n ≥ 5`, each city has [at most two heavy neighbors](HeavyStar.lean).
Two such neighbors and the city give a triple of weight one. The edge between the neighbors has weight `1/3`.
A [contraction](HeavyContraction.lean) can remove the city and increase this weight to `2/3`.
The [change in edge counts](HeavyDemand.lean) gives a demand for one insertion for each contracted tour.

[Hall's inequalities](InsertionHall.lean) for these demands suffice for an [exact lift](InsertionPacking.lean).

Each [proper nonempty set](HeavyForest.lean) contains more cities than heavy edges.
Thus the heavy graph is a forest of paths or a single Hamiltonian cycle.
If a heavy path visits all cities, the closing edge is also heavy.
With `n − 1` or more heavy edges, [one order](HeavyCycle.lean) gives the full tensor.
The [exact decomposition](WindowPacking.lean) then applies for each denominator.

### Which conditions on the tours remain?

[The cycle cover theorem](TripleCovers.lean) gives `3q` permutation covers with all the specified edge counts.
Orient each triangle cyclically. Each vertex then has incoming and outgoing degree `3q`.
A perfect matching between tails and heads removes one unit of each degree.
Each cover has no fixed point, but it can have more than one cycle.
A cycle of length two uses two copies of an edge.

[One orbit for each permutation](ConnectedLayers.lean) is equivalent to the tour requirement.

There is also a [choice of centers](CountedCenters.lean) with `q` triple copies at each city.
Direct two arcs from each center to the other two cities of its triple.
Each city receives `2q` arcs. The same orientation works for each deletion of one city.
After the deletion, each nonempty proper set of the other cities has `q` or more exit arcs.

At `q = 1`, two [permutations](PermutationCenters.lean) `F, G` give the triples `{i, F(i), G(i)}`.
The three covers are `F`, `G` and `G ∘ F⁻¹`.
For even order, the [permutation signs](BalancedParity.lean) exclude three Hamiltonian covers that use one edge of each triangle in each cover.
An exact packing can use two edges of a triangle in one tour and none in a different tour.

For a set `S` with two or more vertices on each side, count the arcs from `S` to its complement.
[The total](LayerCapacity.lean) is `4q` or more.
If one cover has no departures, some other cover has two or more.
An [alternating exchange](LayerExchange.lean) can divide these departures if they lie in different orbits of the relative permutation.
At a [minimum of the sum of squares](LayerMinimum.lean), the departures of the second cover must lie in one orbit.
The minimum applies to one cut. Connectivity requires all cuts at the same time.

For five or more cities, [each extreme tensor has a tight shore](TightExtreme.lean).
This means `λ(S) = |S| − 2` for the internal triple mass, with `3 ≤ |S| ≤ n − 2`.
[Two markers can replace the shore](ShrinkTriples.lean).
The smaller tensor satisfies all triple conditions and keeps each edge in the complement.
At each vertex of the complement, the two markers receive equal shares of the initial boundary weight.
The edge between the markers has weight `2 − y(δ(S))/2`.

In [a minimum counterexample](MinimumTripleFailure.lean), each positive multiplier would fail.
Each such contraction would have a tour decomposition.
If the complement is also tight, the [marker edge](MarkerTours.lean) appears in two thirds of the tours by weight.
A proof by induction must recover the individual boundary weights when the shore replaces the markers.

For a tight shore of three cities, [a rank-one boundary suffices](RankOneBoundary.lean).
Under this condition, the three rows of weights to the complement have the same ratios.
One marker becomes one city. The second becomes a path through the other two cities.
A [mixture of these choices](ShoreExpansion.lean) restores all the edge weights.
This argument can increase the number of tours.

Thus each tight triple of a minimum counterexample has a nonzero two-by-two boundary minor.

### Reassembly across a boundary of rank three

Let `S` contain three cities. Each column has total `B(u) = Σ_{i ∈ S} y(i,u)`.
For `B(u) > 0`, the share of city `i` is `p_i(u) = y(i,u)/B(u)`.

Start with a tour decomposition of the two-marker matrix.
This matrix must keep each exterior edge and the sum of the two marker weights at each exterior city.
[These two conditions on the shares suffice](BoundaryShares.lean) to recover the full matrix.

- Each share is at most `1/2`.
- For each label `i` and distinct exterior cities `u,v` with positive column totals, `p_i(u) + p_i(v) ≥ 1/2`.

In particular, the lower bound `p_i(u) ≥ 1/4` implies the two conditions.
A [six-city family](FullRankTriple.lean) has boundary determinant `8e²/9` and satisfies the two conditions for `0 < e ≤ 4/9`.
At the endpoint, the three diagonal boundary entries vanish.
The [five-city theorem](FiveCityHull.lean) applies to the contraction because each simple two-factor on five cities is a tour.

To see the role of the two conditions, remove the markers from one tour.
If they are separate, two exterior paths remain. A path with a single city has two ends.
The two successors are distinct, and the two predecessors are distinct.
Thus each label has a total share of one or more across all four ends.
If the markers are adjacent, one exterior path remains. The other two labels for the assignment table are free.

[Assign labels jointly](BoundaryCoupling.lean) to the four positions.
The labels on one path must differ. The two paths together must use all three labels.
For two paths, the common label connects one end of each path. An internal edge connects the other two labels.
[The construction](ShorePaths.lean) also covers adjacent markers and preserves each exterior edge.
The [degree equations](SwitchShore.lean) then give the three internal edges.

[The general theorem](CorrelatedBoundary.lean) permits different shares for each tour.
Only the average counts at the exterior cities must equal the specified boundary weights.
A smallest counterexample has six or more cities.
Each tight triple must have a share below one quarter and must fail one of the two conditions above.

### The integer assignment question

For a group of `d` copies of the same exterior tour, use an integer table with four rows and three columns.
Each row gives the counts of the labels at one end.
[These conditions are necessary and sufficient](IntegerEnds.lean) for `d` assignments.

- Each row has sum `d`.
- On each path, the two counts of each label have sum at most `d`.
- Each column has sum `d` or more.

Thus each choice of four permutations of the profile `(2,1,1)` needs only four assignments.
The quarter bound is sharp if all four ends can have the same profile.
[Compatible integer tables for all groups](EndpointPacking.lean) give a packing at the initial denominator.

[Three fixed exterior tours](EndpointParity.lean) show why a joint table needs a different argument.
Their ordered ends are `(3,3;1,0)`, `(0,2;1,3)` and `(1,1;3,2)`.
The city budgets in order from zero to three are `(0,1,1)`, `(2,0,2)`, `(0,1,1)` and `(2,2,0)`.
Two copies have an assignment. One copy has none.

These budgets force two heavy edges at the first label.
The [heavy-edge theorem](HeavyStar.lean) then excludes a positive internal triple.
This obstruction applies to the joint assignment problem.
The [failure of exact packing for feasible triples](TriplePackings.md) uses a different argument.

### Why integral triples do not suffice

A [seven-city example](ProjectionGap.lean) separates the projections themselves.
The objective adds the weights of nine edges in `3y`.
Its minimum is `7/2` on all triple projections and `4` on the projections with integral `3y`.
Each term of a mixture of unit systems satisfies the latter bound.
Six tours of equal weight reproduce the fractional minimizer.

An [eight-city example](TripleParity.lean) has no decomposition into integral triple weights.
Select three cities. Each triple of positive weight contains one or three of these cities.
Each integral decomposition term would have eight triples, each with an odd count.
Their total for the selected cities would be even, but the degree equations require nine.

[A mixture of 19 tours](ParityCertificate.lean) has these projected edge weights.
The [Petersen example](PetersenCertificate.lean) uses 36 tours.
These certificates use [integer weights](TourCertificate.lean) with a common denominator.

### Support on a graph with toughness two

A graph supports a triple projection if the projection has zero weight on all nonedges.
Each positive triple must then induce a triangle.

[The neighborhood bound](TripleNeighbors.lean) applies for `n ≥ 4`.
Use an independent set `A` and a disjoint vertex set `B`.
If each vertex of `A` has at most two neighbors after deletion of `B`, then `2|A| ≤ 3|B|`.
The triple at a vertex and its two neighbors has weight at most one.
Thus two or more of the three incident units must also meet `B`.
A triangle contains at most one vertex of `A`.

The [42-vertex graph of Bauer, Broersma and Veldman](https://doi.org/10.1016/S0166-218X%2899%2900141-9)
has toughness two and no Hamiltonian cycle.
The ten outer vertices of degree four give `A`. The two universal vertices give `B`.
The necessary inequality would be `20 ≤ 6`.

The [minimum total weight on nonedges](ToughExample.lean) is **14/3**.
The [lower bound](ToughGraph.lean) uses the [dual inequality for triples](TripleDual.lean).

Assign vertex prices two on `A`, zero on `B` and one elsewhere.
Use edge price one on edges and two on nonedges.
Only the ten local triangles through `A` have perimeter less than the sum of their vertex prices.
Each exception costs one extra unit. Thus `3 × 50 ≤ 3 × (42 + y(nonedges)) + 10`.

A [directed construction](DirectedTriples.lean) gives 42 triples of unit weight at the bound.
Each vertex selects two successors. The directed graph stays strongly connected after deletion of each vertex.
Thus each strict subset with two or more vertices has two or more exit vertices.
The proof checks these exits with two distance tables.
Three Hamiltonian cycles contain the same multiset of 126 edges as the triples.

### Two other routes to four thirds

For a point of degree two, [domination of a mixture of 2-edge-connected spanning multigraphs](SpanningFace.lean)
is equivalent to membership in the tour polytope.
Each vertex already has the minimum possible degree.
For a weaker requirement, the capacity vector must permit higher degrees.

For half-integral `x`, use the edge copies in `2x`.
Use three colors. After removal of each color, the graph must be connected with all degrees even.
[Hall's theorem](OrientHall.lean) gives a balanced orientation of each complement.
[The mean of three tours](EvenComplements.lean) then costs at most `(4/3)(c·x)` for all symmetric metrics.
The proof assumes that such a coloring exists.
The [Petersen expansion](#a-test-on-the-petersen-graph) on 75 cities gives a half-integral extreme point without such a coloring.

## A sufficient condition for a tour at the subtour bound

Use a symmetric integer table `c` on three or more cities.
Give each city an integer price `p(i)` with the bound below for all `j,l` different from `i`.
The two other cities can coincide.

```text
p(i) ≤ c(i,j) + c(i,l) − c(j,l)
```

If `c·x < 9/2 + Σ p(i)`, then [some tour costs at most `c·x`](PhaseOptimum.lean).
For a triple projection, the strict threshold is `5 + Σ p(i)`.
A subtour optimum below this threshold gives the exact tour value.
The conclusion concerns the value. The subtour point can have fractional entries.

The [new distance](DetourMetric.lean) is `2c(i,j) − p(i) − p(j)` off the diagonal and zero on the diagonal.
Its triangle perimeters are even. Each pair has odd distance if and only if the two prices have different parities.
The fractional cost for these distances is below nine for a subtour point and below ten for a triple projection.

Below eight, the [short walk](PhaseWalk.lean) uses at most three locations of each parity.
For the other costs, [four positions of each parity](PhaseEight.lean) suffice.
An [alternating cycle](SquareAlternation.lean) avoids the pairs at distance three.
The resulting [tour](ZeroClassTour.lean) costs at most eight for the new distances.
A [six-city example](NinePrism.lean) has fractional cost nine for the new distances.
Each tour costs ten or more. Thus a threshold that includes nine would fail.

## The first Chvátal–Gomory closure

Use the inequalities `x(E(S)) ≤ |S| − 1` for sets with two or more vertices on each side.
Include the degree equations, the total edge equation and nonnegativity.
For denominator `k`, combine rows with integer multiplicities, divide by `k` and round down the coefficients and right side.
The [first closure theorem](FirstClosure.lean) gives two equivalent tests for a subtour point.

1. Check these cuts for all positive denominators.
2. Select a root. Examine all laminar multisets `M` of nonempty shores that do not contain the root.
   Count all occurrences of a split. Let `D(a,b)` count the splits between two vertices.
   Use only multisets with even distances. Test the inequality below for each positive integer `k`.

```text
Σ_{a<b} ceil(D(a,b)/(2k)) x(a,b) ≥ ceil(|M|/k)
```

For a triple projection, [integer metrics of diameter at most four](BoundedClosure.lean) also suffice for the full test.
This test uses all positive denominators.

For three or more cities, first identify the splits with a singleton side.
Let `q(i)` count the singleton occurrences at city `i`. Let `m` count the other occurrences.
The price `floor(q(i)/k)` satisfies the [detour bound](ArmDetour.lean) for the rounded distances.
Consequently, [the test passes](FourPeriods.lean) if `m + Σ (q(i) mod k) ≤ 4k` for a subtour point.
For a triple projection the bound increases to `5k`.

### When a test fails

For each subtour point, [fewer support graphs suffice](ToughDenominators.lean).
Keep all and only the edges with positive weight for which `2k` divides `D(a,b)`.
If a test fails, a test with a 1-tough graph also fails at the same denominator.
If deletion of `s` vertices leaves `q ≥ 2` components, then `q ≤ s`.

Set `g = k ceil(|M|/k) − |M|`.
For each denominator, [the test passes](ThirdsObstruction.lean) if **`g ≤ 3` or `4g ≤ 3k`**.
These conditions include all tests for thirds and quarters.
The denominator applies to the multipliers of the inequalities.
It puts no restriction on the entries of the original Held–Karp point or on the metric.

A [reduced obstruction](ReducedObstruction.lean) to a denominator-`k` cut has at most `18(k − 1) − 1` vertices.
It has three or more distinct internal splits.
Their total multiplicity `m` satisfies `2k − g ≤ m ≤ 3g − 2`, with `4 ≤ g < k` and `4g ≥ 3k + 3`.
Multiplication of all split counts and the denominator by the same positive integer also multiplies `g` by that integer.
The ratio `g/k` stays constant.

### Endpoint prices and a tight cut

Let `f` be a symmetric table of nonnegative integers and let `A` be a nonempty proper set.
The [joint bound on the two shores](TightShore.lean) has this consequence for a triple projection `y`.

```text
If y(δA) + 2 f·y < 4, some subtour point x satisfies x(δA) = 2 and f·x = 0.
```

To prove this, add one to the cost of each edge across the cut.
An optimum above two would give a [dual family of splits with endpoint prices](SupportObstruction.lean).
[Divide the splits](ShoreSplitConversion.lean) into families on the two shores.
[Uncross and prune](ShorePrune.lean) each family without loss of the dual inequality.

[Compare complementary levels](PairedLevels.lean) on the two shores.
At some levels only one shore has upper groups.
[Reflection](ReflectedLevels.lean) pairs each excess there with slack at a distinct lower level.
The total bound contradicts the dual inequality.

For the split test, let `M` be the rounded target and `C` the rounded edge costs.
Use nonnegative integer prices with `p(i) + p(j) ≤ 2C(i,j)`.
The [parity identity](ParityResidual.lean) holds for each subtour point.

```text
A = {i | p(i) is odd}
f(i,j) = floor((2C(i,j) − p(i) − p(j))/2)
C·x = Σ p(i) + x(δA)/2 + f·x
```

At a violation, `C·y < M` but `C·x > M − 1` for all subtour points.
For `Σ p(i) = M − 2`, mixed parity would give a point with cost `M − 1`.
Thus **each price vector with this sum has common parity**.
The residual then satisfies `f·y < 2` and `f·x > 1` for all subtour points.

The edges of cost zero give each vertex [two or more neighbors](StrictNeighbors.lean).
Each nonempty independent set has more neighbors than vertices unless the set and its neighbors include all vertices.
Suppose that all edges of cost zero from each group have [at most one external endpoint](SingleExit.lean).
At most two such groups can be disjoint if each complement has three or more vertices.

If `m + g < 3k`, a [threshold](ThresholdResidual.lean) gives prices with sum `M − 2`.
For `m + g < 4k`, some threshold gives sum `M − 2` or `M − 3`.
Let `r(i)` be the distance of leaf length `q(i)` to the nearest multiple of `2k`.
This distance counts the levels with an odd price at `i`.
Let `w = max r − min r`. The [sum across levels](ThresholdSpread.lean) gives two bounds at a violation.

```text
2k + w ≤ m + g
2k + w + E + S < 4g
```

Here `E` is the total triple error and `S` is the total split slack.
The second inequality uses the lower bound of `8/3` on each internal cut weight.

### The gap ratio and the diameter

Let `d` be the minimum distance of a leaf length to a multiple of `k`.
The [two ends of a diameter](ResidueLayers.lean) give `4d ≤ E + S`.
In particular, `E + S < 4` requires a leaf length divisible by `k`.
The [terminal count](NeutralExistence.lean) also gives a lower bound of `4 − E − S` on the number of such labels.

For each integer `0 ≤ h < d`, count the triples that have error `e ≥ d − h`.
At depth `h` from each end, the [initial shore](DiameterTail.lean) has diameter at most `2h`.
A triple with two labels there meets the error threshold.
Such triples have [mass two or more after addition of the split slack](NearEndMass.lean).
The end shores are disjoint until they meet in the middle.
From that level, all triples meet the threshold and their total mass is four or more.

Each triple can count at most `e` times.
The sum uses each split slack at most one time.
This proves the bound on `d`.

Set `u = m + g − 2k` and `W = u + d`.
The spread bound gives a [common parity interval](FoldedPrices.lean) of radius `W`.
If the interval of constant prices is sufficiently long, the [residual cost](ArmDeficit.lean) on the projection lies strictly between `4/3` and two.
For each label, a [triple of small perimeter](SmallPerimeter.lean) then bounds its adjusted leaf length when the diameter is small.

The [combined inequality](GapRatio.lean) at a violation is

```text
20k + 6S < m + 29g.
```

This forces `5k < 8g`. A charge at each label gives a stricter bound.

### The residual perimeter

Set `R = 3g − m`. A violation has `E + S < R`.
Suppose `100g ≤ 71k`. Then `25(u + R) ≤ 21k` and `W ≤ u + R/4`.
The [centered threshold](FoldedPrices.lean) gives prices of one parity with sum `M − 2`.
Write `s(i) = q(i) − k p(i)` and let `f` be the residual edge price.
The [exact balance](ArmDeficit.lean) is

```text
3k (2 − f·y) + E + S = R.
```

Set `P = min(W,R)` and `B = k + u + P`.
The diameter bound gives `D(i,j) + s(i) ≤ B` when `W ≤ R`.
When `W > R`, each label has a [neighbor of price zero](ZeroPriceNeighbor.lean).
Count the [initial shores](RootedError.lean) on the path from this neighbor to the other end.
The [distance bound](AdjustedDistance.lean) gives the same inequality.
The [triple price bound](SmallPerimeter.lean) now gives `s(i) ≤ E`.

Give label `i` the value `r(i) = min(max(s(i),0),R/2)`.
On a triple let `F` be the sum of the three residual prices and `T` the sum of the three label values.
Its [error](PricePerimeter.lean) satisfies the [local inequality](PerimeterCharge.lean)

```text
(R/6) F + (1 − F/2) T ≤ e.
```

Each label has mass three. The total of `F` is `3 f·y < 6`.
Thus the [sum over all triples](MassPerimeter.lean) gives `(R/2) f·y ≤ E`.
This contradicts the exact balance because `R < 6k` and `f·y < 2`.
Consequently, each violation requires **`71k < 100g`**.
The proof uses no enumeration of trees or denominators.

### A bound from intervals

The [interval argument](IntervalDiameter.lean) raises the bound to **`4g ≤ 3k`** for each denominator.
It uses the same `u = m + g − 2k` and `R = 3g − m` as the perimeter argument.
Suppose first that `u < k`.
A [threshold](ThresholdResidual.lean) has deficit two and gives prices of the same parity.
Each adjustment `s(i) = q(i) − k p(i)` has absolute value less than `k`.
The sum of the adjusted lengths is `−u`.

Select a label `i`. Put an interval of radius `|s(v)|` at `D(i,v)` for each label `v`.
Use half-open intervals and count integer levels. A common translation makes all endpoints nonnegative.

If `f(a,b) = 0`, then `D(a,b) + s(a) + s(b) ≤ 0`.
Thus the intervals at `a` and `b` overlap or touch.
The [zero-price graph is connected](IntervalCover.lean) because the projection has cost below two.

At a fixed level let `A` contain the active labels and let `P` contain the labels with positive adjustments.
Each zero-price neighbor of a label in `A ∩ P` belongs to `A ∖ P`.
The [strict neighbor bound](ActiveNeighbors.lean) gives

```text
2 |A ∩ P| + 1[A is nonempty and proper] ≤ |A|.
```

If all labels are active, only `2|P| = n` can prevent the increase by one.
The price bounds [rule out equality](PricePairs.lean).

- The vertices of `P` have positive prices between them.
  The [bound for disjoint groups](RobustTripleCuts.lean) applied to these singletons gives `|P| ≤ 5` in the equality case.
- The strict neighbor bound gives a [perfect matching](PriceBalance.lean) of zero price between `P` and its complement.
  Write `P(i)` for the positive end of pair `i` and `N(i)` for its other end.
  Add an arc from `i` to `j` if the edge `N(i) P(j)` has price zero.
  Each nonempty proper set has an outgoing arc.
- Each edge from a positive end to the complement has price at most one.
  For this bound, count each full level against the interval of the end in the complement.
  This length cancels the adjustment.
  Two positive ends with a common predecessor have price at most one.
  Two ends in the complement with a common successor have price zero.
- A [longest path](ShortOrders.lean) on the pairs gives a [tour of price at most one](MatchedTour.lean).
  A path on all pairs needs only one more edge.
  A path on three of four or five pairs forces a [star](ShortStar.lean) if no longer path exists.
  With four of five pairs, the incoming and outgoing arcs of the last pair give the remaining orders.

This contradicts the strict lower bound of one on each subtour point.
Thus the increase by one applies at each nonempty level.
The [sum across levels](IntervalCount.lean) gives

```text
D(i,j) + |s(i)| + |s(j)| ≤ 2u.
```

Each unit of positive residual price gives [a minimum of `2(k − u)` units of edge error](IntervalPrice.lean).
The balance gives `6k + S < 6u + R`. This also holds when `u ≥ k` because `S < R`.
Substitution gives

```text
18k + S < 5m + 9g.
```

Since `m < 3g`, each violation requires `3k < 4g`.
This is a restriction on the gap of a split test. It leaves open the full first closure.

### Descent to a smaller denominator

Suppose that `k` is the smallest denominator with a violation on a triple projection.
Then **`m + g ≥ 3k`** for each [reduced witness](ReducedObstruction.lean).

Suppose that `u < k`. The interval bound and the definition of the residual give

```text
D(i,j) + q(i) + q(j) ≤ k (p(i) + p(j)) + 2(k − 1) f(i,j).
```

Set `q′(i) = q(i) + (k − 2) p(i)`. Common parity preserves even distances.
At denominator `k − 1` the new edge prices are at most `f(i,j) + p(i) + p(j)`.
The degree equations give a total cost below `2 + 2 Σ p(i)`.
But `m + Σ q(i) = k Σ p(i) + 2k − g`.
Thus the new target is `2 + 2 Σ p(i)` or more.

This [smaller violation](DenominatorDescent.lean) contradicts the choice of `k`.
Thus `k ≤ u = m + g − 2k`.
Since `g ≤ k − 1` and `m ≤ 3g − 2`, the possible interval is **`2k + 1 ≤ m ≤ 3k − 5`**.

### Two terminal directions at a branch

For a reduced violation, put `Z = E + S` and `ρ = Σ ((−q(i)) mod k)`.
Let `X` count the labels with nonzero residue. Let `t` count the terminal shores.
Each terminal shore has split distance zero between each pair of its labels.

Suppose that `m ≥ 3g − 2`. The [triangle budget](TriangleBudget.lean) gives `Z < 2`.
The [terminal and residue bounds](UpperResidues.lean) force

```text
ρ + 3k = m + g,   3 ≤ X ≤ ρ < k,   Σ ceil(q(i)/k) = M − 3.
```

Thus the separator for prices of sum `M − 2` cannot apply to these cases.
At `m = 3g − 2`, the bound `ρ ≥ 3` gives `4g ≥ 3k + 5`.

Suppose now that `m = 3g − 1`. Then `Z < 1`.
The [median bound](NodeBudget.lean) gives `X ≤ Z + 2(t − 2)`, so `t ≥ 4`.

Each label on a terminal shore has residue zero.
The [joint charge](NeutralTerminals.lean) gives `3ρ + 2kt ≤ 4m + (k + 1)Z`.
For `t ≥ 5` the left side equals or exceeds `4m + k + 1`. Thus `t = 4`.

Group labels of split distance zero into cells. Count the directions at each cell.
A cell of degree at most two has only zero residues.
A [short positive step](NeutralStep.lean) from a terminal shore to such a cell requires one unit or more.
The multiplicity bound makes [each terminal step](ShortDirection.lean) shorter than `k`.

Thus each [nonterminal direction](TipDirections.lean) contains two or more terminal shores.
Each branch of degree `d ≥ 3` must have two or more terminal directions.

If the branch has `w` labels of nonzero residue, [these directions](ActiveTips.lean) give `3w + 4 ≤ 2d + 3Z`.
Since `Z < 1`, the integer `w` is at most `d − 2`.
The [sum over branches](ShortBranches.lean) gives `X ≤ t − 2 = 2`, a contradiction.

This proves **`m + 2 ≤ 3g`** for all reduced violations.
If `m + 3 ≤ 3g`, the inequality `18k < 5m + 9g` gives `4g ≥ 3k + 3`.
The equality case above gives the stronger bound `4g ≥ 3k + 5` when `m + 2 = 3g`.

### A common parity at a price deficit of three

Use a reduced violation at the first denominator that fails.
Let the nonnegative integer prices satisfy `p(i) + p(j) ≤ 2C(i,j)` and `Σ p = M − 3`.
Use prices of one parity. Set `b(i) = kp(i) − q(i)` and `f(i,j) = C(i,j) − (p(i) + p(j))/2`.
The sum of the signed radii is `m + g − 3k < k`.

The [neighbor bound](CommonCeiling.lean) gives a nonempty set `I` of labels with negative radii.
All neighbors of `I` at price `f = 0` belong to a set `N` with nonnegative radii and `|N| ≤ |I|`.
The [ceiling prices at the largest possible split count](CeilingParity.lean) include an odd price and an even price.
They have deficit three and all their radii are nonnegative.

The proof uses the bounds `f·y < 3` and `f·z > 2` for each subtour point `z`.
The edges of price zero connect the graph.
If the graph is disconnected, subtract one cut between components from `f`.
The [tight shore theorem](TightShore.lean) gives a subtour point of price two.

If the neighbor bound fails, each nonempty set of negative radii has more neighbors than members.
Count the active intervals for each distance coordinate.
Each active negative radius has all its neighbors active.
The [interval bound](IntervalDiameter.lean) then gives `D(i,j) + |b(i)| + |b(j)| ≤ 2Σ b < 2k`.
The [descent theorem](DenominatorDescent.lean) gives a violation at denominator `k − 1`, a contradiction.

The [triple count](IndependentPrice.lean) makes the obstruction local.
On each triple, the number of vertices in `I` is at most the sum of its edge prices plus one.
The additional unit applies only if the triple is in `I ∪ N`.
Thus `3|I| ≤ λ[I ∪ N] + 3(f·y)`.

- If `I ∪ N` is proper, then `λ[I ∪ N] ≤ 2|I| − 2` and **`|I| ≤ 6`**.
- If `I ∪ N` covers the graph, then `3|I| < n + 9 ≤ 2|I| + 9` and **`n ≤ 16`**.

For `n ≥ 17`, the bound `|I ∪ N| ≤ 12` is independent of the denominator.

### A strict separator bound

Let `f` be a nonnegative integer edge cost with `f·y < 2`.
Give each vertex a nonnegative integer radius `b(i)`. Write `ρ = Σ b(i)`.
Require `D(i,j) ≤ b(i) + b(j)` on each edge of price zero.

For a triple projection, [three terminal shores suffice](CompleteRadii.lean) for **`m < 2ρ`**.
This requires a laminar family of internal splits.
For a general subtour point, the [nonstrict bound](CeilingRadii.lean) gives only `m ≤ 2ρ`.

Suppose equality holds.
Each terminal shore has a [vertex of radius zero](RadiusPruning.lean).
If all radii there are positive, remove one copy of its split. Subtract one from each radius on that shore.
This preserves the distance bound on zero edges and contradicts the nonstrict bound.

Use a vertex of radius zero as the [root](RerootLevels.lean).
Count the splits at each integer level. Count the vertices with a radius that extends across that level.
The second count must equal the first at [each level](SharpRadii.lean).

A positive radius at depth zero would make the sum of the second counts too small.
Thus all labels on each terminal shore have radius zero.

Select two other terminal shores.
At the last level before the nearer one ends, the root group and two descendant groups each have two or more vertices.
Each of these [three groups](LargeGroups.lean) adds one third to the previous lower bound on cost.
This forces `f·y ≥ 2`.

A reduced violation has diameter below `m`. This forces three or more terminal shores.
Use `p(i) = ceil(q(i)/k)` with `p(i) + p(j) ≤ 2C(i,j)` and `Σ p(i) = M − 2`.
The radii `b(i) = kp(i) − q(i)` have sum `ρ = m + g − 2k`.
The [strict bound and terminal count](CeilingProfile.lean) then give

```text
4k − 2g + 1 ≤ m ≤ 3g − 3,    5g ≥ 4k + 4.
```

These last inequalities require the two price conditions.

### A separator bound and a fractional Hamiltonian cycle

Let `c(G − S)` count the components after deletion of the vertices in `S`.
For each finite simple graph on three or more vertices, [this condition suffices](FractionalHamiltonian.lean) for a fractional Hamiltonian cycle.

```text
|S| ≥ 2(c(G − S) − 1)    for each S.
```

The weights vanish on nonedges. Each edge has weight in `[0,1]`.
The weighted degrees equal two, and each nonempty proper cut has weight two or more.
In particular, the condition holds for all 2-tough graphs.

[Chen and Tang, Section 4](https://arxiv.org/pdf/2612.16583#page=19) prove the Scheinerman–Ullman conjecture for 2-tough graphs.
Their proof uses Hamiltonian cycles in chordal graphs and [Wang's theorem](https://arxiv.org/pdf/2609.03412).
The direct proof in Lean uses three facts.

1. If no fractional cycle exists, [duality gives a family of splits and radii](SupportObstruction.lean).
   For each graph edge, the number of splits between its ends is at most the sum of the two radii.
   The total radius is less than the number of splits.
2. [Uncross and prune](PrunedSplits.lean) the splits.
   The root and one vertex in each shore have radius zero.
3. [Count split copies by level](SplitHeights.lean).
   A vertex of radius `b` meets at most `2b` level boundaries.
   Some level has fewer boundary vertices than two times the number of split copies there.
   Delete these vertices. One group contains the root and each split gives one more group.
   [No edge joins two groups](TreeSeparator.lean).
   This contradicts the component bound.

Let `f` be a symmetric table of nonnegative integers.
If `f·y < 1`, the [triple bound](RobustTripleCuts.lean) gives the separator condition for the edges of cost zero.
Thus [some subtour point has cost zero](SupportCycles.lean).

### The gap of three

The [threshold prices](LeafThresholds.lean) count the singleton lengths in one period.
If `m + g < 2k` at a violation, one threshold has prices of the same parity.
After subtraction of half the sum of the endpoint prices, the costs are nonnegative integers.
Their value on `y` is below one.
The subtour point of cost zero would contradict the [unrounded split bound](ThresholdGap.lean).
Thus `m + g ≥ 2k`.

The [triangle budget](TriangleBudget.lean) gives `E + S + m < 3g` at a violation.
Here `E` is the sum of the edge rounding errors on each triple, in units of half the split distance, with weights `λ`.
For each internal split, add the weight of the triples that cross it minus four to obtain `S`.
The two quantities are nonnegative.
Thus `2k ≤ m + g < 4g`.
For `g = 3` only `k = 4` and `k = 5` remain.

- For four, [the number of odd leaf weights](OddLeaves.lean) plus `m` is at most seven.
  [Two terminal shores](EvenTerminals.lean) have even leaf weights.
  [Their joint bound](PairBudget.lean) gives the [four-period test](SmallParityTotals.lean).
- For five, `m` is seven or eight. Thus `E + S < 2`.
  Each of [three disjoint terminal shores](TerminalSplits.lean) has only leaf lengths divisible by five.
  Let `X` count the vertices with a leaf length that is not divisible by five.
  The four-period test requires `X ≥ 4` at a violation.
  But the [three terminal charges](TerminalChargeBound.lean) give
  `3X + 30 ≤ 4m + 6(E + S) < 54 − 2m ≤ 40`.
  The left side is 42 or more. This [excludes a gap of three](StrictGap.lean).

### The gap of four at denominator five

[The denominator-five theorem](Fifths.lean) covers the remaining gap.
The [threshold inequalities](EndpointThresholds.lean) and [terminal charges](MixedTerminals.lean)
leave three [residue patterns](FiveResidues.lean).
The possible pairs `(m,X)` are `(9,5)`, `(10,4)`, `(11,4)` and `(11,5)`.
Each has `m + X ≥ 14`.

For a split tree with `t` terminal shores, the [median bound](NodeBudget.lean) gives
`X ≤ E + S + 2(t − 2)` at each positive denominator.
Each triple contributes its error at most one time.
The [branch count](BranchCount.lean) bounds the contribution of nodes of degree three or more.
The [terminal bound](FourTerminals.lean) excludes four disjoint terminal shores.
Thus `m + X ≤ m + E + S + 2 < 14`, a contradiction.

The [arm identities](OddArmErrors.lean) include the two extremal cases.
Three odd multiples of `k` give zero error.
Offsets `−1, +1, −1` from those lengths give one unit of error for `k ≥ 2`.
The normalized contribution is `1/(3k)` per unit of triple weight.

The [joint bound](TerminalThreshold.lean) also restricts a violation at an arbitrary denominator.

```text
7k < (4k − 5)(2g − k) + 4(k − 1)(t − 2)
```

The ratio bound excludes `2g − k = 1` for `k ≥ 4`.
The first closure for arbitrary denominators remains open.

### Denominator six

[All cuts of denominator six hold](Sixths.lean).
The ratio bound requires `g = 5`. Descent to denominator five then gives `13 ≤ m < 15`.
The even denominator gives `m + Σ (q(i) mod 2) < 15`.
The left side has the parity of `m + Σ q(i)`, which is odd.
Thus `m = 13` and all leaf lengths are even.

The [residue calculation](SixResidues.lean) uses the sums
`H = Σ (q(i) mod 6)` and `ρ = Σ ((−q(i)) mod 6)`.
The five-period test gives `30 < 13 + H`. The gap gives `6 ∣ H`.
Thus `H ≥ 18`. For each even residue `r`, the complement `s` modulo six satisfies `r ≤ 2s`.
Consequently `ρ ≥ 9`. Since `6` divides `H + ρ`, this gives `ρ ≥ 12`.

The budget `E + S < 2` forces three neutral terminal shores.
Their joint bound gives `3ρ + 36 ≤ 4m + 7(E + S) < 66`. The left side is 72 or more.

### Denominator seven

[All cuts of denominator seven hold](Sevenths.lean).
The gap and descent bounds give `g = 6` and `15 ≤ m ≤ 16`.
At `m = 16`, the equality case requires `4g ≥ 3k + 5`, but `24 < 26`. Thus `m = 15`.
Write `H = Σ (q(i) mod 7)`, `ρ = Σ ((−q(i)) mod 7)`, and let `X` count the nonzero residues.
Then `H + ρ = 7X`, `H ≤ 6X`, and `m + H > 35`, so `X ≥ 4`.
The gap gives `ρ ≡ m + 6` modulo seven.

**Why seven units of complementary residue do not suffice.**
Suppose that `m = 15` and `ρ = 7`.
Use the [ceiling prices](CeilingRadii.lean) `p(i) = ceil(q(i)/7)` and the radii `b(i) = 7p(i) − q(i)`.
Each pair of distinct labels has `b(i) + b(j) < 7` because a third radius is positive.

Thus `p(i) + p(j) ≤ 2C(i,j)`. The price sum is `M − 2`.
The residual `f` has cost below two, and each zero edge satisfies `D(i,j) ≤ b(i) + b(j)`.

For a subtour point, count disjoint nonempty groups with positive prices between distinct groups.
The [sum of their cut bounds](SubtourGroups.lean) gives `number of groups ≤ number of omitted vertices + f·y`.
Thus there is at most one more group than the number of omitted vertices.
The [separator argument](TreeSeparator.lean) with coefficient one gives `m ≤ 2 Σ b(i) = 14`.
This contradicts `m = 15`.

At each denominator, the argument excludes `ρ = k` when `m + g = 3k` and three or more residues are nonzero.
For a reduced violation with these price conditions, the [strict separator bound](#a-strict-separator-bound) gives `5g ≥ 4k + 4`.

**The remaining case.** The minimum value of `ρ` is 14.
Suppose there are [four terminal shores](FourTerminals.lean).
For `m = 15`, the budget gives `E + S < 3`. Thus three shores are neutral.
Their charge gives `3ρ + 42 ≤ 4m + 8(E + S) < 84`, which contradicts `ρ ≥ 14`.

Thus there are at most three terminal shores. The median bound gives `m + X < 20`.
The residue bounds give `X ≥ 5`, which contradicts `m = 15` and `m + X < 20`.

### A separation between halves and thirds

[`TwistedPrism.linear_gap`](TwistFamily.lean) gives a metric on `17m + 1` cities for each positive integer `m`.
All nonzero distances are integers from one to four.
A point that satisfies the half-integral, domino and comb constraints costs `179m/9`.
The optimum with thirds, the first closure optimum and the tour optimum all equal `20m`.
Thus the gain from thirds has a lower bound of `m/9`.
