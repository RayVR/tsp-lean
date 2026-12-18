# Metric bounds for stronger subtour relaxations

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
- All cuts with denominator two, three or four in the system below.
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

An [eight-city example](TripleParity.lean) has no decomposition into integral triple weights.
Select three cities. Each triple of positive weight contains one or three of these cities.
Each integral decomposition term would have eight triples, each with an odd count.
Their total for the selected cities would be even, but the degree equations require nine.

This parity argument gives no obstruction to a tour decomposition of the projected edges.

## A sufficient condition for a tour at the subtour bound

Use a symmetric integer table `c` on three or more cities.
Give each city an integer price `p(i)` with the bound below for all `j,l` different from `i`.
The two other cities can coincide.

```text
p(i) ≤ c(i,j) + c(i,l) − c(j,l)
```

If `c·x < 4 + Σ p(i)`, then [some tour costs at most `c·x`](PhaseOptimum.lean).
A subtour optimum below this threshold gives the exact tour value.
The conclusion concerns the value. The subtour point can have fractional entries.

The [new distance](DetourMetric.lean) is `2c(i,j) − p(i) − p(j)` off the diagonal and zero on the diagonal.
Its triangle perimeters are even. Each pair has odd distance if and only if the two prices have different parities.
The fractional cost for these distances is below eight.

A [cut bound](PhaseLower.lean) leaves at most three locations of each parity after identification of cities at distance zero.
The pairs at distance three are a matching.
A [short walk](PhaseWalk.lean) through the locations gives a [tour through all cities](ZeroClassTour.lean) at the same cost or less.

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
Consequently, [the test passes](FourPeriods.lean) if `m + Σ (q(i) mod k) ≤ 4k`.

### When a test fails

For each subtour point, [fewer support graphs suffice](ToughDenominators.lean).
Keep all and only the edges with positive weight for which `2k` divides `D(a,b)`.
If a test fails, a test with a 1-tough graph also fails at the same denominator.
If deletion of `s` vertices leaves `q ≥ 2` components, then `q ≤ s`.

Set `g = k ceil(|M|/k) − |M|`.
For a triple projection, [each test with `g ≤ 2` passes](ThirdsObstruction.lean) for each positive denominator.
For even denominators, [the tests with `g = 3` also pass](ThreeGap.lean).
These results include all tests for thirds and quarters.

A [reduced obstruction](ReducedObstruction.lean) to a denominator-`k` cut has a vertex count below `18(k − 1)`.
It has three or more distinct internal splits. Their total multiplicity is less than `3g`, where `3 ≤ g < k`.

The [triangle budget](TriangleBudget.lean) counts the edge rounding errors and the weight above the cut bound of the crossed splits.
For a gap of two, [three terminal shores](TerminalSplits.lean) and at most two other splits give a contradiction.

For even denominators, [the number of odd leaf weights](OddLeaves.lean) is at most this budget.
If `g = 3`, then `m` plus the number of odd leaf weights is at most seven.
This leaves [two terminal shores with even leaf weights](EvenTerminals.lean).
The [two shores and the other labels](PairBudget.lean) share the same budget.
The count of even leaf weights with a nonzero remainder modulo `k` gives [the four-period bound](SmallParityTotals.lean).

Thus an obstruction with even denominator has `g ≥ 4`.
The first closure for arbitrary denominators remains open.

### A separation between halves and thirds

[`TwistedPrism.linear_gap`](TwistFamily.lean) gives a metric on `17m + 1` cities for each positive integer `m`.
All nonzero distances are integers from one to four.
A point that satisfies the half-integral, domino and comb constraints costs `179m/9`.
The optimum with thirds, the first closure optimum and the tour optimum all equal `20m`.
Thus the gain from thirds has a lower bound of `m/9`.
