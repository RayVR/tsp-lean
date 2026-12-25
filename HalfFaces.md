# A half-integral optimum without a half-integral optimal vertex

[Results by question](Results.md) · [Proof attempts](ProofAttempts.md) · [Midpoint argument](CycleMidpoint.md)

Let `Q` be the symmetric subtour polytope on three or more cities.
Its points have nonnegative edge values and degree two at each city.
Each nonempty proper cut has weight two or more. Thus each edge value is at most one by the cut of its endpoints.
A half-integral point has edge values in `{0, 1/2, 1}`.

**Question.** Can a convex combination of half-integral vertices of `Q` give each half-integral point?
A reduction of the tour bound to these vertices would then follow by linearity.

**Result.** Two edges of subtour polytopes refute this step. Each edge has only one half-integral point, its midpoint.
On 14 cities, two cuts prevent the two possible integral changes.
On 13 cities, the degree and tight cut equations force two different magnitudes in the change.

The [extension to larger instances](#the-restriction-persists-near-the-worst-ratio) preserves each strict violation of a proposed ratio.
Ratios can approach four thirds on positive metrics with a half-integral optimum and no half-integral optimal vertex.
[Lean verifies the 14-city example](HalfFace14.lean), with minimum 21 on every grid of denominator two or more and tour minimum 22.
The example on 13 cities and the full extension near four thirds have written proofs.
Lean verifies the [larger graph reduction](#a-larger-graph-retains-the-denominator).
[Each ratio strictly between one and four thirds](#exact-ratios-and-copies-of-cities) occurs at each positive even denominator.

## Why a segment suffices

Each zero or unit coordinate of a point stays fixed in each term of a convex combination with positive coefficients.
The same rule applies to each tight cut. All these conditions are equalities in valid inequalities.
Thus the terms must belong to the face that these equations define.

Use a symmetric cost of one on unit edges and two on half-edges. Give the remaining pairs cost three.
Set the diagonal to zero. The unit edges in each example constitute a matching.
A path of two edges between distinct cities cannot have two unit edges. Thus the cost is a positive metric.

At a feasible table `z` on `n` cities, the objective equals

```text
2n − number of unit edges + Σ_unit (1 − zₑ) + Σ_unused zₑ.
```

The degree equations give this identity. The terms after the constant are nonnegative.
Add one indicator for each specified tight cut.
Each indicator is a cut pseudometric and adds two to the minimum.
Thus the specified face is the set of optima.

## Two cuts prevent the changes on 14 cities

Use the cycle `0,1,…,13,0`. Number each edge by its initial city in this order.
Give the cycle edges weight one half. Use seven unit chords.

```text
(0,4) (1,10) (2,12) (3,8) (5,11) (6,9) (7,13)
```

Set all cut prices to zero. The degree equations on the cycle force alternating values `1/2 + t` and `1/2 − t`.
Use the plus sign on the even edges.

The chords and the even edges give two cycles. The chords and the odd edges also give two cycles.

| Edges with the chords | First cycle | Second cycle |
| --- | --- | --- |
| Even | `0,1,10,11,5,4` | `2,3,8,9,6,7,13,12` |
| Odd | `0,13,7,8,3,4` | `1,2,12,11,5,6,9,10` |

The first cycle in each row has six crossing edges, all from the other parity class.
Thus `6(1/2 − t) ≥ 2` and `6(1/2 + t) ≥ 2`. This gives `|t| ≤ 1/6`.

Each endpoint satisfies all the cuts.
Write `c,a,b` for the counts of chords, even edges and odd edges across a proper nonempty cut.
The three classes are perfect matchings. Their counts have the parity of the shore size.

- If `c ≥ 2`, the chords suffice.
- If `c = 1`, `a` and `b` are positive. One edge of each kind adds one.
- If `c = 0` and `a` and `b` are positive, each count is two or more. The minimum total from these edges is two.
- In the last case, one of the two rows in the table has no edge across the cut.
  The shore is one of its two cycles. The six edges across the cut each have weight `≥ 1/3`.

Thus the optimal face is the segment `|t| ≤ 1/6`.
The endpoints have thirds. Only the midpoint is half-integral.

### The optimum on each grid

A table is on the `k`-grid if multiplication by the positive integer `k` makes all its entries integral.
On the 14 cities, let `a = 1/2 + t`. The even edges have weight `a`. The odd edges have weight `1−a`.
Thus the optimal points on the grid have a simple list.

```text
a = m/k,   k ≤ 3m ≤ 2k,   m integral.
```

For each such integer there is exactly one optimal point.
For `k ≥ 2` the integer `⌊k/2⌋` meets the inequalities.
For `k = 1` no integer meets them.

| Grid | Optimal values of `a` | Minimum cost on the grid |
| --- | --- | --- |
| 1 | No point on the optimal face | 22 |
| 2 | `1/2` | 21 |
| 3 | `1/3, 2/3` | 21 |
| 4 | `1/2` | 21 |
| 5 | `2/5, 3/5` | 21 |
| 6 | `1/3, 1/2, 2/3` | 21 |

The grid index need not be the least denominator of a point.
For example, the grids of index two and three each reach 21. No single optimum belongs to both grids.
The proof of [preservation under copies](#preserve-the-grid-in-each-direction) gives the same test for each finite set of copies.
The distances between copies of the same city are zero.

[Lean](HalfFace14.lean) verifies the positive metric, the segment, the unique half-integral optimum, the convex hull exclusion and the tour minimum.
The theorem `grid_value_iff` gives the list on the initial cities.
The theorem `grid_optimum_copies_iff` tests existence on the copies. It does not count the optimal points there.

## A tight cut forces a double change on 13 cities

Use these edges in this order. All other values are zero.

```text
Unit   (3,5) (4,6) (7,8) (9,10) (11,12)
Half   (3,4) (5,6) (0,3) (0,4) (5,1) (6,2)
       (0,8) (0,9) (1,7) (1,11) (1,9) (2,8) (2,10) (2,12) (7,11) (10,12)
```

Add one cut price for `T = {3,4,5,6}` and one for `T ∪ {0}`.
Each cut has four half-edges.
Let `d(i,j)` be the change from the midpoint to an arbitrary optimum.

1. Write `a = d(3,4)`. The four degree equations on `T` and its cut equation give
   `d(0,3) = d(0,4) = d(5,6) = −a` and `d(5,1) = d(6,2) = a`.
2. The degree at zero and the second cut give `d(0,8) + d(0,9) = 2a = −2a`.
   Thus the first six half-edges cannot change.
3. Write `t = d(1,7)`. The degrees at 7 and 11 imply `d(7,11) = −t` and `d(1,11) = t`.
   Thus `d(1,9) = −2t`.
4. The degrees at 9, 0 and 8 give `d(0,9) = 2t`, `d(0,8) = −2t` and `d(2,8) = 2t`.
   The degrees at 2, 10 and 12 give `d(2,10) = d(2,12) = −t` and `d(10,12) = t`.

The coordinate bounds require `|t| ≤ 1/4`. A half-integral table requires `t` to be a multiple of `1/2`.
Again only the midpoint qualifies.

### Check of the two endpoints

At `t = 1/4`, let `A = {0,3,4,5,6,9,10}`. Its cut has values `1/2,1/2,1/4,3/4`.
At a cut of weight two the two contractions suffice. Add the weights of parallel edges.
For a cut that splits both shores, apply submodularity to the cut and `A`.
The intersection and union have weight `≥ 2` by the two contraction bounds.

- Contract the complement of `A` to a vertex `r`. The triangles `(0,3,4)` and `(r,5,6)` have half-edges.
  Unit paths connect the triangles. The paths are `0,9,10,r` and the two edges `(3,5)` and `(4,6)`.
  Each split triangle contributes one. If exactly one splits, a unit path must cross.
  If the triangles are intact on opposite shores, all three paths cross. Otherwise a path has two or more crossings.
- Contract `A` to a vertex `r`. Next use `B = {7,8,2}`.
  The cut of `B` has values `3/4,1/4,1/4,3/4` on `(7,1),(7,11),(2,12),(2,r)`.
  Contraction of the complement of `B` gives a unit four-cycle.
  Contraction of `B` leaves five cities of degree two with all values at most one.
  Each cut has a side of size one or two. Its weight is `≥ 2`.

The permutation `(1,2)(3,4)(5,6)(7,10)(8,9)(11,12)` fixes city 0 and sends `t` to `−t`.
Thus the other endpoint is also feasible. These endpoints have quarters.

## Short tours on the two examples

The subtour minima are 21 and 25. The two optimal faces contain no integral point.
All tour costs are integers. Thus the tour lower bounds are 22 and 26.

Each list of three closed walks includes the return to the first city.
The second walk on 14 cities and the first on 13 cities give the lower bounds.

```text
14 cities
0,13,12,2,3,8,7,6,9,10,1,10,11,5,4,0
0,13,7,6,5,11,12,2,1,10,9,8,3,4,0
0,1,10,11,5,6,9,8,7,13,12,2,3,4,0

13 cities
0,8,7,11,12,2,10,9,1,5,6,4,3,0
0,4,6,2,8,7,11,12,10,9,1,5,3,0
0,9,10,12,11,1,7,8,2,6,5,3,4,0
```

For each nonnegative metric these walks also give four thirds against the midpoint.
The lists below count the combined uses of each edge. The unit edges come first.
Read the 14 cycle edges in numerical order.

```text
14 cities    3 4 3 2 3 2 2 | 1 1 2 2 1 2 2 2 2 2 2 1 2 2
13 cities    2 2 3 3 3     | 2 2 2 2 2 2 1 1 1 1 2 2 1 1 2 2
```

Each walk covers all cities. There are at most four uses of each unit edge and two of each half-edge.
Shortcut duplicate cities in the cheapest walk. This gives the bound.

**Independent finite check.** For each endpoint, multiply the entries by the denominator `h`.
For each nonempty subset without the last city, add the scaled values of all edges across its cut.
The table gives the counts for each endpoint. The rank uses only the half-edge columns, the degree rows and the specified cut rows.

| Cities | Rank | Columns | `h` | Cuts | Minimum | Cuts at minimum | Walk costs |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 14 | 13 | 14 | 6 | 8,191 | 12 | 22 | 23, 22, 22 |
| 13 | 15 | 16 | 4 | 4,095 | 8 | 26 | 26, 27, 26 |

## The restriction persists near the worst ratio

**Theorem.** Let `x` be an arbitrary half-integral subtour point on `n ≥ 3` cities.
Let `c` be a nonnegative symmetric metric, with zero distances allowed.
Assume that the minimum tour costs strictly more than `α(c·x)` for some `α ≥ 1`.

There is a positive metric on `N = n + 15` cities with a half-integral point `x'` and the same strict inequality.
No convex combination of half-integral subtour vertices gives `x'`.
If `x` is optimal, then `x'` is optimal and each optimal vertex has entries of one third and two thirds.

### The unit-edge splice

Split a city `v` into `v₁,v₂`. Give each copy two of the four incident half-units and connect the copies by a unit edge.
A unit edge at `v` counts as two half-units.

The split preserves the cut bounds. Cuts that keep the two copies together have the initial bound.
If one copy stands alone, use its degree.
In the last case, let `A,B` be the two nonempty parts of the remaining cities.
The initial two cut weights sum to four or more.
This sum equals `2 + 2w(A,B)`, where `w(A,B)` is the weight between `A` and `B`. Thus that weight and the new unit edge suffice.

Use a separate copy of the 14-city midpoint. Delete the two unit edges `(v₁,v₂)` and `(0,4)`.
Add the unit edges `(v₁,0)` and `(v₂,4)`.
The [unit-edge splice](PairFeasible.lean) preserves feasibility for each point of the 14-city segment.

### A face without half-integral vertices

Use an auxiliary distance `p` with zero diagonal.

- Give cost two to the six remaining unit chords and the two new unit edges.
- Give cost four to each pair incident to the 14 cities with zero value at `x'`.
- Give cost three to all remaining pairs.

All distances are between two and four off the diagonal. Thus `p` is a metric.
The minimum is `3N − 8`. Equality fixes the eight edges of cost two at one and the edges of cost four at zero.
The new point `x'` attains equality.

Consider a point in this face. Its entry on `(v₁,v₂)` is zero.
Write `b` for this entry. The shore of the 14 cities together with `v₁,v₂` has cut weight `2 − 2b` by the degree equations.
The other shore contains `n−1` cities.

Delete the two new unit edges. Restore the two initial unit edges. The two tables are feasible.
For each proper nonempty cut of a table, select a shore that contains at most one endpoint of the restored edge.
Its cut weight agrees with that in the full table.

Thus the 14-city table belongs to the segment. At an interior parameter, splice its two endpoints into the same exterior table.
The point is a strict convex combination of the two results. It cannot be a vertex.
Thus each vertex of the face has thirds. Each convex representation of `x'` stays on this face.

### Keep the ratio and optimality

Send the two copies and all 14 new cities to `v`. Keep all other cities.
Let `d` be the initial metric on the images. It gives `d·x' = c·x`.
Each new tour maps to a closed walk through all initial cities. Shortcuts give the initial tour lower bound.
Replace `v` on an initial tour by all its copies in arbitrary order. This preserves its cost for `d`.

If `x` is optimal, `x'` also minimizes `d`.
In fact, [fractional deletion](SplitPoint.lean) removes the 15 new cities from each competing table without an increase in cost.
Keep one copy of `v`.

Use `d + εp` with `ε > 0`. This metric is positive.
Its tour minimum cannot decrease. The new point costs `c·x + ε(3N − 8)`.
For sufficiently small `ε`, the initial strict inequality persists.

If `x` was optimal, the two minima occur at `x'`. Each optimum must also minimize `p`.

### Ratios that approach four thirds

Use the [three-rail family](RailSharp.lean) with `L` edges on each rail.
Its subtour optimum is `B = 3 + 6/L`, and its tour minimum is `B + 1`.
Set `ε = 1/(NL²)`. Each tour costs at most `4N` for `p`.
The ratio on the new metric lies between

```text
(B + 1)/(B + 3/L²)    and    (B + 1 + 4/L²)/B.
```

The two bounds tend to four thirds. Each instance has a half-integral optimum and no half-integral optimal vertex.

This rules out a reduction by convex combinations at fixed order.
These examples give no violation of four thirds.

## A larger graph retains the denominator

A different reduction permits more cities. Let `n ≥ 3`. Suppose that each tour costs more than `ρ(c·x)` for a symmetric metric `c`.
Allow zero distances between different cities. The input point `x` need only satisfy the subtour constraints.

- If `dx` is integral with integer `d ≥ 2`, [the same strict gap](FixedLift/Violation.lean) holds at a subtour vertex on `2dn` cities.
- If `x` also minimizes `c`, the new vertex can be the unique optimum of a positive metric with strict triangle inequalities.
- For a [half-integral optimum](FixedLift/Strict.lean), this gives a half-integral optimal vertex on `4n` cities.
  The result applies even if the initial optimal face contains no half-integral vertex.

### One cycle of fractional edges

The construction uses the circles of [Carr and Vempala, section 3.1](https://digital.library.unt.edu/ark:/67531/metadc725045/m2/1/high_res_d/7891.pdf#page=8).
Use the given denominator even if it is a multiple of the minimum denominator.
Make `dx(i,j)` edges between cities `i` and `j`. Each [incidence](FixedLift/Incidence.lean) becomes a separate port.
The degree equations give `2d` ports in each city. Let `π` send each port to that city.

The external pairs give a perfect matching `L`. Two perfect matchings `M,H` give an alternating circle in each city.
[Switches](MatchJoin.lean) in the circles make `M ∪ L` and `H ∪ L` Hamiltonian.
The new table has weights

```text
y = M + (1 − 1/d) H + (1/d) L.
```

It satisfies the [subtour constraints](FundamentalFeasible.lean).
Only the cycle `H ∪ L` has fractional edges.
A convex decomposition fixes each unit edge and each zero edge.
The degree equations allow only an alternating change on this cycle.
The tight cut around one city fixes that change at zero. Thus [the table is a vertex](FundamentalExtreme.lean).

### Preserve a strict inequality

Set `c₀(u,v) = c(πu,πv)`. Then `c₀·y = c·x`. Only the external edges contribute.
Each expanded tour projects to a walk that visits all initial cities.
[Shortcuts](ProjectTour.lean) give a tour without a cost increase.
Thus each expanded tour exceeds the same threshold.

If `x` minimizes `c`, then `y` minimizes `c₀`.
[Contraction and fractional deletion](FixedLift/Optimal.lean) send each competitor to a feasible point on the initial cities without a cost increase.

To make the minimum unique, sum the indicators of the zero edges and the tight cuts of `y`.
A tie in this objective implies equality in each active constraint.
Only this vertex satisfies all these equations. Add a common constant larger than each entry to all off-diagonal costs.
This gives a [positive strict metric](FixedLift/Expose.lean) `p`. The degree equations make the added cost constant on feasible points.

For each sufficiently large integer `N`, the [metric](FixedLift/Perturb.lean) `Nc₀ + p` has unique optimum `y`.
For each tour, its strict excess for `c₀` grows in proportion to `N`.
There are finitely many tours. Thus one threshold for `N` works for all of them.
The perturbation can change the exact ratio.

### Two odd cycles at denominator two

For a half-integral optimum on `n` cities, the [two-cycle construction](TwoOddCycles.md) uses `2n+4` cities at path length one.
The old construction uses `4n` cities and prescribes two Hamiltonian cycles.
The new half edges give a triangle and one other odd cycle.
The odd cycles force extremality even before any price perturbation.

The [strict gap proof](TwoCycleGap.lean) applies the same contraction and perturbation results.
A strict violation at a half-integral optimum would persist at a unique half-integral optimum on the larger city set.
This leaves the [fixed-city obstruction](#why-a-segment-suffices) intact.

### Real input points

For `ρ ≥ 0`, select an optimal subtour vertex before expansion.
The strict gap persists. The [denominator bound](SubtourDenominator.lean) permits `2 ≤ d ≤ (n²)!`.
Use `d = 2` for an integral vertex.

Thus each strict violation of four thirds has a [witness](FixedLift/Strict.lean) with a unique optimum and one cycle of fractional edges.
This does not give denominator two in general.
The two Hamiltonian cycles above need not give a tour at the proposed cost or less.

## Exact ratios and copies of cities

Take a real number `1 < ρ < 4/3` and a positive even integer `d`.
[Lean proves](FixedLift/Exact.lean) the existence of a positive strict metric with all these properties.

- The ratio of the minimum tour cost to the subtour optimum is exactly `ρ`.
- The LP optimum `x` is unique. Its minimum denominator is `d`.
- The fractional edges of `x` give one Hamiltonian cycle.

Replace each city by a positive number of copies.
Keep each distance between different cities. Give copies of the same city distance zero.
The new table can have more than one LP optimum.
A point is on the `k`-grid if multiplication by the positive integer `k` gives integral entries.

**Denominators.** The table on the copies has a `k`-grid optimum if and only if `d` divides `k`.
One constant `γ > 0` works for all the copies and all `k`.
If `d` does not divide `k`, each feasible `k`-grid point costs `γ/k` or more above the LP optimum.
Different initial metrics can require different constants.

### Set the ratio

Take [three rails](InflationSharp.lean) of equal length `m`.
Their [optimum costs](RailSharp.lean) are `B = 3 + 6/m` for the LP and `B + 1` for tours.
For large enough `m` the ratio is greater than `ρ`. The half-integral optimum lies on the `d`-grid because `d` is even.

Use the expansion above at denominator `d` and keep the ratio above `ρ`.
An edge of weight `1/d` forces the minimum denominator to be `d`.
Let the resulting LP and tour costs be `L` and `T` on `n` cities.
[Increase](FixedLift/Ratio.lean) each off-diagonal distance by `a = (T − ρL)/(n(ρ − 1))`.
The degree equations add `na` to each feasible cost.
Thus `T + na = ρ(L + na)`. The strict triangle inequalities and uniqueness persist.

### Preserve the grid in each direction

Count edges with their multiplicities after multiplication by `k`. One unit has weight `1/k`.

**Add copies.** [Split one city](FixedLift/Pull.lean) into two. Attach `k` of its `2k` incident units to each copy.
Add an edge of weight one between the copies. This preserves the cost.

A cut that keeps the copies together has its initial weight.
If it separates them, move one copy to the side of the other.
This removes weight one from the cut and adds weight at most one.
If the move empties one side, the initial cut was a singleton. Its weight was two.

**Remove copies.** [Contract each group](FixedLift/Contract.lean). Discard loops.
Each nonempty proper cut has even size and contains `2k` or more units.
At a city of degree above `2k`, select two incident units for a [split](MetricSplit.lean).
Replace them by an edge between the other endpoints. If these endpoints coincide, discard the two units.
The triangle inequality prevents a cost increase.

No tight cut separates the city from the two other endpoints of the selected pair.
Each other cut that loses weight has `2k + 2` or more units and loses two.
All cuts stay even. The total number of units decreases. Thus the procedure ends with degree `2k` at each city.

These two constructions apply to each symmetric metric on three or more cities.
For each positive `k`, they preserve the minimum cost on the `k`-grid.
This conclusion does not require a unique optimum. For `k = 1` the grid consists of tours.

### A lower bound on the excess cost

Let `c` be the initial strict metric. Select an edge `e` of weight `x(e) = 1/d`.
Uniqueness and the finite vertex set give a [constant](FixedLift/Separation.lean) `B > 0` with

```text
|z(e) − x(e)| ≤ B (c·z − c·x)
```

for each feasible `z`. At each other vertex the cost difference is positive.
Thus the two linear inequalities extend from the vertices to the polytope.

For a `k`-grid competitor on the copies, remove the copies first.
The result has `z(e) = j/k`. If `d` does not divide `k`, then `|dj − k| ≥ 1`.
Thus `γ = 1/(dB)` suffices, regardless of the number of copies.
If `d` divides `k`, the construction that adds copies gives a `k`-grid optimum.

This excludes [an exact reduction by copies](ProofAttempts.md#copies-do-not-reduce-the-denominator).
The argument does not cover a change of distances or a higher target cost.
Each ratio in the theorem is below four thirds.
