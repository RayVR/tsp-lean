# Which metric embeddings preserve the subtour cost?

[The two targets](FourThirds.md) · [The integer box reduction](BoxCovers.md) · [Metric bounds](MetricBounds.md#positive-tight-triangular-metrics)

## The decision

Let a larger instance contain the initial cities and some new cities.
The new distance between two initial cities cannot decrease.
A tour of the larger instance gives a tour of the smaller one by shortcuts.
For a transfer of four thirds at no loss, the larger subtour point must also meet the smaller cost bound.

The [Lean proof](MetricEmbedding.lean) gives a test for this strategy.

* [Projection](SubtourSubset.lean) to a subset keeps all denominators valid. The same point works for all symmetric metrics.
* [Insertion](GeodesicMass.lean) of one city at no cost is equivalent to one unit of weight on geodesics through that city at **one** optimum before insertion.
* For a unique half-integral optimum, each new city must be on such geodesics from **one common endpoint**.
  The test applies to each new city even if the enlarged solution has edges between new cities.

The first result can decrease the size of an instance. The second gives a construction and a converse.
A transfer also needs a proof of four thirds for the larger instance.
The two [tour conjectures](FourThirds.md) remain open.

## Projection to a subset

Use a subtour point `x` on a finite set. Select a subset `S` with two or more cities.
The [projection theorem](SubtourSubset.lean) gives one feasible `z` on `S` with three properties.

1. `z(i,j) ≥ x(i,j)` for each pair in `S`.
2. For each natural `d`, if `d x` has integer entries, then `d z` has integer entries.
3. For each symmetric metric `c`, the restriction of `c` to `S` gives `c·z ≤ c·x`.

A denominator can decrease. For example, a point with half entries can give an integral point.
The second property means that the initial denominator remains valid.
In the Lean statements `NatScaled 0` permits all real entries.

### A finite construction

Delete one city `s`. Start with the restriction `z₀` of `x` to the other cities.
Increase symmetric entries from `z₀`. Keep each row sum at most two.
For each nonempty proper set `A` of remaining cities keep

```text
2 |A| − Σ_{i,j in A} z(i,j) ≥ 2.
```

Process each pair `i,j` of different cities.
Increase `z(i,j)` and `z(j,i)` by the smaller row slack, subject to half the slack for each set with that pair.
The [minimum of those bounds](SplitMaximum.lean) keeps the table feasible.
Each scaled internal sum [counts each pair two times](FixedLift/Contract.lean).
Thus the denominator stays valid.

A full row stays full and a tight set stays tight.
Thus each pair of deficient rows has a common tight set at the end.
[Unions and differences](SplitPair.lean) then force all row sums to equal two.

Put `w = z − z₀`. Its unordered weight is one.
At each city `i` its row sum is `x(s,i)`.
Thus `x` is the [subdivision](FractionalSubdivision.lean) of `w` in `z`.

The [converse to subdivision](SplitPoint.lean) also gives the denominator of `w`.
Set `f(i) = c(s,i)`. The exact identity is

```text
c·x = c·z + Σ_{unordered ij} w(i,j) (f(i) + f(j) − c(i,j)).
```

The excesses in parentheses are nonnegative. Delete the other cities in the same way.
No choice in the construction uses the prices.

## The exact test for one new city

Keep the initial distances fixed. Let `B` be the minimum subtour cost on the initial set.
For a specified positive denominator `d`, use the minimum for points with `d x` integral.
Use the same restriction after insertion. The unrestricted version also holds.

For a position `f` define `G` to be the initial pairs `ij` with `c(i,j) = f(i) + f(j)`.
These pairs and only these pairs have a shortest path through the new city.

**Theorem in Lean.** The enlarged instance has cost at most `B` if and only if
some initial optimum `z` has `z(G) ≥ 1`. This sum counts each unordered pair one time.

For necessity, delete the new city. The exact identity forces equality in the initial bound.
Each pair with positive diverted weight has zero excess. These weights sum to one.

For sufficiency, [select one unit](GeodesicMass.lean) from `z` on `G`.
Select pairs in order until the chosen weight equals one. For the last pair use only the remainder.
Each amount is a multiple of `1/d` when the input has denominator `d`.
Subdivide the selected weight through the new city.
The [feasibility and price formulas](FractionalSubdivision.lean) give the required point and cost.

The test uses a single optimum. Different points can maximize different pair weights.

## An exchange of two disjoint edges

Use a feasible point `x` and disjoint pairs `ab,pq`.
For each `0 ≤ t ≤ min(x(ab),x(pq))`, the [full exchange](FullExchange.lean) subtracts `t` from each.
It adds `s` to `ap` and `bq` and `t−s` to `aq` and `bp` for some `0 ≤ s ≤ t`.
It retains each denominator common to `x` and `t`.
Thus it can remove the lighter edge.

The first exchange can decrease only cuts with `ap` on one side and `bq` on the other.
The second exchange has the analogous set of cuts.

For such cuts `S,T`, use the sides that contain `a`.
The two differences contain `p` and `q` respectively. The intersection contains `a`. The union does not contain `b`.
[Posimodularity](FractionalCuts.lean) gives

```text
x(δS) + x(δT) ≥ 4 + 2 x(ab).
```

Thus the two minimum half slacks sum to at least `t`.
Set `s` equal to the smaller of `t` and the first minimum half slack.
The first exchange cannot decrease the cuts that limit the second.
[Even scaled cuts](FixedLift/Contract.lean) give the denominator claim.

If `ab,pq` are in `G`, the two new pair sums cost at most `c(ab) + c(pq)`.
Thus the full exchange cannot increase the cost.
The same choice works for each symmetric price that satisfies those two bounds.

## When the optimum is unique

If the optimum is unique in the chosen domain, `G` cannot contain two disjoint positive pairs.
An exchange on such a pair of edges gives a different optimum.
A family of pairwise intersecting edges is a star or a triangle.

For a direct proof, select a pair `ab`. Each other edge meets `a` or `b`.
Edges `ap` and `bq` with new ends must have `p=q`. Each remaining edge must then meet all three.

The [exact test](StarInsertion.lean) is a row sum of at least one or a triangle sum of at least one on `G`.
At denominator two, two half copies always share an endpoint in this family.
Thus **the row test alone is necessary and sufficient**. The two copies can come from one unit edge.

For example, use the graph metric on a unit square with diagonal distances of two.
The unique optimum uses the four sides. Equality at cost four forces zero weight on the diagonals, and each side has weight at most one.
No added city can be on shortest paths for two opposite sides.
Those equalities would give a sum of two for its distances to the corners.
The two diagonal inequalities give a lower bound of four.

### More than one new city

Let a [noncontractive embedding](MetricEmbedding.lean) keep the optimum cost.
It must keep the distance on each edge of a unique optimum.
Project to the initial cities. Each cost bound is an equality.
Thus each positive initial weight multiplies a distance increase of zero.

For each added city `s`, project to the initial set and `s`.
Use the initial distances again on that set. This cannot increase the objective.
The [insertion test](GeodesicMass.lean) uses only symmetry and the triangle inequalities with the new city in the middle.
The required inequality `c(i,j) ≤ f(i)+f(j)` follows from noncontraction.

Thus each added city needs the row bound at the **same** unique half-integral optimum.
This is a necessary condition for joint insertion. Sufficiency above concerns one added city.

The [box construction](BoxCovers.md) uses a different operation.
It uses copies of the point, pays a bounded amount for each copy and averages the projected tour costs.

## A price reduction that fails

This obstruction has a written proof. The Lean results above do not use it.

Delete `s` and price each remaining pair of distinct cities at

```text
cₜ(i,j) = min(c(i,j), f(i) + f(j) − t),     0 ≤ t ≤ 2 min f.
```

These are distances after a hub offers lengths `f(i)−t/2`.
The triangle inequalities for `c` give `|f(i)−f(j)| ≤ c(i,j)`.
Thus more edges cannot decrease the cost of a route through the hub.
The projected point costs at most `c·x−t`. Its one unit of diverted weight saves at least `t`.
An induction could use that credit if the optimum tour cost increased by at most `4t/3` on restoration.

**The Petersen metric refutes this rule for each choice of city and each permitted price.**
Use an outer pentagon with step one, an inner pentagon with step two, and unit spokes between equal labels.
All labels are modulo five. Use graph distances.

There is no Hamilton cycle. Two spokes need one pair of labels adjacent on the two pentagons.
Four spokes that omit `0–0′` force the cycle `1–0–4–4′–1′–1`.
The other omissions follow by rotation. The number of spokes must be positive and even.

The graph is vertex transitive by rotation and the map `i ↦ (2i)′`, `i′ ↦ 2i`.
Deletion of `0` leaves the unit cycle

```text
1 – 2 – 2′ – 0′ – 3′ – 3 – 4 – 4′ – 1′ – 1.
```

Thus deletion of each city gives a cycle of cost nine.
For a specified `s`, delete a neighbor and use that cycle.
At `s` add a return trip to the neighbor. This gives a spanning closed walk of cost eleven with two visits to `s`.
The full tour optimum is eleven by integrality, the absence of a Hamilton cycle and shortcuts.

For the reduced price, the cycle after deletion of `s` costs at most nine.
Shortcut the two visits to `s` in the other walk. This gives a tour of cost at most `11−2t`.
Consequently the proposed restoration estimate requires

```text
11 ≤ min(9, 11−2t) + 4t/3,
```

which fails for all permitted `t`. The obstruction also applies with each factor below two.
The instance meets four thirds since ten is a lower bound on each feasible cost.

A proof must control multiple uses of the discounted pairs or use a different transfer.
