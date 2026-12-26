# From open paths to the exact tour bound

[Lean for paths](EqualPaths.lean) · [Lean for periodic metrics](SparseMetric.lean) · [Metric bounds](MetricBounds.md#a-single-positive-edge-weight-on-a-bipartite-graph)

## The path test

Select an integer `d ≥ 1`. For a subtour point `x`, denominator `d` means that `d x` has integer entries.
The [equivalence](EqualPaths.lean) holds for each factor `ρ ≥ 0`. Take `ρ = 4/3` here.

For each integer `q ≥ 2`, select **one positive multiple** `p` of `q`.
Select it before the graph and the distances.

* Use `p²` cities. The support is simple and bipartite. Its degree and minimum cut equal `2d`.
* Give each support edge weight `1/d` in `x`. Give the complete graph an integer metric `f` with distances from 1 to `p+1` between distinct cities.
* Partition the cities into **`p` disjoint paths on `p` cities each**.
  All metric edges are available. Pay only for the `p−1` steps in each path.

The required inequality for the total path cost is

```text
cost ≤ (4/3) f·x + p².
```

There is no prescribed start, end, direction or order of the paths. The additive allowance is one unit for each city.

**Lean result.** This test is equivalent to the exact tour bound at denominator `d`.
At `d = 2` it gives the half-integral conjecture. The tests at all sufficiently large denominators give the general conjecture.
The two conjectures remain open.

The [integer box test](BoxCovers.md) permits walks of different lengths, repeated cities and overlap.
It uses a maximum norm metric and a bound on the number of walks.
The [Lean statements](GridTargets.lean) give both implications for each conjecture.

For paths on four cities, [one distribution](FourCityPaths.md) works for all symmetric metrics.
Its factor is `7/8` at denominator two. The construction gives disjoint paths directly.
A [fractional cover with exact edge and endpoint frequencies](RailWindows.md) can cost close to three quarters of the minimum for disjoint paths.

One possible set of side lengths is the set of factorials.
The theorem gives no cutoff for a finite check.
The divisibility condition matters in the proof. An unbounded set of odd side lengths would give vacuous tests on bipartite graphs.

## Why the cost gap repeats

The [uniform reduction](UniformBound.lean) gives simple bipartite supports at the initial denominator.
Let such a support on `n` cities violate the bound.
Use a [normalized metric](MetricMaximum.lean) with `c·x = 1` and minimum tour cost `t > ρ`.
Each distance is at most `1/2`. In fact, the cut inequalities give `2c(a,b) ≤ c·x`.

Select a root `r`. Take `m ≥ 2` copies in cyclic order.
Select the same `d` neighbors of `r` in each copy.
Move the root ends of their edges to the next root. Do not move the other ends.

### Cuts

The [new point](CyclicLift.lean) has the same positive weight, degrees and bipartition.
Each edge belongs to the copy of its initial endpoints.
For a cut, color the two sides differently.

* If all roots have the same color, a nonconstant cut has a nonconstant copy.
  Its contribution is `≥ 2`.
* If the root colors vary, the cyclic order has two or more color changes.
  For each change, select a city other than the root.
  Give the two roots the color opposite to that city.
  This gives a nonconstant cut of the initial graph. It costs `≥ 2`.
  The change affects edges of total weight one. The actual contribution is `≥ 1`.

Thus each nonconstant cut has weight `≥ 2`.
The cut proof needs only a set of incident edges of total weight one at the root.

### Distances

For each layer `i`, keep that layer and send each other city to `r`.
Use `πᵢ` for this map. Add the costs of all projections.

```text
C(a,b) = Σᵢ c(πᵢ(a),πᵢ(b)).
```

This [distance table](LayerMetric.lean) can give different roots distance zero.
It has diameter at most one. A rotation by one layer preserves the point and the distances.

Each support edge contributes its initial cost in its own term and zero in the other terms.
Thus the new point `y` has `C·y = m`.
Each tour projects to a walk through each initial city in each layer.
Metric shortcuts give a tour in each projection.
The total cost is `≥ mt`, even if the tour has no symmetry.

### Integer distances

For an integer `k ≥ 1` set `f(a,b) = ⌊k C(a,b)⌋ + 1` for distinct cities. Keep the diagonal zero.
This preserves the triangle inequality. For a triangle with distinct vertices the two terms on the right exceed their unrounded sum.
The left side is an integer at most one above that sum. Thus it is at most the integer on the right.

There are `mn` cities. The total edge weight of `y` is `mn`.
Thus `f·y ≤ km + mn`. Each tour costs `≥ kmt`.
The [periodic test](SparseMetric.lean) allows an extra `kmn/q` on top of `ρ f·y`.
Select `q ≥ 2` that satisfies

```text
q(t − ρ) > (ρ + 1)n.
```

For **all** `m,k ≥ q` the lower bound then gives

```text
kmt > ρ(km + mn) + kmn/q.
```

Thus the periodic bound for all such inputs at one pair of scales `m,k ≥ q` contradicts the initial gap.
This equivalence needs only the common cyclic symmetry.
The rotation can exchange the two sides of the bipartition.

## Why open paths suffice

Apply the path test with required divisor `nq`. Its side `p` satisfies `p ≥ nq ≥ 3q`.
Take `m = p²/n` and `k = p`. Each is `≥ q`.
The number of cities is `p²`.

[Join the paths](PathPieces.lean) in an arbitrary order. Connect the last path to the first.
The allowance in the path test and the `p` new edges together cost at most

```text
p² + p(p+1) ≤ 3p² ≤ p³/q = kmn/q.
```

This contradicts the strict lower bound.
The exact bound also implies the path test. Select `p = q`.
Cut a tour into consecutive groups of `p` cities. The omitted edges have nonnegative cost.

### What one order proves

A single successful side length `p` also gives a quantitative bound.
Let `n ≥ 3` divide `p`. Use `m = p²/n` and `k = p` in the same construction.
On a uniform bipartite input of order `n`, the minimum tour cost for a normalized metric satisfies

```text
pmt ≤ ρ(pm + p²) + p² + p(p+1),
  t ≤ ρ + (ρ + 2 + 1/p)n/p.
```

This is a written consequence of the cost estimates.
For a general input of denominator `d` and order `a`, use `n = 2(4d−1)a` from the [uniform lift](UniformLift.lean).
The divisibility condition then applies to this larger order.

### What the open problem asks

The error allowance can cover local defects.
For example, a collection of paths of lower cost can omit some cities.
Put them in vacant positions. Each additional city costs at most two diameters.
The complete partition must have the required sizes and cost.
In a fractional cover, each city has total weight one.
A proof must also give disjoint paths, with a bound on the cost increase.

## Why an arbitrary cyclic cover fails

This obstruction has a written proof.
Even a cover with two disjoint Hamiltonian cycles can have cost below `mt`.

Take two copies of `K₄,₄`. Split each into a red and a blue Hamiltonian cycle.
For example, label the two sides modulo four. The matchings of differences 0 and 1 give red, and 2 and 3 give blue.

In each copy select one red edge and one blue edge with disjoint endpoints. Remove these two edges.
For each color, join its two paths by cross edges to form a Hamiltonian cycle.
Connect opposite sides of the bipartition.
In the cyclic cover of order `m ≥ 2`, move one end of each of two edges to the next layer.
Use an internal red edge in the left copy and an internal blue edge in the right copy.
All other edges stay in their layers.

Each color stays Hamiltonian. A circuit of the initial color changes the layer by one.
The two cycles certify minimum cut four. The two graphs are simple and bipartite.

On each graph give distinct cities distance one in a shore and two across the shores.
A shore is the union of the layers of one of the two initial eight-city sets.
Each support edge retains its distance. The cost of the half-integral point scales by `m`.
Each tour needs two or more edges between the shores. One visit to each shore gives the minimum.

```text
original minimum = 16 + 2
cover minimum    = 16m + 2 < 18m.
```

The same comparison holds for distances from shortest paths if internal edges cost zero and cross edges cost one.
Each shore stays connected by its unshifted paths and the shifted edge. The two minima equal two.

Edge costs and cyclic symmetry alone do not imply the lower bound.
The common root of all shifted ends supplies the layer projections in the [positive proof](#distances).
