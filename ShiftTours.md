# Cyclic translations and unit distances in the plane

[Open statements](FourThirds.md) · [Cyclic test in Lean](DigitTargets.lean) · [Plane test in Lean](PlaneTargets.lean) · [Height duality](CyclicLabels.md)

## What the projection buys

The metric can come from one cyclic group. All residues use the same list of shifts.
The test asks for equally large classes of cities in cyclic order.
For each class use a bijection to the next.
The composition of the bijections can have many cycles. No additive error is necessary.

There is also a geometric version with all cities on a short line segment.
Its prices count edges on shortest paths in a graph of Euclidean unit pairs.
Paths can use the other points as transit vertices.
The straight line distance between cities has a different meaning and does not give the tour price.

**Theorems in Lean.** Each test below is equivalent to half-integral four thirds at denominator `d = 2`.
For general four thirds, use the test at all integer denominators above a fixed nonnegative cutoff.
Each test remains open. The equivalences do not prove existence of the classes or the tours.

In each test, first select a function `g` on the natural numbers that tends to infinity at an arbitrary rate.
The input has `N ≥ 3` cities and a feasible subtour point `y` with bipartite support.
All positive entries of `y` are `1/d`. Thus the support has degree and minimum cut `2d`.

## The cyclic test

For each threshold `t ≥ 3` select one number of labels `s ≥ t` and a size threshold `N₀`.
Set `D = s⁴`. Use all inputs below with `N ≥ N₀` and `s` a divisor of `N`.

* Select an odd base `b = 2L+1 ≥ 3`. Use the cyclic group of order `M = bᴰ`.
* Mark `N` distinct residues as cities. Write `uᵢ` for the residue of city `i`.
* Use `3ᴰ ≤ g(N)` and `M ≤ N g(N)`.
* Use the same shifts at each residue. The list has the `3ᴰ` sums `∑ⱼ εⱼ bʲ` for `0 ≤ j < D` and `εⱼ ∈ {−1,0,1}`.
* Charge the minimum number of shifts between two cities. Use `c(i,j) ≤ s²` on each support edge of `y`.

Count the zero shift in the list. It cannot decrease the length of a walk.
For fixed `s` the number of shifts is independent of the order of the group.

### Transport between classes

Select one label `h(i)` modulo `s` for each city.
Find a permutation `σ` of the cities with

```text
h(σ(i)) = h(i) + 1 modulo s,
∑ᵢ c(i,σ(i)) ≤ (4/3)c·y.
```

The permutation forces each label class to have size `N/s`.
Select a minimum cost perfect matching from each class to its successor.
The bound applies to the **sum** of the costs.

### An inequality on translations

The [Lean test](DigitTargets.lean) asks for a single labeling `h`.
For each label `k` use an integer function `F(k,·)` on the cyclic group.
The values have no upper or lower bound. Each function must satisfy one condition.

```text
F(k,x) ≤ F(k,x+z) + 1     for each residue x and each permitted shift z.
```

The same labeling must give this inequality for all the functions.

```text
∑ᵢ (F(h(i),uᵢ) − F(h(i)+1,uᵢ)) ≤ (4/3)c·y.
```

The [transport proof](DigitHeights.lean) gives the equivalence **at fixed labels**.
From a permutation, charge each difference to a path of shifts and sum.

For the converse, send each residue to its distances from all residues.
Use the [integer height dual](LabelDistances.lean) with a cap above the full budget.
A unit shift changes each coordinate by at most one. Thus the dual heights give permitted functions on the group.

The cap on one arc would exceed the budget.
Thus each arc adds one to its label at the full distance price. This also proves equality of the class sizes.

## Why one cyclic group suffices

The [signed digits](BalancedDigits.lean) in `[−L,L]ᴰ` give unique representatives of the residues.
The [length](DigitDistance.lean) of a residue is the maximum absolute value of its signed digits.
A step can change all digits by one simultaneously.
A shorter sum would give a different representation in the same digit range.
Thus this length is the [shift distance](DigitSteps.lean).

Send an integer box of side `L` to the cyclic group by `x ↦ ∑ⱼ xⱼ bʲ`.
Each coordinate difference lies in the signed range. **All distances stay the same** for the maximum norm.

For the converse to the tour bound, apply this map to the [neighborhood construction](NetCovers.md) with `r = s`.
Select the side of the translation grid to be a multiple of `s`. This makes `N` a multiple of `s`.
The projection to the cyclic group increases the number of sites by a factor of at most `3ᴰ`.

Use `⌊√g(N)⌋` as the limit on the number of box sites for each city.
Increase the order threshold until `3ᴰ ≤ ⌊√g(N)⌋`.
This pays for all the residues. The [proof](DigitTargets.lean) works without a rate of growth for `g`.

The resulting permutation satisfies the [fractional assignment bound](CyclicTargets.lean).
In the forward direction a tour gives consecutive labels.
By divisibility the [closing step](PathLabels.lean) also adds one to the label.

## The plane test

Select a positive integer `m`. Use equally spaced base points `pᵢ = (i/(4m),0)` for `0 ≤ i < m`.
Select a set `S` of residues modulo `m` with `0 ∈ S` and `|S| ≤ g(N)`.
For each base point and each nonzero shift `z ∈ S`, use the pair of indices `i, i+z` with indices modulo `m`.
Add the upper intersection of their two unit circles. Count each point only one time.

* Use at most `N g(N)` points in total. Mark `N` distinct base points as cities.
* Put an edge between **each pair** of points at Euclidean distance one. All marks must be mutually reachable.
* Set `c(i,j)` to the shortest path length in this graph. Paths can use all points.
* Find a tour of the marks of cost `≤ (4/3)c·y`.

Here `S` can be arbitrary. No divisibility condition on `N` is necessary.
The [plane theorem](PlaneTargets.lean) only needs the signed digit shifts for the converse.

### No unintended unit distances

For a pair of base abscissas `a,b` the upper intersection is

```text
q = ((a+b)/2, √(1−((a−b)/2)²)).
```

The squared distance from `(x,0)` to `q` minus one is `(x−a)(x−b)`.
Thus only the two specified base points have unit distance to `q`.
The [coordinate bounds](LineTips.lean) exclude unit pairs between two upper points and between two base points.
The graph [subdivides each shift edge](PlaneSteps.lean) into two steps.

A single shift gives at most two horizontal gap sizes because of the reduction modulo `m`.
Thus a fixed short list of shifts gives a bounded number of directions, independent of `m`.

For the digit shifts the [graph distance](PlaneDistance.lean) between base points is two times the cyclic distance.
The factor two cancels from the tour and the subtour costs.
The total number of points is at most `m |S|`.
For the converse set the limit in the cyclic test to `⌊√g(N)⌋`.

## A limit of linear projections

**Written obstruction.** A label map that is a group homomorphism plus a constant does not always suffice.
For fixed `d` and `s ≥ max(4,2d)`, select arbitrarily large multiples `L` of `s`.
Then `M = (2L+1)ᴰ` is one modulo `s`. Each homomorphism from the group to the labels is zero.
A constant labeling cannot have equal class sizes.

To check the input assumptions, let `N = 2n` be the largest multiple of `2s` below `M`.
Mark the consecutive residues from zero to `N−1`.
For `k = 0,…,2d−1` match city `2i` to city `2((i+k) mod n)+1`.
For large `n` these matchings have disjoint edge sets.
Two consecutive matchings form a Hamiltonian cycle because alternate steps change the index by one.

Give the edges weight `1/d`. The union of `d` such cycles gives degree two and all the subtour cuts.
Each edge needs at most `M−N+4d−1 < 2s+4d ≤ s²` shifts of one.
The size and density bounds hold for all sufficiently large `L`.
Thus the obstruction persists at arbitrary order.

The consecutive order of the marks costs at most `N + 2s`.
Each distinct pair costs one or more, so `c·y ≥ N`. For `N ≥ 6s` the tour meets the bound.
Consecutive labels along this order work.
The obstruction applies only to the specified linear rule. The [open task](#transport-between-classes) permits a nonlinear choice.
