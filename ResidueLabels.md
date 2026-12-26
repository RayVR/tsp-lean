# Two circles for the cost of a tour

[Open statements](FourThirds.md) · [Tour bound](ResidueTours.lean) · [Perimeters](ResidueChain.lean) · [Price of a connection](ResidueLevels.lean) · [Real heights](ResidueHeights.lean)

## The bound on the same cities

**Theorem in Lean.** Use a symmetric metric `c` on a finite set of two or more cities.
Select an integer `h ≥ 2`. Use a pair of residues modulo `q = h²` at each city.
The number of possible pairs is `h⁴`, independent of the number of cities.

The metric gives a balanced increment `dᵢ` in this group at each city.
Let `A` be the minimum cost of a permutation `P` with initial labels `aᵢ` in the group and

$$
a_{P(i)}=a_i+d_i.
$$

Select the initial labels and the permutation together. A permutation can have many cycles.
The increments have sum zero on each cycle.
For **each** feasible subtour point `x` the [same increments](ResidueTours.lean) give

$$
 A\leq \operatorname{OPT}_{\rm tour}(c)
 \leq A+\frac{4}{h}c\cdot x.
$$

This includes metrics with zero distances between distinct cities.
Only the order of the component mergers enters the choice of increments.
An optimal point gives an error relative to the LP minimum.
The minimum still needs a choice of initial labels.

The [binary projection](DemandBits.md) can select its increments before the metric, with a logarithmic number of bits.
Here the group and the order of choice change.
The [separation for exact prices](TourBits.md) applies to binary data.

## Two measurements of the same increments

### Perimeter at a price level

At price `t` join each pair of cost `≤ t`. Let `Pₜ` be the partition into components and `r` its size.
For a residue `u` write `[u]₊` for its representative in `{1,…,q}`.
**Zero costs a full turn**.

For coordinate `j` the perimeter in units of a full turn is

$$
 W_j(t)=\frac1q\sum_{C\in P_t}\left[\sum_{i\in C}d_i^{(j)}\right]_+.
$$

Require

$$
 \min(W_1(t),W_2(t))\leq 1+\frac{2r}{h}.
$$

The choice of coordinate can change at each level.
There are only finitely many different partitions to test.
This condition concerns the increments alone.

### Price from real heights

Use one real function `F(b,·)` for each group element `b`.
Use `F(b,i) − F(b,j) ≤ c(i,j)` for all `b,i,j`.
There is no bound on the constants of these functions.

Select one initial label `aᵢ` for each city **before** the functions.
Require the inequality below for all such functions.

$$
 \sum_i \big(F(a_i+d_i,i)-F(a_i,i)\big)\leq B.
$$

The [height test](ResidueHeights.lean) and `A ≤ B` are equivalent.
They also agree for each finite abelian group and arbitrary prescribed increments.

* For a permitted permutation, change the order of the second sum. Each difference costs at most `c(i,P(i))`.
* For the converse, use [row and column prices](AssignmentPrices.lean) with `pᵢ ≤ c(i,j) + uⱼ` for permitted pairs.
  For label `b` put a cone of height `pᵢ` at each city with `aᵢ+dᵢ=b`.
  Its value at `j` is `pᵢ−c(i,j)`. Use base height `min u` at the other cities.
  The maximum of these cones is 1-Lipschitz. It gives a total rise of `≥ ∑p−∑u`.
* Finite duality gives a [doubly stochastic assignment](ResidueAssignment.lean) on the permitted pairs.
  A permutation can meet the same cost bound.

Constants alone force the two lists `(aᵢ)` and `(aᵢ+dᵢ)` to have equal multiplicities.
A uniform fractional choice of initial labels would give zero rise for all functions.

## Why the perimeters suffice

Each component merger can only [decrease the perimeter](ResidueCount.lean).
The sum of positive representatives is positive and has the correct residue.
The smallest such representative cannot be larger.

Add the permutation arcs to the pairs of price `≤ t`.
Each new component is a union of permutation cycles, with total increment zero.
Thus **each new component costs one full turn on each circle**.

If `m` components remain, `h(m−1) ≤ 2r`.
For `r > 1` each part at price `t` has cut weight `≥ 2` for `x`.
Each edge between parts costs more than `t`.
Thus the total weight above `t`, on unordered pairs, is `≥ r`.
If `r = 1` no connection is necessary.

The [forest theorem](JointFee.lean) adds these inequalities for all price levels.
A minimum forest that connects the cycles uses `m−1` edges above `t`.
Its [cost](ResidueLevels.lean) is at most `(2/h)c·x`.
Use two copies of each forest edge to preserve parity.
A [shortcut](SilentCuts.lean) gives the upper bound.

For the converse, a tour has one cycle.
The [successive sums](PathLabels.lean) of the prescribed balanced increments give its initial labels.
This proves the lower bound.

## How to select the increments

The [construction](ResidueChain.lean) works for each chain of partitions.
Start with `N` equal to the number of cities.
Use the band of part counts `N/h < r ≤ N`. For the next band set `N ← ⌊N/h⌋`.
Alternate the coordinates between bands.

Select the labels for the smaller counts first. For a nonempty band use this rule.

1. In its coordinate, put one on a representative of each part of its finest partition. Use zero elsewhere.
2. Find the finest partition with at most `⌊N/h²⌋` parts.
   Change one value in each part to retain the previous total in each part, modulo `q`.
   If no such partition exists, use a single correction for the total.

All previous tests on this coordinate retain their part sums.
The other coordinate retains all its values.

Before the corrections, each part in the band contains a positive number of representatives.
Their total is at most `N`.
Each correction can add at most `q` to the perimeter in residue units.
There are at most `1 + N/h²` corrections.
Thus the perimeter in turns is at most `1 + 2N/h² ≤ 1 + 2r/h`.
The total increment on each circle stays zero.

## Why large cycles alone fail

**Written example.** Use two sets of `q` cities. Set all distances in each set to zero and all other distances to one.
Give each city the same increment `(1,1)`.
A cycle on each set has zero price and admits these increments.

Each tour costs `≥ 2`. A tour with two crossings gives a feasible point of cost two.
Thus the proposed error `(4/h)c·x` is too small for `h > 4`.
At price zero the two perimeters equal two turns. The required bound is `1 + 4/h < 2`.

The [translation test](ShiftTours.md) with a unit increment changes the input.
The example keeps the cities and prices fixed.

## What remains for four thirds

The [pointwise equivalence](ResidueTours.lean) works for each real budget `B`.
For arbitrarily large `h` select increments that meet the perimeter condition.
Select initial labels that meet the height test at `B + (c·x)/h`.
Both choices can depend on the instance.

A tour then costs at most `B + (5/h)c·x`. Thus a minimum tour has cost at most `B`.
The converse uses the construction above.

For `B = (4/3)c·x` the joint choice remains open.
A proof for each half-integral point would settle the [half-integral statement](FourThirds.lean).
The [general statement](SymmetricLimits.lean) needs all feasible points.
Neither the construction of increments nor assignment duality alone supplies this bound.

With a change of graph, [one residue per edge](NetworkCurrents.md) and the same request at each vertex suffice.
This test permits errors in the boundary equations.
