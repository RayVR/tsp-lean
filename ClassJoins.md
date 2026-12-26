# One parity join for each prescribed class

[Open goals](FourThirds.md) · [Edge prices](ClassJoins.lean) · [Projection](JoinProjection.lean) · [Equivalences](JoinTests.lean)

## The question

Can the savings on common edges pay for all the parity joins?

A `T`-join is an edge set whose odd vertices form `T`.
The input gives the terminal sets. The output has only local parity equations and a price for each edge.
The union can have many components.

**Theorems in Lean.** The test at `d = 2` is equivalent to half-integral four thirds.
For general four thirds use all integer denominators `d` above a fixed nonnegative cutoff.
The price bound in the test remains open.

The [height test](RepairHeights.md) replaces the joins and the prices with a law of even sets and monotone heights.
The choices can change with each chain of tests.
The [binary length formula](Hamming.md) uses a root demand for each city. One parity bit suffices for even degree.
The [positive product test](NetworkCurrents.md) replaces the terminal classes by a single cyclic variable on each edge.
The alphabet can stay fixed for all sufficiently large orders.

## The test

For each number `n ≥ 3` of classes select one positive even size `m`.
Different `n` and `d` can have different sizes.
Use all the inputs below.

* A simple bipartite graph of degree `2d` and minimum cut `2d`.
* A prescribed partition of its vertices into `n` classes of size `m`.
* Arbitrary nonnegative edge prices `w`. There is no triangle inequality.

Select a `V`-join and one join for each class.
For each edge count the sets that contain it. Charge for copies as follows.

| Count | Copies |
| --- | --- |
| Zero | 0 |
| Odd | 1 |
| Positive and even | 2 |

The sum of the charges must be at most `4/(3d)` times the sum of all edge prices.
Three uses cost one copy. Two uses cost two copies.

A proof can use `m = 2` for all inputs. This choice gives a partition into arbitrary pairs.
One even size for each `n` suffices. The size has no upper bound.
Thus the number of equations at a vertex can increase at an arbitrarily low rate with the graph order.
The converse gives the test for **all** even sizes.

## What the equations measure

For an edge set `X`, let `U(X)` be the space of binary labels constant on each edge of `X`.
Its [dimension](BinaryAvoidance.lean) is the number of components. An isolated vertex counts as one component.
Union of edge sets gives intersection of these spaces.

The [component criterion](ClassJoins.lean) is exact for all graphs and partitions.
Select an even edge set `S` and an edge set `F`. Pay `w(S) + 2w(F)`.
The indicator of each class must be orthogonal to `U(S ∪ F)`.
Equivalently, each component must meet each class an even number of times.

* From the joins, let `S` contain the edges with one charge and `F` those with two.
  The sum of the parity equations vanishes. Thus `S` is even.
  No join can have an odd number of terminals in a component.
* In the other direction, the [binary incidence theorem](BinaryAvoidance.lean) supplies each class join in `S ∪ F`.
  Their symmetric difference with `S` gives the `V`-join.
  The charge on `S` is one. Each other charge is at most the amount set aside for it.

A connected even walk permits all these joins for each partition into even classes.
Apply the [metric criterion](ParityCharacter.lean) for a walk that meets the bound under the tour conjecture.

## Why a disconnected answer suffices

Start with a [uniform bipartite point](EqualPaths.md) on `n` cities.
Use `m` layers and one root city.
At each root move one unit of incident weight to the next layer, in the same way in all layers.
The [cyclic lift](CyclicLift.lean) keeps the denominator, bipartition and cut lower bounds.
The [proof in Lean](JoinTests.lean) now permits [two cyclic orders](ExpanderTours.md) to preserve expansion as well.
Give all copies of a city the same class.

Project one layer to the initial cities. Map **all** other layers to the root.
A component of the projection that misses the root would contain only one copy of each of its cities.
For each such city the class join requires an even number of copies in this component. This gives a contradiction.

The [projection theorem](JoinProjection.lean) gives a connected even walk on each layer.
Charge each lifted edge the sum of its projected distances.
Only one layer contributes to that sum for each lifted edge.
The total input cost is `m` times the initial cost.
One projected tour meets the initial bound.

## Why individual minima fail

**Written construction.** Let `d ≥ 2`. Use the complete bipartite graph with `2d` vertices on each side.
On the left use the terminal pairs `Lᵢ⁰,Lᵢ¹`. On the right use `Rᵢ⁰,Rᵢ¹`.

Read the indices modulo `d`. Give price one to the edges of the two paths below.

```text
Lᵢ⁰ — Rᵢ⁰ — Lᵢ¹
Rᵢ⁰ — Lᵢ₊₁⁰ — Rᵢ¹
```

Give price `11/10` to the other edges.
The graph has degree and minimum cut `2d`.
Indeed, a smaller shore with `k ≤ 2d` vertices has at most `k²/4` internal edges.
Its boundary has size `≥ 2dk − k²/2 ≥ 2d − 1/2`, hence `≥ 2d` by integrality.

Each superscript-one vertex has only one edge of price one.
Thus each pair has a unique cheapest join, the indicated path.
These paths are edge-disjoint.

The unit edges incident to the superscript-one vertices form a perfect matching.
This is the unique cheapest `V`-join, since each `V`-join has `2d` or more edges.
No edge occurs three times. The total bill is `6d`.
The allowance is at most `(4/(3d)) · (11/10) · 4d² = 88d/15 < 6d`.

For a joint solution, connect each right pair through `Lᵢ⁰`.
Use the matching `Lᵢ⁰Rᵢ⁰, Lᵢ¹Rᵢ¹` for all `i`.
Each `Lᵢ⁰Rᵢ⁰` occurs three times. The charge drops to four copies for each index.

The cost is at most `22d/5`. The allowance is `≥ 16d/3`.
The result has `d` disjoint four-cycles.

Thus the price of some joins must increase to meet the total bound.
The construction applies to quartic graphs at `d = 2`.
The joint bound for arbitrary prices and partitions remains open.
