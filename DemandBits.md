# How many demand bits does a tour need?

[The full binary space](Hamming.md) · [The two projected values](SilentPrices.lean) · [Lower bounds](ProjectionLoss.lean)

## One projection for all prices

Use a subtour point `x` on `n ≥ 2` cities. Select a positive integer `h`.
Use `k` data bits at each city, with `2ᵏ ≥ nʰ`, and one bit for parity.

**Theorem in Lean.** There are balanced labels `dᵥ` of `k` bits that work for each symmetric metric `c`.
Let `D` be the supremum of group lengths of the projected target.
Let `A` be the supremum of its weighted Hamming lengths.
As in the [full problem](Hamming.md#the-matrices), each step from `u` to `v` costs at most `c(u,v)`.
Write `OPT` for the tour minimum and `B` for the subtour LP minimum.

| Bound | Scope | Lean proof |
| --- | --- | --- |
| `D ≤ OPT ≤ D + (4/h)c·x` | Each metric | [Tour](SilentCuts.lean) · [Upper bound on lengths](AffineTours.lean) |
| `A ≤ B` and `h(B−A) ≤ 2(c·x−A)` | Each metric | [LP loss](SilentPrices.lean) · [Upper bound on bits](HammingLength.lean) |
| `A = B` and `OPT ≤ D + (4/h)A` | `h > 2` and `x` minimizes `c` | [The two values](SilentPrices.lean) |

The proofs give witnesses for each lower bound on a length.
For fixed accuracy `ε > 0`, set `h ≥ 4/ε`.
This needs only `⌈h log₂ n⌉` data bits. The cities and the denominator of `x` stay the same.
Select the labels for `x` before the choice of `c`. Then select the lengths for `c`.

For example, use a half-integral point that does not minimize the metric.
The first row uses the cost of that point. The equality in the last row needs optimality.

The result concerns dimension. The number of matrices can be exponential.

## The projection

A column of the full [target](TourTensor.lean) has demand `eᵥ` at each nonroot city.
The root balances the sum. Apply the linear map `eᵥ ↦ dᵥ` to each column below the parity bit.
Use the same map on the inputs to the steps. In the smaller space use **all** inputs of `k` bits.

A shore `S` is **silent** if its labels sum to zero.
Each union of components of a step representation is silent.
Each step adds the same vector to its two ends. The two copies cancel in the sum.
Thus a representation can have no edge across a silent cut.

The construction prevents this loss at each light cut.

1. [Count the cuts](LightCuts.lean) of weight `≤ h` for `x`.
   Use the shore that excludes the root.
   The count is `< nʰ`.
2. [Label the cities](CutSignals.lean) in an arbitrary order. Keep the root for last.
   When a city completes a shore, one value would give sum zero.
   Thus one or more of the `2ᵏ` values remain available. Use the root to balance the total.
3. [Find a forest](SilentCuts.lean) for a minimum representation of the projected target.
   Each proper nonempty shore with no step across it has weight `> h`.
   Thus `(2/h)x` has cut weight `≥ 2` on all these shores.
   The [forest theorem](PricedForest.lean) connects the components for at most `(2/h)c·x`.
4. Use two copies of each forest edge. The parity row gives even degrees.
   [Shortcut the connected walk](ParityTour.lean) to a tour.

For the count, the price of each edge equals the number of selected cuts that separate its ends.
The [subtour connection bound](SubtourConnection.lean) gives a tree with mean boundary size at most `h` on the selected cuts.
On this tree a boundary gives its shore. If it has `j ≥ 1` edges, then

$$
 h+1\le j+\binom hj .
$$

Add the inequalities for all shores. The total of the binomial terms bounds the number of shores.
At most `binom(n−1,j)` shores have boundary size `j`.
Thus the count is at most

$$
 \sum_{j=1}^h \binom hj \binom{n-1}j
 \le \sum_{j=1}^h \binom hj (n-1)^j = n^h-1 .
$$

This uses the [tree method for cut counts](research/Literature.md#cut-counts-and-projected-demands).

## Exact loss on the LP side

For fixed balanced labels, let `b` be a lower bound on the weight of each silent proper nonempty shore.
Use a [cut packing](CutPacking.lean) of total price `B/2`.
The [projected bit tests](HammingCuts.lean) give two times the price of each nonsilent cut.
Let `A₀` be their value.

Each retained cut has weight `≥ 2`.
Each other cut has weight `≥ b`. Thus

$$
 c\cdot x\ \ge\ A_0+\tfrac b2(B-A_0).
$$

For `b ≥ 2` the same inequality holds for the supremum `A ≥ A₀`.
For `b ≤ 2` it follows from `A ≤ B ≤ c·x`.
If `b > 2` and `c·x = B`, this forces `A = B`.

The [converse](ProjectionLoss.lean) gives the exact uniform constant.
Use a metric of price one across one silent cut and zero on each side.
Each tour and each subtour point costs `≥ 2`. A tour that visits each side in one interval costs two.
Each projected length is zero, even for arbitrary affine maps.
On one side, the linear responses can all move to one city at zero cost.
Their sum there vanishes.

Thus if `b` is the minimum weight of such a cut, the worst LP loss relative to `c·x` is `2/b`.
For the tour optimum the bounds are `2/b` and `4/b`.
If there is no such cut, the two values are exact.

## Why the logarithm is necessary

[Lean lower bounds](ProjectionLoss.lean)

For exact recovery on each cut metric with the **same** labels, all sums on subsets that exclude the root must differ.
This needs `n−1` data bits. The nonroot coordinate vectors attain this count.

For an additive loss, use only subsets of size `t ≥ 1`.
If `2ᵏ < binom(n−1,t)`, two of these sets have equal sums.
Their symmetric difference is a nonempty silent shore that excludes the root. It has at most `2t` cities.
By degree two its weight is at most `4t`, for **each** subtour point.
Its cut metric forces loss `≥ (1/(2t))c·x`.

For fixed `0 < ε < 1/2` select `t` with `2tε < 1`.
This proves the logarithmic order in `n` for the stated uniform guarantee.
Different subtour points can use different labels.
This lower bound needs a common set of labels for all costs.

## Two bits after the metric is known

**Theorem in Lean.** For each symmetric metric, [two data bits suffice](LaminarBits.lean) for the exact LP optimum.
The target has one parity row and two data rows. Each city gets a nonzero pair of bits.
The [upper bound](HammingLength.lean) holds for all balanced labels. The metric selects the labels that attain it.

Use a [packing of cuts](CutPacking.lean) of total price `B/2`, where `B` is the LP minimum.
Represent each cut by its shore without the root.

* [Make the positive shores laminar](LaminarPacking.lean). Minimize the sum of price times shore size at the same total price.
  If two positive shores overlap without inclusion, move equal mass from each to its difference with the other.
  The price on each pair can only decrease. The sum of price times shore size decreases strictly.
* Include each singleton as a constraint on the labels. This keeps the family laminar.
* [Select the labels](ClusterBits.lean) from the top down.
  Start with sum zero on all cities. Inside a set, split off a maximal proper member of the family.
  Each smaller member lies in one part. Give each part a nonzero sum.
  Zero splits into two equal nonzero pairs. Each nonzero pair splits into the other two pairs.
  Continue to singletons.
* Each positive shore has a nonzero sum in one of the two rows.
  The [two bit tests for that shore](HammingCuts.lean) retain its full price.

[One bit fails](OneDemand.lean) on all odd orders `n ≥ 3` with the unit metric.
Balance requires an even number of active cities. Partition these cities into pairs.
For each pair use the step at each of the two inputs. The total price is two per pair.

Thus the value of **each** short group length is at most `n−1`. The LP minimum is `n` by degree two.

The [general comparison](TwoBitComparison.lean) can use a target with only three rows on the LP side.
The tour side keeps its full target. The two bits can vary with the original length.

## Tour prices after the metric is known

**Theorem in Lean.** For each `k`, [one metric](TourBits.md) has LP optimum `n` and tour minimum `≥ n+1`.
All balanced labels of `k` data bits give projected lengths `≤ n`.
The [proof](TourBits.lean) gives a lower bound of logarithmic order along a sequence of sizes.
It allows arbitrary affine maps at the cities.

The same half-integral points have [common tours](PairedCover.lean) for all metrics with a factor that tends to one.
Thus a loss in exact price need not obstruct four thirds.

With a metric and a fixed error, [two circles](ResidueLabels.md) suffice at all orders.
The labels are residues modulo `h²`. The additive tour error is at most `(4/h)c·x`.

## What remains for four thirds

The [open comparison](Hamming.md#the-open-comparison) concerns two lengths on the same space.
For an optimal point the projection keeps the LP value. The tour loss tends to zero as `h` increases.
A bound `D ≤ (4/3)A` on those projections would suffice.

For half-integral points the required right side is `(4/3)c·x`.
The problem is to control the cost of a representation with the prescribed sums.

The dimension bound alone does not give this inequality.
