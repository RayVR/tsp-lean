# Exact tour prices after the metric is known

[Tour and LP optima](Hamming.md) · [Dimension](DemandBits.md) · [Theorem in Lean](TourBits.lean) · [Open goals](FourThirds.md)

The [two circle theorem](ResidueLabels.md) permits a small relative error and uses modular increments.
For fixed accuracy it has a fixed alphabet at all orders.

## The separation

**Theorem in Lean.** For each number `k` of data bits, there is one metric `c` with distances one and two between distinct cities.
There is a half-integral LP optimum `x` for `c`. Write `n` for the number of cities.

| Value on this metric | Bound |
| --- | --- |
| Subtour LP minimum | `n` |
| Tour cost | `≥ n+1` |
| Each projected length with `k` data bits | `≤ n` |
| [Hamming maximum with two data bits](LaminarBits.lean) | `n` |

The metric comes **before** the labels. The bound holds for all balanced labels `dᵥ ∈ 𝔽₂ᵏ`, even with zeros.
Use arbitrary affine maps `Xᵥ` to a common binary vector space and a group seminorm `L` on that space.

$$
\begin{aligned}
   L(X_u(a)+X_v(a))&\le c(u,v) \quad\text{for all }u,v,a,\\
   \sum_v d_v=0
   &\quad\Longrightarrow\quad
   L\left(\sum_v \operatorname{lin}(X_v)(d_v)\right)\le n .
\end{aligned}
$$

Here `lin` takes the linear part of the affine map.
For the [block maps](BinaryTransport.lean) each column has one parity bit.

Set `m = 2ᵏ` and `N = m(m+1)+7`. The [size calculation](TourBits.lean) gives

$$
 n=9(N+1)(2N^2+1)\le 2^{6k+14}.
$$

Thus the necessary number of data bits can grow logarithmically or faster, even if the metric selects the labels.
This is a lower bound along the sequence. The [lower bound for fixed labels](ProjectionLoss.lean) has different quantifiers.

**The same points satisfy four thirds.** One list of `2N` tours works for all symmetric metrics `c'`.
Its mean cost is at most `(1+2/N)c'·x`. The factor tends to one.
The separation concerns exact recovery. It gives no fixed positive relative loss.

## How two cycles defeat a projection

A permutation `R` suffices to bound all projected lengths if each cycle has label sum zero.
Give the step from `v` to `R v` an input `aᵥ`.
The two inputs at `v` must sum to `dᵥ`. Propagate these equations along each cycle.
The last equation holds by the zero sum.

Sum the step matrices. The constant terms of the two maps at a city cancel.
Subadditivity gives the [bound](OrbitLength.lean)

$$
 L\left(\sum_v \operatorname{lin}(X_v)(d_v)\right)
 \le \sum_v c(v,Rv).
$$

In the construction the right side is `n`.
The Lean proof tests functions that are constant along the cycles.
Only the zero sums are necessary.

## Three changes of lane

Take `N` letter lanes and a center lane `u`.
Use a [clock](LaneClock.lean) with `2N²+1` positions on each lane.
The first `N²` times `A(i,j)` list the ordered pairs of letters.
The next `N²` times `B(i,j)` list them again. The last time has no change.

At each time select the identity or one permitted [change](HubSteps.lean).

* At `A(i,j)` use the rotation `i → u → j → i`.
* At `B(i,k)` use one cycle on the letters other than `i,k`. Fix `i,k,u`.
* At a repeated letter use the identity.

Advance the clock after the change.
Start with balanced labels on these positions. Each position will represent nine cities. Use the sum of their labels.

Write `qᵢ` for the sum on lane `i`. Some set of `m+2` letters has one common sum.
Select `i` in this set. For each other letter `j` in the set, form the sum

$$
 p_j=\sum_{t\le A(i,j)}(d_{i,t}+d_{u,t}).
$$

There are only `m` possible sums.
[Choose](LaneChoices.lean) distinct `j,k` with equal sums, in order of their first times.
Use the alternate moves only at `a = A(i,j)`, `b = A(i,k)`, `c = B(i,k)`.

The first two rotations together exchange `i,k` and exchange `u,j`.
The last cycle includes `j` and all letters other than `i,k`.
Thus the return map on lanes has two cycles. Its [two classes](HubColors.lean) are the pair and its complement.

The [special cycle](ThreePhases.lean) visits lanes `u,k` at times `a < t ≤ b`. At all other times it visits `i,k`.
Its [label sum](LaneBalance.lean) is `qᵢ + qₖ + pⱼ + pₖ = 0`.
The total sum is zero. Thus the other cycle also has sum zero.

## From positions to cities

For a permutation `P`, let `tri(P)` replace each position by an entry, a middle and an exit.
The exit goes to the entry at the successor. This [operation](TripleStep.lean) keeps the cycle sums if each position has the sum of its three labels.

Let `C` move the clock one step. Let `D` apply the permitted change at each fixed time.
First give each position three slots.

1. The straight permutation `P = tri(C)` uses the same lane at all three slots.
2. The [alternate permutation](LaneSteps.lean) `Q` also goes straight from entry to middle.
   It applies `D⁻¹` from middle to exit. At the exit, it applies `D` and then `C`.

The two permutations give the same next entry after three steps.
The [chosen permutation](LaneChoices.lean) uses straight steps to each exit.
At the exit it can select one of the two moves. This gives the three changes above.

Apply `tri` a second time. Give cost one to the undirected edges of `tri(P)` and `tri(Q)`.
Give cost two to all other pairs of distinct cities.
This [metric](LaneMetric.lean) gives cost one to each step of the chosen permutation.

## Why no tour has cost n

Use the [sign argument](OddRotations.lean).
A tour of unit edges must follow each three-city path in one of two directions.
Each middle city forces its two incident edges.
The edges between paths go from exits to entries. Thus one direction of the tour selects a permitted successor at each city.
See the [source note](research/Literature.md#direction-and-the-sign-of-a-permutation) for this last subdivision.

Write `F = tri(P)` and `G = tri(Q)`.
The permutation `F` has odd order because the clock has odd period.
The relative permutation `F⁻¹G` has odd order too.
Before the second subdivision, the three slots see the identity, `D⁻¹` and `D`.
All rotations have order one, three or `N−2`. The last subdivision puts the relative motion at the exits.

If `T` selects a permitted successor at each city, `F⁻¹T` selects the identity or `F⁻¹G`.
On each cycle of `F⁻¹G` the selection must be uniform, by injectivity.
Thus `F⁻¹T` has odd order. The two factors of `T` have positive sign.
A full cycle on an even number of cities has negative sign.
One or more steps must cost two.

## A common list of tours

[General result in Lean](PairedCover.lean)

Use two permutations without fixed points. For an integer `s ≥ 4`, impose one condition in each direction.
The arcs of the opposite permutation split into `s` classes. Each class connects the cycles of the first permutation.

Give `x` half the combined undirected multiplicities.
Each nontrivial cut has two or more arcs of each permutation unless it is a union of cycles of one permutation.
Such a union has one or more arcs across its boundary in each opposite class. Thus `x` is feasible.

For each choice of permutation and class, keep the permutation and double that class.
The graph is connected and even. Use an Euler tour and use shortcuts.
The [same list](TourBits.lean) of `2s` tours works for all metrics. Its cost sum is at most `2(s+2)c·x`.
This proves four thirds for `s ≥ 6`.

In this construction `s = N`. Group the first times `A(i,j)` by `i`. Put all other times in one group.
Each group connects `i` to the center and the center to all other letters.
The [connection proof](LaneClock.lean) applies in each direction and survives the second subdivision.
All positive entries of `x` have unit cost. Degree two gives the lower bound `n` at each feasible point.

The remaining question is how much of the tour value a small projection can retain at a specified relative error.
The general four-thirds comparison is [open](Hamming.md#the-open-comparison).
