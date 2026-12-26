# Two optima on the same binary space

[Open goals](FourThirds.md) · [Tour optimum](TourTensor.lean) · [Subtour optimum](HammingCuts.lean) · [Exact comparison](HammingTargets.lean)

## The two maximum values

Use one matrix space, one target matrix and one list of constraints.
Only the class of lengths changes.

| Lengths on the binary matrices | Maximum length of the target | Lean proofs |
| --- | --- | --- |
| All group seminorms | Minimum tour cost | [Upper bound](AffineTours.lean) · [Equality](TourTensor.lean) |
| Nonnegative sums of linear bit tests | Minimum subtour LP value | [Upper bound](HammingLength.lean) · [Equality](HammingCuts.lean) |

The equalities hold for each symmetric metric on a finite set of two or more cities.
A metric can give distance zero to two distinct cities.
The proofs give the maxima. The comparison at factor `4/3` remains open.

The [dimension theorem](DemandBits.md) uses `⌈h log₂ n⌉` data bits for a fixed subtour point `x`.
It gives a tour loss of at most `(4/h)c·x`.
For `h > 2` and optimal `x` it retains the full LP value.

For an error of the same size, [two residues per city](ResidueLabels.md) can use the metric.
Their group has size `h⁴` independent of the city count.

## The matrices

Use the field with two elements. Let `V` be the cities and `r` the root.
A matrix has one column for each city. Each column has one parity bit and one bit for each city.

For a binary input `a` indexed by the cities, put `(1,a)` in column `v` and zero elsewhere.
Write `Xᵥ(a)` for this [affine map](BinaryTransport.lean) at input `a`.
The step from `u` to `v` at input `a` is

$$
 M_{uv}(a)=X_u(a)+X_v(a).
$$

The [target](TourTensor.lean) `T` has a zero parity row.
Row `i` is the sum of unit vectors `eᵢ + eᵣ`. The root row is zero.
Thus the demand in column `v` below the parity bit is

$$
 d_v=e_v+\mathbf{1}_{v=r}\mathbf{1},\qquad \sum_v d_v=0 .
$$

A group seminorm `L` is nonnegative with `L(0) = 0` and `L(A+B) ≤ L(A)+L(B)`.
It gives the distance `L(A+B)` between `A` and `B`.
For a cost table `c`, impose the same constraints in the two problems.

$$
 L(M_{uv}(a))\le c(u,v)\qquad(u,v\in V,\ a\in\mathbb F_2^V).
$$

A [weighted Hamming length](HammingLength.lean) has the form

$$
 H(Z)=\sum_k w_k\,\mathbf{1}_{q_k(Z)=1},
 \qquad w_k\ge 0,\quad q_k\text{ binary linear}.
$$

A test `qₖ` can read the **full matrix** in one linear equation.
The number of possible matrices grows exponentially in the number of entries.
These equalities do not give a polynomial size algorithm.

## Why a length gives the tour optimum

Start with a tour. At city `v` add `dᵥ` to the input for the next step.
The total change is zero. The incoming and outgoing blocks at `v` sum to `(0,dᵥ)`.
Thus the sum of the steps is `T`.
Subadditivity bounds `L(T)` by the cost of each tour.

For equality give each step its price `c(u,v)`.
For each matrix in their span, use the minimum cost of a list of steps with this sum.
Two copies of the same step cancel.
The [minimum price](BinaryLength.lean) extends to a seminorm on the full space.
For example, two steps from each city to the root at inputs `0` and `dᵥ` give a representation of `T`.

Read each representation of `T` as a multigraph.
The parity row gives even degree at each city.
Row `i` gives a set of edges with odd vertices `i,r` for `i ≠ r`.
They must be in one component. Thus the multigraph is connected.
The [Euler tour and shortcut theorem](ParityTour.lean) gives a tour that costs no more.
This proves equality.

## Why the bit tests give the LP optimum

Select a test `q` with `q(T) = 1`.
For each input `a` label city `v` by the bit `q(Xᵥ(a))`.
These affine functions cannot all have the same linear part.
If they did, their linear responses to the demands would sum to zero.

Two cities have different linear parts. One translation interchanges equality and inequality of their labels.
Thus a minimum of half the inputs give a nonconstant cut.
Each such cut costs `≥ 2` on a feasible subtour point.
The mean cost for this test is `≥ 1`.
[Sum with the weights](HammingLength.lean) to get `H(T) ≤ c·x`.

For equality, [pack cuts](CutPacking.lean) with prices `p(S) ≥ 0`.
Use the side `S` that excludes the root.
The total price across each pair is at most its cost.
Twice the sum of prices equals the minimum LP value.
The proof uses [metric splits](MetricSplit.lean) and [finite separation](JointRankLaw.lean).

For each cut select `i ∈ S`. Give each of these two tests weight `p(S)`.

* Sum row `i` on the columns in `S`.
* Add the parity row on those columns to the first test.

Each test gives one on `T`.
On a step across the cut one gives zero and the other gives one.
They each vanish on all other steps.
The [resulting length](HammingCuts.lean) meets the constraints and attains the LP value.

## The open comparison

Remove the input metric. Start with an arbitrary seminorm `L` and use the mean step prices

$$
 c_L(u,v)=\mathbb E_a L(M_{uv}(a))
$$

for a uniform binary input `a`.
Each input gives a distance on the cities. The mean is thus a symmetric metric.
A uniform initial input on a tour remains uniform at each step.
The [translation proof](AffineAverage.lean) gives `L(T) ≤ OPT(c_L)`.

**General four thirds** is equivalent to the [comparison](HammingTargets.lean) below.
For each `L` find a weighted Hamming length `H` such that

$$
 H(M_{uv}(a))\le c_L(u,v)\quad\text{for all }u,v,a,
 \qquad H(T)\ge \tfrac34 L(T).
$$

Only the step matrices have upper bounds. Only one matrix has a lower bound.
The [comparison theorem](HammingTargets.lean) works at each size and each nonnegative factor.
The [two-bit theorem](DemandBits.md#two-bits-after-the-metric-is-known) reduces the LP side to three rows.
Select the two data bits at each city after the mean prices are known.
The [equivalent comparison](TwoBitComparison.lean) leaves the tour side unchanged.
The [separation](TourBits.md) excludes a fixed number of bits on the tour side for exact recovery, even after the metric is known.

* A tour bound for `c_L` and the Hamming maximum give the required `H`.
* For the converse use an exact tour length for `c`. Then `c_L ≤ c`. Thus `H(T) ≤ c·x`.

**Half-integral four thirds** is equivalent to `L(T) ≤ (4/3)c_L·x` for all `L` and feasible half-integral `x`.
The [test at a fixed point](HammingTargets.lean) keeps that `x`.
A minimum on all subtour points would change the quantifiers.

## Why pointwise domination fails

[Lean obstruction](HammingRank.lean) · [Matrix rank](RankLength.lean)

Use matrix rank for `L` on `n` cities.
The target contains an identity matrix of order `n−1`.
Each step between distinct cities has rank one.

Suppose `H(Z) ≤ L(Z)` on **all** matrices.
Then `H(uvᵀ) ≤ 1` for each pair of binary vectors.
In fact this last restriction alone forces `H(Z) ≤ 4` for all `Z`.

For the proof select a bit test `q` active on `Z`.
Some outer product `abᵀ` has `q(abᵀ) = 1`, since outer products span the space.
The four matrices

$$
 uv^\top,\quad (u+a)v^\top,\quad u(v+b)^\top,\quad (u+a)(v+b)^\top
$$

sum to `abᵀ`.
One or more of the four test values must be one.
For independent uniform `u,v` the four terms have the same law.
Thus the mean bit on a random outer product is `≥ 1/4`.
The sum with the weights gives `H(Z) ≤ 4`.

From seven cities on, four is less than three quarters of `n−1`.
The required step constraints allow `H(T) = n` on this family.
The mean price is the unit metric. Its subtour optimum is `n`.
The [positive result](HammingRank.lean) and the obstruction apply to the same rank length.

## Relation to the filtrations

The [interface flag](BoundaryFlags.md) and the [repair heights](RepairHeights.md) retain alternative choices of connections.
Here a different object gives an exact cost.
The sublevel sets `A(t) = {Z ∣ L(Z) ≤ t}` satisfy `A(s)+A(t) ⊆ A(s+t)`.
A matrix can have many representations at one level.
The parity bit and the other rows record different constraints on the same collection of steps.

The proof uses ordinary binary addition.
The proofs need no arithmetic height theorem.
See the [source comparison](research/Literature.md#binary-transport-and-cut-prices) for the relation to transport with group coefficients.
