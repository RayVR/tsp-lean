# The information in an odd cut price

[Tree and join costs](TreeJoins.md) · [Affine bound](CutReflection.lean) · [Quadratic obstruction](QuadraticCut.lean)

## The statement

Let `G` be a loopless quartic multigraph with minimum cut four. Edge copies are distinct.
Select a root. Use a maximum entropy spanning tree off the root with edge marginals one half.
Select a uniform pair of root edges independently of the tree. Write `H` for the union.

Let `Xₑ` indicate inclusion in `H`. For each nontrivial cut `C` write `K = |H ∩ C|` and `B = 1{K odd}`.
A price `y_C(H)` is nonnegative. For each sample and edge `e` use the constraint

```text
Σ_{C containing e} y_C(H) ≤ wₑ.
```

For cuts of size six or more, the price can use all information about the sample.
Each cut of size four has an affine price on the support of the law.

```text
y_C(H) = a_C + Σₑ b_Cₑ Xₑ.
```

The coefficients can be positive or negative. Different cuts can use different coefficients.
The sign condition applies only to rows of positive probability.

**The bound holds at all orders.** Each four-edge cut satisfies
`E[B y_C] ≤ (51/80) E[y_C]`. Consequently

```text
E[Σ_C B y_C] + (7/240) Σ_{|C|=4} E[y_C] ≤ w(E)/6.
```

The mean cost of `H` is `w(E)/2`. The combined allowance is `2w(E)/3`.
This is four thirds of the half-integral cost.

**Limit of the estimate.** An optimum can set each cut price to zero on every even outcome.
For such an affine price, `E[y_C] = E[B y_C] ≤ (51/80) E[y_C]`.
Nonnegativity forces the price to vanish on each row of positive probability.

The [join theorem](TreeJoins.md#parity-correction-on-odd-cuts) needs the full optimum.
The [joint obstruction](#shared-capacities-on-a-chain) costs more than the budget for the fixed law.
The affine theorem is an independent estimate for a restricted class of prices.
The [six-tree construction](SixTreeTours.md) changes the law and pays for the joins on the full cycle-cut class.

The [Lean theorem](CutReflection.lean) assumes basis exchange, half marginals, a nonempty crossing and a reflection with a nonnegative cut block.
It proves the determinant estimates and the resulting budget. The construction of this law below is a written proof.
The theorem also holds for each fixed pairing at the root with an independent fair choice from each pair.

## Why the edge capacities suffice

In each row, sum `|C| y_C` for all cuts. The result is at most `w(E)`.
On a cut of size six or more, `B y_C ≤ |C| y_C/6` holds in each row.
On a four-edge cut, `4/6 − 51/80 = 7/240`.
The [budget calculation](AdaptivePrices.lean) sums these estimates.

A shore contains an odd number of odd vertices of `H` if and only if `K` is odd.
In each row the join problem asks for nonnegative edge weights with sum one or more on each such cut.
Its dual is the cut packing problem with capacities `w`. The [T-join theorem](TerminalJoin.lean) permits integral joins.
Thus the order of the choices matters. The mean of the optima can exceed a bound for fixed prices.

## Why one law works for the affine prices

Let `V′` omit the root. For nonempty `U ⊆ V′`, half weight on its internal edges has sum

```text
x(E(U)) = |U| − |δ(U)|/4 ≤ |U|−1.
```

Equality holds for `V′`. These are the [spanning tree polytope inequalities](https://arxiv.org/pdf/1908.00227#page=4).
Thus a tree law with the required marginals exists.

The maximum entropy law is unique and positive on each tree in the smallest face that contains `x`.
The point `x` lies in the relative interior of that face.
It has a representation with positive weight on each vertex of the face.
Mix that representation into a law with a missing vertex. The one-sided entropy derivative is infinite.
The entropy equations give each tree probability as a common constant times the product of positive edge weights.

Select a linear functional whose set of maxima is the face. Multiply each tree weight by the exponential of its value times a parameter.
As the parameter increases without bound, these laws converge to the specified law.
Each law before the limit is a weighted spanning tree law on the full graph off the root.

Trees on the face satisfy basis exchange. For two minimum trees, delete an edge of the first that the second lacks.
The path in the second between the ends contains an edge across the resulting cut.
Exchange the edges. The result is two trees with the same total cost. Thus each new tree is minimum.

At the root, select a pairing. The two choices are independent of all tree edges and preserve basis exchange.
An equal mixture of the three pairings gives the uniform law on the six root pairs.
Use the estimate for each pairing. The same prices restrict to its support.

### A reflection for each tight cut

For a weighted tree use the projection `P` onto the row space of a reduced incidence matrix with columns scaled by square roots of conductances.
The [determinantal basis formula](https://arxiv.org/pdf/math/0204325#page=8) follows from Cauchy–Binet.
For each tree the squared determinant of its minor equals the product of its conductances.
Add an independent rank-one block with each entry `1/2` for each root pair.

Select a four-edge cut `C = δ(U)` with `U ⊆ V′`.
Each tree on the face has `|U|−1` internal edges in `U` by equality of the mean with the upper bound.
In the approximating laws, condition on this event. Its probability tends to one.
The tree in `U` and the tree after contraction of `U` are independent weighted trees.
Each pair gives one initial tree, and the product of weights factors.

Orient the nonroot cut edges out of the contracted vertex.
The transfer current between two such edges is nonnegative.
Inject unit current at this vertex and extract it at the other end of one edge.
The maximum principle puts the source at maximum voltage.
The voltage drop along the second edge is nonnegative.
The projection entry has the same sign, since the two conductance factors are positive.

Select a convergent subsequence of the projection matrices.
The limit is a symmetric projection. By continuity of the principal minors, it represents the initial law.
It has diagonal `1/2`.

The reflection `R = 2P − I` is symmetric, satisfies `R² = I` and has zero diagonal.
Its principal block `A = R[C,C]` is entrywise nonnegative. A different orientation is permitted for each cut.

For distinct edges indexed by `J`, expansion by principal minors gives the [identity](CutReflection.lean)

```text
det(R[J,J] + diag(z)) = E ∏_{e∈J} (2Xₑ − 1 + zₑ).
```

Expand the two sides in `zₑ−1`. The inclusion probabilities `det P[F,F]` give the identity.
Thus `det(I−A) = 0` because `K ≥ 1`. The four eigenvalues are `1,a,b,c` in `[−1,1]` with `a+b+c = −1`.

## From counts to arbitrary affine prices

Let `Z` be a score between zero and one. Write `q = E Z` and `vₑ = Cov(Xₑ,Z)`.
For each affine `y ≥ 0` on the bases,

```text
E[Z y] ≤ (q + 2 Σₑ max(vₑ,0)) E[y].
```

First use the excess count `y = |H ∩ S| − min_T |T ∩ S|` on the sampled bases.
This vanishes almost surely or has mean one half or more.
The covariance with `Z` is `Σ_{e∈S} vₑ`. This proves the inequality for these counts.

For a general affine price, select a minimum price base.
It minimizes the count above each coefficient threshold by [basis exchange](GreedyRows.lean).

Suppose a second base uses a smaller number of expensive edges. Select such a base with maximum overlap with the minimum base.
Each edge unique to the second base is cheap. An expensive edge would permit an exchange that increases overlap without an increase in the expensive count.
The minimum base has an expensive edge absent from the other base. An exchange for a cheap edge contradicts minimality.

All bases have equal size. Subtract the smallest coefficient from all coefficients and adjust the constant.
Sum the excess counts with the nonnegative gaps between consecutive levels and add the minimum price.
This gives `y` and proves the [affine estimate](AffinePrices.lean).

## The determinant calculation

Write `F = 1{K = 4}`. The two means are

```text
E B = (1 − abc)/2,    E F = det(I+A)/16.
```

For `e ∉ C` let `bₑ = R[C,e]`.
In an orthonormal eigenbasis of `A` its coordinate at the fixed direction vanishes.
Write `xₑₐ,xₑᵦ,xₑ𝒸` for its other coordinates.
The exterior columns have sum of outer products `I−A²` by `R² = I`.

Thus `Σₑ xₑₐ² = 1−a²`. The same formula holds for the other two coordinates.

Set `Z = B + s F` with `0 ≤ s ≤ 1`. The [block calculation](CutBlock.lean) gives

```text
4 Cov(Xₑ,Z) = Σ_cyclic xₑₐ² [bc − s(1+b)(1+c)/4]    for e outside C.
4 Cov(Xₑ,Z) = −adj(A)ₑₑ + s det(I+A)/8              for e in C.
```

For the first identity add `e` to the determinant and put one on its diagonal.
This multiplies the integrand by `2Xₑ`.

The Schur complement subtracts `bₑ bₑᵀ` from the initial block.
Use `A` for the sign product and `I+A` for inclusion of all four edges.
Expand the [rank one changes](CutSpectrum.lean) in the eigenbasis. No inverse of `A` is necessary.
For an interior edge, multiplication by its sign cancels that sign in the product.
The remaining three-edge determinant is the diagonal cofactor.

### A nonnegative eigenvalue among the other three

Let `a ≥ 0`. Write `b = −u, c = −v`. Then `u,v ≥ 0` and `u+v = 1+a`.

Use `s = 0`. Interior covariances are nonpositive because each diagonal cofactor is two times a product of three nonnegative entries.
Only the exterior coefficient `uv` can be positive. Thus

```text
E Z + 2 Σₑ max(vₑ,0) ≤ [1 + (1−a−a²)uv]/2 ≤ 51/80.
```

For the second inequality use `4uv ≤ (1+a)²` when `1−a−a²` is positive.
Then `(1−a−a²)(1+a)² = 1+a−2a²−3a³−a⁴ ≤ 11/10`.
Use the tangent `a³ ≥ a/12 − 1/108` and complete the square.

### Three nonpositive eigenvalues

Write `a,b,c = −t,−u,−v` with `t` the largest of the three magnitudes. Their magnitudes sum to one.
The [reserve coefficient](CutBonus.lean) is

```text
m = (1−t)uv,     s = 4uv/((1−u)(1−v)).
```

The inequalities `1−u ≥ 2v` and `1−v ≥ 2u` give `s ≤ 1`.
The increase in mean is `s E F = m/2`.
All three exterior coefficients are nonnegative. The coefficient at `−t` vanishes.
The value `(1−t)uv` is the smallest of the three cyclic products.

For a cut edge let `z₀,zₜ,zᵤ,zᵥ` be the squared coordinates of its unit vector in the eigenbasis.
The zero diagonal gives `z₀ = t zₜ + u zᵤ + v zᵥ`. Thus

```text
adj(A)ₑₑ = Σ_cyclic (1−t²)uv zₜ ≥ m Σ_cyclic (1+t)zₜ = m.
```

All interior covariances remain nonpositive.
Write `σ₂ = tu + tv + uv`. Four times the sum of positive covariances is `σ₂ − tuv − 4m`.
Consequently

```text
E Z + 2 Σₑ max(vₑ,0) = (1 + σ₂ − 3m)/2 ≤ 5/8.
```

Indeed `σ₂ − 3m = t(1−t) + (3t−2)uv`.
For `t ≤ 2/3` discard the last term. For `t > 2/3` use `uv ≤ 1/36 ≤ (t−1/2)²` and `3t−2 ≤ 1`.
Since `B ≤ Z`, the two cases give the same upper bound of `51/80`.

## Fixed prices and one observation

With a fixed price on each cut the [bound](AdaptivePrices.lean) applies to each subtour point on three or more cities.
Use a maximum entropy tree off the root and an independent maximum entropy pair at the root with the prescribed marginals.
The root vector belongs to the convex hull of two-element sets because its entries lie in `[0,1]` and sum to two.
The same face argument applies to the two distributions.
Weighted spanning trees and weighted pairs have real stable generating polynomials.
This property survives products on distinct variables, limits and conditioning on an edge.

The [count on each cut](https://arxiv.org/pdf/1908.00227#page=13) has the law of a sum of independent Bernoulli trials.
Connectivity gives one or more sure successes. If `E K ≥ 2`, the [product estimate](CutProducts.lean) gives `Pr(B) ≤ E K/3`.
The [moment proof](CutTrials.lean) differentiates the polynomial at one and evaluates it at minus one.
No common independent trials across different cuts are required.

At half marginals a tight cut has `Pr(B) ≤ 14/27`.
Condition on the inclusion or absence of one specified edge.
[Negative correlation](https://arxiv.org/pdf/0707.2340#page=24) and fixed row size put the conditional mean in `[3/2,5/2]`.
The [conditional estimate](ObservedCut.lean) is `35/54`.
It permits sums of nonnegative functions of single edge indicators without the projection hypothesis.
The affine argument also permits cancellation between signed coefficients on the bases.

## A quadratic price fails on every nonconstant tight cut

Use `y = (K−2)²`. For one sure crossing and three independent trials with probabilities `a,b,c`, the mean condition gives `a+b+c = 1`.
Write `σ₂ = ab+ac+bc`. Then

```text
E[y] = 2σ₂,      E[B y] = Pr(B) = 2σ₂ − 4abc.
```

The inequality `9abc ≤ (a+b+c)σ₂` gives `E[B y] ≥ (7/9) E[y]`.
The [Lean proof](QuadraticCut.lean) includes zero parameters. A nonconstant count gives strict failure of the individual `2/3` estimate.

The factor `7/9` is attained on `K₄,₄`. Off the root the uniform tree is on `K₃,₄`.
At a second vertex in the root class its degree has law `1 + Bin(3,1/3)`.
At a vertex opposite the root the tree degree has law `1 + Bin(2,1/4)`.

For `Kₘ,ₙ` put weight `z` on the edges at one vertex of the class of size `m`. Use one elsewhere.
Delete that vertex in the matrix-tree determinant. The first diagonal block is `nI` of size `m−1`.
Its Schur complement is `(m−1+z)I − (m−1)J/n` with `J` all ones.
After normalization the degree polynomial is `z((m−1+z)/m)ⁿ⁻¹`.

Condition on absence of its root edge and of one specified incident tree edge.
The latter edge is missing with probability `1/2`. Degree one and absence of that edge have joint probability `(3/4)² · (2/3) = 3/8`.
Thus the conditional odd probability is `3/4`. This failure needs only two edge observations.

These calculations apply to a single cut. The four incident edge budgets can have slack.
The [maximum entropy lower bound](https://arxiv.org/pdf/2311.01950#page=2) limits a specified algorithm.

## Shared capacities on a chain

**Written proof.** For the root convention above, the maximum value of an odd cut packing can be more than `w(E)/6`.
Each price on a four-edge cut uses at most four edge indicators. Larger cuts may use the full sample.
The joint question for quadratic prices stays open.

Use the [graph and point of Jin, Klein and Williamson, Definitions 2 and 3](https://arxiv.org/pdf/2311.01950#page=4).
Give each edge copy cost one. Use `k ≥ 3` blocks, each with two columns of two vertices.
A rung joins the vertices of each column. In each block double the two horizontal edges.
Between blocks use a single horizontal edge on each row.

Join `a` to the two vertices of the first column and `b` to the two vertices of the last.
Double `ab`. These `4k + 2` vertices give `8k + 4` edge copies.
A connector is a pair of single edges between blocks or at an end.

This is a [cycle-cut instance](https://arxiv.org/pdf/2311.01950#page=3).
For a direct decomposition, merge each doubled pair in a block. The two rungs join its two parts.
Merge these parts. The blocks and `a,b` form a doubled cycle.

Delete `b`. Each tree with positive probability takes one copy of each doubled horizontal edge.
It cannot use two copies. The mean count is one.
Each block must then have one rung. Two would close a cycle and the mean count is one.

Each connector off the root has one selected edge since the tree must cross it and the mean is one.
All such choices give trees. The independent fair choices give the uniform law on this support and maximize entropy.

Omit the last column. The root pair then has no effect on the argument.
Each of the first `N = 2k − 1` columns has one odd vertex.
The row bit or its fixed complement is the sum modulo two of the adjacent connector and rung choices.
In order the underlying bits are

```text
left connector, first rung choice, next connector, second rung choice, …, last rung choice.
```

The first bit and the `N` sums give the full string.
Thus the row bits are independent and fair, as in [Claim 5](https://arxiv.org/pdf/2311.01950#page=5).

### A packing in each row

Partition the row bits into maximal constant runs.

1. Give the singleton of each of the `N` odd vertices price `1/2`.
2. For each run of odd length, add `1/2` to the price of the cut around its odd vertices.

An edge with two priced endpoints lies in one run and pays only two singleton prices.
An edge with one priced endpoint pays at most one singleton price and one run price.
Other edges pay nothing.

A run of odd length `r` has `3(r−1)/2` internal copies. Its cut has size `r+3`.
Only a singleton gives a tight cut.
Its price uses its row bit and at most two neighbors. Four underlying edge indicators give those bits.

In an infinite fair string a position starts an odd run with probability `(1/2) Σ_{j≥0} 2^{−(2j+1)} = 1/3`.
Truncation loses at most two runs. The two contributions have mean `≥ 2N/3 − 1`.

Use disjoint groups of eleven consecutive bits. Use this string or its complement as the test in each group.

```text
1 00 11 0 11 00 1
```

If the test succeeds, give the cut around all ten vertices of columns four through eight price `1/2`.
The shore contains five odd vertices. Its boundary gaps have opposite parity. Thus the cut has six edge copies.

At each gap the row changes between runs of length two.
Each boundary edge pays one singleton price and no run price. Thus `1/2` of capacity remains.
The groups use disjoint boundary gaps. Each priced cut has odd parity and each edge meets its capacity.

The mean additional price per group is `(1/2) · 2/2¹¹ = 1/2048`.
Each join must cross each priced cut. This gives the bound

```text
mean minimum join cost ≥ 2N/3 − 1 + floor(N/11)/2048.
budget                 = (2N+4)/3.
```

At `k = 30000` the difference above the budget is `1013/3072`.
This concerns parity correction before shortcuts.

### The same marginals with a different law

**Written construction on the chain.** Select one edge of each connector. Use the two end connectors too.
Alternate the selected row from a fair initial bit.
Alternate the rung position from an independent fair bit.
Select one fair copy of each doubled edge. This includes `ab`.

Each edge has marginal one half. Deletion of `b` gives a tree.
The two special vertices have degree two. The connector bit and the rung bit change in each block.
Their two initial values change at the next block.
Thus all `2k` odd vertices lie on one common fair row.

* With probability `2/3`, pair them in the blocks. Select a fair copy of each required edge.
* With probability `1/3`, pair them across the gaps. Join the two remaining ends through `a,b` with a fair copy of `ab`.

Each doubled horizontal copy has repair probability `(2/3)(1/2)(1/2) = 1/6`.
Each single edge and each copy of `ab` have repair probability `(1/3)(1/2) = 1/6`.
The rungs have zero repair probability.

This rule also changes the root pair distribution.
The [Lean construction](SixTreeLaw.lean) retains a uniform root pair and half marginals on each cycle-cut graph.
The tree and the pair can be dependent.
