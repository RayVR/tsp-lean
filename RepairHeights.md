# One filtration for the total repair cost

[The two goals](FourThirds.md) · [Parity joins](ClassJoins.md) · [Graph theorem](ClassHeights.lean) · [Lean equivalences](HeightTests.lean)

## What the test removes

Each **chain** of tests can have its own distribution of even edge sets.
The same rule applies to the repair heights.
The test has no edge prices and asks for no actual repair.
If each chain passes, one law and one set of heights work on all families.

The [two equivalences](HeightTests.lean) in Lean give the exact scope.
The cost bound for these heights remains open.

* For the half-integral conjecture use `d = 2`.
* For the general conjecture use each integer `d` above a fixed nonnegative cutoff.
* For each number `n ≥ 3` of classes select one positive even class size `m`.
* Test each simple bipartite graph of degree and minimum cut `2d` with these classes.

The union can be disconnected.
The [projection](JoinProjection.lean) uses even counts in each class of each component.
It gives a tour on each layer.

## States and repairs

A binary vertex label is an obstruction if it has odd sum on some class.
Write `Ω` for the set of such labels.
An edge `e` removes the set `Cₑ` of labels with distinct values at its ends.

For an even set `s` of edges, keep the state

$$
U_s=\{f\in\Omega:f(u)=f(v)\text{ for each }uv\in s\}.
$$

An even set has even degree at each vertex. The space of all component labels has one dimension for each component.
The state retains only labels that detect a class violation.
A repair edge sends `U` to `U ∖ Cₑ`.
Thus each step gives the intersection of the space with a kernel.

A set `F` [suffices](ClassHeights.lean) if and only if it removes all labels in the state.
Each edge of `s` costs one copy. Each edge of `F` costs two.

## The height inequality

A test `D` is an upper family of states that excludes the empty state.
If a state is in `D`, each larger state is also in `D`.
Write

$$
D_e=\{U:U\setminus C_e\in D\}\subseteq D .
$$

Select a chain `Γ` of tests by inclusion.
For this chain select a probability law of even sets `s`.
For each edge select a nonnegative number `bₑ` and a monotone function `Hₑ` of families of states.
Use the same choices at each level of the chain. The requirements are

$$
\begin{aligned}
 \Pr(e\in s)+2b_e &\le 4/(3d),\\
 0\le H_e(A)&\le b_e\qquad\text{for each family }A,\\
 \Pr(U_s\in D)&\le\sum_e\bigl(H_e(D)-H_e(D_e)\bigr)
       \qquad(D\in\Gamma).
\end{aligned}
$$

Monotonicity means `Hₑ(A) ≤ Hₑ(B)` for `A ⊆ B`.
No additivity or common probability space for the heights is necessary.
The family `Dₑ` need not occur in the chain.
The [general certificate](RepairHeights.lean) permits arbitrary sets of obstructions.

## Why chains suffice

Specify nonnegative prices `w`. Let `q(U)` be the cheapest cost of a cover of `U` by the sets `Cₑ`.
Each obstruction has a nonempty cut on these graphs.
The [graph theorem](ClassHeights.lean) also treats an obstruction that no edge can remove. One test then fails.

Use the chain `D(t) = {U ∣ q(U) > t}` for positive `t`.
Only the prices and the sets `Cₑ` specify this chain.
The [minimum cover inequality](RepairFiltration.lean) gives

$$
 q(U)\le w_e+q(U\setminus C_e),
 \qquad D(t+w_e)\subseteq D(t)_e.
$$

Write `hₑ(t) = Hₑ(D(t))`.
The test at `t` bounds `Pr(q(Uₛ) > t)` by the sum of the drops `hₑ(t) − hₑ(t+wₑ)`.
For each edge the [integral](RepairArea.lean) of this drop costs at most `bₑ wₑ`.
Only the first interval of length `wₑ` can add to the net area.

Consequently,

$$
 \mathbb E[w(s)+2q(U_s)]
 \le \sum_e\bigl(\Pr(e\in s)+2b_e\bigr)w_e
 \le \frac{4}{3d}\sum_e w_e .
$$

Some row meets this bound. The [component criterion](ClassJoins.lean) gives the parity joins.
A different price vector can select a different chain and a different law.

For the converse, [finite separation](JointRankLaw.lean) gives one distribution of pairs `(s,F)` that meets all edge bounds.
Select an order for the repairs in each row.
Set `Hₑ(A)` equal to the mass of rows that use `e` with state in `A` before that use.
Each row that starts in `D` must exit it.
[Its first exit](RepairHeights.lean) pays for the row.
This construction gives all heights for the same law.

## Why individual levels fail

**Lean theorem.** Start with the full state `Ω`.
If each test can use different heights, the [full condition](SingleHeight.lean) reduces to

$$
 \sum_{e:x\in C_e} b_e\ge 1\qquad(x\in\Omega).
$$

For necessity use the family of states that contain `x`.
For sufficiency select a minimal state in a nonempty test. Select an element `x` of that state.
Each edge that removes `x` takes this state out of the test.
This proves the result for finite `Ω`.

**Written sharp example.** Use $K_{2d,2d}$, with `2d` vertices on each side and `d ≥ 2`.
Partition each side into pairs. Each pair is one class.
Each individual test passes with `s = ∅` and `bₑ = 1/(2d)`, by the minimum cut.
Even at `bₑ = 2/(3d)` the chains cannot all pass with this initial law.

Each fixed initial law that passes all chains at the target budget satisfies
$$
 \mathbb E|s|\ge 4d/3.
$$
Use the chain for unit prices.
It gives a mean bill `E[|s| + 2|F|] ≤ 16d/3`.
Each component after repair contains complete pairs on the two sides. Its order `r` satisfies `r ≥ 4`.
Let `a` and `k` count its initial edges and repair edges.

* If `a = 0`, then `2k ≥ 2(r−1) ≥ 3r/2`.
* If `a > 0`, at most `a` vertices touch initial edges. Contract all these vertices to one vertex.
  Connectivity gives `k ≥ r−a`. Thus `a+2k ≥ 2r−a`.
  Also `a+2k ≥ a`. These two bounds give `a+2k ≥ 3r/2−a/2`.

Sum the bounds for all components. This gives a minimum bill of `6d−|s|/2`.
Comparison with the budget gives the asserted lower bound.

For equality use a uniform random match of the pairs on opposite sides.
Each matched block gives a square.
With probability `1/3` use the square as the initial set in that block.
With probability `2/3` use no initial edges and double a uniform tree of three edges.

Each edge has probability `1/d` to occur in a block.
In its block the mean count is `1/3 + (2/3)·2·(3/4) = 4/3`.
The mean initial size is `4d/3`.

This example separates tests on individual levels from the chain test for a specified initial law.
The budget bound holds with equality for this construction.

## Relation to the boundary flag

The [boundary flag](BoundaryFlags.md) orders subspaces for a single join of two pieces.
Here the chain orders **families** of states.
Many incomparable states can have the same minimum cover cost.
Thus a level can keep alternatives.
The proof uses finite separation and an integral of monotone functions.
It needs no arithmetic height bound.
The [binary length comparison](Hamming.md) uses the same matrix for the exact tour and LP optima.
