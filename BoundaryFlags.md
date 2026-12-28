# The price of compatible partial tours

[General flag theorem](FlagPrices.lean) · [Cut of arbitrary size](BoundaryPrices/Flags.lean) · [Six-edge cut](BoundaryPrices/SixFlags.lean) · [Open goals](FourThirds.md)

## What the geometry computes

A local state can have more than one action. An action sets the boundary behavior and its cost.
Set the probability of each state on each side. Select the joint law and the actions together.
An action on one side can change with the state on the other side.

The [flag theorem](FlagPrices.lean) gives the exact cost of compatibility.
It uses one nested family of subspaces for all the states on an interface.
For a fixed color assignment on a clean six-edge cut there are only three choices of a split and two real prices.
One price suffices if the more frequent color misses an edge at the root.

All these assertions for a single cut have Lean proofs.
The tests include the possibility that **no** compatible law exists.
The open problem is to pay for the actions and the cost of compatibility at the same time.
The price test alone supplies no uniform four-thirds bound.

For a clean cut of size six, a [single new edge](BoundaryPrices/ManyEdges.lean) suffices if a set of new internal edges works.
The [capacity tests](CutRepairs.md) give exact conditions for product sets of repair choices.
On an atom with six distinct interior ports, [two sufficient bounds](BoundaryPrices/README.md#the-two-sums) include the initial repairs across all boundary colors.

## The space at four ends

On four ends, the even binary vectors modulo the all-ones vector form a plane over `𝔽₂`.
Each of the three nonzero vectors represents a split into pairs. A pair and its complement give the same vector.
The binary dot product descends to the plane.
For two path systems the value is one if and only if the splits differ.
This is the condition for one cycle.

Two distinct lines span the plane. The same first line and span permit two different second lines.
Thus the span operation has no cancellation law.

The [rail construction](Rungs.md#why-every-bijection-works) uses the same three lines for a different purpose.
Two choices on each shore permit one common split after any bijection.
Each shore can keep the active pins connected internally.
[The price law](Rungs/Compose.lean) survives the join and gives [a tour bound](Rungs/Composition.lean).

The same three lines also give a [rank bound for repairs](ThreeLines.md#the-three-lines).
The [transmitted functions](TripleLines/Plane.lean) change along these lines.
The proof gives [twelve tours with four prescribed savings](TripleLines/Tours.lean) for proper colorings with the stated cut properties.

The dimension gives a distance on subspaces.

```text
d(U,V) = dim U + dim V − 2 dim(U ∩ V).
```

The triangle inequality follows from the dimension formula in the middle subspace.
Indeed `dim(U ∩ V) + dim(V ∩ W) ≤ dim V + dim(U ∩ W)`.
For zero, the plane and two distinct lines, the three sums of opposite distances are `4,2,2`.
A tree metric has two equal largest sums. This finite geometry excludes tree distances.
The statement about tree distances is a written argument.
The [five-state metric](BoundaryPrices/README.md#three-bits-for-the-last-repair) has optimal distortion four thirds in $\ell_1$.
In [the two-shore proof](BoundaryPrices/Assistance.lean) each new repair changes one bit.
The selection of a single split for exterior repairs permits a common code for each coloring.

## The common filtration

Let the states have laws `p,q`. Each left action `i` has state `l(i)`, price `aᵢ` and vector `xᵢ`.
Each right action `j` has state `r(j)`, price `bⱼ` and linear form `yⱼ`.
The pair is compatible if `yⱼ(xᵢ) ≠ 0`. The field is arbitrary.

Use a finite list of levels `t` with subspaces `F(t)`.
Higher levels have smaller subspaces. Select a common floor `m`.
Make two changes to the local prices.

* Add to `aᵢ` the highest level for which `xᵢ ∈ F(t)`.
* Subtract from `bⱼ` the highest level for which `yⱼ` is nonzero on `F(t)`.

In each maximum include the floor.
At each state use the [minimum adjusted price](MenuPrices.lean).
Add the expectations for the two sides. The largest such sum equals the minimum compatible cost.

**Proof in Lean.** On a compatible pair, each level available on the left is available on the right.
Thus the adjustments have a nonpositive sum.
The [finite dual theorem](CostCoupling.lean) gives state prices `u,v` with

```text
u(l(i)) + v(r(j)) ≤ aᵢ + bⱼ    on compatible pairs.
```

For a bounded dual, a law and prices have the same value.
Use the levels `u(l(i)) − aᵢ`. Set

```text
F(t) = span { xᵢ | u(l(i)) − aᵢ ≥ t }.
```

Set the floor below all `bⱼ − v(r(j))`.
If `yⱼ` is nonzero on a span, it is nonzero on one generator.
Thus the right deduction is at most `bⱼ − v(r(j))`.
The adjusted prices dominate the two state prices. This proves equality.

The [same construction](FlagPrices.lean) applies to each feasible dual price table.
Consequently the test is unbounded if there is no compatible law.
In dimension `d` a flag has at most `d + 1` distinct subspaces. Equal subspaces need only their highest level.

## A cut of arbitrary size

The [row model](BoundaryPrices/Glue.lean) has two edge colors and one repair set common to the colors.
After root deletion each color with the repair must connect the other vertices.
The boundary assignment gives the color and repair status of each cut edge.
For each color select an active cut edge as an anchor.

A local action satisfies parity on its shore.
Each component after root deletion must have an active end.
A [trace](BoundaryPrices/Trace.lean) records the ends with binary label one.
The labels are constant on local components. The anchor has label zero.

A color is disconnected if and only if the two shores have a common nonempty trace.
The symmetric difference of two traces of one color is also a trace.
Consequently the number of common traces is odd if and only if the empty trace is the only one.
Indeed, addition of a common nonempty trace pairs the members without a fixed point.

Use one coordinate for each admissible pair of traces, one trace of each color.
The [product of their indicators](BoundaryPrices/Product.lean) gives the left vector and the right linear form.
One evaluation tests connectivity of the two colors together.
The [dimension bound](BoundaryPrices/Flags.lean) uses active edges and parity. Cut edges at the root and repairs across the cut are possible.

### Joint choice of boundary probabilities

The boundary probabilities can vary.
The [full cut test](BoundaryPrices/Flags.lean) uses **one common pair of state price tables** `u,v`.
For each possible boundary assignment select a flag and its floor.
The adjusted price of each local action with that assignment must dominate the price of its state.
Check that `p·u + q·v` stays below the budget.

This is equivalent to a law with the prescribed state probabilities and the correct total cost.
The matched actions must agree on the cut. Their joint law determines the probabilities of the assignments.
There is no initial globally valid row in the hypotheses.
The [vertex price rule](BoundaryPrices/Glue.lean) assigns costs on the two shores and charges the exterior for the crossing repairs.

## The two prices on six edges

No cut edge meets the root or belongs to the repair.
Give four edges one color and two the other color.
The root is on the right. The two ends of the smaller color cannot have a common nonempty trace.
For the larger color the left action has zero or one split.
The right action bans zero, one or all three splits.

[Select a split](BoundaryTolls.lean) `k` and prices `t,s ≥ 0`. Use these local adjustments.

| Left action | Add | Right action | Subtract |
| --- | ---: | --- | ---: |
| No split | `0` | Bans all | `0` |
| A different split | `t` | Bans only `k` | `t` |
| Split `k` | `t+s` | Accepts `k` | `t+s` |

The maximum sum of the expected minima is exact for [actual rows](BoundaryPrices/SixFlags.lean).
To see why, write `Uᵢ = u(l(i)) − aᵢ` and `Vⱼ = bⱼ − v(r(j))`.
Then `Uᵢ ≤ Vⱼ` for each compatible pair.
Let `z = min Vⱼ` and `M = max Uᵢ`.
If `M ≤ z` use zero prices.

If `M > z` an action at `M` must have a split `k`.
Let `z+t` be the maximum of `z` and the left values without split `k`.
Set `z+t+s = M`.
A right action that accepts `k` has value `≥ M`.
One with a ban only on `k` has value `≥ z+t`.
The offset `z` cancels because the masses agree.

If a root edge has the other color, [the exterior must accept a split](BoundaryPrices/SixFlags.lean).
Move `t` into the common offset. This gives the test with `t = 0`.

### Four ends and one price

When each side has one split and equal splits clash, only `s` is necessary.
For each state write `g(k)` for the increase from its minimum price to its cheapest action without split `k`.
Use infinity if there is no such action. Write `g′` for the right side.
For probability laws the exact increase from the two minima is

```text
max over k, s ≥ 0 of   E min(s,g(k)) + E min(s,g′(k)) − s.
```

This is a written evaluation of the [one-price theorem](BoundaryTolls.lean).
The excess is zero if and only if the probabilities that the two sides need `k` sum to at most one for each `k`.
For necessity use a positive `s` below all positive finite gaps.
For sufficiency bound each minimum by `s` times the indicator of a positive gap.

### Why the prices must vary together

**Written example for abstract menus.** The left has one state.
Split `k` costs zero, a different split costs one and no split costs two.

Half the right states by mass ban all splits. The others ban only `k`. The right prices are zero.
Compatibility forces mean cost `(2+1)/2 = 3/2`.

For the specified split the adjusted sum is `min(2, 1+t, t+s) − t/2`.
At `s = t = 1` this gives `3/2`.
On each axis the value is at most one.
A different specified split gives at most `min(2,t) − (t+s)/2 ≤ 1`.

Thus a test on each axis alone is insufficient.
The example concerns abstract menus. It makes no assertion that these prices occur on a quartic atom.

## A tree of pieces

**Written extension.** Prescribe one law of states at each node.
A single local action specifies all its incident labels and one cost.
On each tree edge impose the bilinear compatibility rule.
The optimum uses one flag for each edge. At each node select one action of minimum cost with all incident prices.

To prove the formula, select a law of state and action at each node.
On each edge use a compatible table with the two induced action marginals.
Conditional sampling from the root to the leaves gives a joint law with these tables.
A zero probability action needs no conditional choice.

In the finite linear dual, the two prices for the marginals of an edge sum to at most zero on compatible pairs.
The span construction increases each price weakly and preserves those inequalities.
Apply it independently on each edge. Each node uses the minimum price of a complete local action.
Thus no independence of the incident choices is necessary.

On a triangle, let each node send a common binary label to its two neighbors.
Each edge can have uniform end laws and different labels with probability one.
No global law has these properties. A cycle can need more constraints.
The graph of pieces must be a tree. The pieces can contain cycles.
