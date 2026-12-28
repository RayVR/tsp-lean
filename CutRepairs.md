# Repair capacities on a cut

[The price of compatibility](BoundaryFlags.md) · [One edge](BoundaryPrices/OneEdge.lean) · [Sets of new edges](BoundaryPrices/ManyEdges.lean)

## One more edge suffices

Set the colors on a cut of size six. Four ends have color `b`. The other two have the opposite color.
The root is on the right. No cut edge touches the root or belongs to the repair.

Each partial row satisfies the local parity and visibility conditions in [the gluing theorem](BoundaryPrices/Glue.lean).
Thus each component after root deletion has an active end of its color.

**Theorem in Lean.** If a set of new internal edges gives compatibility, at most one of those edges suffices.
The root colors and the initial internal repairs are arbitrary.
It applies to the new repairs only.

**Proof.** If the rows conflict, they have a [common split](BoundaryPrices/SixFlags.lean) of the four ends.
The left side has at most one such split. New edges can only remove splits.
If no single edge works, the same split survives each new edge independently, on each shore.

The split gives a binary label on the four ends. Set the value at one end to zero.
On each shore, two extensions constant on the local components agree away from the root.
Their difference is zero on all active ends. Visibility makes it zero at each remaining vertex.

Thus the same label is constant along the full set of new edges.
The conflict persists.

This proves [the extraction theorem](BoundaryPrices/ManyEdges.lean).

Apply this argument on each outcome of a joint law.
The two local marginals stay fixed. The probability of use of each new edge cannot increase.
For a variable boundary law, [six choices](SixPortRepairs.md) give an upper bound of one sixth on each new edge.
The Lean theorem `six_extract` gives the equivalence for all upper bounds simultaneously.

The [two-shore theorem](BoundaryPrices/README.md#why-a-single-exterior-split-suffices) reserves exterior edges for one specified split.
It permits a ban on all splits. The [sum across colorings](BoundaryPrices/Pool.lean) includes all initial repairs in the same budget.

## A flow test for the capacities

Give left and right actions `i,j` fixed nonnegative masses `pᵢ,qⱼ` of common total `M`.
Some pairs are free. A repair resource `e` has capacity `cₑ ≥ 0`.
It works on a product `Aₑ × Bₑ` of two sets of actions.
A law must use a free pair or pay for one resource on each outcome.

Call `S × T` blocked if it contains no free pair.
Let `N(S,T)` contain each resource with a product that meets the rectangle.
The [exact test](RepairRectangles.lean) is

```text
p(S) + q(T) ≤ M + c(N(S,T))    for each blocked rectangle.
```

Necessity follows because the mass in the rectangle is `≥ p(S) + q(T) − M`.
For sufficiency one can split each resource into two nodes with a capacity edge between them.
Allow entry from `Aₑ` and exit to `Bₑ`. Free pairs have a direct arc.
The inequalities are the cut conditions for a flow of value `M`.

The Lean proof uses [simultaneous edge prices](CouplingCaps.lean) and finite sums on price levels.

In the dual, `uᵢ ≤ vⱼ` on free pairs and `uᵢ ≤ vⱼ + wₑ` on a paid product.
At level `t` use `S = {i | uᵢ > t}` and `T = {j | vⱼ ≤ t}`.
A nonempty product can meet the rectangle only for

```text
max over Aₑ of u − wₑ ≤ t < max over Aₑ of u.
```

Thus each resource contributes at most `cₑ wₑ` to the sum on all levels.
This proves the dual bound. A single law meets all the capacities.

### Subspace tests

Let a pair be free if and only if `yⱼ(xᵢ) ≠ 0` for vectors `xᵢ` and linear forms `yⱼ`.
Select a subspace `W` and two sets of resources `D,F`.

* Select left actions with `xᵢ ∈ W` and all their resources in `D`.
* Select right actions with `W ⊆ ker yⱼ` and all their resources in `F`.

Test the same inequality with `c(D ∩ F)` on the right.
[These tests suffice](SubspaceRepairs.lean).
For a blocked rectangle use the span of the left vectors.
Use the unions of the resources on the left and on the right for `D,F`.
The selected sets contain the rectangle. The capacity term stays the same.

### Four tests for each pair of resource sets

On a clean cut of size six, a resource is a new edge.
An action on the shore of the edge accepts it if it removes all splits there.
The opposite shore always accepts it.
On a conflicting pair this is the [exact condition](BoundaryPrices/OneEdge.lean) if one of these two conditions holds.

* The repair is on the left.
* The exterior accepts a split before repair.

Indeed, a left action has at most one split.
A right action that accepts a split can ban at most one.
Thus compatibility requires removal of all conflicts on that side.
A root edge of the other color suffices for the second condition.

If the condition holds for each edge and exterior action, use [four families](SplitRepairs.lean) for the subspace tests.

| Left requirement | Right requirement | Number |
| --- | --- | ---: |
| Has split `k` | Bans `k` | 3 |
| Has some split | Bans all splits | 1 |

Keep the resource restrictions `D,F` and the capacity `c(D ∩ F)`.
Each nonempty blocked rectangle lies in one of these four rectangles.
If it contains two different left splits, each right action bans all three.
If all left splits coincide, use that split.

[The capacity theorem](BoundaryPrices/OneEdge.lean) and [extraction](BoundaryPrices/ManyEdges.lean) apply together.
They test the full budget for new repairs for these conditions.
If an exterior bans all splits, an edge there can remove some bans and retain one.
For this situation the [general price test](RepairRectangles.lean) with the actual success relation remains exact.

## Why the product condition matters

**Written counterexample for abstract resources.** Use two actions on each side with equal probabilities.
There are no free pairs. Each of two resources has capacity `1/2`.
The first works on the two diagonal pairs only. The second works on the upper right pair only.

The inequality holds for each rectangle.
One cell needs no positive lower bound. Each row and each column can use the first resource.
The full rectangle has the two resources.

The lower left cell has no resource. Equal marginals then force zero mass in the upper right cell.
The first resource needs mass one.

Thus one cannot omit the product condition for general resources.
This is an abstract table. The one-edge extraction on an actual cut uses no product assumption.
