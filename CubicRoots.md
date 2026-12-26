# All roots of a cubic line graph

[Degree blocks](DegreeCuts.md) · [Root divisions](RootDivisions.md) · [Path substitution](CubicLineGraphs.md)

## The result and its status

**Written theorem.** Let `H` be a finite connected cubic multigraph without loops or bridges.
Use one label for each edge. At each vertex join its three labels by a triangle.
Keep all copies of a side. This gives the quartic line graph `L(H)`.

Select an **arbitrary** root label `r`. Remove it and keep the four ends of its edges as pins.
At each other label, specify one unavailable division of its four ports into pairs.

* The root accepts law A and two laws B with different divisions.
  Select the two divisions after the specification of the child orders.
* Each child receives A or a mixture of A and its two permitted laws B.
* Each row connects the children. Each internal edge has mean multiplicity at most `2/3`.

Use [the three laws](RootDivisions.md#one-path-decomposition).
Law A gives the six pairs equal probabilities.
Law B for a division gives each of its pairs probability `1/3` and the empty and full sets probability `1/6` each.
The sets record the ports with odd multiplicity.

Thus these blocks can occur at **arbitrary depth** in a decomposition by tight cuts.
Use the [recursive construction](DegreeCuts.md#recursive-construction-and-metric-bound).
The tour bound for a half-integral point is four thirds if the complement of one city has a decomposition.
If each city permits one, the bound is `4/3 − 2/(3n)` on `n` cities.
The graph `H` can lack a Hamiltonian cycle.

The [Lean graph theorem](CubicConnector.lean) excludes a triangle or square through the root edge.
The [top rule](TerminalLine.lean) permits triangles and squares. It uses only A.
The new result supplies the other two laws at a root **below the top**.

Lean proves the [cancellation rule](RootChildLaw.lean), the [repair estimate](RootRank.lean) and the [result for balanced choices](RootConnector.lean).
The construction of those choices below and the reduction for multigraphs are written proofs.
For related results see [the literature notes](research/Literature.md#james-kurz-on-substitution-at-four-edges).

## A sufficient test on the signs

First let `H` be simple with minimum cut three.
Write `r = uv`. The two ends of `r` give the division by ends.
The two other divisions pair a side at `u` with a side at `v`.
These two cross divisions will suffice.

Select a perfect matching `M` with probability `1/3` on each edge.
Such a [finite cover](RationalSplitCover.lean) exists. Each matching in its support uses one edge of each cut of size three.
Indeed, each such shore has odd size. The number of edges in the cut from `M` is odd with mean one.

At each vertex `x` of `H` mark the incident edge in `M`. Write `b(x)` for a fair bit.

* If `b(x) = 1`, select the two sides through the mark in this triangle.
* If `b(x) = 0`, select the single opposite side.

At the ends of each marked edge use opposite bits.
For B alone, use equal bits at the ends of a marked root.
An unmarked label has one selected side at each end.
For a reference side from its label to another label `p` at `x`, the bit of that side is

```text
b(x) xor [p is not the mark at x].
```

For A use independent fair bits on the different marks.
At an unmarked label the two marks are distinct by simplicity.
Thus each of the four cross pairs has probability `1/6`. A mark on the label gives the other two pairs probability `1/6` each.

For B couple some pairs of distinct marks.
Each such pair uses one fair bit, with a specified xor between its two choices.
Give different pairs and all single marks independent fair bits.
A reversal of all bits interchanges the selected and unselected sides.

At an unmarked root specify the xor `t` of its two reference sides.
The two values of `t` give the two cross divisions.
This prescribes the relative bit of the two root marks.
Together with the equal bits at a marked root, it gives B.

At an unmarked child use a positive sign for agreement of the reference sides and a negative sign for disagreement.
Give a marked child sign zero.
The [sign test](TriangleUniformPorts.lean) asks only that each child have mean sign zero.

In fact the division by ends has probability `1/3`. The two cross divisions must then have probability `1/3` each.
Reversal gives equal probabilities to the two pairs in each division. Thus the child receives A.

Two marks with a common bit can bias only the labels that join their endpoints.
Each other unmarked child has two independent bits in this matching. Its conditional mean sign is zero.

### The repair cost is unchanged

The [partition proof](DegreeCuts.md#how-to-pay-for-connectivity) uses reversal symmetry for each matching.
The bits can be dependent.

For a set `P` of paid internal sides, add all free sides to the selected sides.
Count the components on the children and subtract one.
The [mean of this deficit](RootRank.lean) is at most `|P|/12` for each `P`.

A triangle is remote if it does not contain the root label.
A remote side is available if it meets the mark and the triangle uses the single side opposite the mark.
Its probability is `(2/3)(1/2) = 1/3`.
The internal side of each root triangle is available when the root is marked, also with probability `1/3`.

The [repair theorem](ParityRepairs.lean) connects the components by double copies.
The probability of a repair on each internal side is at most `1/12`.
Its mean multiplicity is at most `1/2 + 2/12 = 2/3`.
No pin needs a repair.

## A triangle at the root

Let the triangle be `uvw`. The result for `K₄` follows from the [cycle argument](#a-cycle-through-the-root).
For `H ≠ K₄` the three external neighbors are distinct.
If two agree, the triangle with that neighbor has cut size at most two.
Thus these four vertices give all of `H`, which forces `K₄`.

Use `uw,vw` as the reference neighbors at the root.
The matching `M` contains one edge of the triangle. The three possibilities have equal mass.
Use the couplings in the table.

| Mark in the triangle | Constraint |
| --- | --- |
| `uw` or `vw` | `b(u) xor b(v) = 1 xor t` |
| `uv` | `b(u) = b(v)` and `b(u) xor b(w) = 1 xor t` |

The first line gives the correct root xor because the mark occurs at one of the two reference neighbors.
The second line couples the marked root to the external mark at `w`.

At `uw` use the sides to `uv` and `vw` as references.
When `vw` is marked, `b(w)` is opposite to `b(v)`. The reference xor is `1 xor t`.
When `uv` is marked, the reference xor is `t`.
These two events have equal mass.

Interchange `u,v` for the other label.
No other child joins the endpoints of a coupled pair.

### Failure with independent choices at a marked root

Give the marked root and the external mark at `w` independent bits. The second event gives a fair xor.
The three division probabilities at `uw` are then `1/3, 1/2, 1/6`.
An edge of a triangular face of the triangular prism gives an example.
There are no empty or full child sets. Thus the only possible law in the permitted region is A.

## Squares at the root

Use this identity at an arbitrary label `f = xy`.
Let `p,p′` be the other edges at `x` and `q,q′` the other edges at `y`.
Use `[p]` for membership in `M`.

```text
[p][q] − [p′][q′] = [p] + [q] + [f] − 1.
```

This follows from `[p′] = 1 − [p] − [f]` and the same formula at `y`.
The right side has mean zero.
Thus the [two events have equal mass](RootChildLaw.lean), for **each** cover with the required frequencies.
A fixed xor on the first event cancels the opposite xor on the second event.

Let `r` be an edge in no triangle.
Write `x₁,x₂` for the other neighbors of `u` and `y₁,y₂` for those of `v`.
They are four distinct vertices.
A link is an edge `xᵢyⱼ`.

The number of links is zero, one, two or four.
Three would give a cut of size two on the six vertices.
Four gives `K₃,₃`, covered by the [cycle argument](#a-cycle-through-the-root).

### Two links with a common end

By symmetry let the links be `f₁ = x₁y₁` and `f₂ = x₁y₂`.
Put `a = ux₁` and `bⱼ = vyⱼ`.
The five vertices `u,v,x₁,y₁,y₂` span `K₂,₃`.
A seventh internal edge would give a bridge.
The three external edges `ux₂, d₁, d₂` have distinct external ends, where `dⱼ` starts at `yⱼ`.
A common external end with the five vertices would give a cut of size at most two, or the graph `K₃,₃`.

The two marks at an unmarked root can also bias `fⱼ` when `a,bⱼ` are marked.
This gives a fixed xor there.
When `f₃₋ⱼ,dⱼ` are marked, couple them to give the opposite xor at `fⱼ`.
The identity gives equal mass to the two events.

In the second event each `y` vertex has a mark away from `v`.
Thus the root is marked. The new pair is disjoint from the root.
At most one such new pair occurs. Its only joining label is `fⱼ`.
This proves the sign test for each child.

### A strip of squares

The remaining links have disjoint ends. With no link, couple only the two root marks.
With a link, start a strip of squares with `r` and the link as rungs.
Extend the strip in each direction.
At a rung, follow the two edges away from the preceding rung.
If their other ends are distinct new vertices joined by an edge, add that edge as the next rung.
Stop when no extension is possible.

Each interior vertex has degree three in the strip.
If one edge goes directly from one end of the strip to the other, the remaining cut has size at most two.
The strip must contain all vertices. The two edges close it in the same order or with a twist.

The graph then has a spanning cycle through `r`.
Omit the two rails at one gap next to `r`. Follow the first rail to its end and the other rail back.
Use the two end rungs. This also works for a twist.

For an open strip, the two external neighbors at each end coincide or are nonadjacent.
The two ends can have a common external vertex.
Write `eᵢ = uᵢvᵢ` for the rungs, with `e₀ = r`.
Index the rails in each direction away from the root.
Include the last two outgoing edges at each end.

Use a reference side at each end of `r` in the same direction along the strip.
Two marked rails in that direction give bit xor `t` at their near ends.
Two marked rails in the other direction also give `t` since the two reference tests change together.
Mixed root marks have no other joining label by the condition on links.

At a nonroot rung use its two outgoing rails as references.
When the two incoming rails are marked, the reference xor equals the prescribed bit xor at the preceding rung.
Each bit changes along its rail and each reference test changes.
When the two outgoing rails are marked, couple them with the opposite xor.
Apply this rule successively in each direction.
Thus the prescribed bit xor alternates along each half of the strip.

The identity gives equal mass to the two events at each rung.
If two outgoing edges have the same external endpoint, each mass is zero.

The pairs used in one matching are disjoint.
Consecutive pairs meet at common vertices and exclude each other.
The same exclusion holds for pairs at opposite ends with a common external vertex.
No rail in a new pair is incident to the root.

Two internal rails of one pair have only their two rungs as joining labels.
A diagonal would give a fourth incidence at a saturated vertex, or close the strip.
At the open end, two marked rails have only their last rung as a joining label.
Thus all contributions cancel at each nonroot rung. Other children have zero conditional mean sign.

## A cycle through the root

This argument covers `K₄`, `K₃,₃` and the closed strips.
Use a Hamiltonian cycle of `H` through `r`.
The remaining edges form a perfect matching.

At each matched edge select an end for a detour through its label.
At the opposite end make the detour in a second copy of the cycle.
In the line graph these two cycles use all the sides of each triangle once between them.

The marks at the ends of `r` are distinct.
Reverse one of the two detour choices to change the cross division at the root.
The [two-division theorem](RootDivisions.md) gives the required three laws for arbitrary child orders.
This step can give a permitted B at one child.
The argument uses no cyclic consistency condition on signs.

## Cuts of size two and parallel edges

For the full multigraph statement use induction on the number of edges of `H`.
A cubic graph with minimum cut three is simple or has two vertices with three parallel edges.
In that exception the line graph is a doubled triangle.
A doubled cycle has two different root divisions from two Hamiltonian decompositions.
Use one copy of each edge in each cycle. Interchange the copies on one link at the root.

Let a cut of size two have shores `X,Y` and edges `x₁y₁,x₂y₂`.
The ends on each side are distinct. A common end would make its third edge a bridge.
Close each shore by the edge between its two ends.
These two smaller cubic graphs are connected and bridgeless.

A bridge in a closure would remain a bridge after replacement of its new edge by the other shore.
The new edge itself lies on a cycle since each shore is connected.

In the line graph form the set of labels internal to `X` and the set of labels internal to `Y`.
Each set has a four-edge boundary, with two sides to each cut label.
Its graph with the exterior contracted is the line graph of its closure.
Contract each set to one vertex. The middle graph is a doubled four-cycle.

Use the factor that contains the root, with the other factors as children.
At each join first use the three laws on the child side.
Its two available divisions specify one unavailable division for the parent.
Use the parent rule and condition on the common subset of odd pins.
The [substitution rule](ShoreSubstitution.lean) preserves connectivity, parity and the internal budgets.
This proves the claim, also when the root is one of the two cut labels.

A change of the child orders can change the two available divisions.
The result does not prescribe the two cross divisions at each root of a multigraph.

## What remains

Some simple quartic blocks with no nontrivial cut below six have no cubic line graph representation.
The sign argument uses a partition into triangles and a matching of their labels.
The open question is how to obtain the three boundary laws with the same repair budget on arbitrary blocks.
