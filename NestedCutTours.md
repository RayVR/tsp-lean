# Twelve tours for nested ten-edge cuts

[Cut bounds](TenCutTours.md#which-cuts-count) · [Lean theorem](NestedCutTours.lean) · [Proof status](FourThirds.md)

## Result

Use a bipartite quartic graph with the same cut bounds as in the [six-mark theorem](TenCutTours.md).
A cut with ten edges is **large** if each side has eight or more vertices.
The large cuts must be laminar.
Select a reference vertex and use the shore away from it for each such cut.
Two of those shores must be disjoint or one must contain the other.

**[Theorem in Lean](NestedCutTours.lean).** One list of twelve tours has mean cost at most four thirds of the half-edge point for all symmetric metrics.
The start can be different from the reference vertex.
There is no limit on the number of disjoint shores or the depth of the tree.
The result includes [unbounded families of disjoint matching cuts](#many-disjoint-matching-cuts).

This proof selects [one pair of factors](TenCutFactors.lean) with each color on each large cut.
Each missed cut has size twelve or more by the [small shore bound](TenCutSizes.lean).
Thus [six copies of each factor](QuarticWide.lean) admit disjoint doubled connectors.
General half-integral four thirds remains open.

## What the boundary must retain

Give each edge a head. Use two heads at each vertex.
Color the edge by the class of its head in the bipartition.
Each vertex has two edges of each color.

For a shore `C`, a port is an edge of its cut.
Its class is the class of the endpoint in `C`.
The number of edges with head in `C` is `2|C|`.
After removal of the internal edges, half the ports have head in `C`.

On a monochromatic cut, the incoming ports are the ports of that color.
Thus only a large cut with five ports of each class can cause a conflict.
Its shore away from the reference vertex is a constrained shore.
The incoming five must include a member of each class.

**[Extension theorem](TenCutTree.lean).** At a constrained shore, prescribe five such incoming ports.
One orientation on the shore meets this condition and the constraint at each smaller constrained shore.
At the full graph use an empty list of incoming ports.
The assertion includes all compatible choices at one boundary. That strength permits recursion.

## The simultaneous assignment

Let `C` be the parent, `T` its incoming ports and `W = E(C) ∪ T`.
Use the maximal proper constrained subshores and the residual singletons as the children.
Laminarity gives a partition. Each child `X` has `2|X|` head slots.

* An edge can use a slot only if it touches that child.
* At a large child reserve one slot for each port class.
  Only a port of that class can use it.
* All other slots have no class constraint.

There are `|W| = 2|C|` slots.
The [Hall count](TenCutHall.lean) and [assignment](TenCutAssign.lean) fill them all.
An internal edge of a child can only use a slot of that child.
The remaining five slots of each large child thus give admissible boundary data for the next application.

## Why Hall holds

For `F ⊆ W`, let `u(X)` count its available slots in `X`, and `d(X)` its incidences there.
Write `t = |F ∩ δC| ≤ 5`. Then `Σ d(X) = 2|F| − t`.

**Ordinary count.** For each child `X`, assume `u(X) = 2|X|` or `u(X) ≥ |{e ∈ F : e touches X}|`.
Let `A` be the union of the children with all slots available.
The other children can cover all edges of `F` that touch them.
The remaining edges lie in `E(A) ∪ (T ∩ δA)`. Their count is [at most](TenCutHeads.lean) `2|A|`.

Indeed `|δA| ≥ 2|T ∩ δA|`. For a proper parent and `|A| ≥ 4` this follows from the cut bound.
For a smaller `A`, use `|δ(C ∖ A)| ≥ 10` and

```text
|δ(C ∖ A)| = |δC| + |δA| − 2|δC ∩ δA|.
```

For the full graph `T` is empty.

**Loss at a child.** The [local slot count](TenCutSlots.lean) gives `2u(X) − d(X) ≥ 0`.
Equality requires all or none of each incident star.
If the two ordinary bounds fail at a child, this difference is three or more.
At such a child `F` contains one full class of five ports.

To check the count, a large child has `2|X|−5` internal edges.
With no port and a nonempty set of internal edges, `2|X|−2` slots are available.
With ports of only one class, `2|X|−1` slots are available.
Only the full set of five ports in that class can cause a loss.

A failure `Σ u(X) < |F|` gives `Σ (2u(X) − d(X)) ≤ t−2 ≤ 3`.
Thus `t = 5`, with one such child `X`.
At each vertex of `C ∖ X`, the set `F` includes all or none of its star.

**[The two cuts](TenCutBranch.lean).** Start two shores with `X`.
Add the vertices with no edges in `F` to the first and those with full stars to the second.
The first cut has the five ports of `X` in `F` and the five ports of `C` absent from `F`.
The second has the complementary choice on each boundary.

Each cut is large. Each new shore is a proper subset of `C`.
That equality would give a full port class on the parent as its incoming or outgoing set.
The two proper shores meet in `X` and cover `C`. They cross, a contradiction.

## Many disjoint matching cuts

**Written family.** Use two classes of `m ≥ 10` vertices with indices modulo `m`.
Join left vertex `i` to right vertices `i+j` for `0 ≤ j ≤ 9`.
Each consecutive pair of offsets `(0,1), (2,3), …, (8,9)` gives a Hamiltonian cycle.
A cut has ten edges or more. At equality each of the five cycles crosses exactly two times.

In cyclic order each side is then an interval in each cycle.
If each side has two or more vertices, each class meets each side.
The left indices on one side form a proper nonempty cyclic interval with first index `a`.

For offsets `0,1` the right interval starts at `a` or `a+1`.
For offsets `2,3` it starts at `a+2` or `a+3`. The two requirements conflict.
Thus a cut of size ten isolates one vertex.

Replace each vertex by a [block with five deleted edges](TenCutTours.md#arbitrarily-many-disjoint-cyclic-shores).
At a left vertex use its five left ports on offsets zero through four.
At a right vertex use its five right ports on those offsets. Use the other ports on the other offsets.
Each link joins opposite classes.

The minority forest argument in the block construction applies without change.
A large cut of size ten must put each block on one side and thus isolate one block.
These cuts are laminar. The `2m` disjoint blocks all have balanced matching cuts.
This exceeds the count of six in the six-mark test.

## A legal choice that cannot extend

**Written obstruction to the extension theorem without laminarity.**
Use four blocks in the cyclic order `O,A,X,B`, with five edges in each gap.
Let `C = A ∪ X ∪ B`. Use the reference vertex in `O`.
The table gives the numbers of left and right ports that face the previous and next blocks.

| Block | Previous (L,R) | Next (L,R) |
| --- | --- | --- |
| O | 2,3 | 3,2 |
| A | 2,3 | 5,0 |
| X | 0,5 | 5,0 |
| B | 0,5 | 3,2 |

Use ordinary blocks for `O,X`. For `A` delete one right vertex and three distant independent edges from the same regular graph.
For `B` delete one left vertex instead. Use girth above 80 and distance above 80 between the deleted objects.
The four neighbors of a deleted vertex have mutual distance above 70 in the remainder by girth.
On each set, these deletions decrease the internal boundary by at most seven.

For a minority of size `s ≥ 68` the initial boundary exceeds `17` by the same spectral estimate.
For smaller minorities the same forest proof applies.
Thus the graph satisfies the cut bound. Each union of consecutive blocks has a ten-edge cut if it is nonempty and proper.

Prescribe all five edges from `O` to `A` as incoming at `C`.
The five from `B` to `O` must point out. This is a mixed choice at `C`.
Balance forces all five edges from `A` to `X` to enter `X`.
All five edges from `X` to `B` must leave.

Each of the ten edges at `X` then has a right head.
The inner cut fails the required split. The two shores `A ∪ X` and `X ∪ B` cross.

This graph has twelve tours by the [disjoint region construction](CircuitFactors/Regions.lean).
Split three of the five links to the next block at each block.
The two full gaps of each large cut then contain each color.
The [joint choice theorem](TenCutBoundaries.md) applies to crossing cuts with distinct endpoints, including this example.
It retains each mixed choice that also avoids the traces of halves on the two sides.
