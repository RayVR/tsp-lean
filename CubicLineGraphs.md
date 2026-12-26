# A strict bound for arbitrary ports on cubic line graphs

[Degree blocks](DegreeCuts.md#a-graph-of-triangles-with-arbitrary-four-port-subgraphs) · [Parallel pairs](ParallelLineGraphs.md) · [Fixed tour counts](CycleCovers.md)

**Theorem.** Let `H` be a finite connected bridgeless loopless cubic multigraph.
Use its line graph `G`. Each edge of `H` is a label of `G`.
Each vertex `u` of `H` gives a triangle `Δᵤ` on its three labels. Keep the three edges of each triangle as distinct copies.

Replace each label by a disjoint path of positive length. Connect its four incidences to its two ends, two to each end.
Each label can use a different order. Give each path step weight one and each triangle edge weight one half.
These edges are the **caps**. Write `x` for this point on `n` cities.

One finite list of tours, with equal weights, satisfies this bound for **all** symmetric metrics `c`.

```text
mean tour cost ≤ (4/3 − 2/(3n)) c·x
```

This is a written proof. The [four disjoint repairs](FourTriangleRepairs.lean) and the [matching law](RationalSplitCover.lean) have Lean proofs.
The theorem permits cuts of size two in `H`. The list length has no specified limit.

## The cut and the row

Each nontrivial partition of the labels into two colors has two or more mixed triangles.
In fact, one such triangle would give a cut vertex in `H`. In a connected cubic graph a cut vertex implies a bridge.
Each mixed triangle contributes two cap edges to the cut. Thus `G` has minimum cut four.

The [path point](RailPoint.lean) satisfies the subtour constraints. Each city has degree two.
A cut that splits two paths has weight two or more. A cut that splits no path uses the preceding cap bound.

If a cut splits only one path at one step, the two ends are on different sides.
The caps form cycles. A positive number of crossings then gives two or more.

If no cap crosses, the other labels form two classes with no edge between them.
Each class is nonempty since the caps have distinct labels at their ends.
Each class has only two edges to its exterior, at the split label. This contradicts the cap bound.

A **row** on `G` has multiplicities zero, one and two. It is connected, spanning and even.
A label **splits** if its two incidences at one path end have odd total multiplicity.
The other end then has the same parity.

For each specified label `r` there is a rational law of rows with these properties.

* Each cap has mean multiplicity at most `2/3`. Each label splits with probability `2/3`.
* At `r` each of the six pairs occurs with probability `1/6`. Its two edges have multiplicity one. The other two have multiplicity zero.

The label `r` is **protected**. For simple `H` the law at `r` works for all port orders simultaneously.
In fact the odd pair is uniform at each label. Doubles are possible away from `r`.
For a multigraph, specify the orders first. The [parallel pair proof](ParallelLineGraphs.md) needs that freedom.

For a simple graph, each uniform pair also permits [two paths through a set of new labels](BundleTours.md).
The [Lean construction](BundleCover.lean) retains each exterior count and repeats the list twice.
It proves the factor `4/3` after this substitution.

## From a protected label to the strict bound

Write `m` for the number of paths and `L` for their total length. Thus `n = L + m`.
The [usual lift](PortLoadTours.lean) uses one copy of each step at a split label and two copies elsewhere.
Parity holds at each end. The result is connected and even. Each step has mean use `4/3`.

For each step, use the law that protects its label `r`.
In the third of the rows where `r` does not split, its two caps attach to the same end.
Remove the two copies of the specified step. At the other end select one of the two caps with equal probabilities. Add two copies of that cap.

The graph after removal of `r` stays connected. A connected even row with degree two at `r` has this property by an Euler circuit.
Each piece of the path attaches to that graph. This includes a piece of length zero.

Parity does not change. The step saves `2/3` in expectation.
Each incident cap had mean use `1/2`. Its increase is `2 · (1/6) · (1/2) = 1/6`.

Use one such law for each step and one unmodified law for each label, with equal weights.
Each step saves `2/(3n)`. Each cap saves `1/(3n)` or more from the two unmodified laws at its ends.

Use an Euler circuit and shortcut the cities after their first visits. The choices are independent of the metric.
Clear the rational denominators to get the list.

## Four repairs that avoid two triangles

First assume that `H` has minimum cut three and more than two vertices. It is simple.
Select a perfect matching `M` with probability `1/3` for each label.
The [finite list theorem](RationalSplitCover.lean) gives this law for a bridgeless cubic graph.
Each cut of size three meets each matching in the list in one edge.
The count is odd by parity and its mean is one.

Contract each cycle of `H − M` to a vertex. A cut in the quotient uses only matching edges.
Thus each nontrivial cut has size four or more.

Specify two triangles and omit the matching edges at their vertices.
For a partition into `b ≥ 2` parts, `2b − 2` or more edges still go between parts.
Thus [two disjoint sets](TwoSpareEdges.lean) of the remaining matching edges each connect all cycles.
Select a tree in each set. A one-vertex quotient uses empty trees.

At each vertex the incident matching label is the **mark**.
Orient the matching edges independently with fair bits. Use bit zero at a tail and one at a head.
At a tail use the two triangle edges at the mark. At a head use the opposite edge.

These are the odd edges. The resulting cycles in `G` are the cycles of `H − M` with the marks inserted at their tails.

At each mark the pair is on one side, uniform between the two sides.
At an unmarked label, the matching edges at its two ends differ.
Thus the two choices are independent and fair. Each of the [six pairs](TriangleUniformPorts.lean) has probability `1/6`.
Each cap is odd with probability `1/2`.

For each selected tree edge, double one of the two available caps at its head.
This [connects the cycles](SpareMatchingEdges.lean). Each tree gives two choices by use of the first or second cap at each head.
The [four repairs](FourTriangleRepairs.lean) are disjoint and avoid the two specified triangles.
Select the triangles after the matching and the orientations if necessary.

A cap is available at a head with probability `(2/3)(1/2) = 1/3`.
A uniform choice of repair doubles it with probability at most `1/12`. Thus its mean use is at most `2/3`.
Use the two triangles at `r`. This proves the row theorem for minimum cut three.

**Stronger factors.** Each cap is opposite one label in its triangle.
It saves `1/6` in each step law of that label. Each unmodified law at the three labels of the triangle saves `1/6` more.

Thus weight `1/3` for each unmodified law suffices. Replace `n` by `L + m/3` in the bound.
For paths of length two or more, omit the unmodified laws and use `L`.

## The induction at cuts of size two

Allow virtual edges in `H`, with at most one real edge for each pair of vertices.
Select a root edge `r` and a rational `q₀` in `[0,1]`. Use `q₀ = 0` for a real root.
The virtual edges describe attachments. They need no row on their own.

Use a perfect matching `M`, one bit for each vertex and charges. Let `T` be a tree on the cycles of `H − M`.
The induction gives a rational law on these objects.
The tree uses matching edges and omits `r`.

1. Each edge is in `M` with probability `1/3`. Given `M`, each bit is fair.
   Real matching edges have opposite bits. Given `M` with `r ∈ M`, the root bits agree with probability `q₀`.
2. At a real edge missing from `M`, each end selects its neighbor in the odd pair by the triangle rule.
   Given only that `M` omits this edge, these two choices are independent and uniform.
3. Charge each head of each tree edge. For each virtual matching edge with two heads that the tree omits, charge one head.
   The latter rule excludes `r`. A charge occurs only at a head.
4. Each vertex receives a charge with probability at most `1/4`. At each end of `r` the bound is `1/12`.
   There is no charge at these ends when `r ∈ M`.

### Bases

For more than two vertices and minimum cut three, use the preceding trees. Omit the marks at the two root ends.
Give each matching edge opposite fair bits, independently, except for the specified correlation at the root.
Select a tree with equal probabilities. Away from the root ends the chance of a charge is at most `(1/2)(1/2)`.
The two root ends have no charges.

For two vertices with three parallel edges use the empty tree. Select one edge with equal probabilities.
Use the specified bits on `r`. If one other edge is real, give it opposite fair bits.
Give the remaining virtual edge equal fair bits with probability `1 − q₀` and opposite fair bits otherwise.
If `r` is real, use opposite bits on one other edge and equal bits on the last.
If all edges are virtual, give the two other edges opposite bits.

For an unmarked real edge there are two equally likely marks. The two local choices change together when the mark changes.
The mean probability of equal bits is `1/2`. With fair marginals this gives the required independence.
Divide the charge for two heads equally. Its probability at one end is at most `(1/3)(1/2)(1/2) = 1/12`.

### A cut away from the root

Among shores of cuts of size two that contain no root end, select a smallest shore `S`.
Write the cut edges as `ac,bd` with `c,d ∈ S`.
The terminals on each side are distinct. A shared terminal would give a bridge.
Close the exterior by a virtual edge `e = ab`. Close `S` by a virtual edge `f = cd`.

Each closure is bridgeless since a cycle through the two cut edges closes with the new edge.
The closure of `S` has no cut of size two. Such a cut would lift to a smaller shore in `S`.
For a cut through `f`, replace `f` by the wire at the terminal on that shore.

Use induction on the exterior. Set `q` to the probability that the bits at `a,b` agree given `e ∈ M`.
Use the base on the closure of `S` with root `f` and parameter `q`.
Couple the two matching laws independently given the shared indicator for `e,f`.
Remove `e,f` and put the two wires in the matching if that indicator is one.

If the indicator is zero, use independent samples on the two sides.
Two cycles merge into one. The union of the two trees is a tree.
The choices across each unmarked wire are independent and fair.

For indicator one, keep the exterior bits. Give `c` the bit opposite to `a` and `d` the bit opposite to `b`.
Use independent samples for the other choices on `S`.

The two new bits are fair given the full matching. Given only the matching on the closure of `S`, their joint law is the prescribed one.
This distinction permits dependence on the exterior matching.
Each remaining real edge keeps its two local choices with the new names for the wires.

The tree on `S` omits `f`. If the exterior tree used `e`, replace it by the two wires and the tree on `S`.
If the exterior tree omitted `e`, add one wire to the union. Select a wire with an exterior tail if possible.
For two exterior heads, one has a charge for `e`. Use that wire.

Thus exterior charges do not increase. Each terminal in `S` gains at most `1/6`, the probability of a matched wire with a head there.
Together with the internal `1/12` this meets the limit.

### All cuts of size two contain the root

There is only one such cut `{r,g}`. The symmetric difference of two would be a cut of size two away from the root.
Close the two sides as before. Each closure has no cut of size two, by the same lifting argument and uniqueness.
Use their virtual edges as roots, with parameters zero and `q₀` respectively.

Couple the matching indicators as before. With indicator zero the samples are independent.
With indicator one, use opposite bits across `g`. Sample the second side first.
Condition the first side on its matching and the required bit at `g`. This bit was fair given that matching.

The bits across `r` agree with probability `q₀` given the full matching since the first virtual root has opposite bits.
Join the two trees by `g` only. Its head charge adds at most `1/6` at each of its ends.
The two ends of `r` keep the bound `1/12`. This finishes the induction.

## How to assign doubles

For simple `H` declare all edges real. At each charged vertex double one of the two available caps incident to the mark.
The available choices for one mark have total capacity `2/12`. That mark has charge probability at most `(1/3)(1/2)`.
Two or more marks together have all three choices, with total capacity `3/12`.

The charge bound is `1/4`. Thus Hall's theorem gives the doubles after multiplication of the list by a suitable integer.

At an end of `r` a charged mark differs from `r`. Put all such doubles to the side opposite `r`.
This costs at most `1/12` there. No double touches `r`.

The choices connect the cycles and leave the odd pairs unchanged. This proves the theorem for simple `H`.
For general `H`, [expand the virtual edges](ParallelLineGraphs.md).
