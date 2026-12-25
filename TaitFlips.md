# Two edge colorings and an alternating cycle

[Six matchings](MatchingPlanarity.md) · [The test on an arc](AlternatingArc.lean) · [The test on blocks](TaitPairs.md) · [One cover for all extensions](PeripheralCovers.md)

A **Tait coloring** is a proper edge coloring with three colors on a cubic graph.
Its three color classes are perfect matchings.
Two Tait colorings give a list of six matchings that covers each edge two times.
A cycle double cover generates the pair if each matching complement is a symmetric difference of classes of the cover.

**Question.** If each pair has such a cover, must a connected cubic bipartite graph be planar?
The cover can differ for each pair.
The [theorem for general lists of six](MatchingPlanarity.md) permits lists that do not split into two colorings.

Here are two results for finite simple three-connected cubic bipartite graphs.

* Flips on peripheral cycles connect all perfect matchings.
  The replacement flips for one cycle can keep all edges of one specified exterior component unchanged.
* If each pair of Tait colorings has a cover, each such peripheral flip can use a two-color switch.
  Thus all Tait colorings belong to one Kempe class.

The converse of the second result fails [on twelve vertices](#a-limit-of-the-kempe-test).
The [reduction for the planarity question](TaitPairs.md) also uses a test at a square.

**Proof status.** The [balance equation and the obstruction on an arc](AlternatingArc.lean) have Lean proofs.
The graph arguments below are written proofs.

## A test on an arc

Let `C` be a cycle that alternates between edges of a perfect matching `N` and edges off `N`.
Write `N′` for the matching after the flip on `C`.
The exterior has all the vertices and all edges off `C`.
After removal of the edges of `N`, the exterior consists of paths between vertices of `C` and cycles off `C`.
Each vertex of `C` is the end of one path.

**Arc test.** Let `P` be one such path of even length.
Write `u,v` for its ends and `B` for its component in the exterior before the removal of `N`.
Assume that no other exterior component meets the interiors of the two arcs of `C` between `u` and `v`.
Then no cover generates a pair of Tait colorings with red matchings `N,N′`.

In fact this test also works when other components meet the two arcs.
For that result require an even number of color changes in each such component on the spokes of one open arc.
A spoke is the unique edge off `C` at a vertex of `C`.
Count a change at each vertex where the two colorings differ on its spoke.

**Proof.** Extend `N,N′` to Tait colorings `F,Y` by alternate blue and green edges on each complementary cycle.
On `P` the two colorings alternate blue and green.
If necessary, exchange blue and green in `Y` for agreement on `P`.
This permutation leaves the list of matchings unchanged up to order.

Assume one cover generates the pair.
Give each class two bits `α,β` for its selection in these two sums of classes.

* `X` is the symmetric difference of the red complements. Thus `X = C`.
* `Z` is the symmetric difference of the blue complements.

The two classes of each edge have bit sum `(X,Z)` on that edge, with arithmetic modulo two.
The three pairs at a vertex form a triangle.
Thus the first bit has a constant value `t_D` on the pairs in each exterior component `D`.
The second bit is constant along `P` since `Z` vanishes there.

For each vertex `w` of `C` let `D(w)` be its exterior component and `z(w)` the value of `Z` on its spoke.
This value is the indicator of a color change.
Write `i,j` for the first and last edges of the selected arc and `I` for its internal vertices.

The [balance equation](AlternatingArc.lean) is

```text
Z(i) + Z(j) = Σ_{w ∈ I} (t_D(w) + t_B) z(w).
```

To prove this, use the sum of classes with bit `(α + t_B) β`.
On each interior spoke its value is its term on the right.
On `i` its value is `Z(i)` plus the constant second bit on `P`.
One class on `i` has first bit `t_B` and occurs on the first edge of `P`.

The other class has the opposite first bit. The same formula holds on `j`.
Even degree at the interior vertices gives the equation.

The parity condition makes the right side zero.
A component with all its contacts in one open arc contributes zero.
The sum of `Z` on its spokes is zero by even degree. A chord counts at its two ends.

At `u` one coloring uses red on `i` and the other uses the color different from red and the spoke color.
Thus `Z(i) = 1` if and only if the spoke is green. The same rule gives `Z(j)` at `v`.
The two spoke colors differ since `P` has even length. This contradicts the equation.

## A local criterion on a peripheral cycle

A cycle is peripheral if it is induced and its vertex complement is connected.
It is conformal if its vertex complement has a perfect matching.

Let `C` be peripheral and conformal. Select a perfect matching `M` of `H = G − V(C)`.
Extend it by the two alternate sets on `C` to give `N,N′`.
These conditions are equivalent.

1. For some pair of Tait colorings with these red matchings, one cover generates the pair.
2. All exterior paths after removal of `N` have odd length.
3. The graph `H` has a perfect matching disjoint from `M`.
4. Some perfect matching of `G` is disjoint from `N` and `N′`.
5. Some coloring with red matching `N` can change it to `N′` by one switch of two colors on `C`.

**Proof.** The exterior is connected. Thus the arc test gives 1 ⇒ 2.
The graph `H − M` omits the first and last edges of each path.
A path of length two leaves an isolated vertex.
A perfect matching of this graph exists if and only if all the exterior paths have odd length.
This proves 2 ⇔ 3.

For 2 ⇒ 4 use the odd positions on each exterior path and alternate edges on the exterior cycles.
For 4 ⇒ 5 use this disjoint matching as the third color.
The cycle then alternates between the first two colors.
For 5 ⇒ 2, the third color occurs at the two ends of each exterior path. This requires odd length.

For 4 ⇒ 1 color this disjoint matching green in two reference colorings with red matchings `N,N′`.
The reference colorings agree off `C` and exchange red and blue on `C`.
Use three bits for the green complement and the two red complements.
Each blue complement is the sum of the green complement and its red complement.
The three bits give a flow without a zero edge since the first two matchings are disjoint.
The [three-bit theorem](CycleCovers.md) gives one cover for the pair.

Here the choices of blue and green matter.
The [test for all extensions](PeripheralCovers.md) gives a stronger requirement.
It also shows when a single cover works for all the choices.

## Flips on peripheral cycles

**Theorem.** Let `G` be a finite simple three-connected cubic bipartite graph.
Let a perfect matching `N` alternate on a cycle `C`.
Select one component `B` of the exterior `G − E(C)`.
There is a sequence of flips on peripheral alternating cycles from `N` to `N △ E(C)`.
No flip uses an edge of `B`.

**Proof.** Use induction on the number of edges off `B`.
When the exterior is connected, `C` has no chord since a chord forms its own component.
Removal of the leaves on `C` leaves a connected graph. Thus `C` itself is peripheral.

Assume that the exterior is disconnected. The contacts of a component are its vertices on `C`.
Each component has two or more contacts by connectivity and the absence of bridges.
The contacts of `B` divide `C` into open gaps.

Some other component `D` meets two different gaps.
If no such component exists, select a nonempty gap. Delete its endpoints.
No path from the gap can then go to the rest of the graph.
If `B` consists of a chord, its other gap is nonempty by simplicity.
If `B` has vertices off `C`, these vertices remain after deletion of the gap endpoints.
This contradicts three-connectivity.

### An alternating path between two gaps

The component `D` has an odd path `Q` between two different gaps.
It alternates between edges off `N` and edges in `N`. The first and last edges are off `N`.
A chord gives such a path directly.

For a larger component orient its matching edges from right to left and all other edges from left to right.
The contacts are sources or sinks of degree one.
Contract the matching edges in `D`. Each internal vertex has indegree and outdegree two.

Each internal vertex lies on a directed walk from a source to a sink.
The set of internal vertices unreachable from the sources has no incoming edge and thus no outgoing edge by balance.
Connectivity excludes this set unless it is empty. Use the opposite directions for the assertion about sinks.

If no directed path joins contacts in different gaps, each internal vertex can receive paths from only one gap.
Each reachable sink gives that gap.
An edge between internal vertices forces their gaps to agree.
The edges at the contacts then put all contacts in one gap, a contradiction.
Expand a simple directed path to obtain `Q`.

### Split the flip

The ends of `Q` divide `C` into two odd arcs `R,S`.
Choose `R` to start and end in `N`.
First flip on `R ∪ Q`. Then flip on `S ∪ Q`.
The path `Q` changes two times. Thus the result is the required one.

Each new cycle is disjoint from the edges of `B`.
Each omitted arc contains a contact of `B` in its interior since the ends of `Q` lie in different gaps.
Thus the new exterior component with `B` contains all of `B` and the omitted arc.
It has more edges. Apply induction to each flip with its larger exterior component.

For two arbitrary perfect matchings, flip on the disjoint cycles of their symmetric difference.
Apply the theorem to each flip. This proves connectivity by peripheral flips.

## Kempe classes

A Kempe switch exchanges two colors on one cycle of these colors.
All Tait colorings with the same red matching are equivalent by such switches on the complementary cycles.
Global color permutations are possible by switches on all cycles of two colors.

Join two perfect matchings if they are disjoint.
Each such pair determines a Tait coloring with the third matching as the remaining color.
The connected components of this graph of matchings correspond to the Kempe classes.
Each switch keeps one color class, and colorings with a shared matching are equivalent.

By the arc test, if each pair of colorings has a cover, each peripheral flip admits a two-color switch.
By the flip theorem all Tait colorings then belong to one Kempe class.
The conclusion applies at each order, even when all Tait colorings have equal sign.

## A limit of the Kempe test

Use left vertices `1,2,3,p,q,r` and right vertices `a,b,c,x,y,z`.
The neighbor sets on the left in order are

```text
bcx   cay   abz   axz   bxy   cyz.
```

Write the right partners in left order for a matching.
The graph has one Kempe class. Here is a direct check.

* A matching uses `0,1,2` or `3` of the edges `1x,2y,3z`. The counts are `4,9,3,1`.
  For zero there are two independent cycles of length six. For three the rest is forced.
  For one there are three choices of the edge and three choices for the other two top rows.
  Each has one completion. For two there are three choices of the remaining top row.
  Only one of its two available letters permits a completion.
* The matching `xyzabc` is disjoint from all four with zero.
  These include `cabxyz`, which is disjoint from `bczaxy` and `byzaxc`.
  Also `bczaxy` is disjoint from `cyaxbz` and `xabzyc`.
* Apply the rotation `(123)(pqr)(abc)(xyz)` to the last four matchings.
  Their four orbits of size three supply the other twelve matchings.

A Kempe switch preserves the product of the three permutation signs.
On a cycle of length `2k` each of the two signs changes by `(−1)^(k−1)`.
Thus **no pair of colorings has negative product**.

Use `xcbayz` and its two rotations, then `xyzabc, bcazxy, cabzxy`.
Each edge occurs two times. Only `xyzabc` has negative sign.
By the [sign theorem](MatchingSigns.md) the graph is non-Pfaffian.

It is a brace. Each pair of left vertices has four or more neighbors in total.
Each triple has five or more since each pair on the right also has four or more neighbors.
Each set of four has all six neighbors by cubicity.
These are the bounds for extension of two disjoint edges by Hall's theorem.

There is a pair of colorings that no cover generates.
Use the peripheral cycle `1 x p a 3 b 1`. Off it, use the matching `2c, qy, rz`.
The remaining vertices induce the path `y 2 c r z` with the additional edges `y q` and `y r`.
The exterior path `b q x` has length two.
The arc test gives the claim with positive product.
