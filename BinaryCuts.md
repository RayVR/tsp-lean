# Three walks on a binary tree of tight cuts

[Ordered chains](Spine.md) · [Failure record](ProofAttempts.md#what-the-three-walks-must-share) · [Results by question](Results.md)

A binary tree permits a pair of contacts to have **zero** uses in one walk.
A construction that cannot omit a pair loses even on three paths.
This page gives a written proof. The [ordered-chain result](Spine/Theorem.lean) has a Lean proof.

The [nine-tour theorem](ThirdCuts/README.md) treats integral `3x` on the tree below.
Lean verifies all [twelve patterns](ThirdCuts/Patterns.lean) and the [induction](ThirdCuts/Tree.lean).
The proof uses the contacts of `3x` directly. Each copy occurs in four of the nine walks.

## From a real point to a graph

Let `x` be a subtour point. Use a tree with the cities as leaves.
Each internal node has three neighbors. Each tree edge gives a tight cut of `x`.
Select an internal node as the center. The three branches partition the cities.

At any internal node, remove the node to get three parts `A,B,C`.
Each part has cut weight two. Thus the total weight between each two parts is one.
The weight between the two children of each branch away from the center is one.

Construct an auxiliary graph.

1. Start with a triangle that has an arc in each direction on each side.
2. Replace a vertex by two children. Give each child one of its two incoming arcs.
3. Distribute the outgoing arcs between the children without restriction. Add one new arc in each direction between the children.
4. Repeat the operation at a vertex of choice.

For walks, use each arc as a separate undirected edge.
A walk means a connected even spanning multigraph. Its count on an arc can exceed one.
The two arcs from a split stay a pair when subsequent splits move their ends.
The center has three such pairs.

**Sampling claim.** There is a distribution of these graphs with mean edge counts `2x`.
If `qx` has integer entries, with `q` a positive integer, a list of `q` graphs suffices.

Give each edge of `x` its weight in each direction.
Use one source slot for each ordered pair of branches at the center.
Also use one source slot for each direction between the two children of each other internal node.
Each directed edge has one slot. Its ends belong to different branches at the center or to different children of their first common ancestor.

Each source slot has mass one. Each city receives mass two.

Use the source slots as rows of an assignment matrix. Give each target city two columns, each of mass one.
Split the incoming mass arbitrarily between them.
Keep each edge label in its cell.
By the Birkhoff theorem, a distribution of permutations has this matrix as its mean.
In each selected cell select an edge in proportion to its weight.

For integer `qx`, use `q` copies at each column.
The [regular matching theorem](RegularMatching.lean) gives `q` assignments with the exact counts.

Each leaf has two incoming arcs.
A branch with `b` leaves has `2(b−1)` internal arcs, two for each internal node of that branch.
Thus it has two incoming arcs from the exterior.

At each split, each child receives one arc from its sibling and one from the exterior of the parent.
This proves the claim.

**Failed step.** Some auxiliary graphs have no distribution of walks with mean use at most `2/3` on each arc.
The [price obstruction](LadderPrices.md) has 134 vertices. Its minimum walk cost exceeds the proposed budget.

Such a distribution on every graph would give a common mean bound `(4/3)x` on this class of real subtour points.
If three walks suffice with equal weights, `3q` walks suffice on grid `q`.
The graph question can be stronger. The auxiliary graph can have a cut of size three.
In that case half of its edge table violates the subtour constraint.

## Two new vertices force exact use

For a graph in this class, replace each arc `u→v` by

```
u → s ↔ t ↔ v
```

The new graph is still in the class.
Split `v` to give `s` the arc from `u`. Let `v` keep all old outgoing arcs.
Split `v` again to give `t` the incoming arc from `s` and the outgoing arc to `s`.
Keep the other arcs at `v`.
Use new vertices for each replacement.

Let a distribution of walks on the new graph have mean use at most `2/3` on each arc.
The cuts of `{s}` and `{s,t}` have three arcs each.
Each walk crosses each cut a positive even number of times. The mean is at most two.
Consequently each walk of positive probability crosses each cut twice, and each arc in those cuts has mean `2/3`.

Let `a` be the count on `u→s`.
Each parallel pair has count `2−a`.
The value `a=2` would isolate `t`.
Thus `a` is zero or one.

- When `a=1`, replace the path by the initial edge.
- When `a=0`, remove the part attached only to `v`. This removes two incidences at `v`.

This preserves connectivity and even degree on the initial vertices.
It gives a law of connected even spanning **subgraphs** with exact marginal `2/3` on each initial arc.
Each member uses an individual arc at most one time.

Conversely, expand such a law.
For a selected arc use one copy of each step. Give each parallel copy the same probability.
For an omitted arc take the two copies on each parallel pair.
Each parallel copy has mean `(2/3)(1/2)+1/3=2/3`.
For three equal rows, give the two rows that use an arc different copies at each parallel pair.

Thus the universal question is equivalent to the exact subgraph question on the same class.
The argument for necessity uses a larger graph.
The equivalence also holds for three equal rows.
A restriction on the use of an initial pair survives in the projection.
Its two arcs start the two replacement paths.

## How often must a central pair be missing?

Use three paths `A,B,C` of equal length `L ≥ 2`, with two parallel edges at each step.
Connect the top ends by a triangle. Connect the bottom ends by a second triangle.
Use one edge on each triangle side.

This graph belongs to the auxiliary class.
Use opposite cyclic orders for the two triangles. Give the two edges of each step opposite directions.
Start with the two directed triangles on the same three vertices.

To extend a path, split its bottom vertex.
Move the incoming and outgoing bottom contacts to the new vertex. Keep the other arcs at the initial vertex.

Replace all arcs by the paths of the preceding section.
The resulting graph has `15(L+1)` vertices.
A walk covers the center if it uses a member of each of the three initial central pairs.
Test use at the first edge of each replacement path.

**Sharp probability.** Require mean use at most `2/3` on each arc. The maximum probability of a walk that covers the center is

```
3/(L+1).
```

**Three walks.** For a list of three equal rows this probability is **zero**.
In fact, projection gives the [exact counts on the prism](ProofAttempts.md#exact-counts-can-force-a-missing-pair).
Those counts force each row to omit a different central pair.
A list of three exists by expansion of the exact prism list.

At `L=2` this gives a graph on 45 vertices.
A distribution exists in which all walks cover the center. In a list of three, none do.
Even for distributions with no bound on the list length, the maximum tends to zero as `L` increases.

### Upper bound

Project to the three paths.
In one projected walk let `m` count uses of triangle edges and let `t` count uses of path edges.
The exact marginals give `E[m]=4` and `E[t]=4L`.
A path has an odd count at all its steps or an even count at all its steps.
The top triangle forces zero or two odd paths.

With two odd paths, each triangle uses the edge between those paths or the two edges through the even path.
The first choice on the two triangles would disconnect the even path.
With no odd paths, each triangle is complete or empty.
Two empty triangles would disconnect the paths.

| `m` | Covers the center | Minimum `t` | Reason |
| ---: | :---: | ---: | --- |
| 3 | Yes | `4L` | One triangle makes no contact at one end of the even path, or one triangle is empty. Each path must be complete. |
| 4 | No | `4L−2` | Each triangle uses two edges through the even path. That path can omit at most one step. |
| 6 | Yes | `6L−4` | All paths are even. One or more paths connect the triangles. Each of the other two can omit at most one step. |

Two gaps on the same path would isolate a city between them.

Let `a` be the probability of `m=6`.
The mean of `m` forces probability `2a` for `m=3`.
Thus

```
4L = E[t] ≥ 2a·4L + (1−3a)(4L−2) + a(6L−4)
          = 4L−2 + 2(L+1)a.
```

It follows that `a ≤ 1/(L+1)`.
The probability of a walk that covers the center is `3a`.

### Equality

Use the three rows of the table with probabilities `2/(L+1)`, `(L−2)/(L+1)` and `1/(L+1)`.

- For `m=3`, select one even path. Use the two edges through it at one triangle and the single opposite edge at the other.
  Use all steps.
- For `m=4`, select one even path. Use the two triangle edges through it on each side.
  Omit one step of the even path.
- For `m=6`, use three even paths. Select one complete path. Use the two triangles. Omit one step on each other path.

Use two copies of each present step on even paths. Use one copy on odd paths.
Use uniform choices for the paths, the two different sides and the gap positions.
Give the two parallel copies equal probability for each single use.
Each walk is connected, even and spanning.

The mean counts are four on the six triangle edges and `4L` on the `6L` path edges.
The choices give equal means in each set, also at the first and last steps.
Thus each individual edge has mean `2/3`.
Expansion gives the required distribution on the larger graph.

## Why two local color rules fail

For three subgraphs with the exact counts, label each arc by the row that omits it.
Write the three labels as the nonzero two-bit numbers `1,2,3`.
At each vertex the three label counts must have the same parity.
This is equivalent to zero exclusive-or of the incident labels.
For connectivity, each graph after deletion of one label must stay connected.

**Keep the initial labels at each split.**
Give the three central pairs three different labels, with a common label on each pair.
The complements are connected and even.
Split a vertex. Give each child the two arcs to one of its two neighbors.

The new graph is a cycle of length four with two parallel edges on each side.
The two new arcs must have a common label for parity.
Deletion of that label removes two sides and disconnects the graph.
A new choice works. Give the clockwise arcs label `1` and the other arcs label `2`.

**Require different labels on the two incoming arcs at each stage.**
This restriction can prevent all solutions, even with a free choice at the center.
The table gives the resulting graph.

Start on `0,1,2`. For each new vertex split the vertex in the middle column.
Keep the initial name on the other child.
For an earlier arc, identify each new vertex with its parent in reverse order.

| New vertex | Parent | Arcs in order |
| --- | --- | --- |
| Center | — | `3→1,3→2,1→3,1→2,2→5,2→1` |
| 3 | 0 | `3→4,7→3` |
| 4 | 0 | `6→7,5→6` |
| 5 | 0 | `5→0,0→5` |
| 6 | 4 | `6→4,4→6` |
| 7 | 0 | `7→0,0→7` |

Normalize the first label to 1.
Each center vertex has the same two distinct labels on its incoming and outgoing arcs by parity.
The four possible strings on the first six arcs are `121323`, `122112`, `131232` and `133113`.

At a split, the two inherited incoming labels `s,t` differ.
The two new incoming labels `i,j` must satisfy `i≠s`, `j≠t`.
Their exclusive-or must equal that of the inherited edges at one child.
The four possible ordered pairs give four distinct values. Thus each extension is unique.

| First six labels | All labels | Common label on the cut of `{0,5}` |
| --- | --- | --- |
| `121323` | `1213231332112322` | 2 |
| `122112` | `1221122331221311` | 1 |
| `131232` | `1312321223113233` | 3 |
| `133113` | `1331133221331211` | 1 |

In each example one row omits all edges of that cut.
Without the extra restriction, `1312321232322323` has even connected complements.
Check parity at each vertex and connectivity after deletion of each of the three labels.

The counterexamples rule out the two choices of local data.
The [ladder proof](LadderPrices.md) excludes both a law and three rows on the full class.
The question for real subtour points with a binary tree of tight cuts remains open.

## Three walks on the half-integral point itself

Use a trivalent tree as [above](#from-a-real-point-to-a-graph) with a **half-integral** point `x`.
Use the contacts of the point directly.

The total edge counts of three connected even spanning walks are **exactly** `4x`.
They can use two copies of the same edge in a walk.
Each walk connects the leaves below each node by edges below that node.
The root is the selected center.
The [cycle cut result of Jin, Klein and Williamson](https://arxiv.org/abs/2211.04639) also gives the metric bound.

### Label the contacts

Use the copies of `2x` as individual contacts. At the center take one group for each pair of branches.
At each other internal node use one group between its two children.
Each group has two contacts.

Use two-bit labels `0,1,2,3`. Addition means exclusive-or, written `⊕`.
The labels in a group must differ. The sum of labels at a city must be zero.

At the center give the three groups pairs of labels `d,d⊕1`.
Each `d` is a separate choice.
The four contacts of each branch have sum zero.
If the branch has two children, its contacts divide into two at each child.
Indeed, each child has four contacts on its cut, two of them to its sibling.

The two inherited contacts at a child must have a nonzero sum.
Their sums agree because the sum on all four is zero.
If the two contacts come from one group, their sum is one.
For contacts from different groups, fix the labels in the first group.
The rule then excludes one value of `d` in the second group.

Process the three groups in order. Each group meets two branches and excludes at most two of the four choices.

Move away from the center.
At a split let `h` be the common nonzero sum on the two inherited contacts of each child.
Give the group between the children labels `d,d⊕h`.
This makes the total at each child zero.

If a child has two children, examine the two contacts that one grandchild inherits.

- Two old contacts have sum `h`. The same holds for two new contacts.
- For one old and one new contact, exactly one value of `d` gives sum zero.

The two grandchildren have the same sum.
Thus each of the two children excludes at most one value. Select one of the permitted values and continue.
At the leaves the label sums are zero.

### Read the walks

For a label `i≠0`, put the contact in the two rows other than `i`.
If a contact has label zero, put two copies of it in the row omitted by its partner.
Each row then meets each group.
Induction from the leaves gives a connection within each branch.
The three central groups connect the branches.

At a city let `nᵢ` count the contacts of nonzero label `i`.
Zero label sum gives the same parity for `n₁,n₂,n₃`.
A row has degree equal to the sum of two of these counts plus an even number.
Thus all degrees are even. Each contact has two uses across the rows.

The proof needs the two contacts at each child.
An integer check covered 216 possible divisions at the center and 1,728 local split cases.
Each case had a permitted choice.

### A limit of convexity

Use the four pairs `12,34,56,78`. Put the first two pairs on one side of the middle cut.
Put the other two on the other side.
Between these sides use the tree edge that joins the two branch nodes.
Use these positive weights.

| Edges | Weight |
| --- | ---: |
| `12,34,56,78` | 1 |
| `13,47,68` | `2/3` |
| `15,35,57,24,26,28` | `1/3` |

The degrees and tree cut weights are two.
The 254 nonempty proper sets have minimum cut weight two by direct enumeration.

In a convex decomposition into subtour points each positive term must keep all zeros and tight cuts.
Each pair edge then has weight one.
Put `s=x(15)=x(35)` by the degrees at 1 and 3.
The degree equations give `x(13)=1−s`, `x(57)=1−2s`, `x(47)=2s` and `x(24)=1−2s`.
The middle cut gives `x(13)+x(24)=1`, so `s=1/3`.

No half-integral term is possible.
The [ordered-chain construction](Spine.md) applies to the four pairs in the given order.
The obstruction applies to a convex decomposition of the point.
For real weights even two proposed [tests on the inherited labels](ProofAttempts.md#why-the-inherited-labels-can-block-the-next-split) fail.
