# A midpoint for every simple quartic support

[Proof guide](README.md) · [Proof attempts](ProofAttempts.md)

## Statement and limits

The full proof below is a written argument. Only some steps have a Lean proof.

Use a symmetric nonnegative table on three or more cities. The diagonal is zero.
A subtour point has degree two at each city and weight two or more across each nonempty proper cut.

For a half-integral point, double the weights. This gives a loopless quartic multigraph `G` with minimum cut four.
An edge of weight one gives two parallel copies. A fractional edge gives one copy.

**Midpoint theorem.** Let `S` be a proper shore of `G` with these properties.

- The cut of `S` has size four.
- The shore contains two or more vertices.
- No pair in `S` has two parallel edges.

Then the point is the mean of two distinct feasible half-integral points.
Each point has fewer fractional edges. All changes are internal to `S`.

This applies to each simple quartic graph of minimum cut four.
Use the complement of one vertex as `S`.

**Consequence.** Use a fixed metric and a half-integral subtour point.
Let the minimum tour price be more than four thirds of the price of this point.
If the theorem applies, keep a member of the pair of minimum price.

Its price is at most the previous price. The minimum tour price stays the same.
Iteration ends because the number of fractional edges strictly decreases.

Let the number of fractional edges be minimal for a half-integral counterexample.
Each proper tight shore of size two or more must contain a unit edge.
This includes each side of each proper tight cut with two or more vertices on each side.
It also requires a unit edge away from each vertex.
The number of disjoint shores of this type is a lower bound on the number of unit edges.

**Scope.** The argument gives a reduction of the support. It gives no tour bound for the remaining points with unit edges.
[Three unit edges](ProofAttempts.md#three-unit-edges-suffice-for-arbitrarily-large-extreme-points) permit extreme points of unbounded order.

Some optimum tours can omit a unit edge.
The two terms of the midpoint need not be vertices of the subtour polytope.

## The local change

An atom here is a quartic graph in which each cut with two or more vertices on each side has size six or more.
The cut of a single vertex has size four. Use simple graphs.

**Rooted statement.** In an atom with a specified vertex `r`, an even closed trail exists that avoids `r`.
Use the signs `+1` and `−1` in alternation along the trail. Add the signs to the edge multiplicities or subtract them.

Each choice preserves all degrees. Each cut retains four or more edges.
The bound of six on larger cuts is only an input condition.

The trail is a simple even cycle or two odd cycles that meet only at one vertex.
For two odd cycles, traverse one cycle and then the other.
At the common vertex one cycle has two positive edges and the other has two negative edges.

Each changed edge has multiplicity zero or two. All cut sizes stay even by the degree equations.
The decrease in a cut is at most half the trail length.
Thus a trail of length four or six suffices, since a loss of three or less must be even.

For the remaining argument let all such short trails contain `r`.
Then two triangles away from `r` cannot meet at a vertex.
If they have a common edge, their four other edges give a four-cycle.

## Select a cycle decomposition

Partition the edges of the atom into simple cycles. This is possible because all degrees are even.
Each vertex belongs to two distinct cycles.
Use these criteria in order. Each criterion preserves the preceding optima.

1. Maximize the number of cycles.
2. Maximize the number of even cycles.
3. Minimize the number of triangles that avoid `r`.
4. Minimize the sum of the component counts of `B − i` over all vertices `i` of `B`.

Here `B` is the simple intersection graph of the cycles.
Two cycles are adjacent if they meet. The graph `B` is connected.

Two cycles have at most two contacts. For a contradiction, let them have `k ≥ 3` contacts.
Compress each arc between consecutive contacts into one edge.
The multigraph on these contacts has `2k` edges and degree four.
After deletion of one contact it has `2k−4 ≥ k−1` edges on `k−1` vertices.

Thus it contains a cycle. Parallel edges can give a cycle of length two.

Remove this cycle from the compressed graph. The remainder is even and has degree four at the deleted contact.
Thus it has two or more cycles. Expansion increases the number of cycles, a contradiction.

Two odd cycles have at most one contact. At two contacts, each odd cycle gives one even arc and one odd arc.
Connect arcs of equal parity to get two even cycles.

A triangle away from `r` has at most one contact with each other cycle.
At two contacts the other cycle must be even. Its two arcs each have length two or more by simplicity.
An arc of length two must contain `r`, or it gives a four-cycle with the longer triangle arc.

Connect the arcs in pairs across the two cycles. One new cycle is even, the other odd.
A new triangle must contain `r`. This contradicts the third criterion.

Mark the two adjacent vertices of `B` that represent cycles through `r`.
These are the protected vertices.
Each remaining vertex of `B` has three or more distinct neighbors.
For triangles this follows from the previous paragraph. Other cycles have length five or more and at most two contacts with each neighbor.

If all cycles were protected, each vertex would be a contact of the same pair of cycles.
The graph has five or more vertices. The pair has at most two contacts.

## Select one cycle or two adjacent cycles

Reduce `B` to a 3-connected graph `L` with a protected clique of at most two vertices.
At each stage use these properties.

- One or more vertices have no mark. Neither of the two initial protected vertices can become unprotected.
- Each unprotected vertex retains all its initial neighbors and gains none.
- The only possible added edge joins the two protected vertices.
  A path in `B` represents that edge. Its internal vertices do not belong to the current graph.

If a separator of size one or two exists, select one of minimum size. Let `Z` denote this separator.
Each component after deletion of `Z` attaches to all members of `Z`.
The previous protected clique meets at most one component. Keep a different component and `Z`.
Make `Z` a clique and protect it in the next graph.

If necessary, a path through a discarded component supplies the new clique edge.
Replace the previous clique edge on this path by its representative path.
This gives the three properties again. The order decreases at each step.
Use `F` for the last protected clique.
The graph `L` has four or more vertices by the degree bound at an unprotected vertex.

If a vertex of `L ∖ F` represents an even cycle, select that cycle.
If all such cycles are odd, select adjacent unprotected vertices `C,D`.
Require that `L−C−D` stays connected after deletion of one more vertex.

For order four, `L` is complete. Each unprotected pair works.
For order five, the missing edges are a matching. Extend the protected clique to an edge if necessary.

From the other three vertices, select two that meet all missing edges and are adjacent.
If an edge between those three is absent, select one of its ends and the third vertex.
If those three form a triangle, select all ends there of missing edges and complete the pair. Contraction gives a complete graph of order four.

For larger order, apply the theorem of Ota and Saito on contractible edges.
Two vertices cannot meet all contractible edges of a 3-connected graph of order six or more.
See [Saito, Covering contractible edges in 3-connected graphs I](https://doi.org/10.1002/jgt.3190140603).
A [survey of the result](https://ediss.sub.uni-hamburg.de/bitstream/ediss/7445/1/Dissertation.pdf#page=25) gives the order restriction explicitly.
Contraction of the selected edge preserves 3-connectivity. Delete the contracted vertex and one more vertex.

For a pair, `C` and `D` are odd cycles with one common vertex `v`. Their union gives the proposed trail.
For a single selection the even cycle gives the trail.

## What a bad cut can split

Let one sign choice fail. Color the vertices by the two sides of a cut that violates the bound.
The new size of this cut is zero or two. The initial cut has size six or more because all degrees stay four.

All unselected cycles together contribute at most two crossings. Each contributes an even number.
Thus at most one unselected cycle `E` has vertices of different colors.

On the other unselected cycles the color is constant. Adjacent constant cycles have the same color.
Use these colors at the neighbors of the selected cycles.

- If `E` is in `L`, remove it together with the selected vertices from `L`.
  The remainder is connected. A representative path for a clique edge avoids all removed vertices.
- If there is no `E`, the same argument works with only the selected vertices removed.
- If `E` is not in `L`, a representative path might use it.
  Delete the possible added edge and the selected vertices.
  Before this edge deletion the remaining graph has no cut vertex.
  When it has three or more vertices, deletion of one edge preserves connectivity.

The last argument has one exception. The graph `L` can have order four with two selected cycles.
Its other two vertices can have opposite colors if only a new clique edge joins them.
The next paragraph treats this exception.

In all other cases the neighbors in question have one common color.
Use zero for this color and one for the opposite color.

### The four-vertex exception

Let `X` have two contacts with each of `C,D`.
The contacts with `C` and `D` must alternate along `X`.
In the cyclic order of these four contacts, suppose the two contacts with `C` are consecutive.
Then the contacts with `D` are consecutive.

Connect the arc between the two consecutive `C` contacts to the arc of `C` that avoids `v`.
Use the same rule for `D`.

The other two arcs of `X` each close a cycle through `v`.
This would replace three cycles by four.

Let `X,Y` be the two constant cycles of opposite colors in the exception.
Each selected cycle meets `v` and has all its other vertices on `X,Y`.
It has length three or five. The split cycle `E` is external to `L`. It supplies two crossings. Thus no doubled edge crosses.

If one of the two cycles is a triangle, the two contacts have opposite colors.
The doubled edges connect those contacts directly or connect each to `v`. This is impossible.

Thus each selected cycle has two contacts with each of `X,Y`.
Use `X` for the cycle with the color of `v`.
Let the two edges at `v` disappear on `C` and double on `D`.
The four contacts in order after `v` on `C` have labels `XXYY`, up to reversal.
On `D` they have labels `XYYX`.

Write `0` for `v`. Compress each arc of `X,Y` between consecutive contacts.
These orders represent the four cycles. Reversal or a cyclic shift gives the same cycle.

```text
C = (0,1,2,3,4)     D = (0,5,7,8,6)
X = (1,5,2,6)       Y = (3,7,4,8)
```

The contact orders on `X,Y` follow from alternation.
The same edges partition into five cycles.

```text
(3,7,8)   (0,1,6)   (1,2,5)   (0,4,7,5)   (2,3,4,8,6)
```

Expansion gives a contradiction to the maximum number of cycles.
The opposite colors exclude all intersections of `X` with `Y`.

### The minority contacts

With one selected cycle, only its contacts with `E` can have color one.
There are at most two. If `E` does not exist, no changed edge crosses.
If `E` exists, it supplies two crossings. Thus no doubled edge can cross.

At most two deleted edges can cross because they are a matching on the cycle.
This cannot reduce a cut of size six or more to two.

This argument needs only the common color on the other neighbors and the bound of two contacts with each other cycle.
It will also apply to a different even cycle below.

Next select two cycles.
If no cycle splits, only `v` can have color one on the selected cycles.
Then no cut size changes, since two edges at `v` double and two disappear.
Thus there is a split cycle `E` with exactly two crossings. No doubled edge crosses.

Let `D` have the two doubled edges at `v`. Let `C` have the two deleted edges there.
Write `U` for the vertices of color one on the selected cycles.
Apart from `v`, each such vertex is a contact with `E`.

On `C`, doubled edges pair all contacts of color one.
On `D`, the number of these contacts is also even.
The two neighbors of `v` have its color, and the other vertices occur in doubled pairs.
Thus each selected cycle has zero or two contacts of color one.

Four or more deleted edges must cross. Each member of `U` can supply only one, with a limit of two at `v`.
Thus `U` has two or four contacts with `E`.
A selected cycle with two such contacts has length five or more, since a triangle away from `r` has no double contact.
The cycle `E` is even, since two odd cycles cannot have two contacts.

## The split cycle cannot hide another component

A complete cycle away from the selected pair can also have color one.
The fourth criterion in the choice of decomposition excludes this possibility.

All neighbors of `C,D` other than the pair and `E` lie in one component of `B−{C,D,E}`.
The cycle `E` meets a selected cycle. Thus it belongs to `L`.
The choice of the pair gives connectivity after these three deletions.
Use `M` for the component with the other neighbors. Its cycles have color zero.

Each other component attaches only to `E`. Its cycles have one common color.
Let one such component have color one.
Cut `E` into open arcs at the two or four contacts in `U`.

Some component of color one has contacts in two different open arcs.
If this fails, select an open arc with a contact of color one.
Use the union of all vertices of the cycles in the components of color one attached in that open arc.
The union meets no selected cycle. Its cut consists entirely of edges of `E`.

In this open arc, the union contains all vertices of color one and no others.
There are at most two intervals of such vertices since `E` changes color only twice.
Thus the cut has at most four edges. Each side contains a cycle, a contradiction.

Select such a component `Q`.
There is a selected cycle `T` with two contacts in `U` such that `Q` meets the two open arcs between them on `E`.
For four contacts this follows from the alternating order proved above.
For two contacts it follows directly.

**Repartition.** Cut each of `T,E` at their two contacts.
Connect each arc of `T` to one arc of `E`. This gives two simple cycles with the same two contacts.
The new cycles have different parities.

Each arc of `E` has length two or more since it meets `Q`.
With four contacts, each such arc also meets the other selected cycle. Thus its length is three or more.

With two contacts, four deleted crossings force `v` to have color one.
Thus `T = D` and its two contacts are the neighbors of `v` on `D`.
One arc on `D` has length two. The other has length three or more.
No new triangle occurs.

**Count the components.** Use the components after deletion of `T,E` in `B`.
They stay fixed when the two cycles are replaced.
Let `b` count those adjacent to each of the two cycles.
For the component count `c`, this gives

```text
c(B−T) + c(B−E) = 2 + c(B−{T,E}) − b.
```

Deletion of a cycle other than these two gives the same component count as before.
In that test the two cycles are adjacent, with the same combined set of neighbors.

Before the change, only the component with the other selected cycle can contribute to `b`.
It remains adjacent to the two new cycles.

- With four contacts, the other selected cycle meets each arc of `E` by alternation.
- With two contacts, one arc of `D` meets `C` at `v`. The other has internal vertices on cycles of `M`.
  The cycle `C` also meets that component. Without this contact it would have at most three vertices and two contacts with `E`.

The change adds `Q` to the count `b`.
This strictly decreases the sum of the component counts, a contradiction.
Thus the side of color one is `U`.

## The last small cut

The side `U` avoids `r`. Let `s = |U|`. Thus `s ≤ 5`.
The initial cut has two edges of `E` and at most `s+1` deleted edges.
Its size is six or more. Thus `s ≥ 3`.

The degree sum gives `≥ (3s−3)/2` internal edges.

For `s = 4` this gives five or more internal edges. For `s = 5` it gives six or more.
For each size there is a four-cycle or two triangles with a common vertex.
Indeed, some vertex has three or more neighbors.
If the degree is four, two edges between the neighbors give a four-cycle or two triangles.

If the maximum degree is three, two edges between its three neighbors give a four-cycle.
The possible fifth vertex can meet at most one of the three neighbors without a four-cycle.
This leaves at most five edges on five vertices or four edges on four.
Each short trail contradicts the assumption.

Thus `s = 3`. The three vertices induce a triangle.
There must be two deleted crossings at `v`. Thus the triangle contains `v` and its two neighbors `a,b` on `D`.

The edge `ab` is on `E`. Indeed, `D` has length five or more. The two other edges at each contact are on `E`.

Replace `a,v,b` on `D` by `a,b`. Replace `a,b` on `E` by `a,v,b`.
The shorter cycle is even and avoids `r`.
Each other cycle has at most two contacts with it.
After deletion of the shorter cycle, each pair of adjacent cycles other than `D` stays adjacent.
The only new contact needed is the contact between `C` and the longer cycle at `v`.

The shorter cycle works by the single-cycle argument.
The graph `L−D` is 2-connected. Thus deletion of one more vertex or edge preserves connectivity.
All neighbors of the shorter cycle met `D`.
This proves the rooted statement.

## Passage to a tight shore

Select an inclusion-minimal tight shore `A ⊆ S` of size two or more.
If `k = |A|`, the induced subgraph has `2k−2` edges. Simplicity in `S` gives `k ≥ 4`.
Contract the other side to one vertex `r`. Discard its loops.

This quartic graph is an atom.
A nontrivial cut with two or more vertices on each side has a side strictly in `A`.
Its size is even and cannot be four by minimality.
Parallel edges would give a cut of size at most four around their two ends. Thus the atom is simple.

Apply the rooted statement. It changes no edge at `r`.
For each result use the same exterior and the same four attachments.
Cuts in one side retain four or more edges.
For a cut that splits the two sides, use `P` for its intersection with `A`.
Use `R` for its exterior intersection.

In the lifted graph use the cuts of `P` and `A ∖ P`. For the exterior, use the cuts of `R` and `Aᶜ ∖ R`.
Each has size four or more. The two cuts in `A` count each attachment one time and each internal crossing two times.

Thus there are two or more internal crossings. The same argument gives two or more exterior crossings.
Together they give the required four.

Divide the new multiplicities by two. Each changed edge is integral in each result.
All unchanged edges keep their original value. The two points have the required mean.
