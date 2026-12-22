# A midpoint on a tight shore without unit edges

[Proof guide](README.md) · [Proof attempts](ProofAttempts.md)

## Statement and limits

[ShoreLift](CycleMidpoint/ShoreLift.lean) proves the local theorem in Lean.
[Dyadic](CycleMidpoint/Dyadic.lean) proves the uniform decomposition and the consequence for four thirds.

Use a symmetric nonnegative table on three or more cities. The diagonal is zero.
A subtour point has degree two at each city and weight two or more across each nonempty proper cut.

For a half-integral point, double the weights. This gives a loopless quartic multigraph `G` with minimum cut four.
An edge of weight one gives two parallel copies. A fractional edge gives one copy.

**Midpoint theorem.** Let `S` be a proper shore of `G` with these properties.

- The cut of `S` has size four.
- The shore contains two or more vertices.
- No pair in `S` has two parallel edges.

Then the point is the mean of two distinct feasible half-integral points.
Each split removes four or more undirected fractional edges from each point. All changes are internal to `S`.

This applies to each simple quartic graph of minimum cut four.
Select one vertex. Use its complement as `S`. The split keeps all its incident edges fixed.

**Uniform decomposition.** Select a region `D` of cities. For `h` undirected fractional edges, use `m = ⌊h/4⌋`.
The initial point is the mean of `2ᵐ` feasible half-integral points, with repetitions allowed.

- Each member keeps each edge with one or two ends in the complement of `D`.
- In each member, each nonsingleton proper tight shore contained in `D` has an internal unit edge.
- The number of binary choices along a branch is at most `⌊n/2⌋` on `n` cities.

**Consequence for four thirds.** Use all cities for `D`. Keep a member of minimum price for the specified cost.
This cannot increase the price of the subtour point. All tour prices stay fixed.

The selected member remains optimal for each objective that the initial point minimizes.
The initial zero edges stay zero, and the initial tight cuts stay tight.
New zero edges and new tight cuts are possible.

Thus a half-integral violation of four thirds implies one on the same cities with a unit edge in each nonsingleton proper tight shore.
This applies to each side of each tight cut with two or more cities on each side.
It also requires a unit edge away from each vertex.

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

The proof uses a simple even cycle or two odd cycles with one common vertex.
[Atomic](CycleMidpoint/Atomic.lean) gives the two signed edge sets and bounds each change on each cut.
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
4. Minimize the sum of the label counts of the cycles.

The [label count](CycleMidpoint/LabelCount.lean) of a cycle `T` counts the binary vertex labels constant along each edge of `G−T`.
This number depends only on `G` and the edges of `T`. Each constant label qualifies.

Let `B` be the simple intersection graph of the cycles.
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

- One or more vertices have no mark. Each initial protected vertex that remains keeps its protection.
- Each unprotected vertex retains all its initial neighbors and gains none.
- The only possible added edge connects the two protected vertices.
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
The graph `L−C−D` must stay connected after deletion of one more vertex.

For order four, `L` is complete. Each unprotected pair works.

For order five or more, [FixedEdge](CycleMidpoint/FixedEdge.lean) proves the required contractible-edge theorem.
Extend the protected clique to an edge. A disjoint contractible edge exists.
Delete the contracted vertex and one more vertex. The remaining graph is connected.

A related result applies to general pairs of vertices at order six or more.
See [Saito, Covering contractible edges in 3-connected graphs I](https://doi.org/10.1002/jgt.3190140603).
For order five, the two protected vertices must be adjacent.
The [counterexample](ProofAttempts.md#why-the-protected-pair-must-be-adjacent-at-order-five) explains this restriction.

[GlobalSelection](CycleMidpoint/GlobalSelection.lean) gives the choice in the initial graph.
[StableTransfer](CycleMidpoint/StableTransfer.lean) also applies when a path replaces an added clique edge.

For a pair, `C` and `D` are odd cycles with one common vertex `v`. Their union gives the proposed trail.
For a single selection the even cycle gives the trail.

## What a bad cut can split

Let one sign choice fail. Color the vertices by the two sides of a cut below the bound.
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
Its other two vertices can have opposite colors if only a new clique edge connects them.
The next paragraph treats this exception.

In all other cases the neighbors in question have one common color.
Use zero for this color and one for the opposite color.

### The four-vertex exception

Let `X,Y` be the two constant cycles of opposite colors.
They have no common vertex. Each selected cycle meets each of them. They cover all selected vertices except `v`.

The split cycle `E` supplies the two crossings in the new cut. Thus no doubled edge crosses.
Name the selected cycle with the two deleted edges at `v` as `C`. The other cycle is `D`.
The doubled edges of `C` pair all its other vertices by color.

One edge connects two contacts with `X`. A second edge connects two contacts with `Y`.

Repartition `C,X` at their two contacts. Keep the long arc of `C` and an arc of `X` that meets `D`.
The result contains `v` and the edge between the two contacts with `Y`. It has two contacts with `D`.

Repeat with `Y`, again with an arc that meets `D`.
The initial contacts with `D` remain and a third contact occurs. The number of cycles did not change.
This contradicts the contact bound. See [Contacts](CycleMidpoint/Contacts.lean), `Maximum.no_two_edges`.

### The minority contacts

With one selected cycle, only its contacts with `E` can have color one.
There are at most two. If `E` does not exist, no changed edge crosses.
If `E` exists, it supplies two crossings. Thus no doubled edge can cross.

At most two deleted edges can cross because they are a matching on the cycle.
This cannot reduce a cut of size six or more to two.

This argument also applies to the chord construction below.

Next select two cycles.
If no cycle splits, only `v` can have color one on the selected cycles.
Then no cut size changes, since two edges at `v` double and two disappear.
Thus there is a split cycle `E` with two crossings. No doubled edge crosses.

Let `D` have the two doubled edges at `v`. Let `C` have the two deleted edges there.
Write `U` for the vertices of color one on the selected cycles.
Apart from `v`, each such vertex is a contact with `E`.

On `C`, doubled edges pair all contacts of color one.
On `D`, the number of these contacts is also even.
The two neighbors of `v` have its color, and the other vertices occur in doubled pairs.
Thus each selected cycle has zero or two contacts of color one.

Four or more deleted edges must cross. Each member of `U` can supply only one, with a limit of two at `v`.
Thus `U` has two or four contacts with `E`.
With two contacts, `v` must have color one to supply two deleted crossings.
The two neighbors of `v` on `D` then have color one. Thus the two contacts are on `D`.

A selected cycle with two such contacts has length five or more, since a triangle away from `r` has no double contact.
The cycle `E` is even, since two odd cycles cannot have two contacts.

## The split cycle cannot hide another component

A complete cycle away from the selected pair can also have color one.
The fourth criterion in the choice of decomposition excludes this possibility.

Use `S` for the full side of color one. Put `R = V(C) ∪ V(D)`, `U = R ∩ S` and `Z = S ∖ R`.
Suppose `Z` has a vertex.
Only edges of `E` can leave `Z`.
All other unchanged cycles have constant color. A vertex of `U` belongs only to selected cycles or to `E`.

The cut of `Z` has size six or more. A singleton would need four edges on `E`, but it has only two.
The other side contains the selected cycles.

**Arcs of the split cycle.** With four contacts, the two pairs alternate along `E`.
If they do not alternate, one arc between the contacts with `C` contains the two contacts with `D`.
Connect this arc to the arc on `C` through `v`. Connect the other two arcs.
The number of cycles stays fixed, but one meets `D` three times.

Select a cycle `T` from `C,D` with two contacts in `U`.
The choice can make each open arc of `E` between these contacts meet `Z`.

For a contradiction, suppose that each candidate has an arc on `E` free of `Z`.
Then at most one edge from each contact goes to `Z`.
With four contacts, such an arc contains an internal contact with the other selected cycle.
At this contact no edge goes to `Z`.

Thus at most three edges connect the contacts to `Z`.
At most two more leave `S` on `E`.
This gives at most five edges across the cut of `Z`, a contradiction.
See [Hidden](CycleMidpoint/Hidden.lean), `hidden_arc`.

**Repartition.** Cut `T,E` at the two contacts. Connect the arcs in opposite pairs.
The two new cycles have different parities. Each has length four or more.

- With four contacts, each arc of `E` contains a vertex of `Z` and a contact with the other selected cycle.
- With two contacts, `T = D`. The two arcs on `D` have length two or more.
  One goes through `v`. The other has length three or more.
  Each arc of `E` also has length two or more.

The first three criteria keep the same values.

**Count labels.** Name the new cycles `A,A′`. Let a binary vertex label be constant along each edge of `G−A`.
It is constant on `A′`, on the untouched selected cycle and on all cycles other than `C,D,E` from the initial partition.

All neighbors of `C,D` other than the pair and `E` have one common label.
Indeed, `E` meets the pair and thus belongs to `L`.
The choice of the pair gives connectivity after the three deletions.

The untouched selected cycle has a neighbor other than `T,E`. Thus the common label applies to this full cycle and to `v`.
Each vertex on `T` other than the two contacts also has this label.
The cycle `A′` contains the two contacts and a third vertex of `R`.

- With four contacts, its arc of `E` meets the untouched cycle.
- With two contacts, its arc of `T` has an interior vertex.

Thus the two contacts have the common label. The label is constant on `T`, hence on each edge of `G−E`.
It also agrees at `v` and a fixed vertex of `Z` on the arc in `A′`.

Half the labels constant on edges of `G−E` have this agreement.
Reverse the labels on `Z`. This preserves constancy and reverses agreement.

Thus the label count of `A` is at most half that of `E`. The same bound holds for `A′`.
The initial count of `T` was positive. The counts of all untouched cycles stay fixed.

This contradicts the fourth criterion. Hence `S = U`.
See [CrossingArcs](CycleMidpoint/CrossingArcs.lean) and [SwitchedScore](CycleMidpoint/SwitchedScore.lean).

## The last small cut

The side `U` avoids `r`. With four contacts it has size `s = 4` or `s = 5`.
Its cut consists of two edges of `E` and at most `s+1` deleted edges.
The degree sum gives `(3s−3)/2` or more internal edges, strictly more than `s`.

Select `s+1` internal edges. There is a cycle since there are more edges than vertices.
Remove one edge of the cycle. The remaining `s` edges contain a cycle.
If a cycle has even length, use it. If the two lengths are odd, use the symmetric difference.

This gives a nonempty subgraph with even degrees and an even number of edges, at most six.
If this subgraph is not one cycle, it has two edge-disjoint triangles.
On at most five vertices they must have a common vertex. Each possibility gives a short change.
See [DenseSet](CycleMidpoint/DenseSet.lean).

With two contacts, `U` consists of `v` and its neighbors `a,b` on `D`.
The edge `ab` belongs to `E`, since these two vertices are its only vertices of color one and it has two crossings.

The chord `ab` and the odd arc of `D` give a simple even cycle.
Use the one-cycle argument with `D` as the selected cycle.
The chord is the only new edge. Thus at most three initial crossings occur on edges of `G−D`.
That count is even, hence at most two.

All vertices of the new cycle belong to `D`. At most two have the minority color.
The deleted edges are a matching. They contribute at most two crossings, but four are necessary.
See [Single](CycleMidpoint/Single.lean) and [PairChange](CycleMidpoint/PairChange.lean).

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
All unchanged edges keep their initial value. The two points have the required mean.

## Number of binary choices

In a proper split, the two members keep the initial zeros and units. This follows from their mean and the bounds zero and one.
The changed edges, and only those edges, go from one half to zero or one.

Compare the two members. At a vertex with a strict increase on one edge, a decrease occurs on a different edge by the degree equation.
Start with a strict increase on `ij`. Select a decrease on `ik`.
At `k`, some edge increases. It differs from `ij`, since `k` is distinct from `i,j`.

Exchange the two members for the same count of decreases. Thus four or more undirected half edges disappear.
[Progress](CycleMidpoint/Progress.lean) counts the two orientations and proves a decrease of eight or more.

Split again if a proper tight shore in the region has no unit edge.
There are at most `2n` undirected half edges by the degree equations.
This gives the stated depth bound. Repeat each terminal table to fill its remaining binary levels.

The mean gives the initial entry on each edge and hence the initial value of each objective.
If the initial table minimizes an objective, each member must attain this value.
A larger value would increase the mean above the minimum.
