# Four bits detect nonplanarity in cubic graphs

[Two cycle double covers](CycleCovers.md) · [Flow construction in Lean](FourBitTheta.lean) · [Sources](research/Literature.md#planarity-and-the-number-of-bits)

**Theorem.** Let `G` be a finite connected bridgeless cubic multigraph without loops.
These statements are equivalent.

1. `G` is planar.
2. Each nowhere-zero binary flow of dimension four on `G` has a realization by a cycle double cover.

Thus four bits suffice in the question of [Hušek and Šámal, Section 3.3](https://arxiv.org/pdf/2607.24724#page=10).
The same equivalence holds in each dimension above four. Three bits cannot detect nonplanarity.

**Proof status.** The planarity characterization has a written proof below.
Lean proves the [construction on three paths](FourBitTheta.lean), the [obstruction to a cover](ThetaObstruction.lean) and the [completion by binary flows](CoreFlow.lean).
The existence of the paths and the reduction at small cuts use written arguments.
No claim of priority follows from the source comparison.

## What a realization means

Each edge has a vector of bits. At each vertex the incident vectors sum to zero.
All sums of bits in this proof use arithmetic modulo two.
A nowhere-zero flow has no zero edge vector.

Use one class for each binary vector of the given dimension. A class can be empty.
Each class has even degree at each vertex. Each edge occurs in two distinct classes.
The **names** of its classes must sum to its specified vector. This is a realization.

A coordinate of the flow is then the symmetric difference of the classes with that bit one.
For the reverse implication, suppose that each coordinate is a symmetric difference of classes of one double cover.
Give each class the bits of its selections.
The two names on an edge differ because the flow is nowhere zero.
Thus classes with the same name have disjoint edge sets and can merge.

On a plane graph use the face boundaries. They span the binary cycle space.
Each edge has two different incident faces by bridgelessness.
Write each coordinate by a sum of face boundaries. This gives a realization in all dimensions.
See also [Observation 3.11](https://arxiv.org/pdf/2607.24724#page=10).

A failure in dimension four gives a failure in each larger dimension.
Append zeros and project the names of a proposed realization onto the first four bits.
In dimension three the [translation theorem](EightClasses.lean) always supplies a realization.

## How to complete the flow

The useful fact here applies to graphs of arbitrary degree.

**Completion lemma.** Let `G` have minimum cut three or more. Let `K` be a connected subgraph with vertex set `S`.
Write `H = G − S`. Specify a bit `t(e)` for each edge.
There are three binary flows `p,q,m` on `G` with these properties.

* The support of `m` lies in `H`.
* Each edge `e` off `K` has `p(e) = 1`, `q(e) = 1` or `m(e) = t(e)`.

Consequently a flow with a nonzero value on `K` can keep all its values incident to `S` in its initial coordinates.
Add `m` to its first coordinate `x` with target `t = 1 + x`. Append `p,q`.
The new flow is nowhere zero.

**Proof.** A set in the cographic matroid is independent if each component stays connected after its deletion.
Arbitrary bits on such a set extend to a binary flow.
For example, correct the odd degrees with a tree in each component of the graph after deletion.

Partition the edges off `K` into three independent sets.
Use two copies of the cographic matroid of `G` and one of `H`.
All edges off `H` are loops of the third matroid.
The first two sets get ones in `p,q`. The third gets the specified bits in `m`.

For an edge set `Y` off `K`, write `c(J)` for the number of components of a graph `J`.
The cographic rank of `Y` in `G` is `|Y| − c(G − Y) + 1`.
Delete all of `Y` and add a tree between the resulting components to see this formula.
Use the same count in each component of `H`.

The [matroid partition theorem](https://csclub.uwaterloo.ca/~krmatthe/CO/446/1.pdf#page=44) requires the sum of the three ranks to be `≥ |Y|` for each `Y`.
Equivalently,

```text
2(c(G − Y) − 1) ≤ |Y| + |Y ∩ E(H)| − c(H − Y) + c(H).
```

Select a component `J` of `H`. Count the parts of `J − Y`.
Let `a` parts have no surviving edge to `S` and `b` parts have such an edge.
The sum of the values of `a` is `c(G − Y) − 1` since `K` stays connected.

Let `d` count deleted edges in `J` and `h` count deleted edges from `J` to `S`.

Each of the `a` parts has three or more deleted edges in its boundary in `G`.
If `a + b ≥ 2`, each of the `b` parts has a deleted edge to a different part of `J`.
Thus `2d + h ≥ 3a + b − 1`, also when `J` has only one part.
Subtract `a + b − 1` and sum. Edges of `Y` with two ends in `S` only increase the right side.
This proves the inequality.

The [Lean proof](CoreFlow.lean) uses the integral [repair theorem](RepairLaw.lean) from the tour problem.
It counts [cells of a joint partition](CorePartition.lean) and packs [three connections](CoreConnections.lean).
Two connections can use `K`. The third must connect the components in the exterior with no more uses of a spoke.
This gives the same three flows.

## The obstruction on a theta

A theta consists of three internally disjoint paths between distinct vertices `r,s`.
Use paths of length two or more. Use an induced theta with a connected nonempty vertex complement.
The graph is cubic with minimum cut three or more.

Use two initial bits. Number the paths in the order of their vectors `01,10,11`.
On each path replace the vector on the last edge into `s` by `00`.
At `r` the values sum to zero. At `s` all three are zero.

Each internal path vertex has one edge to the exterior. Use the value that gives sum zero there.
These values on the edges to the exterior sum to zero.
Complete the two coordinates there by parity on a tree.
The [extension proof](ThetaValues.lean) only needs connectivity off the three paths between all vertices other than `r,s`.

For `K` use the three paths without the last edges. Its vertices are all theta vertices other than `s`.
Each theta edge has an end in `K`. The completion lemma thus keeps the first two coordinates on all theta edges.
It gives a nowhere-zero flow with four coordinates.

Let a double cover realize the flow.
At a cubic vertex the three pairs of names form a triangle. Each name occurs an even number of times in the six incidences.
A name occurs at most three times, hence zero or two times.

Write `a,b` for the first two bits of a name.
Use these functions in path order.

```text
a,    b,    a + b.
```

The selected function agrees on the two names of each edge of its path.
At an internal vertex the two pairs share a name. Thus the function is constant along the path.
Write `t₁,t₂,t₃` for the three constants. The [parity proof](NamesOnPaths.lean) also applies to edge sets with two odd ends.

At `s` all three names have the same first two bits. Thus `t₁ + t₂ + t₃ = 0`.

At `r` add the six incidence values of `ab`. The sum is zero since each name occurs two times.
In path order the contributions are `t₁`, `t₂` and `t₃ + 1`.
In fact `ab + (a+1)(b+1) = a + b + 1` on the third edge.
This gives `t₁ + t₂ + t₃ = 1`, a contradiction.

This proves the [four-bit obstruction](FourBitTheta.lean).
Since the two initial coordinates are functions on the names, the proof works for an arbitrary number of classes.

## Why the paths exist

Let `G` be a nonplanar cubic graph with minimum cut three.
Let each cut of size three have only one vertex on one side.
Then `G` is simple and triangle-free. A parallel pair gives a cut of size two. A triangle gives a cut of size three.
The graph has six or more vertices.

It is also three-vertex-connected. A cut vertex would give a bridge.
After removal of two vertices, each component needs three or more edges to them.
Two components would use all six incidences. Move one removed vertex to the component with two of its neighbors.
This gives a cut of size at most two.

### A crossing in the exterior of a cycle

A peripheral cycle is induced and has connected vertex complement.
By [Tutte's theorem](https://www.math.uni-hamburg.de/home/diestel/papers/others/BruhnTutte.pdf#page=1) the peripheral cycles span the cycle space.
By [Mac Lane's criterion](https://arxiv.org/pdf/2607.24724#page=10) a basis with at most two occurrences of each edge would imply planarity.
Thus some edge occurs in three or more peripheral cycles.
At one end two of them use the same second edge. Call these cycles `X,Y`.

Each vertex on `X` has one neighbor in `H = G − V(X)`. This neighbor is a terminal.
If a terminal occurs twice it is a leaf of `H`. Its contacts on `X` are nonadjacent by triangle-freeness.
A terminal with three contacts would be all of `H` and give `K₄`.
Use `X` and the two edges to the leaf for the theta. The complement of the theta is connected since only a leaf left `H`.

For the rest of the proof the terminals are distinct.
There are two vertex-disjoint paths in `H` between pairs of terminals. Their contacts alternate around `X`.
To see this, note that `X ∩ Y` consists of disjoint paths, with no isolated vertices by cubicity.
A gap on `X` between successive shared paths has an interior vertex since `Y` is induced.

The exterior arcs of `Y` pair the endpoints of the shared paths.
If two pairs alternate, use their arcs in `H`.
In the absence of alternation, number the endpoints in order on `X` with the shared paths in positions `1–2, 3–4, …`.
A noncrossing pair has one even and one odd position, since each open interval contains an even number of endpoints.

From the even position to its odd partner in forward order, the open interval consists of complete shared paths.
No endpoint there pairs with an endpoint beyond the interval.
A nonempty interval would thus give a different component of `Y`.
Consequently each exterior arc spans one gap on `X`.

Select an internal vertex `z` on a shared path of length two or more.
Its terminal lies off `Y` since `Y` is induced.

In the connected graph `G − V(Y)` use a path from that terminal to `X − V(Y)`.
Stop at its first vertex of `X`. The part in `H` joins the terminal of `z` to a terminal of a gap.
It avoids the exterior arc of `Y` across that gap. The two pairs alternate as required.

### A minimal connected side

Extend the two disjoint paths to a partition of `H` into connected red and blue vertex sets.
Add vertices along edges to the sets until they cover `H`.
The colors at four terminals alternate on `X`. Minimize the red size for connected partitions with such an alternation.

A boundary vertex is a red vertex with a blue neighbor.
Such vertices exist by connectivity. Select one such vertex `z`.

* If `z` is a terminal, it has one red neighbor. If it changes to blue, the two sets stay connected. This change must destroy alternation.
  The other red terminals thus form one interval. The terminal `z` forms a second interval by itself.
* If `z` is not a terminal, it has at most two red neighbors.
  Its deletion must disconnect red. A change to blue would keep all terminal colors.
  It has two red neighbors and separates red into two components.
  Keep one of these components red. The rest of `H` is connected.
  By minimality the terminals of the retained component form at most one interval.

For a nonterminal each component thus contains the terminals of a full red interval.
The initial red terminals formed two or more intervals. The two components contain all of them.
Thus there are two red intervals for each type of boundary vertex.

Each boundary vertex lies on a fixed red path from the first interval to the second.
For a nonterminal this follows from separation. A boundary terminal is the only terminal of its interval.
Read the boundary vertices in path order.

The first boundary vertex must be the only terminal of the first interval.
If not, the red part before that vertex has no blue contact and only one edge to the vertex.
For a nonterminal use the component on the first side.
For a terminal of the second interval use the rest of red.

Combine this part with its interval of vertices on `X`.
The two edges of `X` at the interval ends and the one red edge form a cut of size three.
Each side has two or more vertices. This contradicts the cut hypothesis.
The same argument from the other end gives the second boundary terminal.

No vertices can occur between successive boundary vertices.
Each has only one red edge toward the other and each internal boundary vertex separates the two intervals.
An intervening region would have no terminal, no edge to blue and only two edges to the rest.
This contradicts minimum cut three.

Thus the red set is a path with only its two ends as terminals. Each red vertex has a neighbor in blue.
The two contacts on `X` are nonadjacent since the two blue intervals are nonempty.
The red path, its two edges to `X` and the two arcs on `X` give the required induced theta.
Its vertex complement is the connected blue set.

## Reduction at small cuts

A cut of size two separates two connected shores. Close each shore by an edge between its terminals.
The terminals differ since a shared terminal would give a bridge.
In a graph of minimum cut three, close a nontrivial cut of size three by a new vertex on each side.
Join it to the three terminals on its side. Contraction of the opposite shore gives this graph.

The closures are smaller connected bridgeless cubic graphs.
For size two, a cycle through a cut edge uses the two cut edges and closes with the new edge.
For size three, contraction preserves bridgelessness.
If the two closures are planar, glue their drawings along the closing edges or the deleted stars.
A reflection permits each of the orders at three edges. Thus one or more closures are nonplanar.

Each bridgeless cubic graph has a nowhere-zero three-bit flow.

For minimum cut three this follows from the same partition theorem.
If deletion of `Y` gives `c ≥ 2` components, then `2|Y| ≥ 3c` by the cut bound.
Thus `3(|Y| − c + 1) ≥ |Y|`. For `c = 1` this is immediate.
Three independent sets in the cographic matroid cover all edges. Extend ones on each set to a flow.

At a cut of size two use induction and identify the two closing-edge values by an invertible linear map.

Use induction on a nonplanar graph. Take a four-bit flow with no realization on a nonplanar closure.
On the other closure append a zero bit to a nowhere-zero three-bit flow.

At a cut of size two match one nonzero value.
At a cut of size three the ordered triple on each closing star is `x,y,x+y` with `x,y` independent.
An invertible linear map matches the ordered values. Glue the flows.

A proposed realization would restrict to the first closure.
Each class uses an even number of cut edges. On two cut edges the two pairs of names must agree. Give that pair to the closing edge.
On three cut edges each class has even degree at the new vertex. Keep the three pairs unchanged.

The restricted realization contradicts the choice on the first closure for each cut size.
This completes the induction.

## What the theorem says about matchings

The theorem tests **all** specified four-bit flows. The six-matching problem requires **one** suitable choice.
The [joint distance test](CycleCovers.md) can use different classes for the two groups of three bits.

The [matching list obstruction](CommonClasses.md) tests whether one double cover supplies all complements of a specified list by symmetric differences.
Other lists and two different covers can still work.
For bipartite cubic graphs [six matchings suffice](MatchingPlanarity.md) to detect nonplanarity.
In this test each edge occurs in two matchings.
The [test for a pair of Tait colorings](TaitPairs.md) restricts the four bits to two pairs that each give a flow without a zero edge.
It gives the same planarity criterion for Pfaffian cubic bipartite graphs.
