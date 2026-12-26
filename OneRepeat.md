# Three rows from a walk with one repeated vertex

[Length test](ShortVisit.lean) · [Cut test](OneRepeat.lean) · [Substitution](VisitBlocks.lean) · [One path](OnePath.md)

## The result

Delete the root of a simple quartic graph. Keep its four incident edges as pins.
Require cut size `≥ 6` for each cut with `≥ 2` vertices on each side.
Let `m` denote the number of remaining vertices.

**Theorem in Lean.** Specify two pins `P`.
Find a spanning trail between their ends with at most `m` internal edges.
Two visits to one vertex are possible. That vertex can be adjacent to the root.

For each even set `F` of pins, there are three connected spanning rows on the internal edges.

* The first row is the prescribed trail.
* The three boundaries are `P`, `F` and `P △ F`.
* Each internal edge has total multiplicity two.

A row has boundary `F` if the addition of those pins makes its degree even at each internal vertex.
A row after the first can use two copies of an edge.
The proof gives all eight responses with one initial trail.

The [length test](ShortVisit.lean) includes a Hamiltonian path.
For `m` edges, the degree sum with the two pins is `2m + 2`.
Positive even degrees force one vertex `x` of degree four and degree two elsewhere.
At `x` the trail uses all four incidences.

This gives **three fixed tours** for each choice of an omitted root edge in the complement of `P`.
For example, name the pins `a,b,c,d` with `P = {a,b}`.
Take `F = {a,c}`. The last pair is `{b,c}`.

Add the pins to the rows and take Euler circuits. Each circuit gives a tour by shortcuts.
Before shortcuts the total load is zero on `d` and two on each other copy.

For `G = 2x` and omitted copy `uv`, the total tour cost plus `2c(u,v)` is at most `4 c·x`.
The [omission proof](ReserveOmission.lean) and [tour conversion](SixTreeTours.lean) use the same tours for all symmetric metrics.

The result applies to completed walks. The [half marginals](OnePath.md#what-one-path-gives) for initial trees need a different argument.

## Why the repeated vertex can be removed from the repair

Use two copies of each edge. Subtract the first trail with its two pins.
Let `H` denote the residual multigraph. Its root has degree six. Its repeated vertex `x` has degree four.
Every other internal vertex is ordinary.

Write `d(S)` for the size of the cut in `H`.
Each cut is even. For a nonempty internal set `S ≠ {x}`, the bound is `d(S) ≥ 6`.

The first row uses at most one copy of each edge.
On each singleton cut away from `x`, the first row uses two copies.
The [more general theorem](OneRepeat.lean) permits other four-edge cuts if the first row leaves `≥ 2` edges of each.
At most one pin can meet `x`.

### Divide the edges at the repeated vertex

Let `T` be the internal edges incident to `x`. Each has residual multiplicity one.
Put `t = |T|`. Use two colors `A,B` for the next two rows.
Assign `2 − |F at x|` edges of `T` to `A` and the rest to `B`.

Each color needs one or two edges. With the requested pins, each row has degree two at `x`.

For a nonempty set `S` of ordinary vertices, let `s` count its edges to `x`.
Let `m(S)` count the colors missing from those edges.
The [choice of colors](VisitSplit.lean) ensures

```text
d(S) ≥ 2 + 2s + 2m(S).
```

For `s = 0,1` use `d(S) ≥ 6`.
For `s ≥ 3`, the two colors occur and `d(S ∪ {x}) = d(S) + 4 − 2s ≥ 6`.
When `s = 2`, the only risk is a monochromatic pair with `d(S) = 6`.

Two distinct [pairs of this kind](VisitPairs.lean) cannot have a common edge.
Their intersection would be nonempty. Their union would meet `≥ 3` edges at `x`.
The cut sizes would be `≥ 6` for the intersection and `≥ 8` for the union.
Submodularity would give `12 ≥ 6 + 8`.

Thus the pairs are disjoint. Give the two members of each pair different colors and fill the two color quotas.

### Connect the ordinary vertices

The next two rows need connected sets `A,B` that contain their assigned edges at `x`.
A third set `R` must connect only the ordinary vertices.
It will supply the parity correction. One set of residual capacities applies to the three sets together.

Temporarily attach `x` to `R` by one edge from `T`.
Apply the [integral repair theorem](RepairLaw.lean) to these three initial sets.
Give the edges of `T` zero extra capacity.

For a set `D` of paid edges, make each other edge free.
In each of the three graphs, label each vertex by its connected component.
Group the ordinary vertices by the triple of labels. Let `q` count the [classes](VisitClasses.lean).

* The component deficit of `R` is at most `q − 1`. Its temporary edge joins `x` to a class.
* Each component of `A` different from the component of `x` contains a class with no edge of color `A` to `x`.
  The same count applies to `B`.

Thus the total deficit is at most `q − 1 + ∑ m(S)` for the sum on all classes.
Write `b(D)` for the residual capacity of paid internal edges disjoint from `x`.
Only paid edges can join two classes. The edges to `x` contribute `t` to the sum of class cuts.
The pins at ordinary vertices contribute `6 − (4 − t) = 2 + t`.
The [rank inequality](VisitRank.lean) follows from

```text
2q + 2t + 2∑ m(S) ≤ ∑ d(S) ≤ 2b(D) + 2t + 2.
```

The [integral packing](VisitPack.lean) thus exists.
Use a subset of `R` to correct the parity of `A` for `F`.
The required change at `x` is zero. The only available edge there is temporary. Thus the repair cannot use it.

Give all remaining copies to `B`. Its [parity](VisitRows.lean) is automatic.

## A child can exchange two rows

Contract the children of a tight partition.
The quotient must have the prescribed first row for all eight requests.
That row must use at most one copy of each internal edge.
Each child must accept the three rows for each first pair and each even second request.
It can use different internal walks for different requests.

The first boundary at a child can contain four pins.
This [exchange](VisitChildren.lean) removes the need for a new child hypothesis.

* The first row connects each child to a different child. Its boundary at the child is nonempty.
* If it has four pins, the last two local boundaries are complementary.
  At each incident internal edge only one copy remains for the last two rows.
* The two rows each connect the child to the rest. Each has a nonempty even boundary there.
  Each boundary must be a pair.

For a full first boundary, the child interchanges the first two requests and reverses the exchange after construction.
The xor of the first two requests does not change.
The [substitution](ReserveJoin.lean) keeps each edge count and each boundary parity.

Consequently, the [six-pair property](VisitBlocks.lean) has no depth limit at such splits.
Use one short trail for each pair on the quotient. The trails can have common edges.
For the [three probability laws](TripleCorners.lean) on a single block, the four pairs in two divisions suffice.
This weaker condition on its own does not give all child responses.

## Two repeated vertices can disconnect the reserve

This written example limits the method. It does not limit the choice of a different first walk.

Take ten vertices. Let `r` be the root with neighbors `0,1,2,3`.
Use these edges in addition to the four root edges.

```text
0—1, 1—a, a—0                  2—b, b—c, c—3, 2—c, 3—b
u—0, u—a, u—2, u—b             v—1, v—a, v—3, v—c
```

This simple quartic graph has no nontrivial cut below six.
To see this, let `L = {0,1,a,u,v}` and `R = {r,2,3,b,c}`.
The two sides each have seven internal edges and minimum internal degree two.
The crossing edges form three disjoint stars of size two.
No four vertices form a clique. This proves the cut bound for two, three or four vertices.

For five vertices, use the complement if necessary to keep `≥ 3` vertices in `L`.
With five or four vertices in `L`, the induced edge count is at most seven.
With three, there are at most four edges in the two sides and at most three between them.
Thus each set of five vertices also has cut size `≥ 6`.

Use the first trail `0 u 2 c v a u b 3 v 1`.
It has two visits each to `u,v`. After deletion of `r,u,v` there is no edge between `{0,1,a}` and `{2,3,b,c}`.
A reserve confined to the ordinary vertices cannot connect them.
But `0 a u b 2 c 3 v 1` is a spanning path for the same pair.
The obstruction applies to the first choice and the location of the reserve.

Can the two remaining rows use different partitions of the edges at repeated vertices?
They must connect the components of the reserve and correct their parities at the same time.
