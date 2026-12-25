# A planarity test with six perfect matchings

[The sign test and the reduction at small cuts](MatchingSigns.md) · [Two specified cycles](CommonClasses.md) · [Three-bit flows](CycleCovers.md)

**Theorem.** Let `G` be a finite connected cubic bipartite multigraph.
The graph is planar if and only if this condition holds.

> Use a list of six perfect matchings that covers each edge two times.
> For each such list, one cycle double cover of `G` generates all six complements by symmetric differences.

A class of the cover is an even edge set. Each edge occurs in two distinct classes.
There is no limit on the number of classes. Each list can use its own cover.

Six is the smallest positive list length that gives a planarity test with equal edge counts.
Such lengths are multiples of three by the degree at each vertex.
For three matchings the complements themselves give a cycle double cover, also on nonplanar graphs.
The proof also gives a [test with one alternating cycle](#a-test-with-one-alternating-cycle) for nonplanarity.

**Proof status.** This is a written proof.
Lean proves the [sign obstruction](MatchingSigns.lean) and a [parity test on the class names](ClassObstruction.lean).
The graph structure and the constructions of the lists use written arguments.

## The two types of nonplanar graphs

For a plane graph the face boundaries generate the cycle space.
A cubic bipartite graph has no bridge. The faces thus give one double cover for all lists.

For the converse, the [small cut argument](MatchingSigns.md#small-cuts) reduces the problem to nonplanar cubic braces.
For a non-Pfaffian brace the [three lists](MatchingSigns.md#three-lists-with-negative-sign-product) include a list with negative sign.
No single cover can generate that list.

For a Pfaffian brace all balanced lists have positive sign.
The [structure theorem of McCuaig and Robertson, Seymour and Thomas](https://thomas.math.gatech.edu/PAP/pfafsurv.pdf#page=8) gives two possibilities for a nonplanar brace.

* The graph is the Heawood graph.
* The graph is a trisum of three smaller braces along a square.

The next construction applies to the two types of Pfaffian brace and to non-Pfaffian braces.
Thus there is also a direct proof of the planarity test without permutation signs.

## A construction from one perfect matching

Use three internally disjoint paths `P,Q,R` with the same two distinct ends `u,v`.
A vertex `s` off these paths has three paths, one to the interior of each of `P,Q,R`.
These last paths share only `s` and have no internal vertices on `P,Q,R`.
Thus the six paths form a subdivision of `K₃,₃`.

Let `N` be a perfect matching that alternates on `P ∪ Q` and uses no edge of `R`.
Write `N′` for the other matching after a flip on `P ∪ Q`.

**Claim.** There is a balanced list of six that no cycle double cover generates.
It contains `N,N′`. For the other four matchings use two multiplicities `a,b` of degree two.

| Edges | `a` | `b` |
| --- | --- | --- |
| Off the three paths | `1 − N` | `1 − N` |
| On `P` | `N` | `1 − N` |
| On `Q` | `1 − N` | `N` |
| On `R` | Alternate `0,2` or `2,0` | `2 − a` |

At `u` the first edges of `P,Q` have equal entries of `a`.
Start `a` on `R` with zero if these entries are one. Start it with two if they are zero.
All three paths have the same length parity by bipartiteness.
For odd lengths the entries at `v` agree with the entries at `u`.
For even lengths the two entries on `P,Q` change between zero and one. The entry on `R` changes between zero and two.
Thus the entries at `v` sum to two.

At an internal vertex of `P` or `Q` the two path entries sum to one.
The third edge has entry one since `N` matches the vertex on the path.
At an internal vertex of `R` the two entries sum to two. The third edge belongs to `N` and has entry zero.
Off the paths `a` has degree two by the matching property.

On each edge `a + b + N + N′ = 2`. Thus `b` also has degree two.
Split each of `a,b` into two perfect matchings by bipartite edge coloring.
These four matchings together with `N,N′` give the list.

### Two cycles that cannot use one cover

Use the two matching complements from `a` and the complement of `N`.
Their symmetric difference has indicator `1 + a + N` modulo two, which gives `P ∪ R`.
With `N′` the same formula gives `Q ∪ R`.
The table gives these two identities also on the edges off the three paths.

One double cover cannot generate these two cycles.
This is the [two-cycle obstruction](CommonClasses.md#two-cycles-that-cannot-come-from-one-cover).
Use the three paths from `u` to `s`.
The two bits change from three different nonzero directions to zero at the three contacts with the paths from `s`.
This proves the claim.

## A non-Pfaffian brace

Use the [star in a conformal subdivision](MatchingSigns.md#a-star-in-a-conformal-subdivision).
The row branches are `r,s,t` and the column branches are `a,b,c`.
All three segments from `t` are single edges.

Use the paths `P = arb`, `Q = asb` and `R = atb`.
From `c` the three segments to `r,s,t` give the contacts.
Match alternate edges of `P ∪ Q` and use the edge `tc`.
The interiors of `rc,sc` have even size. Match them internally and use the perfect matching off the subdivision.
The result alternates on `P ∪ Q` and has no edge of `R`.

## The Heawood graph

Label the points modulo seven. A line `L_i` contains the points `i, i+1, i+3`.
Use the matching `N` that pairs each point `i` with `L_i`.
These three paths have ends `0,L₁`.

```text
P = 0  L₀  1  L₁
Q = 0  L₄  4  L₁
R = 0  L₆  2  L₁
```

The matching alternates on `P ∪ Q` and has no edge on `R`.
From `s = L₂` go through `3` to `L₀`, through `5` to `L₄` and directly to `2`.
These paths give the three required contacts.

## A trisum of cubic braces

Use the last trisum of the structure theorem.
It identifies a square `u v x y u` of three braces. Each brace has vertices off the square.
In each brace some square vertex has a neighbor off the square by connectivity.
Select an edge from this vertex to the exterior and an edge between two other square vertices.
These edges extend to a perfect matching. The fourth vertex must have an exterior partner.
This argument applies to each of the two neighbors on the square and thus to all four vertices.

By cubicity each square vertex has one exterior edge in each brace. No square edge can remain.
All three braces are cubic.

Write `H_i` for the part of brace `i` off the square.
Each component has a perfect matching since the opposite square edges extend. Thus each component has equal color counts.
Each adjacent pair of square vertices can use their two exterior edges with the opposite square edge as above.
By color balance these two exterior edges go to the same component.
Thus all four go to one component. Connectivity of the brace implies connectivity of `H_i`.

### Three matching choices on a square

In each brace use the fact that two disjoint edges extend to a perfect matching.

| Choice | Edges in the matching |
| --- | --- |
| `M⁰` | `uv, xy` |
| `M¹` | `xy` and the exterior edges at `u,v` |
| `M²` | `uv` and the exterior edges at `x,y` |

For `M¹` specify `xy` and the exterior edge at `u`.
The matching must use the exterior edge at `v` since its square neighbors have partners.
The choice `M²` follows by exchange of the two opposite edges.

In the trisum use `M¹` in the first brace, `M⁰` in the second and `M²` in the third.
Discard all square edges.
This gives a perfect matching `N`. The first brace matches `u,v` and the third matches `x,y`.

### The three paths

In each of the first two braces use the cycle of `M⁰ △ M¹` through `uv`.
It omits `x,y` since `xy` belongs to the two matchings.
Remove `uv` from each cycle. The two remaining paths `P,Q` run from `u` to `v`.
On `P` the first and last edges belong to `N`. On `Q` they do not.
Thus `N` alternates on `P ∪ Q`.


In the third brace use the complement of `M²` and remove all square edges.
The vertices `u,v` have degree one, `x,y` have degree zero and all vertices of `H₃` have degree two.
Thus one path `R` joins `u` to `v` without an edge of `N`.

The paths have nonempty interiors in the three different connected graphs `H_i`.
From `s = x` use its exterior edge into each `H_i`. Continue to the first contact with the path there.
This gives the required three disjoint interiors.
The [one-matching construction](#a-construction-from-one-perfect-matching) proves the claim for the trisum and completes the planarity proof.

## A test with one alternating cycle

There is also a graph characterization with no reference to a list.

**A connected cubic bipartite multigraph is nonplanar if and only if it has the following configuration.**

* A perfect matching `N` alternates on a cycle `C`.
* A path `R` joins two distinct vertices of `C` with interior off `C` and uses no edge of `N`.
* One component off `C ∪ R` has neighbors in the interiors of `R` and the two arcs of `C` between the ends of `R`.

A minimal tree from the component to the three interiors gives the paths from `s` in the construction.
The resulting subdivision of `K₃,₃` proves nonplanarity.
The three constructions above prove the converse after reduction at small cuts.
Here is the extension to the full graph.

### Extension across a cut of size two

In the other closure use a three-edge-coloring. Use one color as the matching.
Make its membership on the closing edge agree with the first closure.
Join the two matchings across the cut.

If the subdivision uses the closing edge, extend it through the other closure.
Use a cycle of two colors through the other closing edge and remove that edge.
For an edge of `C` use the matching color and one other color.
For an edge of `R` use the two other colors. For the three paths from `s` there is no color constraint.
The two cut edges have the same matching status as the removed edge. Thus the extended cycle or path has the required status.

### Extension across a cut of size three

Use the matching color in the other closure on the specified one of the three cut edges.
Delete the two new vertices and join the matchings.
At the deleted vertex in the first closure the subdivision uses zero, two or three incidences.

For two incidences, use the cycle of their two colors in the other closure with its new vertex removed.
This keeps the alternation on `C` or the absence of matching edges on `R`.
For three incidences the subdivision has a branch there.

* If the branch is on `C`, connect its two cycle incidences first by this rule.
  Use the cycle of the two nonmatching colors from the third incidence to its first contact with this path.
  Such a contact exists since the cycle includes the other nonmatching incidence at the deleted vertex.
  Thus even if the third incidence belongs to `R` it has the required extension.
* If the branch is internal to `R`, connect the two incidences of `R` by the cycle of the nonmatching colors.
  The third incidence has no color constraint. Use a cycle through it and one of the other two incidences to the first contact.
* At `s` no incidence has a color constraint. Connect two incidences first and extend the third to the first contact as above.

In each construction the first contact gives the new branch.
The paths have disjoint interiors since they stop at this contact.
Only a single vertex of the first closure needs replacement. This proves the characterization.

## Consequence for tour constructions

The [paired wire theorem](SubcubicPrices.md#statement) realizes each specified list of six matching complements as six rows of split pairs.
It works for each Euler circuit with the specified hypotheses. The wiring can have arbitrary subdivisions.
In the other direction, six split sets with the exact counts give six matching complements on the cubic link graph.

For a bipartite cubic link graph, generation of each such list by one cycle double cover is equivalent to planarity.
On each nonplanar link graph some feasible split list excludes this representation.

The [two-cover criterion](CycleCovers.md) needs one list. The two covers can differ.
For bipartite graphs two copies of one edge coloring give such a list.
For general bridgeless cubic graphs its existence is the Berge–Fulkerson conjecture.
The [price inequality](CheaperColor.md) can also use distributions with more than six rows.

## Lists from two colorings

The [test for two Tait colorings](TaitPairs.md) restricts the lists to two partitions of the edges.
It still detects each nonplanar Pfaffian cubic bipartite graph.
The remaining graphs after the reductions have no square and one Kempe class.
For a [peripheral flip](TaitFlips.md) a cover for each pair of extensions implies [one cover for all extensions](PeripheralCovers.md).
