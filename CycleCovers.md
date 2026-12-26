# Two cycle double covers and six perfect matchings

[Fixed tours](MetricBounds.md#six-tours-and-perfect-matchings) · [One cover](#the-limit-of-one-cover) · [Sources](research/Literature.md#cycle-double-covers-and-matching-covers)

## The distance test

On a finite loopless cubic graph, use eight classes with different three-bit names.
A class can be empty. Each class has even degree at each vertex.
Each edge belongs to two different classes. The cycle components give a cycle double cover.

For each edge, count the bits that differ between its two names.
This is the Hamming distance. Do this for two covers and add the distances.

**These two conditions are equivalent.**

* Six perfect matchings cover each edge two times.
* Two such cycle double covers have total distance four or more on each edge.

The [equivalence](PairedCycleCovers.lean) holds for the representation by a rotation of the edge ends.
The [simple graph statement](PairedCycleCovers.lean) uses the [rotation at each cubic vertex](CubicDarts.lean).
The proof also applies to graphs with bridges.

A [single price table on a quartic graph](PricedMatchings.md) gives a further equivalent test for six perfect matchings.
The test permits six subsets with arbitrary weights.
For a [cubic link graph](SubcubicPrices.md), six equal rows with specified split counts are equivalent to the same matching condition.
This holds for each Euler circuit, even after arbitrary subdivisions.
For the [three-subset theorem](PairedPrices.md), the link graph can be cubic without a three-edge-coloring.
That theorem uses different connections in the three rows.

For example, names 001 and 100 give distance two. Names 111 and 110 give distance one.
These two pairs on the same edge give a total of three and do not satisfy the test.

### From two covers to six matchings

For each bit in each cover, use the symmetric difference of the classes with bit one.
The result has even degree at each vertex. The number of occurrences of an edge is its total distance.

At each vertex the six sets give at most twelve incidences.
The distance bound requires twelve or more. Thus each set has degree two and each edge occurs four times.
The six complements give the required matchings.

### From six matchings to two covers

Use the complements of the six matchings. Divide the six sets into two triples in an arbitrary order.
Use the three membership bits in each triple as a flow with binary coordinates.
At each vertex the three incident values sum to zero because each set has degree two.
Each edge occurs four times in total. Thus each triple gives a nonzero value on that edge.

[Convert each flow](EightClasses.lean) to a cycle double cover.
The sum modulo two of the two names on each edge is its flow value.
Thus the total distance is four.

### The translation of a specified flow

Write the three nonzero values in cyclic order at a vertex as `x,y,z`.
They sum to zero. Use the pairs `{y,z}, {z,x}, {x,y}` on the three incident edges.
The sum of each pair gives the value of its edge.
The same translation of the three names at the vertex keeps those sums.

This is the construction in [Kintali, equation (5.2)](https://arxiv.org/pdf/2607.14140#page=8) with a different choice of origin.
Add `y` to each name. The pairs become `{0,x}, {x,z}, {0,z}` because `x + y = z`.
Thus the two formulas have the same solutions after a change of the vertex translation.

For an edge `e = uv`, let `f(e)` be its flow value.
Let `g(u,e)` be the next value in the cyclic order at `u`.
The two ends agree on the pair if the translations `t` and one bit `b` for each edge satisfy

```text
t(u) + t(v) + b(e) f(e) = g(u,e) + g(v,e).
```

The [linear system](CycleClassShift.lean) has a solution.
To check consistency, use an arbitrary linear functional that vanishes on the left side.
Its edge forms `a,b,c` at each vertex sum to zero. Each vanishes on its own flow value.
Thus a change of origin by `y` adds `(a+b+c)(y) = 0` to the local test.
An exchange of the two names on `e` adds `a(f(e)) = 0` for its form `a`.

The [local identity](CycleClassParity.lean) gives

```text
a(y) + b(z) + c(x) = 1[a ≠ 0] + 1[b ≠ 0] + 1[c ≠ 0]    modulo two.
```

If a form vanishes, the other two agree and the sum is zero.
If all forms are nonzero, they are distinct. The left side reduces to `a(y)`.
If this were zero, the independent forms `a,b` would vanish on the plane spanned by `x,y`.
The annihilator of that plane has dimension one. Thus the left side equals one.

Sum at all vertices. Each nonzero edge form contributes two times.
The functional vanishes on the right side, which proves consistency.

This proof uses a specified nonzero flow as input. The converse above constructs the two flows from the matchings.
The equations for one cover impose no relation to a second cover.

For two specified flows `f,g` the distance sum on `e` is `wt(f(e)) + wt(g(e))`.
Here `wt` counts the one bits. A translation or an exchange of the two names preserves this sum.
The [source comparison](research/Literature.md#cycle-double-covers-and-matching-covers) separates this choice of flows from the proof for one flow.

## The limit of one cover

This part is a written proof. Use an arbitrary probability distribution on subsets of the same eight classes.
Use their symmetric difference. Suppose that each edge occurs with probability `≥ 2/3`.

**The graph then has a proper three-edge-coloring.** The converse holds if the cover can be chosen.
For the converse, take the three complements of the color classes and select one with equal probabilities.
Use five empty classes.

For the forward direction, make a graph on the eight names.
Join two names if they occur together on an edge. A random subset of names gives a cut.
Each edge has cut probability `≥ 2/3`.

### Four colors for the names

Identify names that have the same bit in each cut of positive probability.
No edge disappears into a loop. Each quotient edge has cut probability `≥ 2/3`.
Thus each triangle splits in each such cut. The expected number of edges that cross is two or more. The maximum is two.

The vertices adjacent to the two ends of an edge cannot contain a path `x,y,z` of length two.
The two cliques of size four on that pair with `x,y` and `y,z` must each split two against two.
Thus `x` and `z` would have the same bits.

Suppose four colors do not suffice. Select an induced failure of minimum order.
Each vertex has degree four or more, or a coloring after its deletion would extend.
Also, two nonadjacent vertices cannot have the same neighborhood.

Select one cut of positive probability. Its two sides are triangle-free.
Each side needs at most three colors.

In a nonempty side, select the neighbors of one vertex in that side.
They are an independent set. Their removal leaves at most four vertices there by the degree bound.
That triangle-free graph is bipartite.

Thus one side `A` contains an odd cycle and the other side `B` contains an edge.
The cycle must be a pentagon without chords, since `A` has at most six vertices.

If `A` has six vertices, `B` has two.
The sixth vertex in `A` meets two or more pentagon vertices and no adjacent pair.
It has the same two neighbors there as one vertex of the pentagon.
These two vertices must also meet all of `B` by the degree bound.
These equal neighborhoods contradict minimality.

Thus `A` is a pentagon and `B` has two or three vertices.
Suppose the removal of `b` leaves `B` independent. Then `b` must meet all five vertices of `A`.
If `b` has a nonneighbor there, give them the same color.
Use two colors for the other four vertices of `A` and a fourth for the rest of `B`.

If `B` has one edge, its ends are adjacent to all of `A`. This contradicts the path exclusion.

Thus `B` is a path on three vertices. Its center meets all five vertices of `A`.
Each end meets three or more pentagon vertices.
The path exclusion for the edge to the center prevents three in a row.
Thus each end has two nonneighbors in `A`. They are nonadjacent.

If these pairs intersect, give the ends and a vertex in the intersection one color. The other four pentagon vertices need two colors.
If the pairs are disjoint, give each pair the color of its end. Use different colors at the ends. The last pentagon vertex gets a third color.

The center gets the fourth color. This contradiction proves the claim.

### Three colors for the cubic graph

Give the four colors the four names in the binary plane.
At a cubic vertex the three pairs of class names form a triangle.
Indeed, each pair has distinct entries and each name has even incidence.
Give each cubic edge the sum of the plane colors of its pair.
The three sums at each vertex are distinct and nonzero. They give a proper three-edge-coloring.

The [Petersen graph](PetersenTours.lean) has a perfect matching double cover and no three-edge-coloring.
Even a different choice for each cycle of one cover cannot work there.
The fifteen edges give total cycle length thirty. Girth five permits at most six cycles.

## What remains open

Prescribing the first two matchings can prevent a solution even on a Hamiltonian cubic graph.
In a [family with one common edge](MatchingExtensions.md#one-common-edge), each matching extends by itself.
The [exact count for triangles](MatchingExtensions.md#an-exact-count) also tests the choice of two rows.
The [translation for a prescribed bit on each edge](CubicSigns.lean) has just one parity constraint.
For the four remaining matching indices the [coloring of the triangles](CornerBijection.lean) is a distinct requirement.

The [four-bit theorem](FourBitFlows.md) gives a limit on the translation.
On each nonplanar bridgeless cubic graph some nowhere-zero four-bit flow has no realization by a cycle double cover.
Even for bipartite graphs a specified [list of matchings](CommonClasses.md) can fail the test with one cover.
For connected cubic bipartite graphs the [sharp test for six matchings](MatchingPlanarity.md) characterizes planarity.
The [sign test](MatchingSigns.md) characterizes the Pfaffian property.
These tests quantify over the lists. On a bipartite graph two copies of one edge coloring give a list that works.

Two applications of the translation cannot prove the distance bound without a joint choice of flows.
The existence of that choice for each bridgeless cubic graph is equivalent to Berge–Fulkerson.
The [fixed-tour criterion](MetricBounds.md#six-tours-and-perfect-matchings) has the same requirement on these long expansions.

The [metric price test](CheaperColor.md) permits a different distribution for each price table and an arbitrary finite number of samples.
The obstruction to one cover leaves that test open.
