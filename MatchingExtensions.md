# Extension of two prescribed perfect matchings

[Two cycle double covers](CycleCovers.md) · [Exact count](MatchingExtensionCount.lean) · [One common edge](#one-common-edge) · [Sources](research/Literature.md#cycle-double-covers-and-matching-covers)

A perfect matching double cover has six rows. Each edge occurs in two rows.
A pair of perfect matchings *extends* if it can occupy the first two rows.
The order of the four other rows matters in the count.

Two disjoint perfect matchings on a cubic graph always extend.
The remaining edges give a third perfect matching. Use each of these rows two times.

**One common edge can prevent extension.**
For each positive integer `k` there is a simple Hamiltonian cubic graph of order `8k+6` with these properties.

* The two matchings agree on one edge. Their symmetric difference is one circuit.
* Each matching by itself extends to six rows.
* The two matchings together do not extend.
* Each cut with a cycle on each side has size four or more.
* After removal of the first two rows from two copies of the graph, each nontrivial cut has size four or more.

The [construction below](#one-common-edge) is a written proof.
The six-row problem without prescribed rows remains open.

## An exact count

Start with a finite connected loopless cubic graph `H` of order `n` with one or more edges.
Let `T(H)` be the number of proper edge colorings by three named colors.
Give each edge a sign in `{0,1}`. There must be an even number of ones.

At each vertex of `H` make a triangle. Its three vertices have the three incident edge names.
A *corner* is a triangle edge. Index it by its vertex of `H` and the edge name opposite it.
Each edge name `e` has two occurrences. Four corners meet that name.

Make two ports for each name. Put two of its four corners at each port.

* For sign zero, keep the two pairs from the two triangles. Join the ports by a direct edge.
* For sign one, use an arbitrary partition into two pairs. Join the ports by a path of length two through a new center.

Match the centers in arbitrary pairs. The graph is cubic.
The corners form disjoint circuits on the ports.
Suppose each circuit is even. Alternate the first two matchings on each circuit.
Include the center matching in each of the first two rows.

**The number of ordered completions is**

```text
2^(n/2 + 1) T(H).
```

The count has no dependence on the sign positions, the splits, the center matching or the initial alternations.
For sign one on all edges the corner condition gives a proper four-edge-coloring of the line graph.
For parallel edges of `H` keep one adjacency for each shared end.

### The four remaining rows

Use the four elements of the binary plane as indices.
Each corner needs one more index. Each link from a port to a center or a different port needs two.
The center matching needs none.

At a port the two corner indices must differ. The two remaining indices go on the link.
On a direct edge the two pairs agree. At a center they must be disjoint.
Thus for sign one the four corners must have four distinct indices, for each partition.

The three corners in each triangle have distinct indices.
Write `t(v)` for the omitted index. It is the sum of the three corner indices.
Let `d(v,e)` be the index on the corner opposite `e` at `v`.
The pair of indices on the two adjacent corners is the complement of `{t(v), d(v,e)}`.

In the binary plane two pairs are equal or disjoint if and only if they have equal sums.
Thus `f(e) = t(v) + d(v,e)` has the same nonzero value at each end.
The three values at each vertex are distinct. They give a proper three-edge-coloring of `H`.

For the converse choose such a coloring `f` by nonzero plane elements.
Set `d(v,e) = t(v) + f(e)`. Each pair `{t(v), d(v,e)}` is a coset of the line with direction `f(e)`.
For `e = uv` with sign `b(e)` the two cosets satisfy the sign rule if and only if

```text
det(f(e), t(u) + t(v)) = b(e)     over the binary field.
```

The [pair identity](SignedCorners.lean) and the [bijection](CornerBijection.lean) give the two directions.
The [port equations](CornerSlots.lean) give one incident edge for each remaining index.
The [count in Lean](MatchingExtensionCount.lean) uses the corner indices and the link pairs as its two tables.
These tables specify all four rows. The construction of the graph and its first two rows above is a written argument.

### A translation equation in arbitrary dimension

Let `W` be a binary vector space of dimension `d`.
Give each edge `e` a nonzero linear form `a(e)` on `W`.
At each vertex the three forms must sum to zero.

For labels `t(v)` in `W` define `b(e) = a(e)(t(u) + t(v))`.
The [possible signs](CubicSigns.lean) are all vectors of even sum.
For `m` edges each such vector has [the same number of preimages](CubicSignCount.lean).

```text
2^(dn + 1 − m)
```

Indeed, the sum of the signs is zero by the vertex equations.
Suppose a linear relation holds on all sign vectors in the image. At a vertex its three coefficients give a relation on the three incident forms.
No single form vanishes, and two cannot sum to zero since the third is nonzero.
Thus all three coefficients agree.

Connectivity makes them constant on the graph.
The map has rank `m−1`. The count follows from its kernel dimension.

For the plane use `a(e) = det(f(e), ·)`. The three nonzero colors sum to zero.
Here `d = 2` and `2m = 3n`. This gives the stated exponent `n/2 + 1`.

### One circuit and a Hamiltonian graph

Suppose `H` is simple. Give sign one to a spanning tree and one more edge, and zero to all other edges.
There are `n` centers.

Start with the triangle circuits. Process the tree edges in an arbitrary order.
At each tree edge split the four corners across the two triangles.
This joins two circuits because the current forest has one circuit for each component.
At all other edges keep each initial pair together.
The result is a single circuit of length `3n`.

Make pairs of incident edges of sign one.
Give the edge of sign one off the tree to one of its ends.
Process the tree from the leaves to a root.
At each nonroot vertex with odd count, give the parent edge to that vertex.
If the count is even, give it to the parent.

The root count is even by the total. Each vertex receives zero or two edges since its degree is three.

Match the centers for each such pair.
The two edge names share a corner in the triangle at their common end.
Replace that corner of the circuit by a path through the two matched centers.
The replacement paths use distinct centers and distinct ports.
The result is a Hamiltonian cycle on `4n` vertices.

The graph is simple. A direct link joins two ports of the same name, whereas a corner joins distinct names.
If `H` is the [Petersen graph](PetersenTours.lean), the count is zero.
The Hamiltonian cycle and its complementary matching give a proper three-edge-coloring and hence a different six-row cover.

## One common edge

This construction does not require the triangle model.
Let `k` be a positive integer. Use this cyclic word.

```text
p A₁ ... Aₖ p q Bₖ ... B₁ q

Aᵢ = xᵢ zᵢ yᵢ wᵢ
Bᵢ = zᵢ wᵢ xᵢ yᵢ
```

Make a circuit on its `8k+4` positions. Join the two copies of each letter by a chord.
Subdivide each chord for `p,q` by one center. Join the two new centers.
The result is a simple cubic graph on `8k+6` vertices.
Put the two centers between the middle `p,q` of the word to get a Hamiltonian cycle.

Number the initial circuit edges from zero. Edge zero starts at the first `p`.
Use the even edges for one matching and the odd edges for the other.
Add the center edge to each. This is their only common edge.

### The parity constraint

Suppose the pair extends. Give each initial circuit edge its one remaining index in the binary plane.
For a letter `a` let `h(a)` be the sum of the incoming and outgoing indices at its first occurrence.
Those two indices differ. Thus `h(a)` is one of three nonzero colors.

The second occurrence gives the same sum. The two pairs agree on a direct chord and are complementary on each subdivided chord.

Two letters cross if their occurrences alternate on the circuit.
Between the two occurrences of `a`, a letter with two interior occurrences contributes zero to the sum of the changes.
Thus the incoming indices at `a` differ by `h(a)` plus the sum of `h(b)` on the letters `b` that cross `a`.
The determinant with `h(a)` is one if and only if the two pairs at `a` are complementary.
Two distinct nonzero plane colors have determinant one.

In the crossing graph count the neighbors of each letter that have a different color.
The count must be odd at `p,q` and even at all other letters.

The converse holds for each word with two occurrences of each letter and a single circuit.
Prescribe odd counts at the subdivided chords and even counts at the direct chords.
Given such a coloring, choose the index on the first circuit edge.
Add `h(a)` at each position `a` to get the next index.
This closes because each value occurs twice for each letter.

The determinant test gives the required relation at each chord.
Use the two missing indices on each incident link.
Thus the number of ordered completions is four times the number of such colorings.

### The contradiction

The letters `p,q` do not cross. Each crosses all other letters.
Different blocks do not cross. The four letters of a block have crossing graph the path `xᵢ yᵢ zᵢ wᵢ`.

If `p,q` have the same color, each vertex of a path needs even degree in its differently colored path edges.
A forest has no nonempty even edge set. Each path is monochromatic and contributes zero or four to `p`.

If the colors differ, use the names 1 and 2.
On each path, color 3 needs an even number of unlike path neighbors. Each of colors 1 and 2 needs an odd number.
If an end has color 3, the next vertex must also have color 3. This forces the full path to have that color.

Two internal threes alone each have one unlike neighbor. A single internal three forces the other internal vertex to match its adjacent end.
That end then fails its parity test.

Without color 3 the middle two colors agree, and the end colors are the other color.
Thus the contribution to `p` is even. This contradicts the requirement at `p`.

### Extension of each matching

The complement of the even matching has a six-cycle through the two centers and the four positions of `p,q`.
Its other cycles alternate between odd circuit edges and direct chords. They have even length.
Alternate two colors on each cycle. With the even matching these give three perfect matchings. Use each matching two times.

The complement of the odd matching has two cycles of length `4k+3`.
Use these orders. The letters in parentheses denote the block of the occurrence.

| Cycle | Four positions of block `i` in order | Last three positions |
|---|---|---|
| First | `x(A), x(B), w(B), w(A)` | second `p`, its center, first `p` |
| Second | `y(B), y(A), z(A), z(B)` | first `q`, its center, second `q` |

In each row read the blocks in order from 1 to `k`.
The odd matching sends the four positions of the first cycle to positions `3,1,4,2` in the second.
It pairs the last three positions in order.

Keep the odd matching as one row. Label the other rows `1,2,3,4,5`.
Give each edge of the odd matching one more index and each cycle edge a pair.
At a position the outgoing pair must be the two indices that remain after removal of the incoming pair and the matching index.

Start with incoming pairs `12` and `13`.
Before the last block give all matching edges index 4.
The pairs then alternate between `12,35` and between `13,25` on the two cycles.
Each block of four returns to its initial pairs.

Use this table for the last block and the last three positions.
The matching indices agree across each matching edge by the permutation above.

| Cycle | Matching indices | Initial pair and seven successive pairs |
|---|---|---|
| First | `4231544` | `12,35,14,25,34,12,35,12` |
| Second | `2143544` | `13,45,23,15,24,13,25,13` |

The pairs return to their initial values. At each vertex each index occurs one time.
This proves the extension for the odd matching.

### Cut sizes

The crossing graph stays connected after deletion of one letter.
The two special letters have four or more common neighbors, and each other letter meets the two special letters.

A cut of size at most three that splits the circuit gives one interval on each side.
It cuts two circuit edges and at most one chord path.
If there is a full pair of occurrences on each side, delete the split letter if there is one.
No remaining letter from one side crosses a letter on the other side. This contradicts connectivity.

Thus one interval has a single position.
It cannot contain a center on its side. A lone center there would also cut the center edge, and two centers would cut too many spokes.
A cut that keeps the circuit together can separate only one center at this size.
Thus each nontrivial cut has size three or more and each cut of size three isolates one vertex.

For the residual graph use one copy of the circuit and two copies of each chord path.
Omit the center edge.
All degrees are four. A cut of size two that splits the circuit would split no chord, contrary to the interval argument.
A cut that keeps all circuit vertices together must cut two or more doubled spokes.
Thus all nontrivial residual cuts have size four or more, despite the failure to complete the two rows.
