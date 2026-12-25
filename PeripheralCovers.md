# One cover for all extensions of a peripheral flip

[The obstruction on an arc](TaitFlips.md) · [The test for a specified pair](TaitPairs.md) · [The sign test](MatchingSigns.md)

Let `G` be a finite simple cubic bipartite graph.
Let `N,N′` be perfect matchings with a peripheral cycle `C` as their symmetric difference.
Thus `C` is induced and `G − V(C)` is connected.
A Tait extension of a matching is a proper edge coloring with three colors that uses the matching as its red class.
A cover generates a coloring if it generates the three matching complements by symmetric differences of its classes.

**Theorem.** These conditions are equivalent.

1. For each pair of Tait extensions of `N,N′` some cycle double cover generates the pair.
2. One cycle double cover generates all Tait extensions of `N` and `N′`.
3. One cycle double cover generates each cycle of `G − N` and each cycle of `G − N′`.
   It also generates the complement of one perfect matching disjoint from `N` and `N′`.
4. The paths and pieces below satisfy a parity test in the binary field.

This is a written proof.
Lean proves the [arc obstruction](AlternatingArc.lean) and the [passage from incidence equations to a single set of letters](PeripheralPieces.lean).
The proof gives a test for a specified pair and a single test for all pairs.
The test needs no upper bound on the number of classes in the cover.

## Paths and pieces

Delete the edges of `C` and the shared matching edges `M = N ∩ N′`.
The **exterior paths** join vertices of `C`. The **exterior cycles** lie off `C`.
These are all the components.
An exterior path has two end edges, called spokes.

The first requirement is **odd length for each exterior path**.
If an even path exists, no pair has a cover by the [arc test](TaitFlips.md#a-test-on-an-arc).
Assume that all the paths have odd length.

Each path `j` belongs to one cycle `X_j` of `G − N` and one cycle `Y_j` of `G − N′`.
Its type is `(X_j,Y_j)`.
In a Tait extension of `N` the two spokes of `j` have the same color.
This color is constant on all paths of the same `X_j` since each intervening cycle edge has the other color.
Each such cycle permits an independent color choice. The same holds for `N′` and `Y_j`.

Contract each exterior path and each exterior cycle to a node. Keep only the edges of `M`.
Write `W` for the resulting multigraph. Keep loops and count each loop two times at its node.
Each path node has even degree since its internal vertices are even in number.
Each cycle node has even degree by bipartiteness.

Divide the edges of `W` into **pieces**.

* Each edge between path nodes gives one piece. This includes a loop at a path node.
* Delete the path nodes. Each component on cycle nodes gives one piece with all its edges to path nodes.

Each piece meets a path node by connectivity of the exterior.

**Parity test.** Give each piece one of the letters `X,Y`.

* A piece with letter `X` can meet only paths with the same `X_j`.
  For letter `Y` all the paths must have the same `Y_j`.
* At each path node the number of incidences with pieces of letter `X` must be even.
  The number for `Y` is then also even.

These are linear equations on one bit for each piece.
A piece that meets two different types has at most one possible letter.
A piece that meets only one type has two possible letters before the parity conditions.

## Names for a specified pair

Fix two extensions `F,F′` of `N,N′`. Use a bit for the complement of each color.
On each exterior path `j` let `x_j,y_j` be the blue complement bits on its spokes for `F,F′`.
On each exterior cycle use the bits on one edge as an initial choice.
The sum `z_j = x_j + y_j` is constant along the path or cycle.
All sums of bits in this proof are modulo two.

**Pair test.** At each cycle node one can replace `(x_j,y_j)` by `(x_j + 1,y_j + 1)`.
At path nodes keep the specified bits.
A cover for this pair exists if and only if some such choices and bits `λ_e` on `W` satisfy

```text
Σ_{e at j} λ_e = 0                         at each node j,
x_i + x_j = (1 + λ_e)(z_i + z_j)          on each edge e = ij.
```

For a one the `x` bits must agree. For a zero the `y` bits must agree.
The equations are linear since all `z` bits are fixed.

### Necessity

Give each class of a cover for the pair four bits for its selection in these sums.

1. The red difference `C`.
2. The red complement of `F`.
3. The blue complement of `F`.
4. The blue complement of `F′`.

Each edge has a pair of names. The sum of the two names gives its four membership bits.
Each pair has distinct names since the second and third sums have no shared zero edge.
The three pairs at a vertex form the sides of a triangle.

The first bit is constant in the exterior since that graph is connected.
On `C` each pair has one name with the opposite first bit.
These names agree all along `C` by the triangles at its vertices.
Translate all names by a fixed vector.
Make the exterior first bit zero and the shared name on `C` equal to `(1,0,0,0)`.

Omit the first bit in the exterior. The sum on a shared red edge is `r = (0,1,1)`.
At a spoke of path `j` the two names must be

```text
A_j = (0, 1, 1 + y_j),      B_j = (1, 1 + x_j, 1).
```

The two edges of `C` at the spoke are red in opposite colorings.
Their names of first bit zero give the displayed pair.

Follow the exterior path. At each internal vertex one name stays fixed and the other changes by `r`.
The pair on the incident red edge is the name that changes and its new value.
Thus the two names stay in the two sets `{A_j, A_j + r}` and `{B_j, B_j + r}`.
Use zero for a change in the first set and one for a change in the second set.
The two spokes have the same pair. Thus each kind of change occurs an even number of times.

On an exterior cycle start with the pair on one edge.
The names have different leading bits since this edge is off `M`.
Each belongs to a set of the indicated form for a unique choice of `x_j,y_j`.
The sum of the last two bits on the edge gives `x_j + y_j = z_j`.
Thus the choice is one of the two allowed choices.
A circuit returns to the same pair and thus also has even counts.

A red edge must use the same set at its two ends.
Thus the change bit `λ_e` and the selected `x` or `y` bits must agree.
This gives the equations.

### Sufficiency

On `C` use the shared name and the second name from each edge sum.
This gives the displayed spoke pairs.
On a cycle the initial pair can always give the required sum by a choice from each of the two sets.
In fact their four possible pairs have the two sums that differ by `r`.

Use the changes `λ_e` to continue each path or cycle.
Each next edge has the required sum since the two blue bits change together.
By parity each path or cycle ends with its initial pair.
The equations on the red edges give one pair for each edge.

The three pairs at each vertex form a triangle.
Thus each name gives an even class, and each edge has two distinct names.
The four bits generate all the required complements.
The second red complement differs from the first by `C`.
In each coloring the green complement is the sum of the red and blue complements.
This proves the pair test.

## From all pairs to one choice of letters

Suppose condition 1 holds.
The proof needs only two pairs for each path type. Use `z = 1` on all cycle nodes in these pairs.
For each incidence of a path `j` with a piece `D` write `u` for the change bit on that edge.
The [equations in Lean](PeripheralPieces.lean) use a single bit `q_D` on the piece with

```text
q_D = x_j + (1 + u)(1 + x_j + y_j).
```

For a piece on cycle nodes use their shared `x` bit.
The pair test gives the equation at each incidence.
For one edge between paths, the two expressions agree by the edge equation.
In each instance the bits `u` sum to zero at each path node.

Let two paths at one piece differ on the two type coordinates.
Use the first type `(X*,Y*)` in this test.

```text
x_j = [X_j = X*],   y_j = [Y_j ≠ Y*].
```

The two paths have `(x,y) = (1,0)` and `(0,1)`.
The equation forces `q_D` to equal zero and one, a contradiction.

Thus each pair of types at a piece shares a coordinate.
They must all share one coordinate.
Indeed, if two types differ on `Y` and agree on `X`, a third type must have this same `X`.
Exchange coordinates for the other possibility.

All parity conditions must hold for the same letters.
For the second test at type `(X*,Y*)` use a pair of extensions with

```text
x_j = [X_j = X*],   y_j = [Y_j = Y*]       at each path node,
z_j = 1                                    at each cycle node.
```

At a path of the fixed type `x = y = 1` and `z = 0`.
In a piece incident to this type, all other types have `z = 1`.

For a piece on cycle nodes, the `x` bits on the cycle nodes are constant by connectivity.
They also agree with those of all other types at the piece.
Thus all edges from this piece to paths of the fixed type have the same `λ`.
If the only shared coordinate is `X`, this bit must be one.
If it is `Y`, the bit must be zero.
The same rules hold for a single edge between path nodes by the pair test.

Use this bit for the letter, with one for `X` and zero for `Y`.
The parity equations hold at all path nodes of the fixed type.
Repeat for each type.
All pieces incident to different types have forced letters. Thus these choices agree.
This proves 4. There are at most `|C|/2` path types, so the number of tests is at most `|C|`.

## One cover for all pairs

Suppose condition 4 holds. Give each edge the bit of its piece.
For each pair of extensions use the same `x` value in each piece of letter `X`.
The known `z` value gives the other bit at each cycle node.
For letter `Y` use the same rule with `y`.
These assignments satisfy the pair test.
At a cycle node all edges have the same bit and the degree is even.

The choices of the change bits are independent of the extensions.
Use vectors of names indexed by all pairs.
On `C` the shared name is in the same position in each pair.
In the exterior the leading bit distinguishes the two names on each path or cycle.
The same name changes in each coordinate at each vertex.

On a shared red edge, order the two names by the blue complement bit for `F`, which changes by one.
Thus the vector pairs form triangles. They supply a single cover for all the extensions.
This proves 2.

A switch of blue and green on one complementary cycle changes the blue complement by that cycle alone.
By the [odd path criterion](TaitFlips.md#a-local-criterion-on-a-peripheral-cycle) there is a perfect matching disjoint from `N` and `N′`.
Use it as the green class in an extension. Thus 2 implies 3.

Conversely the cycles in 3 give each red complement by their sum.
Use the disjoint matching as the green class in one extension of each red matching.
The sum of the red and green complements gives the blue complement.
Switches on the individual complementary cycles give all choices. Thus 3 implies 2 and 2 implies 1.

## When the parity condition adds a restriction

Form a bipartite multigraph `K`. The edge of path `j` joins `X_j` to `Y_j`.
The graph is connected since consecutive paths at an edge of `C` share a cycle on one side.
If `K` is a tree, it suffices to test each piece for a shared coordinate.
To prove this, select an admissible letter for each piece.

Mark edge `j` of `K` if the incidence count of letter `X` at path `j` is odd.
The same test with letter `Y` gives the same mark since each path node has even degree.
Each piece has an even number of incidences with path nodes by even degree at its cycle nodes.
All these incidences contribute to the same vertex of `K` for its selected letter.
Thus the marks form an even edge set, which is empty on a tree.

### The first possible length

Let `|C| = 2k`. The graph `K` has `k` edges.
Its number of vertices has the parity of `k + 1`.
To see this, read the paths as a bijection between the `k` left vertices and the `k` right vertices of `C`.
Compose with the inverse of each of the two alternate bijections on `C`.
The cycles of the two permutations count the vertices on the two sides of `K`.
The product of the signs is the sign of a single `k`-cycle. This gives the parity.

If `k ≤ 4` and `K` is not a tree, it has at most `k − 1 ≤ 3` vertices.
One side is a singleton. Give all pieces its letter. This satisfies the parity condition.

The bound is sharp. Use the cycle `a₁ b₁ a₂ b₂ … a₅ b₅ a₁`.
Use the exterior paths `j_i = a_i y_i x_i b_{σ(i)}` and the matching below.

```text
σ = (1 3 5)(2 4),       M = {x₁y₃, x₃y₄, x₄y₂, x₂y₅, x₅y₁}.
```

The graph is cubic and bipartite. The exterior vertices form a cycle of length ten.
Use `N` with the edges `b_i a_{i+1}` and `N′` with the edges `a_i b_i`, in each instance with `M`.
The paths in the cycles give these partitions.

```text
X     {1,3,5}   {2,4}
Y     {1,3,4}   {2,5}
```

Each piece is one edge between paths with a shared coordinate.
But the edge from path 3 to path 4 needs `Y` and the edge from path 4 to path 2 needs `X`.
Thus path 4 violates parity. No letter choice works.
The [odd path criterion](TaitFlips.md#a-local-criterion-on-a-peripheral-cycle) still gives a cover for some pair.
This distinguishes the two quantifiers even for a single peripheral flip.
