# Which pairs of Tait colorings have one cycle double cover?

[General lists of six](MatchingPlanarity.md) · [Peripheral flips](TaitFlips.md) · [All extensions of a flip](PeripheralCovers.md)

A **Tait coloring** on a cubic graph is a proper edge coloring with three colors.
A **cover** here is a cycle double cover. Its classes are even edge sets.
Each edge belongs to two distinct classes.
The cover generates a coloring if the complement of each color class is a symmetric difference of its classes.

These results have written proofs.

* A linear system on connected blocks characterizes generation of two specified Tait colorings by one cover.
  It applies to all finite loopless cubic multigraphs with two such colorings.
* A cover exists with at most four relative permutations. Five can give failure.
  Two Kempe switches always give a pair with a cover. Three can give failure.
* On a connected Pfaffian cubic bipartite multigraph, planarity is equivalent to generation of each pair by some cover.
* For all connected cubic bipartite multigraphs the open implication reduces to simple non-Pfaffian cubic braces of girth six or more with one Kempe class.
* The same reduction on simple cubic braces holds for pairs with a single peripheral cycle as the red difference.

In the last statement, a **brace** has the extension property for two disjoint edges.
[Lean proves the arc obstruction](AlternatingArc.lean) and a [parity criterion for peripheral flips](PeripheralPieces.lean).

The [test with six arbitrary perfect matchings](MatchingPlanarity.md) characterizes planarity on cubic bipartite graphs.
A list of six that covers each edge two times need not split into two colorings.
The Berge–Fulkerson conjecture asks for the existence of one such list on each bridgeless cubic graph.
The [equivalence with two covers](CycleCovers.md) allows different covers for the two groups.

## The block test

Use the three nonzero vectors of `V = 𝔽₂²` as colors.
Let `F,Y` be the two colorings.
At each vertex `v` a permutation `π_v` takes the three incident colors of `F` to those of `Y`.
Each permutation gives a linear map on `V`.

Form the blocks by connectivity along edges with equal endpoint permutations.
Keep the edges between different blocks and their colors in `F`.
Let `∂B` be the set of edges from block `B` to other blocks.

**Theorem.** One cover generates `F,Y` if and only if vectors `s_B ∈ V` and bits `λ_e` satisfy

```text
s_B + s_D = λ_e F(e)             for each edge e from B to D,
Σ_{e ∈ ∂B} λ_e = |B| mod 2       for each block B.
```

### Names at a vertex

A cover for the pair can use names in `V × V` with sum `(F(e),Y(e))` on each edge.
In fact each coordinate of the color vector is one matching complement.
Give each class the bits for its selection in these four sums.
In the other direction, each name gives an even class if the three pairs at each vertex form a triangle.
Two coordinates of a coloring give the third complement by addition.

At a vertex the three pairs in a cover form a triangle by even incidence.
After projection to the four bits the three names stay distinct since no edge sum vanishes.
They have the form

```text
(u_v, w_v) + (c, π_v c),    c ∈ V − {0}.
```

To see this, index each name by the `F` color of the opposite edge.
The sum of two different indices is the third index.
Thus subtraction of the displayed color terms gives the same translation for all three names.

Let `δ_e` indicate different permutations at the ends of `e = vw`.
The two permutations agree on `F(e)`.
If they differ, one exchanges the other two colors relative to the other permutation.
The unordered pairs on `e` agree if and only if some bit `b_e` gives

```text
u_v + u_w = b_e F(e),
w_v + w_w = (b_e + δ_e) Y(e).
```

A first bit of one exchanges the indices of the two names.
For different permutations use the opposite choice in the second coordinate.

### Elimination of the translations

Let `L_F` be the space of bit vectors `b` with a solution of the first translation equation.
Define `L_Y` in the same way. A cover exists if and only if `δ ∈ L_F + L_Y`.

Use the binary determinant `det(a,b) = a₁b₂ + a₂b₁`.
For a solution of the first equation put `h(e) = det(F(e),u_v)`.
This value agrees at the ends. It gives an even edge set since the three incident colors sum to zero.

In the other direction, each even set `h` gives unique vectors `u_v` by this formula.
Two incident colors form a basis and the third equation follows by parity.
Agreement on each edge puts the translation difference in the span of its color.

Thus `L_F` is the image of the even sets by a linear map `b_F`.
Use a cyclic order of the colors.
At each end of `e` select the edge with color next after `F(e)`.
The sum of their `h` values is `b_F(h)_e` by the determinant equation.
Use the same order for `Y`.

Changing the selected edge at one end adds `h(e)` by even incidence.
The cyclic orders at the two ends differ in relative parity if and only if `δ_e = 1`.
It follows that

```text
b_F(h) + b_Y(h) = δ h
```

with pointwise multiplication.
Thus `δ ∈ L_F + L_Y` if and only if `δ(1 + h) ∈ L_F` for some even set `h`.
The translation must then be constant in each block.
On the boundary take `λ = 1 + h`. This set has odd degree at each vertex before restriction.
Summation in a block gives the required parity.

For the other direction, extend the boundary bits to an odd edge set.
In each block the vertices with a parity error are even in number.
Pair them and add paths in the block modulo two.
The complement `h` is even and `δ(1+h)` satisfies the first equation by the block vectors.
This proves the test.

## Four relative permutations suffice

The possible neighbors of a permutation have the opposite parity.
There are three such permutations, one for each color fixed by the relative transposition.

If at most two permutations of each parity occur, each block omits a boundary color.
The matching of that color pairs its vertices internally.
All blocks thus have even size. Use zero vectors and zero bits.

If only one parity occurs, all blocks are even and the zero solution works.
The last possibility has three permutations of one parity and one permutation `π` of the other.

Select one color `c`. Mark the boundary edges of that color with bit one.
Give vector `c` to each block of the unique type adjacent to `π` by that color. Give zero to the rest.

At a block of type `π` the number of incident edges of color `c` on the boundary has the parity of its size.
At each other block the boundary has only one possible color and has even size.
Thus all the equations hold.

A Kempe switch exchanges two colors on one cycle of these colors.
At each vertex two switches give a product of zero, one or two transpositions in order.
This gives at most four permutations.

## A sharp obstruction at a trisum

Identify the squares `u v x y u` of three cubic braces, then delete the square edges.
Write `H_i` for the part of brace `i` off the square.
Each `H_i` is connected and has one edge to each of the four square vertices.
See the [proof of this property](MatchingPlanarity.md#a-trisum-of-cubic-braces).

Number the colors `1,2,3` with cyclic indices.
In brace `i` use a perfect matching with the exterior edge at `u` and the edge `xy`.
It also uses the exterior edge at `v`.
Give the matching color `i` and alternate the other two colors on its complementary cycles.
The two exterior edges at `x,y` have the same color.
They are the first and last edges of a five-edge path through `x,v,u,y` in the complement.

After the removal of the square, use these spoke colors in order `u,v,x,y`.

| Coloring | Spokes of part `i` | Interior of part `i` |
| --- | --- | --- |
| `F` | `i, i, i+1, i+1` | The extension above with this color order |
| `Y` | `i, i, i+2, i+2` | Exchange `i+1` and `i+2` in `F` |

This gives two Tait colorings of the trisum.
The three parts have the three transpositions as their permutations.
The four other vertices are singleton blocks. The permutation is the identity at `u,v` and a three-cycle at `x,y`.

In the block equations let `b_i` be the bit from `u` to `H_i` and `d_i` the bit from `x` to `H_i`.
Let `c_i` be the vector of color `i`.
Then

```text
s_u + s_x = b_i c_i + d_i c_{i+1}.
```

Use the determinant with `c_i`. This gives `d_i` since distinct colors have determinant one.
Sum on `i`. The left side gives zero since the three colors sum to zero.
But `Σ d_i = 1` at the singleton `x`. This is a contradiction.

### Three switches can fail

Use three cubes in the trisum.
Each `H_i` is a square `u_i v_i x_i y_i u_i` with spokes to `u,v,x,y` in that order.
The four edges of the square in this order have `F` colors `i+1, i+2, i, i+2`.
These switches in order give the coloring `Y` in the table.
Each row alternates the specified two colors at the time of the switch.

| Colors | Cycle in order |
| --- | --- |
| `2,3` | `x x₁ v₁ u₁ y₁ y y₂ x₂ x` |
| `1,3` | `u₂ v₂ x₂ y₂ u₂` |
| `1,2` | `x x₂ y₂ y y₃ u₃ v₃ x₃ x` |

Thus the example uses five relative permutations and has Kempe distance three.
These are the minimum possible numbers for failure.

## Reduction of the planarity question

In a plane graph the face boundaries generate the cycle space.
A connected cubic bipartite graph has no bridge. Thus its face boundaries give a cover for all pairs.

For the other direction use the [small cut reduction](MatchingSigns.md#small-cuts).
A pair on a closure extends to the full graph by two colorings of the other closure.
Permute the three colors independently for each coloring to agree at the cut.
A cover of the full graph restricts to the closures by even incidence on the cut.
Thus a counterexample of minimum size must be a simple three-connected cubic brace.

### Pfaffian graphs

The [structure theorem for Pfaffian braces](https://thomas.math.gatech.edu/PAP/pfafsurv.pdf#page=8) leaves the trisum and the Heawood graph in the nonplanar case.
The trisum argument applies above.

Write the Heawood graph as the cycle modulo fourteen with chords `2k — (2k + 5)`.
Use `C = 0 1 2 3 4 5 0`.
The other eight vertices have a connected induced graph and a perfect matching

```text
6—11,  7—8,  9—10,  12—13.
```

Extend it by the two alternate sets on `C`.
The exterior path `0 13 8 9 4` has even length and uses no matching edge.
Thus the [arc test](TaitFlips.md#a-test-on-an-arc) excludes a cover.

To apply this result to a Pfaffian graph before the cut reductions, each closure must also be Pfaffian.
A negative balanced list on a closure extends with its sign unchanged.
The [sign characterization](MatchingSigns.md) thus gives the required inheritance.
This proves the equivalence for Pfaffian cubic bipartite multigraphs.

### A square in a non-Pfaffian brace

Use a square `a t b r a`.
By [Giannopoulou and Wiederrecht, Proposition 1.13](https://arxiv.org/pdf/2110.02013#page=6) this square belongs to a conformal odd subdivision of `K₃,₃`.
A square in such a subdivision has four branch vertices and four single edges.
The other two branches give disjoint exterior paths `P` from `t` to `r` and `Q` from `a` to `b`.
Each has even length.

The union of these paths and the square omits only the interior of one odd segment in the subdivision.
Thus the vertex complement of this union has a perfect matching.

Use the alternating cycle `C` with the two-edge arc `a r b` and the path `Q`.
Use alternate edges on `C`.
Match `P` with `r` removed. Use the matching off the union.
The path `a t b` has even length and no edge of the matching.
The path `P` puts `r` in the same exterior component.
No other exterior component can meet the open arc `a r b`.
This proves failure by the arc test.

### A single peripheral flip at a square

The proof for a square in a non-Pfaffian brace also gives a peripheral flip.
Apply the [flip theorem](TaitFlips.md#flips-on-peripheral-cycles) to `C`.
Keep the exterior component that contains `a,t,b,r` fixed.

Some peripheral flip must change the matching at `r`.
It uses `a r b` since the third edge at `r` stays fixed.
The edges at `t` also stay fixed. Thus `a t b` gives the required even exterior path.

### A single peripheral flip in a trisum

Use the three braces with the square `u v x y u` as above.
In each brace use two perfect matchings.
One contains `uv,xy`. The other contains `xy` and the exterior edges at `u,v`.
Use the flip on the cycle of their difference through `uv`.
Replace it by peripheral flips with the exterior component of `xy` fixed.

One such flip uses `uv`. Its cycle `C_i` consists of `uv` and a path `P_i` through `H_i`.
It omits `x,y` since `xy` stays in the matching.
The complement of `C_i` in the vertices has a perfect matching `M_i` with `xy`.
Its induced graph is connected by peripherality.

Remove the edges of `C_i` and `M_i`. Remove also the two edges `uy,vx`.
The remaining paths pair `x,y` and the internal vertices of `P_i`.
There are two possibilities.

* In the first, a path connects `x` to `y`.
* In the second, the paths from `x,y` end at distinct internal vertices of `P_i`.
  Record the bipartition color of the end of the path from `x`.

If the first possibility occurs, select that brace and one other.
If all three have the second possibility, select two with the same recorded color.
Number the selected braces one and two.
Use `C = P₁ ∪ P₂` in the trisum. This is an induced cycle since `C_i` was induced in each brace.

Off `C` use `M₁,M₂` without `xy`.
In the third brace match `x,y` by their exterior edges and use `uv`.
Omit `uv` from this matching.

The vertex complement of `C` is connected.
The third part connects `x,y`. In each selected brace the connected complement of `C_i` loses only `xy`.
Thus each of its vertices keeps a path to `x` or `y`.

For equal recorded colors the two paths through `x` give one even exterior path of `C`.
This excludes a cover by the arc test.

Next let the first part have a path from `x` to `y` after the removals.
If an exterior path has even length, apply the arc test. Else all have odd length.
The third part supplies a single path `j₀` from `u` to `v`, since its two edges at `x,y` are in the matching.
All other paths have their ends in the interior of one of `P₁,P₂`.
Each side has such a path.

No path on the first side shares a [cycle index](PeripheralCovers.md#paths-and-pieces) with a path on the second side.
In fact each cycle index uses one alternate set of `C`.
At `u,v` that set uses edges of the same `P_i` since each `P_i` has odd length.
The cycle through `j₀` thus stays on that side apart from `j₀`.
The other cycles cannot change sides.

The first two parts of the vertex complement are connected to each other even without the third part.
The path from `x` to `y` in the first part replaces the deleted edge `xy` for connectivity in each selected brace.
Thus the contracted graph of paths and cycles connects the two sides without `j₀`.
Consecutive path nodes at a change of side belong to one piece.
It has no shared cycle index. This violates the [necessary condition for all extensions](PeripheralCovers.md#from-all-pairs-to-one-choice-of-letters).

This proof needs only the odd path test and the test for a shared coordinate.
It applies to each cubic trisum of braces.

### The remaining implication

By [the result on peripheral flips](TaitFlips.md#kempe-classes), more than one Kempe class also gives failure.
Thus only non-Pfaffian cubic braces of girth six or more with one Kempe class remain.
For each of their peripheral conformal cycles and each exterior perfect matching the [piece equations](PeripheralCovers.md) must hold in a counterexample.
Their necessity does not establish that such a counterexample exists.
