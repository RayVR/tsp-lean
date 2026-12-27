# Three binary lines and four spare edges

[Tour theorem](TripleLines/Tours.lean) · [Four-edge cuts](TripleLines/Splice.lean) · [Root prices](TripleLines/Root.lean) · [Open conjectures](FourThirds.md)

## Result

Give a loopless quartic multigraph `G` a proper edge coloring with four colors.
Each vertex has one edge of each color. Delete one color to get a cubic graph `H`.
For each of the four choices assume these [two cut properties](TripleLines/Count.lean).

1. Each nontrivial cut has size three or more.
2. If three shores partition `H` and all three boundaries have size four, none has size six in `G`.

Here a nontrivial cut has two nonempty sides.
No bipartition of the vertices is necessary. The first property implies minimum cut four in `G`.
Use the [subtour point](RegularGraphPoint.lean) `x` with weight one half on each edge copy.

**[Theorems in Lean](TripleLines/Tours.lean).** Select the start. Each list works for all symmetric metrics `c` on the same `n` cities.

| Choice before the metric | Number of tours | Upper bound on mean cost |
| --- | ---: | --- |
| A set `Z` of up to four edges | `12` | `(4/3)c·x − c(Z)/6` |
| Equal savings on all edges | `6n` | `(4/3 − 2/(3n))c·x` |

The [sum of the three split prices](TripleLines/Root.lean) is nonpositive for all admissible prices at each root.
The [median inequality](Complementary.md#the-two-price-inequalities) is open for these graphs.

All three conclusions extend to repeated joins across four-edge cuts.
Use the same color on each port in the two contractions.
Each contraction has four distinct colors at its new vertex. Thus a permutation of the names suffices at each join.
The [Lean composition proof](TripleLines/Splice.lean) takes the common coloring as input.
It does not require the two cut properties on the joined graph.

## The common bound

There are six factors, one for each unordered color pair.
For a set `P` of paid edges, contract each edge not in `P`.
Keep the edges of each factor for free in its own test.
Write `dᵢⱼ` for the number of components in that test minus one. Put `D = ∑ dᵢⱼ`.

The [reserve theorem](TripleLines/Budget.lean) gives

```text
D = 0    or    2D + 4 ≤ |P|.
```

This holds for all paid sets. It also holds for arbitrary labels constant on the free edges and on the two colors.
In that version each deficit is the number of labels minus one.

**Twelve tours.** Use each factor two times. Each edge occurs six times.
Across the twelve rows [integral connector packing](RepairLaw.lean) needs `2D ≤ |P ∖ Z|` for each `P`.
Thus disjoint connectors can avoid `Z`.

Use two copies of each connector. Apply metric shortcuts.
Each edge has total multiplicity at most eight before shortcuts. On `Z` the bound is six.

**Strict bound.** Use each factor `n` times. The order `n` is even.
Permit `n/2 − 1` connectors on each edge. For `D > 0` use `|P| ≤ 2n` to get

```text
nD ≤ n(|P| − 4)/2 ≤ (n/2 − 1)|P|.
```

Each edge has total multiplicity at most `4n − 2`. Divide by `6n`.

**Prices.** After root deletion, select a paid set of interior edges. Add the root and pay its four edges.
The two ends of a factor at the root have the [same interior label](PartRoot.lean) by parity.
Thus the extension has the same deficit.

The four spare edges pay for all the new edges in the test.
This gives the [interior rank bound](TripleLines/Root.lean) with mass `1/3` on each split and capacity `1/6` for each edge.
The [three state prices](PartColors.lean) at each other vertex have nonpositive sum.

## Why the part count fails

Use a simple quartic graph with a proper four-coloring. Delete the root.
Set one matching free and give all other interior edges price one.
The free parts are `n/2 − 1` pairs and one singleton. The paid set has size `3n/2 − 3`.

The [previous sufficient test](PartPrices.lean) asks for `2(m + q − 1) = 2n − 4` paid edges.
Here `m` counts parts and `q` counts even parts after deletion.
The test fails for all `n > 2`. This refutes the count as a universal method, even for the graphs below.

## The rank saving

Use the full graph. For a partition into `M ≥ 2` free parts let `q` count the even parts.
A part is even if its number of vertices is even. Write `t` for the number of even parts with boundary six.

[Each cut](TripleLines/Budget.lean) has four or more edges.
On an even part each color crosses an even number of times.

A color that crosses uses two or more edges. The other three need three or more. The total is even.
Thus each even part needs eight edges unless its boundary has size six.
At size six the [four counts](TripleLines/Colors.lean) are `2,2,2,0` in some order.

Consequently `2(M + q) ≤ |P| + t`.
The [new rank estimate](TripleLines/Six.lean) pays the full difference.

```text
2D + 4 + t ≤ 2(M + q).
```

Select three colors `a,b,c`.
Mark each even part with six exits if one of the three colors misses its boundary.
Write `T` for the marks. Each has four exits in the triple, two of each of two colors.

Use binary functions `x` of the `bc` labels, `y` of the `ac` labels and `z` of the `ab` labels.
Each function has one value on each free part. Put `s = x + y + z`.

The [addition map](PartDimension.lean) has kernel of dimension two.
Indeed, in a relation, each function is constant along all three colors. Their union is connected.
Its image `W` has dimension `d_bc + d_ac + d_ab + 1`.

Use the binary dot product on odd parts. The form vanishes on `W`.
Two terms in a product share a color. The [vertex sum](PartTriple.lean) cancels along that matching.

Let `R` contain all vectors supported on `T`. The form also vanishes on `W + R`.
The radical has dimension `q`. Thus `dim(W + R) ≤ (M + q)/2`.

Put `L = W ∩ R`. The [binary plane argument](TripleLines/Plane.lean) gives `3 dim L ≤ 2|T|`.
Subtract `dim R = |T|` and add `dim L`. This yields the [triple estimate](TripleLines/Deficit.lean)

```text
6(d_bc + d_ac + d_ab) + 6 + 2|T| ≤ 3(M + q).
```

Add the four estimates. Each pair occurs two times. Each of the `t` parts has a mark three times.
Division by six gives the stated bound. For one free part all six deficits are zero.

## The three lines

For each `s ∈ L` select a representation `s = x + y + z`. The choice need not be linear.
At each part use these three functions of `s` with values in the binary plane.

| Edge color | Value | Reason for transmission |
| --- | --- | --- |
| `a` | `(y+z,y) = (x+s,y)` | The labels `y,z` are constant along `a`. |
| `b` | `(x,x+z) = (x,y+s)` | The labels `x,z` are constant along `b`. |
| `c` | `(x,y)` | The labels `x,y` are constant along `c`. |

Their differences use the three lines of the [four-end plane](BoundaryFlags.md#the-space-at-four-ends).
On unmarked parts the three functions agree. At a mark keep the two functions for the two exit colors.
At an unmarked part keep two copies of the common function.
The two functions agree on an input if and only if that coordinate of `s` is zero.

Let `m` count the distinct functions. The [dimension lemma](TripleLines/Detection.lean) gives `dim L + 1 ≤ m`.
If a coordinate is nonzero on `L`, restrict the domain to its kernel.
This costs one dimension and identifies two distinct functions. Induct on `m`.

For `m > 1` select one function `p`.
A switch for `p` is a part with one copy of `p`.
Use all parts with two copies and an arbitrary subset of the switches.

The [cut count](TripleLines/Transmission.lean) in the triple is at most two edges for each switch.
Indeed, an edge transmits one function. At one end of a crossing edge, the side differs from the test for `p`.
Only one color at that switch can cause the difference.

**[Switch count](TripleLines/Count.lean).** There must be two or more switches by minimum cut three.
Assume there are only two, `X,Y`, and `M ≥ 3`.
On one side there is a nonempty set `U` of parts that cannot switch. Use that side.

The cuts of `U`, `U ∪ X` and `U ∪ Y` have sizes from three to four.
Write `b` for the first size. The number of edges from `U` to `X` is

```text
(b + 4 − |δ_H(U ∪ X)|)/2 ≥ b/2.
```

Equality forces `b = 4` by parity. The three shores `U,X` and their joint complement would contradict the second cut property.
Thus each switch uses more than half the edges of `U`, a contradiction.

Each switch counts for at most two functions. Thus `3m ≤ 2|T|` for `M ≥ 3`.
For `M = 2` use `2m ≤ 2|T| ≤ 4` and `dim L ≤ m − 1`.
The two bounds give the required dimension estimate. For `m = 1` the dimension is zero.

## Composition at a four-edge cut

Let `D₁,D₂` be the sums of deficits on the two shores before contraction.
Each pair meets the cut in two edges. Its label at the new vertex is the [common value](TripleLines/Shared.lean) on those two edges.
For each pair subtract one from the number of common labels. Sum these differences to get `J`.
Inclusion and exclusion give `D = D₁ + D₂ − J`.

If `D > 0` put a shore with positive deficit first.
On the second contraction pay all four ports and the paid interior edges. The reserve gives `2D₂ ≤ |P₂|` for the interior cost.

On the first contraction keep the paid edges of `P` except those internal to the second shore.
A free port can differ from the new vertex only if its label is a second common value for that pair.
Only the two other ports can do this. Thus `2J` additional edges suffice.

The first contraction gives `2D₁ + 4 ≤ |P| − |P₂| + 2J`.
Add the two bounds to get the [same reserve](TripleLines/Splice.lean), with no loss per join.

## A family with six-edge cuts

The arguments in this section are written proofs. The tour and composition theorems above have Lean proofs.

**Base graph.** For `m ≥ 3` use two copies of `(ℤ/mℤ)²` with coordinate vectors `a,b`.
Join left `v` to right `v+d` for `d ∈ {0,a,b,a+b}`. Give each offset a distinct color.
For two distinct offsets the difference has order `m`.
Each factor has `m` cycles of length `2m`. Thus the number of components before repair has no fixed bound.

The two left vertices `0,a` and the two right vertices `a,a+b` form a square with cut size eight.
The [size test at four vertices](TenCutTours.md#which-cuts-count) needs ten edges.

In each cubic graph the three offsets reduce to `0,a,b` by translation and a change of basis with determinant `±1`.
A shore with sets `X,Y` of left and right indices has cut size `∑ |(X+d) △ Y|` for these three offsets.
Assume the cut has size four or less. Its two counts differ by at most one.

- For equal counts one offset has difference zero. Use this offset as zero and the other two as the new basis.
  Then `Y = X`. If one shift gives `X` again, the other changes a multiple of `m` entries in each direction.
  Thus each shift must change one entry in each direction on a nontrivial cut.
- For unequal counts put the smaller set on the left, with offsets negated if necessary.
  Each translate of `X` lies in `Y` of size `|X| + 1`. Thus each shift adds at most one entry to `X`.
  If one shift gives `X` again, the other must do the same. This gives a singleton shore.

The remaining sets have a single incomplete row and a single incomplete column.
All other rows and columns are constant. At their intersections those constants must agree.
Only the intersection of the two partial lines can differ. Thus `X` is a singleton or its complement.
For unequal counts, a singleton cannot have its three translates in a set of size two.

It follows that cuts of size three isolate a vertex. Cuts of size four isolate an adjacent pair.
No smaller cut occurs. Three shores of width four would imply an order of six. Thus the two hypotheses hold.

**Join at six edges.** Use two such graphs. Delete the ends of a color-zero edge on each.
Join the six ports by color, left to right. Permute the three nonzero color names on the second graph first.
Give the diagonal `a+b` different names in the two graphs.

To check the cut hypotheses, select a deleted color for the cubic test.
Write `u,v` for the two removed vertices of each initial cubic graph.
Their joint boundary has size `k = 4` for adjacent ends and `k = 6` for nonadjacent ends.
All `k` ports have distinct surviving ends by bipartiteness and the simplicity of the base graph.

Split one piece into two nonempty sets. Let `q` count internal edges across this split and `p` count ports on the first set.
In the initial cubic graph the two boundaries have sizes `p+q` and `k−p+q`.
Each has size three or more. These facts force `q ≥ 2`.

- For `q ≤ 1` and `k = 4` the two sides would be singletons.
  For `k = 6` a side has width at most four. It has one or two vertices, each with at most one port.
  A singleton has two internal exits and an adjacent pair has two or more. These bounds contradict `q ≤ 1`.
- If `q = 2`, one side has width at most four unless `k = 6` and `p = 3`.
  One of `u,v` has two or more neighbors in the first set. Add that vertex to the set.
  Its previous width five decreases to four or less. But the enlarged set and its complement each have three or more vertices.
  Thus the exception is impossible.

Consider a cut of size four or less that splits the two pieces. Then `q = 2` in each piece, with no crossing port.
Each small side is a singleton with one port or an adjacent pair with two ports.
The port counts force the two small sides to face each other and have the same size.
Two singletons isolate an adjacent pair in the join.

Two pairs imply `k = 6`. For `k = 4` the opposite set in the piece would also have width four.
For `k = 6` the two ports of the pair complete a path of length three from `u` to `v`.
The removed edge had offset zero. Thus the path offsets from `{a,b,a+b}` satisfy `d₁ + d₃ = d₂`.

Thus the two end colors are the names of `a,b`.
The different diagonal names preclude agreement on both ports.

A cut that splits only one piece is a cut of its initial cubic graph with `u,v` together.
With no split the only nontrivial cut is the join itself.
Thus only singleton cuts, adjacent pairs and the join can have width four or less.

Each piece has `2m² − 2 ≥ 16` vertices.
Three shores of width four would need two disjoint pairs and one more shore.
Its complement of size four rules out a third width of four.
This proves the hypotheses with a six-edge cut between two large cyclic shores.

## Why minimum cut three alone fails

This is a written counterexample for a **fixed** coloring. The excess in the six deficits is unbounded.
It applies even to simple bipartite graphs in which each four-edge cut isolates a vertex.

Use `m ≥ 7` coprime to six. Index `m` disjoint squares `uᵢ vᵢ wᵢ xᵢ` modulo `m`.
Make a cubic graph `K` with the following color classes.

| Color | Edges |
| --- | --- |
| `a` | `uᵢ vᵢ` and `wᵢ xᵢ` |
| `b` | `uᵢ xᵢ` and `wᵢ vᵢ` |
| `c` | `wᵢ uᵢ₊₁` |
| `d` | `vᵢ xᵢ₊₂` |

If `a` or `b` is removed, the other three colors form a Hamiltonian cycle.
Start at `wᵢ` with color `c`. Four steps give a change of index `−1` or `3`.
If `c` or `d` is removed, the squares form a ring with steps two or one.
Thus deletion of each color leaves a connected graph without bridges.
It follows that `K` has minimum cut three. A cut of size one or two contradicts the deletion test for a color on the cut.

Replace each vertex of `K` with a pair of vertices in layers zero and one.
Add a rung between them with the missing color.
Replace each edge by its two copies between opposite layers, with the initial color.
This gives a proper four-coloring of a simple bipartite quartic graph `G`.

**Cuts.** Remove a color `j`. Write `B` for the graph after removal of `j` from `K`.
For a cut in the lift let `A` be the pairs wholly on the first side and `C` those wholly on the second.
The other pairs are split. The cut has size at least

```text
|δ_B A| + |δ_B C| + number of split pairs with a surviving rung.
```

If `A,C` are nonempty the first two terms give four or more.
If all pairs split, the rung count gives `2m` or more.
In the remaining nontrivial cuts one of `A,C` is empty and there is a split pair.
The first two terms give two or more. One surviving split rung suffices.

If no split rung survives, then `j` is `c` or `d`.
Each split pair has degree three in `B`. The vertices of `B` for these pairs induce a subgraph of a matching.
A single such vertex has three exits and two or more have four or more exits.
This proves minimum cut three for each triple.
With no color removed, the same count uses minimum cut three in `K` and all rungs.
Each cut of size four in `G` therefore isolates one vertex.

**Deficits.** Give the rungs price zero and the other `12m` edges price one.
After contraction the factors have the following component counts in `K`.

- `ab` has `m` squares.
- `cd` has `2m` independent edges.
- Each other pair has `m` paths on four vertices. The two ends of each `c` or `d` edge have distinct partners in the square matching.

Thus `D = 7m − 6`. Even `2D ≤ 12m` fails.
Thus the second cut property has a role in the proof.

**Change of rows.** The [twisted lift theorem](Rungs.md) gives `5/4` on this entire family.
The base is `K`, and all twist bits are one.
The [exact schedule](Rungs/Lists.lean) gives each edge rate `5/8` before shortcuts.
The construction needs no proper coloring.

## Open step

The plane argument uses the second cut property only to rule out a value with two switches.
The example shows that the loss can persist across the four triples.
Can a change of color on selected alternating cycles, or a mixture of colorings, always pay for the split prices on bipartite atoms?
