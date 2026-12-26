# Contractions for fractional cycles of arbitrary length

[Three short cycles](ThreeCaps.md) · [Exact repair of a return](CapReturn.lean) · [Representative sides](CapRepresentatives.lean)

Let `x` be a feasible half-integral subtour point whose half edges form vertex-disjoint cycles.
For cycles that meet at cities, first use the [circuit test](PentagonRanks.md#two-visits-at-one-city).
The unit edges give paths that pair the ports of these cycles.
If the point itself is a tour, the metric bound holds directly.

Contract the unit paths and the triangles. Each other cycle gives a cyclic word of the labels after contraction.
Keep all positions, also when a side becomes a loop.
Each nonconstant cut of the labels has four or more sides by the [necessary cut bound](RailNecessaryCut.lean).

**Theorem.** If the operations below give one label, the metric four-thirds bound holds at `x`.
The words can have arbitrary lengths.
For one `k > 0` the proof gives `12k` connected even spanning walks with total counts `16k x`.
One choice of `k` works for all positive path lengths with the same permutation of ends.
Metric shortcuts give one list of tours for all symmetric metrics.

For example, if the cycles have lengths at most five, [five labels in each block suffice](#five-labels-in-a-block).
There is no bound on the number of blocks or the number of cycles in a block.

This is a written proof. It uses the [three-word certificate](experiments/three_caps.py) for one operation.
Lean proves the [partition test](CapRepresentatives.lean) for representative sides and the [pair repair test](CapReturn.lean).

## The operations

A run is a maximal cyclic interval of one label.
For each word, use a convex polygon with one vertex for each **side** of the word, in cyclic order.
A port corresponds to the polygon edge between its two sides.
Use one triangulation of each polygon for all operations. An edge of the triangulation can be a boundary edge or a diagonal.
Select the triangulations for the full sequence of operations.

At each operation identify the specified labels in all words.
A side used to join two labels then becomes a loop. It cannot be used to join distinct labels a second time.

1. **Two sides of one word.** Use two sides between the same distinct labels.
   Their polygon vertices must be adjacent in the triangulation. Merge the two labels.
   A return `a x a` at three consecutive positions always works.
2. **Two sides of different words.** Use parallel sides between distinct labels and merge those labels.
   Put a link between the two words.
3. **Three runs.** Use a word with three runs. Its three sides between runs must form a triangle of the triangulation.
   Each other polygon vertex must be adjacent to a vertex of this triangle.
   Merge the three labels.
4. **A group of short words after compression.** Use at most three words with four or five runs each.
   In each word join the sides at the two ends of each run by a triangulation edge.
   Each nontrivial cut of their joint support must contain four or more sides of these words.
   Merge this support.
5. **One side for each choice of complement.** Select sides on a set of labels.
   Use at most one representative side from each component of the links between words.
   For each partition into `t` nonempty classes, count the `m` selected sides between classes.
   Require `2m ≥ 3(t−1)`. Merge the set.

Use these restrictions on the list of operations.

* The links of the second operation form a forest on the words. Include isolated words.
* In one tree of this forest use at most one word in the last three operations. It has only one use there.
* A word used for three runs must be isolated in the forest.

A two-run word needs only the first operation on its two sides between runs.
For the third operation a fan in each of the three polygons at the central triangle suffices.
Returns at consecutive positions impose no diagonal constraints.

## From a triangulation to a distribution of changes

Put a vertex in each triangular face.
Join faces across each diagonal. At each polygon boundary edge put a leaf incidence for its port.
Do this also for the initial triangles. A triangle has only one face.

Pair the leaf incidences by the unit paths. The result is a cubic multigraph.

This graph is connected and has no bridge.
For a contradiction, use two nonempty color classes with at most one edge between them.
The internal edges on the faces of each polygon form a tree.

Let one color have `n` vertices in `c` components of its internal forest.
The forest uses `2(n−c)` of the `3n` incidences. This leaves `n+2c` incidences.
At most one of these incidences goes to the other color.
Thus each color contains a complete path edge.

If a tree edge crosses, no path edge crosses. The two colors occupy two intervals on the split polygon.
Give each path its color. At most two initial sides cross.

If no tree edge crosses, each polygon has one color. Give a crossing path the color of one end.
Only the two sides at the other end can cross.
The induced cut on paths contradicts the four-side bound before contraction of triangles.

A loop in a connected cubic graph would make its remaining incident edge a bridge.
Independently, the number of vertices in a cubic graph is even. Thus this graph has no loops.

Use a [perfect matching cover](RationalSplitCover.lean) of `3k` rows with edge frequencies `1/3`.
Equivalently, the [parity lemma](ParityInterval.lean) applies with all vertices prescribed and all frequencies `1/3`.
On a two-edge cut the degree sum makes each shore even. The mean selected degree one forces a perfect matching.

Use a single copy of a path off the matching and two copies on the matching.
Give each polygon vertex a bit.
An edge of the triangulation has different bits if and only if its cubic edge is off the matching.
Each triangular face has two differences. This gives a unique extension from one bit.
For instance, extend from one face along the tree of faces.

Thus the two selections of sides are complements. The probability of a difference is `2/3` on each triangulation edge.

Use a single copy of a side for bit one. At each port the parity of the selected degree agrees with the path count.
At an initial triangle select the two sides with equal bits by making their bits one.
Each side then has frequency `2/3` and the triangle is connected.

## Choice of complements

Use four copies of each matching row.
A fair bit takes each value on two of these copies.
The links in a tree prescribe that the two indicated sides on each link have opposite bits.

For a fixed row, the choice on one word gives all the others in the tree. Each side has the root bit or its complement.
The relation can change with the row. A fair choice at the root thus gives a fair choice in the full tree.

**Three runs.** The three polygon vertices of the specified face have two differences.
Select the complement that selects two of them.
The two sides join the three labels. Each is selected with probability `2/3` by the matching law.

For a different vertex, let `S` be its bit and `T` the bit of an adjacent vertex on the face.
Then

```text
Pr(S = 1) ≤ Pr(T = 0) + Pr(S = T) = 1/3 + 1/3.
```

This choice uses all four copies alike.

**Short words after compression.** Keep only the four or five sides between runs of each word.
At each compressed position the two side bits differ with probability `2/3` by its triangulation edge.
The [three-word rank theorem](ThreeCaps.md#the-three-word-rank-theorem) has no hypothesis on degree parity at the labels.

Apply it to these words. Each word uses a fair bit in the four copies.
The [integral repair theorem](RepairLaw.lean) gives doubled connections on the sides between runs.

The choices connect the group in each copy and each such side has total use at most `8k`.
The internal sides of each run keep the fair bit rule.

**Representative sides.** The [six selections](CapRepresentatives.lean) use each representative side on two or four rows.
Divide the `3k` matching rows into triples.
For each triple use the six selections in three pairs. Use each pair two times to give four copies for each matching row.
Use the representative bit for its full tree of words.

For each side in this tree the bits on a pair stay unchanged or have a joint complement.
This choice can change across the three pairs.
The total in six selections is two or four.
Thus after repetition the total is even and at most `8k`.

The representatives connect the specified labels in each copy.

Here is the partition argument for this last operation.
By [integral packing](ThreeConnections.lean), `2m ≥ 3(t−1)` gives three connected sets on the representatives.
Each edge is in at most two sets. Add edges to give each edge two uses.

For the three pairs use the successive sets `(1,2),(2,3),(3,1)`.
Each edge has counts `1,1,2` in some order. Complementing a pair changes its count `u` to `2−u`.
The total is thus two or four.
For necessity, six connected selections use `≥ 6(t−1)` crossing sides in total and at most `4m`.

Give a fair bit to the root of each remaining tree.
The two sides of each link have opposite bits in each copy, also for trees with a representative.
This connects the labels in the second operation.

## Repair and assembly

Each side has an even total at most `8k`.
For parallel sides of one word in the first operation, let `X,Y` be the sets of copies that select them.
Their symmetric difference has `8k` copies by the triangulation edge.
Consequently

```text
(8k − |X|) + (8k − |Y|) = 2(12k − |X ∪ Y|).
```

The [pair repair test](CapReturn.lean) assigns two copies of one side to each missed row.
This gives each side its exact total. No other operation uses these sides for a repair.
The two labels are connected in each row.

Each merger connects its labels after the preceding identifications.
Induction along the sequence thus gives connectivity on the initial labels.
The paths and initial triangles connect the cities of each initial label.

Add pairs of copies to fill the remaining side deficits.
All degrees are even. The paths have mean `4/3` and the sides have mean `2/3`.
This gives the asserted walk counts and the [tour bound](CycleExpansion.lean).

**Six copies for a triple.** If the sequence omits the group operation, `6k` walks suffice.
Use two copies of each matching row. Use the six selections for each triple.

In each tree without a prescribed choice, select an arbitrary root side.
Give it bits `(0,1),(0,1),(1,1)` on those three pairs of copies.
Each side in that tree has total two or four on the triple, by the same complement argument.

The choice for three runs uses the same bits on the two copies.
All totals are even and at most `4k`. The pair repair test applies at this scale.
The exact aggregate counts are `8k x`.

## Five labels in a block

Use only cycles of lengths three to five.
For each initial biconnected block of the label graph, use one of these conditions.

* At most three words contribute sides.
* The block has at most five vertices.

Ignore loops. A pair of parallel edges counts as a circuit.
First use returns at consecutive positions. They use only polygon boundary edges.
A contraction of an edge can split a block but cannot join distinct blocks.

Other parts attach to the block at single vertices. Each cut in a block thus inherits the four-side bound.
After returns, each label of a word occupies one cyclic interval.
Two distinct runs of the same label without a return would use six or more positions.

Use the two-run and three-run operations when possible.
Test for returns after each contraction. Each word used for two or three runs becomes constant.
All its preceding returns used only boundary edges. The necessary triangulation is thus available.

Each remaining active word is a simple cycle of length four or five after compression.
It belongs to one block. In a block with at most three words the group operation applies.
In a block with at most five vertices each label belongs to two or more words by the cut bound.

* Two words with the same support satisfy the group test on that support.
  If a fifth label remains, each word through it now has two runs.
* With no duplicate support, each word omits at most one label. The omitted sets are disjoint.
  There must be three or more words. Two different supports alone would give a label of degree two.
  Select three words. Each label belongs to two or more of them.
  A cut has a smaller side of size one or two. Each selected word through a label there must cross the cut.
  Two or more words cross, each with two or more sides.

These operations exhaust the blocks. They use no links between words.
They prove the bound with one list of `12k` walks for all positive path lengths.

## A limit of the operations

On the complete bipartite graph with four labels on each side, use the four words

```text
0 4 1 5       0 6 1 7       2 4 3 5       2 6 3 7.
```

Each label occurs two times. Pair its two positions by a unit path.
The label graph has minimum cut four and no parallel edges.

No three words meet the group condition. Each such triple has a label of degree two.
No word has three runs.

One representative from each word gives at most four edges.
No support with two or more labels passes the partition test.
On three vertices the graph has no triangle. On four vertices the test needs five edges.

Thus the operations need not start, even for four squares.
The [square theorem](MixedFourThirds.lean) already proves the bound on this input.
The obstruction concerns the proposed contractions only.

The [bundle theorem](BundleTours.md#what-the-result-adds) covers another family on which no operation can start.
It permits arbitrarily long odd caps and extreme points with a positive metric gap.
