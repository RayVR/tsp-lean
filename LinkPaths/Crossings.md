# Triples across different pieces

A [six-edge piece](TwoTriples.md#new-triples-at-successive-cuts) can supply six links to triples that cross cuts.
The initial network can [supply nine](../SixMarks/README.md#twelve-tours-at-arbitrary-depth).
Decide which links form those triples after all the replacements.

## The result

**[Lean theorem](Regroup.lean).** Start with a loopless six-regular network of minimum cut six.
There are two options for the initial links.

* [Expose nine specified links or less](Expose.lean) for groups across the cuts.
* Use the [group theorem](GroupTours.lean) for three disjoint triples, six pairs or a mixture.
  Optionally expose one initial group for new triples.

At each replacement, count all six port ends in the degrees.
Use loopless pieces of degree six. Each nonempty proper subset of a piece must have a total of six or more internal exits and port ends.
Choose two disjoint sets of at most three internal links in each piece.

* Keep the first set as a group.
* Expose the second set.
* Keep all old groups and exposed links.

Alternatively a piece can [expose six links](../SixMarks/README.md) with no local group.
The [composition](Nested.lean) permits both choices at the same depth.

There is no limit on the depth. Form arbitrary disjoint groups of at most three exposed links each.
Keep the other groups intact.
The graph of sets and groups can have cycles.

Apply the [quartic block and path theorem](README.md#the-path-theorem).
At a new city, two links in one group meet. Adjacent new cities must use different pairs.
The [twelve tours](GroupTours.lean) work for all symmetric metrics.
Their mean cost is at most $4c^\top x/3-c(S)/6$, with the same reserve $S$ as in the path theorem.

## Why the labels can wait

For six links the [local proof](../SixMarks/Omissions.lean) supplies two triples or three pairs with auxiliary positions.
For nine initial links, three links [in reserve](../SixMarks/Extra.lean) accept all labels.
The other six use the same proof as in a piece.
Each omission retains all specified labels with at most one exception in each piece.

The next argument gives a second proof for three exposed links and one local triple.

The [two-triple theorem](ShoreTriples.lean) supplies distinct labels in each local set.
Each assignment of distinct labels on one set comes from a permutation of the three labels.
[Permute the classes](Expose.lean) before the parity correction. Each omission uses the partition for its inverse image.
This works for all even port requests.

At the initial network an order can exchange its two bits.
The two bits give connected even spanning sets. Thus each choice of one initial group permits arbitrary distinct labels.
The [replacement theorem](Nested.lean) preserves this freedom simultaneously on all exposed sets.

For each exposed link, join its initial set on the left to its new group on the right.
Give the other links private endpoints. This bipartite multigraph has maximum degree at most three.
A [proper edge coloring](Double.lean) with three colors gives distinct labels to all links in each initial set and in each new group.
The proof completes the graph to a regular one and uses [perfect matchings](../RegularMatching.lean).

For example, take three pieces. From each piece expose one link to each of three new triples.
The graph of sets and triples is the complete bipartite graph on two sides of size three.
The three perfect matchings give the labels.
Each piece can also have its own disjoint internal triple.

### A common partition

The result permits a prescription of distinct labels on one of the two local sets.
The [partition obstruction](Groups.md#eight-triples-can-prevent-a-connected-partition) excludes a single connected partition in general.
The construction can change the partition with the choice of omitted label.

## One more mark than colors

**[Lean theorem](Coordination.lean).** Select a positive integer $k$ and a finite family of finite multigraphs.
Each graph must contain $k$ edge-disjoint spanning trees.
Mark a maximum of $k+1$ edges in each graph. The number of graphs has no bound.

Select disjoint groups of marked edges of size at most $k$. Groups can cross between graphs.

There is one coloring of all edges with $k$ colors that meets two conditions.

* Each color spans and connects each graph.
* Each group has distinct colors.

For the [tour construction](Nested.lean) use $k=3$.
A piece can [expose five links](../FiveMarks/README.md) with one partition. A different partition for each omission permits [six](../SixMarks/README.md).
The two choices can occur at the same depth.
All initial groups, the twelve tours and the cost reserve have the same guarantees.
The proof below selects the two exposed links with equal labels for $k+1$ marks.
The [binary argument for five](../FiveMarks/README.md#sixteen-binary-coefficients) coordinates two pairs.

### Which pair can repeat

**[Lean proof](Split.lean).** Start with a partition into connected classes. This gives a partition of the marks.
Each refinement into at most $k$ parts is possible.

For a split, move one new part to a class with no marks by [multiple exchange](Exchange.lean).
No marks move in the other direction. Permute the colors after the last split.

If there are at most $k$ marks, give all marks distinct colors.
Suppose there are $k+1$. Select two marks $x,y$ of the same color.
Let $B$ contain all marks other than $x$ that can have the color of $x$ in some partition.
Put all other marks in $A$. Each part has size at most $k$, since $x$ and $y$ are in different parts.

Select $a$ in $A$ and $b$ in $B$.
Use a partition with $x,b$ together. If $a=x$, the pair agrees.
For $a\ne x$, the mark $a$ has a different color.

Move $x$ to the color of $a$ by exchange. Keep the color of $b$.
If $a$ stays, it agrees with $x$, against the definition of $A$.
Thus $a$ moves and agrees with $b$.

Consequently, each pair across $A,B$ can have a common color.
By refinement, its two members can be the only equal pair.
Thus **each** assignment with distinct colors in each part and all $k$ colors in the union extends.

### The common choice

**[Lean proof](Slots.lean).** Make one left vertex for each part and one right vertex for each group.
An edge represents a mark. A mark in no group has a private right vertex.

For each graph with $k+1$ marks, add one private right vertex.
Join this vertex to the two parts to increase the degree of each part to $k$.
Its degree is $2k-(k+1)=k-1$.
Use a [proper edge coloring](Double.lean) of this bipartite multigraph with $k$ colors.

Each part sees all colors on its incident edges.
Remove the new edges. Each color could disappear in only one part.
Two edges of that color would violate the rule at the private vertex.
Thus all $k$ colors remain. Each group has distinct colors as required.

The [composition theorem](Coordination.lean) keeps the pairs of sets through all substitutions.
A local choice depends only on the labels in its own piece.
The [last step](Regroup.lean) chooses the colors after all groups are known.

### Limits for two and three colors

**Written arguments.** With two colors the bound of three marks is sharp.
Use the complete graph on four vertices. A path through all vertices and its complement are two spanning trees.
Mark the edges of a square. Put opposite edges in each of two groups.

Each color must use two adjacent edges of the square.
The two paths have the same endpoints and different middle vertices.
Only the diagonal between the middle vertices can connect each path to its fourth vertex.
Only one copy exists.

With three colors the [triangle with doubled spokes](../FiveMarks/Sharp.lean) excludes six marks for a single connected partition.
The [bound of five](../FiveMarks/README.md) is sharp.
The [two-triple theorem](TwoTriples.md) at six marks lets the partition change with the omitted label.
The [six-mark theorem](../SixMarks/README.md) also permits groups across the graphs.

**Written consequence for matroids.** Use a matroid in each piece. Require its ground set to be the disjoint union of $k$ bases.
The same $k+1$ bound gives partitions into bases with the required distinct colors.
The argument uses [multiple symmetric exchange](https://doi.org/10.2307/2038987) for the splits and for the choice of the repeated pair.
The rest of the proof concerns only labels. The Lean theorem concerns graphs.
