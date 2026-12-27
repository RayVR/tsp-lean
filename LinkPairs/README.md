# Twelve walks for all turns in a network of blocks

[Half-integral problem](../FourThirds.md) · [One balanced cut](../BalancedTurns/README.md) · [Internal cut test](../SixBlocks/README.md) · [Three binary lines](../ThreeLines.md)

## The graph test

**Lean proof.** Partition the vertices of a bipartite quartic graph into nonempty blocks.
A link is an edge between blocks. For a cut **inside one block**, let $s$ count the vertices on its smaller side.
Count only internal edges in the table.

| $s$ | 1 | 2 | 3 | 4 | 5 | 6 or more |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Minimum internal cut size | 3 | 5 | 7 | 9 | 11 | 12 |

Select a simple connected spanning graph $D$ on the blocks, with maximum degree twelve.
For each edge of $D$, the specified blocks must have three or more links between them.
Other links have no restriction. The [minimum cut is four](Minimum.lean).

Before the construction, select a set $Z$ of protected edges.
It can include six internal edges in each block. For each edge of $D$, keep three or more links out of $Z$.
No other restriction applies to the links in $Z$.

The [order theorem](../LinkOrder/Network.lean) gives the same walk and tour conclusions with fewer conditions.
There is no upper bound on degree. Each selected adjacency needs three links. Two must be available.
The proof here gives distinct colors at each selected adjacency at the same time.

The [network theorem](Triples.lean) gives one list of **twelve connected even spanning walks**.

* Each walk uses each edge at most two times.
* Each edge has total use at most eight. For an edge in $Z$ the bound is six.
* Each of the six pairs at a vertex has odd total use in **eight of the twelve walks**.

The third property applies to all turns in the same list. The graph can have an unlimited number of balanced four-edge cuts.

## Paths and prices

Each vertex has two visits in a rotation of the graph.
Join the visits by a path of zero or more steps. The edges of the contracted graph become cap edges.
The rotation can have more than one circuit.

Let $H$ be the total cost of the steps. Let $W$ and $W_Z$ denote the cap cost and its restriction to $Z$.
For $c^\top x=H+W/2$, [twelve tours](Tours.lean) give the mean bound

$$
\frac1{12}\sum_j c(T_j)
\le \frac43 c^\top x-\frac16 W_Z.
$$

For each choice of paths, the list works for all symmetric metrics.
For one Euler circuit, [twelve sets of changes](Rotation.lean) give the same quotas.
For all columns and all nonnegative prices, the mean cheaper color cost is at most $2W/3-W_Z/6$.
Here $W$ and $W_Z$ denote the total price and the price on $Z$.

## The coloring

[Select two links](Selection.lean) at each edge of $D$.
Two of the three available links have their ends in the same class at the first block.
Orient them in opposite directions. Each block has as many prescribed tails as heads, at most twelve of each.

An [orientation](Tails.lean) with two tails at each vertex exists if each cut has sufficient free edges to cover the prescribed imbalance.
Hall's theorem assigns the free edges to the vacant tail positions.
For a set $A$ of vertices let $T,H$ count prescribed tails and heads in $A$.
Let $b$ be the number of free edges across the cut. The Hall inequality is $H\le T+b$.

Examine this [inequality inside each block](Local.lean). Here $A$ is the part of the set in that block.
If the internal boundary has size twelve or more, the upper bound on the number of prescribed heads suffices.
For a nontrivial cut with smaller internal boundary, one side has size $s$ and internal boundary size $b>2s$.
The number of link ends there is at most $4s-b<b$.

Balance on the block gives the same absolute imbalance on the other side.
[Add the inequalities](Orientation.lean) for all blocks. Each internal edge enters the sum at most one time.

The edges with tails in the first class form a factor of degree two.
Split this factor and its complement into perfect matchings for a [proper coloring in four colors](Colors.lean).
The two links at each edge of $D$ have tails of different classes.
Thus [one coloring](Cover.lean) gives them different colors at all selected pairs.

## The price of repairs

Each pair of colors gives one factor. There are six factors in three complementary pairs.
For a set $P$ of paid edges, add the free edges to each factor.
Its price is the number of components less one.
The repair test asks that **two times the sum of the six prices** be at most $|P\setminus Z|$.

**Inside a block.** Give the vertices labels that are constant on the free edges and the edges of one factor.
Let $d$ be the number of labels in the block less one.
The factor has degree two at each vertex before restriction to the block.
Thus the [label estimate](../SixBlocks/LabelCuts.lean) permits no exception for that row.
If $d>0$, internal edges with a change of label number $6d+6$ or more.

An internal edge can change labels in at most one row of a complementary pair.
For $p$ paid internal edges, six times the sum of the two deficits is at most $\max(0,p-6)$.
[Add the bounds for the three pairs](Internal.lean) and divide by three.
This leaves the six protected edges in each block.

**On the quotient.** Only one factor misses two links of different colors.
The first links and the second links form two disjoint spanning sets.
In each set, use a link as a connector only when its adjacency has no edge of the factor.
Each selected link has a charge in at most one row.
The [two disjoint sets](Parallel.lean) pay for the two copies of the price.

This proof only needs a parallel link of a different color for each selected link.

[Contraction](Lift.lean) adds the internal and quotient estimates.
[Integral repair](Walks.lean) packs the connectors across twelve walks without a shared edge.
Each edge occurs six times before repair. A repair adds at most two uses and does not change parity.

Two different colors occur on opposite sides in two of the three splits.
This gives the count of eight at each turn.

The [same argument](Walks.lean) applies to a proper coloring with the [four-edge reserve](../TripleLines/Budget.lean).
It gives the path and price bounds of this section with four protected edges of choice.
The reserve need not come from a block partition.

## A chain of balanced cuts

**Written construction.** Use [large bipartite quartic blocks](../BalancedTurns/README.md#a-family-with-no-first-vertex-join) of girth above 500.
Let a block have $t$ neighbors in a chain. Delete $2t$ edges of one perfect matching at mutual distances above 500.

Join consecutive blocks by four links. In each block, join two left ends to two right ends of each neighbor.
The four links of each join have two ends in each class on each shore.

A cut inside a block with smaller side of size $s\le500$ induces a forest on that side.
Each connected component of this forest contains at most one exposed end.
Thus its contribution to the boundary is two times its order plus one or more.
For $s>500$, the spectral estimate gives $(4-2\sqrt3)s/2-4>12$ or more internal edges.
These blocks satisfy the table. The construction permits six protected edges in each block and one protected link at each join.

## A monochromatic cut

**Lean obstruction.** If the four links of a cut have a single color, one row in each complementary pair misses the cut.
Make all other edges free. [Two times the sum of the prices](Monochrome.lean) is six or more. The four links supply only four.

**Written witness.** In the chain, use the same color on the deleted matching of each block.
Give all links that color. This is a proper coloring.
The obstruction applies to that choice. The orientation in the proof gives a different coloring on the same graph.

## Limits

The internal cut test differs from the [completion test](../BalancedTurns/README.md).
The completion test permits an internal cut of size ten with large shores.
This proof needs twelve in the table. The network theorem permits many joins in one piece and gives a common list for all turns.

A [simple quotient](../LinkCuts/README.md) can use the same [rank estimate](Lift.lean).
The [choice of colors](../LinkCuts/Spread.lean) and [prices on ends](../LinkCuts/Shares.lean) give a bound with no degree limit.
A minimum cut of eight alone can fail for a fixed coloring.
The general half-integral conjecture remains open.
