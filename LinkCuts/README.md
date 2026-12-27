# Twelve walks with all turn quotas on a simple quotient

[Half-integral problem](../FourThirds.md) · [Parallel links](../LinkPairs/README.md) · [Cut prices](Shares.lean) · [Tour theorem](../LinkPairs/Tours.lean)

## The graph test

**Lean proof.** Use a bipartite quartic graph with a partition into two or more nonempty blocks.
Inside each block use the [internal cut test](../LinkPairs/README.md#the-graph-test).
Contract each block to a vertex. Ignore loops. The other edges are the links.

Select a set $Z$ of protected edges. It can include six internal edges in each block.
All links in the complement of $Z$ are available.
For a simple quotient use this table. Count vertices of the quotient.

| Number of blocks on the smaller side | Minimum number of available links across the cut |
| ---: | ---: |
| 1 | 8 |
| 2 | 12 |
| 3 or more | 16 |

There is no upper bound on the number of links at a block.
The proof uses no given coloring or bipartition of the quotient.

The [subgraph theorem](../LinkOrder/Walks.lean) can impose this table on an initial set of blocks.
Each new block needs two available links to the current set and two links with ends in one class there.
A [written family](../LinkOrder/README.md#a-simple-quotient-with-nested-cuts) permits nested cuts of size eight and blocks of degree four.

The [network theorem](Walks.lean) gives one list of **twelve connected even spanning walks**.

* The minimum cut in the full graph is four.
* A walk uses an edge at most two times. The total for all walks is at most eight, or six on $Z$.
* The total use of each pair of incident edges is odd in eight of the twelve walks. This holds for all six pairs at each vertex.

For a rotation and paths of arbitrary lengths, [twelve tours](../LinkPairs/Tours.lean) have mean cost at most

$$
\frac43 c^\top x-\frac16 W_Z.
$$

Here $c^\top x$ is the full path cost plus half the cap cost. The protected caps have total cost $W_Z$.
The paths can have zero steps. The list works for all symmetric metrics.
For one Euler circuit, [twelve sets of changes](../LinkPairs/Rotation.lean) also work for all price columns.

## Balance chosen links at each block

The [orientation theorem](Balance.lean) needs only a loopless quartic graph with connected blocks.
In each block select **an arbitrary even number of its links**.
The two blocks at a link can make different choices for that link.

One orientation gives two heads at each vertex and as many heads as tails in each selected set at its block.

1. Identify the vertices in the complement of one block. The selected links have even degree at the new vertex.
2. Add [internal edges](Parity.lean) for even degree at each vertex inside. Connectivity suffices by the [parity correction theorem](../FreeCorrection.lean).
3. Split each vertex according to this selection in its own block. Keep the selected ends together and all other ends together.
4. Orient the split graph with [equal numbers of heads and tails](HalfStars.lean) at each vertex. Hall's theorem supplies the orientation.

In one block the selected ends form a set of split vertices.
Its internal edges cancel in the balance equation. Only the selected links contribute at the boundary.
The two parts of each vertex together have two heads.

## One proper coloring

Use the bipartition of the full graph. In each block select two links with ends in the same class.
[Balance the chosen pairs](Spread.lean). The two links have tails in opposite classes.
All connected blocks can do this together. Two blocks can select the same link.

Edges with tails in one class form a factor of degree two.
Split each factor into two perfect matchings. The two chosen links receive different colors.

For each color, two or more exits at each block have different colors from it.
To see this, select an exit of a different color. Some pair of colors contains its color and excludes the specified one.
That pair gives an even factor. It uses an even number of exits, hence two or more.

## Pay for all six factors

On the quotient use the six factors from the full graph. Their degrees can change after contraction.
Group them in three complementary pairs. Each factor gives one row.

Select a set $P$ of paid edges. In each row add all edges in the complement of $P$.
The row price is the number of components less one.
[Each component other than a largest one](Shares.lean) needs 48 units from its own ends of edges in $P\setminus Z$.

For each row, use this [price at an end](Rates.lean).

| Row degree at the end | Price |
| ---: | ---: |
| 0 | 6 |
| 1 | 4 |
| 2 or more | 3 |

No row edge leaves its component. Thus a singleton receives $8\cdot6$ units or more.
In a component of order two each vertex has row degree at most one, by simplicity. The component receives $12\cdot4$ units or more.
A larger component receives $16\cdot3$ units or more. The largest component needs no payment.

**The common budget.** Each end can pay in only one row of each complementary pair.
If all three prices are at most four, their sum is at most twelve.

If a row has degree zero, all incident links use at most two colors.
[Each row of the other two splits](OtherRows.lean) has degree two or more, since each such row omits at most one of those two colors.
The three prices sum to at most $6+3+3=12$.

Each edge pays at most 24 units. Consequently

$$
2\sum_{j=1}^6 \operatorname{price}_j(P)\le |P\setminus Z|.
$$

The [internal estimate](../LinkPairs/Lift.lean) transfers this bound to the full graph.
[Integral repair](../LinkPairs/Walks.lean) gives the twelve walks.

The [weighted cut test](Rates.lean) also permits parallel links.
Give each end in a shore the price for its degree **inside the shore**, with loops excluded.
For each nonempty shore of at most half the order, its ends of available boundary links must pay 48 units in total.
The row degree is at most the internal degree if the row misses the cut.

## A family with six-cycles and many eight-edge cuts

**Written construction.** On a cycle of $n\ge48$ blocks, join two blocks if their circular distance is at most four.
The resulting quotient is simple of degree eight. Keep all links available.

Select a nonempty shore of order $s\le n/2$.
If its complement has a run of four consecutive blocks, open the circle inside that run.
Each shore vertex can see at most the next four shore vertices in the linear order.
Thus the number of internal links is at most $\sum_{j=1}^4\max(0,s-j)$.
The boundary has lower bounds 8, 14, 18 and 20 for orders one, two, three and four or more.

If all runs have length three or less, the complement has $n/6$ runs or more.
The cycle edges alone give $n/3\ge16$ exits or more.

At each block use the [six-cycle construction](../ShoreSums/README.md#trees-with-six-exits-and-six-cycles).
Delete four far apart edges for the eight links and six more for the new cycle.
Orient the quotient with four tails at each block. Join a free left end at each tail to a free right end at its head.

Check the internal cut table for $s$ vertices on a smaller side inside this block.
For $s<200$, the initial vertices give an induced forest.
Each tree contains at most one end of a deleted edge.
A tree that attaches to the new cycle has no port and only one attachment.

For a tree with a port the internal boundary equals two times its order plus one.

Each component with no port is a tree or has one cycle.
A tree contributes two times its order plus two exits. A component with a cycle has order six or more and contributes two times its order.
Together these bounds suffice. For $s\ge200$ the [spectral estimate](../ShoreSums/README.md#trees-with-six-exits-and-six-cycles) gives $0.26(s-6)-10>12$ internal exits or more.

All $n$ blocks give disjoint cyclic shores with eight exits.
The [sum test at girth six](../ShoreSums/README.md) fails on these blocks since $1999(n-1)>1600n$.
The [girth-eight theorem](../FactorContacts/GirthEight.md) excludes the six-cycles.
The quotient has no parallel links.

## Minimum cut eight with a fixed coloring

**Written construction with a Lean price bound.** Put $m\ge4$ copies of $K_8$ in a ring.
Join each consecutive pair by four independent links. Each vertex gets one link to a different copy.

The graph is simple of degree eight. A cut that splits a copy has seven or more internal edges and even total size.
Each other nontrivial cut has eight links or more.

Partition the edges inside each copy into seven perfect matchings.
Give one matching color zero and two matchings each of the other three colors.
Give each edge between copies color zero. At each vertex each color occurs two times.

A proper coloring before contraction also gives this quotient coloring.
For each quotient vertex delete four far apart edges of a [large bipartite block](../LinkPairs/README.md#a-chain-of-balanced-cuts), one of each color.
Orient the cycles of each quotient color.
Join the free left end of that color at the tail to the free right end at the head.

Pay only the $4m$ edges between copies.
Three rows miss each paid edge. [Two times the sum of the prices](../LinkPairs/Monochrome.lean) has lower bound $6(m-1)>4m$.
The failure applies to this fixed coloring. A different coloring or distribution remains possible.

## Open question

The [order proof](../LinkOrder/README.md) permits many levels when each block makes one selection.
Can one orientation control two selections at the same block?
The balance theorem applies to disjoint connected blocks. An inner correction for a larger block can use edges of a smaller block.
The proof gives no simultaneous balance for those two selections.
The general half-integral conjecture remains open.
