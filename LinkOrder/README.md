# The exact cost to join two regions

[Half-integral bound](../FourThirds.md) · [Twelve tours](../LinkPairs/Tours.lean) · [Simple quotients](../LinkCuts/README.md) · [Four states at a cut](../TurnJoins/README.md#four-states-at-a-cut)

## The result

**Lean proof.** Use a bipartite quartic graph of minimum cut four.
Partition the vertices into nonempty [separated blocks](../LinkPairs/README.md#the-graph-test).
A link joins two blocks. Its class at a block is the side of the bipartition that contains its end there.
A region is a set of blocks.

Protect six or fewer internal edges in each block and a set of links.
Write $Z$ for the protected set. An edge is available if it is not in $Z$.

Start with a [single block](Requests.lean) or a [subgraph with a cut bound](Core.lean).
For the subgraph use the [weighted test](../LinkCuts/README.md#pay-for-all-six-factors) on two or more blocks.
For a simple subgraph the bounds of eight, twelve and sixteen available links suffice.
Only the selected subgraph needs to meet this test.

Join two disjoint regions by one of the two rules. Repeat until one region contains all blocks.

* [Six available links](Requests.lean) between the regions suffice. There is no condition on their ends.
* [Two available links](Requests.lean) suffice under one condition.
  At one block select two links across the join with ends in one class there.
  The selection can include protected links. They can go to different blocks in the other region.

A block can make one selection. The initial subgraph uses the selection at each of its blocks.
A single block starts with its selection available.
The first rule uses no selection.

The [result](Realize.lean) gives twelve connected even spanning walks.

* Each walk uses each edge at most two times. Total use is at most eight, or six on $Z$.
* Each pair of incident edges has odd total use in eight walks. The same list works for all pairs.

For a rotation, join the two visits to each vertex by a path of zero or more steps.
For each choice of paths the [twelve tours](../LinkPairs/Tours.lean) work for each symmetric metric $c$.
Write $W_Z$ for the cost of the protected cap edges. The mean bound is

$$
\frac43 c^\top x-\frac16 W_Z.
$$

## An order of the blocks

Each new block can use its own selection.
Start from [one block](Realize.lean) or [the subgraph](Walks.lean).
Add a block with two available links to the region.
Also select two links to the region with ends in one class at the new block.
The two pairs can agree. Each new block can use the same rule.

The formal [order test](Earlier.lean) uses sets.
For each proper set that contains the initial region, some new block must meet the rule.
A valid order implies this test. Use the first absent block in the order.
The converse follows by successive additions.

With [three links to the region](Network.lean), two ends at the new block belong to one class.
Only two links need to be available. This condition from a single block also implies minimum cut four.
A cut of complete blocks has three or more links.
A cut through a block has three or more internal edges.
Each cut has even size.

Select a **connected spanning graph** on the blocks.
Require three links at each adjacency and keep two available.
A traversal from one block gives the rule above.
This drops the [previous degree limit](../LinkPairs/Triples.lean) of twelve and permits one more protected link at each adjacency.
The previous construction also selects two different colors at **each** selected adjacency.
The order can omit some of these comparisons.

## Why the price is exact

Fix one proper coloring of the full graph with four colors.
On the quotient each pair of colors gives a row. There are three complementary pairs of rows.

For a set $P$ of paid links, add the free links to each row.
In a region, use only internal links. Count the components less one in each row.
The [budget](../LinkPairs/Lift.lean) requires twice the sum of these six counts to fit the available paid links for all $P$.

Equivalently, use labels constant on the row edges and the free links. Count distinct labels less one.
The component labels attain the largest count.

Suppose two nonempty disjoint regions have this budget for the same coloring.
Let $D$ be the links between them. Let $r$ count the rows that miss all of $D$.
Then their union has the budget [if and only if](Join.lean)

$$
2r\le |D\setminus Z|.
$$

**Necessity.** Pay only for $D$. Give the two sides different labels in each absent row.
Use a constant label in the other rows.

**Sufficiency.** In each row the union costs at most the sum of the two counts plus one.
One more unit requires disjoint label sets.
Thus $P$ must contain all links across the join. The row must miss all these links.
The internal payments and the payment at the join use disjoint sets of edges.

| Distinct colors on nonempty $D$ | Absent rows | Required available links |
| ---: | ---: | ---: |
| 1 | 3 | 6 |
| 2 | 1 | 2 |
| 3 or 4 | 0 | 0 |

The count follows by selection of two colors absent from the cut.
The [six-link proof](Cross.lean) allows even a monochromatic cut.
A [monochromatic four-edge cut](../LinkPairs/README.md#a-monochromatic-cut) exceeds the budget.
The price is exact for this fixed coloring and this test. It gives no lower bound for the best tour.

## One coloring for all joins

Each block can select one even set of links with ends in one class there.
The [orientation](../LinkCuts/Balance.lean) balances all these sets.
The [proper coloring](../LinkCuts/Selections.lean) puts at most half of each selection in one color.
For a pair this gives two colors.

For a subgraph with the cut bound, use four links in one class at each block.
Eight or more incident links guarantee such a choice.
For each color, two or more links have other colors.
The [price proof](../LinkCuts/OtherRows.lean) applies to that subgraph.

The [internal estimate](../LinkPairs/Lift.lean) pays for the blocks and permits six protected edges in each.
The [integral repair theorem](../LinkPairs/Walks.lean) pays for two copies of each row.
No step has to change a coloring that a smaller region used.

## A simple quotient with nested cuts

**Written construction.** Use the [fourth power of a cycle](../LinkCuts/README.md#a-family-with-six-cycles-and-many-eight-edge-cuts) on $n\ge48$ blocks.
Orient its edges forward at distances one through four. Select two of the blocks as layer zero.
Add $m\ge2$ layers of two new blocks each.
From each layer to the next put all four links, directed forward.

Close the last layer to layer zero in the same way.

The quotient is simple. The two selected blocks have degree twelve. Each new block has degree four.
Each vertex has equal numbers of incoming and outgoing links.
The initial cycle power meets the subgraph test.

The incoming links from the preceding layer give the pair at each new block.
Protect all four links from the last layer to layer zero.

Take two such graphs. Join them by a directed cycle of six new links.
Alternate three distinct initial blocks from each side. Exclude layer zero. Keep these six links available.
The [six-link theorem](Walks.lean) joins the regions without a new selection.

A cut through a cycle power has eight or more edges.
If a cut separates the two cycle powers, the last six links cross it.
A nonconstant cut that keeps the two powers together has four or more edges.
The first and last layers that differ from the powers each contribute two or more boundary links.
These counts use different interfaces even for a single such layer.

Each new block gives a four-edge cut. Each nonempty initial segment of the new layers gives an eight-edge cut.

For each block of degree $t$ use the [bipartite block construction](../LinkCuts/README.md#a-family-with-six-cycles-and-many-eight-edge-cuts).
Delete $t/2$ distant edges for the ports.
Join a left end at each tail to a right end at its head.
Use six more deleted edges for the internal six-cycle.
The same internal cut proof applies.

At most six edges supply ports. Thus the large-set estimate gives $0.26(s-6)-12>12$ for $s\ge200$.

All the incoming links have their ends in the same class.
A cut through a block has three or more internal edges and even total size.
This family has no parallel links. The simple quotient test needs eight available links at each new block.

## What remains open

The price formula applies to regions that each meet the internal test.
Connections in a six-edge shore can use paths through the other shore.
The [two-city example](../PortStars/Substitution.md#a-limit-on-arbitrary-prescribed-colors) shows this risk for arbitrary boundary prescriptions.
The theorem gives no automatic internal budget from minimum cut alone.

Can one share the price between shores when one internal budget depends on the connectivity in the other shore?
[Joint repairs on cubic blocks](../CubicLinks/README.md) give one positive case.
Each of the three internal color pairs must connect each block.
The [internal budget fails](../CubicLinks/Separate.lean) in each block with more than four cities.
The [four-edge join proof](../TurnJoins/README.md#why-the-repair-budget-survives) pays for this dependence with a reserve after root deletion.
The general half-integral conjecture remains open.
