# Joint repairs on cubic blocks

[Two blocks and networks](Two.lean) · [Exact price](Budget.lean) · [Tours](Tours.lean) · [Root prices](Root.lean) · [Open problem](../FourThirds.md)

**Lean result.** Each side of a cut can have a repair deficit that exceeds its internal budget.
The six factors can pay for all repairs together.

## Two blocks

Use two loopless cubic graphs of the same order $s$.
Give each a proper edge coloring with colors 1, 2 and 3.
In each graph each pair of colors must form a Hamiltonian cycle.
These are cubic Kotzig graphs.

Add an arbitrary perfect matching between the graphs. Give its links color 0.
There is no condition on the orders of the cycles or on the correspondence between the two colorings.

For $s ≥ 6$, select six links without restriction.
Let $Z$ contain all other links and at most two edges of each internal color across the full graph.
The connectors must avoid $Z$.

* [Twelve walks](Two.lean) are connected, even and spanning. The full graph is quartic with minimum cut four.
* Each edge occurs at most two times in each walk. Its total count is at most eight, or six on $Z$.
* At each city, select two distinct incident edges. The sum of their counts is odd in eight walks.
  One list meets all these turn quotas simultaneously.

Give each edge weight one half in $x$. Write $c(Z)$ for the sum of the costs on $Z$.
For each start city, [one list of twelve tours](Tours.lean) has mean cost at most

$$
(4/3)c·x - c(Z)/6
$$

for all symmetric metrics $c$.
The [path theorem](../LinkPairs/Tours.lean) gives the same bound for each rotation and each path length. Zero length is possible.
Use the new point on the expanded graph and the costs of the cap edges from $Z$ in that bound.

**Written consequence.** List the $s$ edges of each color in an arbitrary cyclic order.
For each of the $s$ shifts give protection to two consecutive edges of each internal color and all but six consecutive links.
The $12s$ tours have mean cost at most

$$
(4/3-2/(3s))c·x+(8-s)c(L)/(6s),
$$

where $L$ is the set of links. Each internal edge has protection two times. Each link has protection $s-6$ times.
For $s ≥ 8$ the last term is nonpositive.

## Why the internal budgets fail

[Lean obstruction](Separate.lean). Keep this coloring and restrict all six rows to a block.
The three rows with links have one perfect matching each.
Pay for all internal edges and use one label for each matched pair in each of these rows.
Use constant labels for the other three.

The doubled deficit is $6(s/2-1)$. The internal budget is at most $3s/2$.
For $s > 4$ the [internal test](../LinkPairs/Lift.lean) fails even with no protection.
Thus the [join theorem with separate budgets](../LinkOrder/Join.lean) does not apply to these rows on this partition.

For example, take two copies of $K_{3,3}$ with a perfect matching between them.
For arbitrary odd $a ≥ 3$, use two classes indexed by the residues modulo $a$ in each block.
Join left $i$ to right $i$, $i+1$ and $i+2$ with the three colors.
A pair of shifts gives a cycle through the two classes since the difference is a unit.
This written family gives unbounded orders.

## The exact test on a network

The number of these cubic blocks has no upper bound. One link at each city must go to a different block.
Contract the blocks. The quotient must stay connected after deletion of each single vertex.
Again permit protection of at most two edges for each internal color across the graph.

For each partition into $m$ nonempty groups of blocks, the number of available links $a$ between groups must satisfy

$$
a ≥ 6(m-1).
$$

Available links are those outside $Z$. The [quotient proof](Quotient.lean) uses this condition.
The [cut proof](Cuts.lean) gives minimum cut four in the full graph.
The [network theorem](Two.lean) gives the same walks and tour bound.

**[Exactness](Budget.lean).** For these six factors on a connected graph, this partition condition is necessary and sufficient for the doubled repair budget.
Necessity also holds without the deletion assumption.
Pay only for links between groups. Each of the three factors without links has $m$ or more parts.
No claim of necessity applies to other tour laws.

**[Four blocks](../Complementary.md#sharp-rooted-allowance-on-four-blocks).** Color each copy of the complete bipartite graph with three vertices in each class by three matchings.
Each pair gives a Hamiltonian cycle. Give all twelve links the fourth color.
The partition into single blocks needs eighteen available links.
Thus this choice fails even without protection. The [rooted construction](../BranchRows/SixPrices.lean) permits different colors on the links.

### How the exterior pays

For each set $P$ of paid edges, add all free edges to every factor.
Write $d$ for the number of components minus one in a row.
The total charge is twice the sum of these six deficits.

1. Each factor without links connects every block internally.
   Its components give a partition into $d+1$ groups. Each link between groups belongs to $P$.
   The available links in $P$ thus supply $6d$ or more for each test.
   One third of their budget for each test suffices.
2. A factor with links has colors $0,j$. Assign it the next internal color $b$ in cyclic order.
   A nonconstant cut that misses the factor must [split two or more blocks](Outside.lean).
   With only one split block, exterior connectivity makes all other blocks agree.
   The links then force agreement at each remaining city.
3. In each split block [two or more edges](Mixed.lean) of color $b$ cross.
   The cycle on $j,b$ crosses an even positive number of times and no edge of color $j$ crosses.
   Thus each component of a disconnected row has four or more exits of color $b$.
4. Count exits at the two ends. The [component estimate](Price.lean) gives $2(d+1)$ or more paid edges of color $b$ for positive $d$.
   Protection costs at most two of them. The three rows use distinct colors.

The [integral repair theorem](../RepairLaw.lean) assigns disjoint connectors to two copies of each row.
A connector edge occurs two times in its walk. Each edge occurs in six rows before repair.

The [exterior test](Blocks.lean) also allows identification of two specified cities after removal of each block's internal edges.
For this version use no internal protection.
A cut that splits only one block must then give the two cities different labels.
Charge two additional units at each of those cities. This uses the two reserves for each internal color.

### Root prices

A [protected star](../TripleLines/Root.lean) suffices for the first of the [two root inequalities](../Complementary.md#the-two-price-inequalities).
No reserve for four arbitrary edges is necessary.
For the network, apply the partition test after exclusion of the one link at the root.
Each internal color has only one edge there.

The [split price theorem](Root.lean) gives one repair for the two colors in each split after root deletion.
The sum of the three charges is nonpositive for each admissible price table.
This applies to two blocks of order eight or more.
The proof does not give the median inequality.

## A limit at four blocks

The [four-block graph](../Complementary.md#sharp-rooted-allowance-on-four-blocks) has twelve links.
The partition into single blocks needs eighteen for the fixed coloring here.
Even the walk budget fails for these six factors.
The [rooted network theorem](../BranchRows/SixPrices.lean) permits variation of the boundary colors and proves the two price inequalities on that graph.

[Three different cycle partitions](Partitions.md) can share a single link budget.
Each pair of internal colors can use its own side for a Hamiltonian cycle.
The other side needs length six for the walks or length ten for the full reserve.
The [three-line test](../ThreeLines.md) needs connected cubic graphs after removal of each color.
Removal of color zero here disconnects all the blocks.
The general half-integral problem remains open.
