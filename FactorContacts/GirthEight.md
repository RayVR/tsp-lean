# Girth eight with no limit on eight-edge shores

[Tour theorem](EightTours.lean) · [Common component labels](README.md) · [Half-integral conjecture](../FourThirds.md)

## The result

**Lean proof.** Let $G$ be a quartic graph on $n\ge2$ cities.
Use these assumptions.

* The girth is eight or more.
* Each cut with four or more vertices on each side has eight or more edges.
* The graph has a proper edge coloring with four colors. A bipartition suffices.

There is no limit on the number of disjoint shores with eight exits.
These cuts can cross and their edges can share endpoints.
A cycle of length eight can use only two colors.

Let $x$ give each edge weight one half.
For each start, one finite distribution of tours satisfies

$$
\mathbb E[c(T)] \le
\left(\frac{5429}{4072}-\frac{1357}{4072n}\right)c^\top x
=\left(\frac43-\frac1{12216}-\frac{1357}{4072n}\right)c^\top x
$$

for all symmetric metrics $c$.

The [fixed coloring proof](README.md) gives a larger margin if one coloring has minimum two-color cycle length ten.
The [five-shore theorem](../FactorSwaps/EightCuts.md) permits girth six with a limit on disjoint shores.
The new proof uses all proper colorings and a second extension of the groups at threshold two.

## Arbitrarily many cycles of length eight

**Written construction.** Use a [tree of blocks](../FactorSwaps/EightCuts.md#arbitrary-depth-and-five-leaves) of maximum degree three with two or more leaves.
Use the same matching color for all deletions that supply tree links.
Use that color on the links.

In each block delete eight more edges, four in each of two matching colors.
Keep all deleted edges in the block at mutual distances above 120.
Add an eight-cycle. Put four new vertices in each class.
In each class, match the four new vertices to the four free ends of each color in the opposite class.
Alternate the two other colors on the cycle.

The graph is bipartite, quartic and properly colored.
The eight-cycle is a two-color cycle. Any other cycle that uses new edges needs a path between distinct ports of an original block.
Each such path has length 120 or more.

For a cut of size below eight, at most twenty deletions in each original block suffice for the same majority argument.
Move the minority trees of the original blocks to the majority side.
Each move decreases the cut by two or more per vertex in the tree.
All original blocks then have the same label, since a tree link bundle has size eight.

Each new vertex of the other label contributes two edges to the reduced cut.
Thus the smaller side of the initial cut has at most three vertices, by evenness of the cut size.
The girth bound then gives four or more exits for this side if nonempty.
Each leaf block with its new cycle has eight exits.
The number of leaves has no fixed limit.

The theorem includes this coloring in the average. A different coloring could have longer two-color cycles.

## The return path

**[Lean lemma](../FactorSwaps/Overlap.lean).** Let the girth be $g$ or more.
Select a cycle of length $g$ in one factor of degree two.
Let a second factor omit just one edge of the cycle.
The new cycle through the path has length $2g-2$ or more.

In fact, the new cycle contains the path of $g-1$ edges.
The rest of the new cycle and the omitted edge form a second cycle.
Thus the return path has $g-1$ or more edges.
The formal proof counts the edges after removal of the internal vertices of the first path.

At a given vertex, let $A,B$ be the cycles in colors $01,02$.
Exchange colors zero and one on $A$. Let $B'$ be the new cycle in colors $02$.
If $A$ and $B$ have length eight, they have one common edge.

This uses the [matching intersection lemma](../FactorSwaps/Overlap.lean).
The exchange removes only this edge from $B$. Thus [the length of $B'$ is fourteen or more](ExchangeWeights.lean).

## Mean cost with an excluded edge

Assign a weight $w$ to each vertex on a two-color cycle.
Use 10 at length eight, 8 at lengths ten and twelve, and 6 at length fourteen or more.
Each cycle receives 80 or more units. These cycles have even length.

The exchange is an involution and preserves $A$.
Consequently,

$$
2w(A)+w(B)+w(B') \le 36.
$$

If $A$ has length eight, weight 10 on one of $B,B'$ forces weight 6 on the other.
If $A$ is longer, its weight is at most 8.

Under the uniform law on proper colorings all three terms $w(A),w(B),w(B')$ have equal means.
Thus the mean weight of one pair is at most 9.
This also holds if a specified edge has color three. The exchange and the permutation of colors one and two preserve that condition.

For a specified edge, sum this bound for each color that the pair omits.
The [mean weight](MeanWeights.lean) of the three pairs that omit the color of that edge is at most 27 in total.
This condition is important because the color of the edge can change with the coloring.

## The second extension

Use the [label count](README.md#merge-groups-with-common-labels) for a fixed coloring and free edges $D$.
Let $L$ be the union of the $m$ large free parts.
For a vertex $v\notin L$, let $p$ count its contacts with $L$.
The high vertices have $p\ge2$. Let $h$ count edges to high vertices for a vertex with $p<2$.
Let $z$ count the rows at $v$ with a component that misses $L$.

After the last merge, the $b_2$ regions have union $W$, the set $L$ with all high vertices.
Add the set $T$ of vertices with $p=1$ and $z\ge2$.
Assign each to the region of its one contact.

**[Two common labels](Attachments.lean).** Each of the three other edges occurs in one or more of these $z$ rows.
A contact excludes one color. The three possible pairs use the other three colors.
Two of these pairs use all three colors.

An edge to a high vertex gives a common contact color, since the pair for that row excludes the contact colors at both ends.
Thus all $1+h$ edges from the new vertex to $W$ lead to its region.

Let $K$ be the set of new vertices for this region.
If an edge occurs in two of the $z$ rows, its other end has at most one contact.
If it has one contact, that contact must have the same color.
This other end also belongs to $K$.

Let $d_0$ count edges from $v$ to vertices with no contacts.
Of the three other edges, only edges in $K$ and these $d_0$ edges can occur in two rows.
Consequently, $2z\le3+\deg_K(v)+d_0$.
The contribution of $v$ to the [boundary of $K$](ExtraCut.lean) is at most $7-2z+d_0$.

Let $d$ count edges from a vertex with no contacts to vertices with one contact.
Join each $K$ to its region. Each edge from $K$ to $W$ saves two from the sum of their boundaries.
The resulting [cut estimate](AllCuts.lean) is

$$
8b_2 + \sum_{v\in T} 2(1+h+z)
\le 8+|\delta(W)|+7|T|+\sum_{p=0}d.
$$

## The local inequality

Use the notation $s_t,j$ of the [first extension](README.md#two-estimates-at-threshold-two).
Set $U=10s_6+5s_4+5s_3$. Write $F$ for the total weight of the $z$ rows.
Use weight 24 for the first estimate of the last cut and weight 6 for the second estimate.
Charge the boundary of $W$ with weights 8 and 22 on its two bounds.
The total cost at a vertex $v\notin L$ is then

$$
3U+8s_2+22\,\mathbf1_{p<2}(p+h)+6\,\mathbf1_{p=0}d
-48j+\mathbf1_T\big(42-12(1+h+z)\big)+3F.
$$

The [mean of this expression](EightCost.lean) is at most **166**.
Here are the estimates used in the proof.

* For $p\ge2$, use $F\le10\binom{4-p}{2}$.
* For $p=1$, use $2z+2h\le6+r$, where $r$ counts edges to high vertices with a common contact color.
  The discount $j$ applies for $r\ge2$.
* For $p=0$, [count occurrences](ZeroContacts.lean) to get $2z+2h+d\le12$.
  A neighbor with one contact excludes one occurrence. A high neighbor excludes two or more.

For $p+h\le1$, use the mean for all available pairs. These pairs omit each contact color.
Their total weight has mean at most 54 if $p=0$, and at most 27 if $p=1$.
Subtract six for each available pair missing from $F$.
For $p+h\ge2$, the bound $F\le10z$ suffices.

## The repair price

Let $c_i$ count the components of the union of $D$ and the edges in color pair $i$.
The [sum of the charges](EightPrice.lean) gives

$$
240\,\mathbb E\sum_i c_i \le 720m+720+166(n-|L|).
$$

Thus a uniform complementary pair has mean excess at most
$m-1+(83/360)(n-|L|)$.
The allowance $83/360$ is below $3/13$ by $1/4680$.

Give the uniform even law probability $194/509$.
For the remaining mass use the complementary pairs with the uniform law on proper colorings.
The [price estimate](Mixture.lean) omits a largest free part.
Each other part pays at most $1357/16288$ times its boundary size.
The [tour theorem](EightTours.lean) follows from integral tours after repair and metric shortcuts.

The proof permits unrestricted eight-edge cuts at girth eight.
A six-cycle would need more weight to reach 80 units.
The proof also needs eight exits for the regions that contain large parts.

The [boundary sum proof](../ShoreSums/README.md) allows six-cycles and six-edge cuts.
It uses disjoint families and the number of vertices they omit.
Its [test on whole blocks](../ShoreSums/Partitions.lean) needs a separate local estimate in each block.
