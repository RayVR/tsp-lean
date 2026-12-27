# Six-edge cuts and a sum for disjoint shores

[Tour theorem](TenTours.lean) · [Common component labels](../FactorContacts/README.md) · [Half-integral conjecture](../FourThirds.md)

## The result

**Lean proof.** Let $G$ be a quartic graph with two or more vertices and girth six or more.
Use a proper edge coloring with four colors. A bipartition suffices.

Write $d(A)=|\delta(A)|$.
For each family of $m$ pairwise disjoint sets of four or more vertices, let $o$ count the vertices in the complement of the union.
Use the [boundary sum](Boundaries.lean)

$$
1999(m-1)\le 200\sum_A d(A)+o.
$$

The sets can be disconnected. Their union can be a proper subset.
A pair of complementary sets has six or more exits, since each cut size is even.
There can be arbitrarily many disjoint sets with six exits.
An excess above ten exits on one set can cover a deficit on another.
Each vertex in the complement supplies one more unit.

Give each edge weight one half to form $x$.
For each start city, one finite distribution of tours satisfies

$$
\mathbb E[c(T)]\le \frac{1333}{1000}c^\top x
=\left(\frac43-\frac1{3000}\right)c^\top x
$$

for each symmetric metric $c$.
The [first disjoint set estimate](../FactorSwaps/Packing.lean) implies the boundary sum.
The converse fails on the trees below.

## Why the sum helps

Select a set $D$ of free edges. Let $L$ be the union of the $m$ components of $D$ with four or more vertices.
These components are the large parts. Put $o=|V\setminus L|$ and let $T$ be the sum of their boundary sizes.
Write $w=1999$.

Use all six factors of a proper edge coloring.
In each row, add $D$ and count the components.
Let $N$ count the components that meet $L$, with one count for each row.

Apply the [common label merges](../FactorContacts/README.md#merge-groups-with-common-labels) at thresholds six and two.
Let $b_t$ count the groups at threshold $t$.
The first merges save three labels for each decrease of one group. The last merges save one.
Thus the [two thresholds](TwoThresholds.lean) give

$$
N\le 6m-3(m-b_6)-(b_6-b_2)=3m+2b_6+b_2.
$$

For $v\notin L$, write $p=p(v)$ for the number of edges to $L$.
At threshold $t$, add each vertex with $p\ge t$ to the group of its neighbors in $L$.
The [regions](../FactorContacts/Regions.lean) are disjoint, with no edges between regions.
Set $s_t(p)=p$ for $p<t$ and $s_t(p)=4-p$ for $p\ge t$.
The boundary sum gives $w(b_t-1)\le200\sum_{v\notin L}s_t(p)+o$.

Apply the same sum to the large parts. This gives

$$
w(N-6)\le600T+200\sum_{v\notin L}\big(3p-2\max(0,p-2)\big)+6o.
$$

The local expression equals $2s_6(p)+s_2(p)$.
It also equals the [first incidence bound](../FactorSwaps/SixFactors.md#the-local-saving).
Here only three disjoint families need the estimate, even when some of the initial row components cross.

## A conflict between two return paths

Select a uniform proper coloring. At one fixed vertex, let $A,B,C$ denote the cycles in colors $01,02,12$.
Exchange colors zero and one on $A$. Write $B',C'$ for the new cycles.

Suppose $|A|\le8$ and $|B|=6$.
The cycles share only the edge $e$ of color zero at the vertex.
The other five edges of $B$ form a path in $B'$.
The return path and $e$ form a cycle. Thus the path has five or more edges.

Suppose also that $|C'|=6$. Apply the argument in reverse to $C'$ and $C$.
Suppose the two returns have five edges each. They start and end with the same edges of $A$ adjacent to $e$.
Their next edges from each end have color two and thus also agree.
These lead to vertices in $A^c$, since $A$ has no chord.

The middle edge of each path must join the same two outside vertices.
The graph is simple. One path uses color zero there after the exchange. The other uses color one before it.
The exchange leaves this edge unchanged. This proves the [conflict](../FactorSwaps/ReturnConflict.lean)

$$
|A|\le8,\quad |B|=|C'|=6
\quad\Longrightarrow\quad
|B'|>10\ \text{or}\ |C|>10.
$$

Let $s,t,u$ be the probabilities of lengths at most six, eight and ten for a specified pair at this vertex.
The return bound gives $3s\le2$ and $s+2t\le2$ by the exchange involution.
In fact, the events $|A|\le8$, $|B|=6$, $|B'|\le8$ cannot all occur.

Put $J=\Pr(|A|=|B|=6)$.
By symmetry $J=\Pr(|B'|=|C'|=6)$.
If $|A|=|B|=6$, then $|B'|,|C'|>6$ or one of the two long cycle events occurs.
Thus $J\le 1-2s+J+2(1-u)$.
Cancellation gives the [new bound](../FactorSwaps/JointCount.lean) $2s+2u\le3$.

Charge 20, 15, 12 or 10 units for lengths six, eight, ten or twelve and above.
Each cycle receives 120 units or more.
The mean at each vertex of each factor is at most

$$
10+5s+3t+2u\le 16+\tfrac32s\le17.
$$

This reduces the mean for six factors from 105 to 102 units.

## The repair price

Let $Q(A)=36d(A)$ for a large part.
Use $Q(A)=102,192,276$ for sizes one, two and three in that order.
For each vertex in $L^c$, the [charge](../FactorSwaps/LightPrices.lean) includes twelve times the local expression above.
It also includes the length charges for components that miss $L$.
Free edges can only increase the component size.
For the charges at parts of size two and three use the [free edge discount](../FactorSwaps/SixFactors.md#components-without-a-large-part).

The six rows give three complementary pairs.
For each pair count the components of the two rows after addition of $D$, less two.
The [mean](TenMean.lean) of this excess for the factor law is at most

$$
\frac{2000}{360w}\sum_A Q(A)+\frac{2o}w.
$$

For the [uniform even law](Level.lean) the mean pair excess is at most
$(\sum_A U(A)+o)/(4w)$.
Use $U(A)=200d(A)$ for a large part, $2w$ for a singleton and $w$ for all other parts.
The discount of one quarter cancels the first large part in the boundary sum.

Give the uniform law probability $9/40$.
Charge each vertex of $L^c$ to its own free part.
The [combined charge](TenTours.lean) for each part is at most $333d(A)/4000$.
For the three small sizes use $d(A)\ge 2|A|+2$.

Each edge of $E\setminus D$ occurs at most two times.
Thus the mean pair excess is at most $333|E\setminus D|/2000$ for each $D$.
The [repair theorem](../CycleMixtures/Tours.lean) gives the stated tour ratio.

## A test on the quotient

**[Lean proof](Partitions.lean).** Partition the vertices into blocks. All edges between distinct blocks are links.
The quotient has one vertex for each block and one edge for each link.
Loops from internal edges have no effect.

For each partition of the quotient into $k$ parts, use $5(k-1)$ or more links between parts.
Five disjoint spanning trees suffice.

For each block of order $n$ with $d$ links, use $n+9995\ge1000d$.
For each set of $s\le n/2$ vertices in the block, count the internal exits $i$ and the link ends $p$ there.
The [local test](Reserve.lean) is

$$
1000(i-p)\ge1999\min(5,s)+s.
$$

The same block can have more than six links.
The test depends only on vertex sets and the edges of their cuts.

For a shore $A$ of four or more vertices, let $Q$ be the blocks with a strict majority in $A$.
Write $v(Q)$ for the total order of these blocks.
In each block select the smaller side of $A$, with ties in favor of the intersection with $A$.
Write $t$ for the sum of the smaller sizes.

Each link in the [projected cut](Majorities.lean) occurs in the initial cut or has a minority end.
All internal exits occur in the initial cut.
Thus

$$
1000d(A)\ge1000d_H(Q)+1999\min(5,t)+t,
$$

where $H$ is the quotient. Also $|A|\le v(Q)+t$.
For empty $Q$, $t=|A|$.
If $t=4$ and $Q$ is empty, girth gives $d(A)\ge10$ directly.
In all cases,

$$
1000d(A)+v(Q)\ge1000d_H(Q)+|A|+9995\,\mathbf1_{Q=\varnothing}.
$$

Strict majorities preserve disjointness.
Use all nonempty $Q$ as parts of a partition of the quotient.
Add each omitted block as a singleton.
For such a block, $9995+n\ge1000d$ covers its term.
The partition bound gives $9995(k-1)\le1000\sum d_H$ for the complete partition.

[Sum the shore estimates](Transfer.lean) and cancel the quotient costs.
This gives $9995(m-1)\le1000\sum d(A)+o$, which implies the boundary sum.
The proof also gives a [transfer at other rates](Transfer.lean) with a local test at the same rate.

## Trees with six exits and six-cycles

**Written construction.** Select a finite tree of maximum degree three with two or more vertices.
Use one large bipartite quartic Ramanujan graph of order $M$ and girth above 500 for each vertex.
Use $M\ge10^6$.
[Morgenstern, Theorem 4.13(b)](https://www.cs.ubc.ca/sites/default/files/tr/1991/TR-91-11.pdf#page=14) supplies [graphs of this degree](../TenCutTours.md#arbitrarily-many-disjoint-cyclic-shores).
Select a proper coloring in four colors for each graph.

At each tree vertex of degree $t$, delete $3t$ edges of color zero.
Assign three to each neighbor.
For each tree edge, join the three left ends in each block to the three right ends in the other.
Give these six links color zero.

In each block delete three more edges in each of colors zero and one.
Add a six-cycle with alternate colors two and three.
Match the three new vertices of each class to the free ends of each color in the opposite class.
Use the colors of the deleted edges.
This gives six new vertices and twelve new edges to initial vertices in each block.

Select all deleted edges in each initial block at mutual distances above 500.
There are at most fifteen deletions in a block, and balls of fixed radius have bounded size.
Thus this choice is possible for sufficiently large $M$.
After deletion, distinct exposed ends in the same initial block have distance 500 or more, also for former mates.

The graph is quartic and bipartite.
Each new six-cycle uses two colors.
A different cycle that uses a new edge must contain a path between distinct exposed ends in an initial block.
Thus the girth is six.

Use the blocks of order $M+6$ in the quotient test. Each has at most eighteen links.
A partition of the tree into $k$ nonempty parts cuts $k-1$ or more tree edges.
Thus the quotient has $6(k-1)$ or more links between parts.

For the local test select $s\le(M+6)/2$ vertices in a block.
First let $s<200$.
The $a$ selected initial vertices induce a forest of $c$ trees.
Each tree contains at most one exposed end.
If $b$ edges join selected initial vertices to selected new vertices, then $p+b\le c$.
The selected vertices induce at most $a-c+b+(s-a)$ edges.

Consequently $i-p\ge4s-2(s-c+b)-2p\ge2s$, as required.
For $s=1$ the internal cut also has three or more edges.

For $s\ge200$ the initial boundary on the $a$ initial vertices has size

$$
(4-2\sqrt3)a(1-a/M)\quad\text{or more}.
$$

This is greater than $0.26a$.
At most fifteen edges disappear. Thus
$i-p\ge0.26(s-6)-33>10+s/1000$.

Each cut that splits a block has three or more internal edges.
Evenness gives four or more edges in total.
The quotient bound covers all other nontrivial cuts.
This proves all hypotheses of the tour theorem.

Each leaf gives a disjoint cyclic shore with six exits.
There is no limit on the number of leaves or the number of nested cuts along a path.
Three leaves violate the [first disjoint set estimate](../FactorSwaps/Packing.lean), since $30>10+18$.
The [girth-eight proof](../FactorContacts/GirthEight.md) also excludes this family by its hypotheses.
A [different family](../LinkCuts/README.md#a-family-with-six-cycles-and-many-eight-edge-cuts) has girth six and an unlimited number of disjoint cyclic shores with eight exits.
The sum test here fails there. The link prices give twelve walks with all turn quotas.

## Three parts with six exits

**Written obstruction to the boundary sum.** Use three such blocks.
Give each block three deleted edges of color zero for links.
Use three links between each two blocks.
In a cyclic order send two left ends to the next block and one to the previous block.
Join these ends bijectively to the three right ends at each destination.

The same estimates give girth six and minimum cut four.
Each block has six exits.
The three blocks cover all vertices. Thus the boundary sum would give $3998\le3600$.
This excludes the estimate on arbitrary disjoint sets.
The [six-port theorem](../SixBlocks/README.md#networks-of-minimum-cut-six) still gives twelve tours on this example.

In fact, the quotient has minimum cut six.
For $1\le s\le5$ there is a forest on the selected vertices.
If $p=0$, this gives $i\ge2s+2$. If $p>0$, the local estimate gives $i\ge2s+p$.
For $6\le s<200$ the same estimate gives $i\ge12$.
For larger $s$ the spectral estimate gives $i>12$.
Thus the example satisfies the six-port hypothesis on the internal cuts.

The [sum at scale nine](NineExits.md) gives equality for the three-part partition.
At girth eight this also applies to networks of many triangles, with six or twelve links at each block.
