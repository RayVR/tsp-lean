# Exact turns across four-edge cuts

[Half-integral bound](../FourThirds.md) · [One piece](../TurnMix/README.md) · [One Euler circuit](../CheaperColor.md) · [Repair budgets](../PortStars/Substitution.md)

## The theorem

**Lean proof.** Start with loopless bipartite quartic graphs on four or more vertices.
In each graph, a cut with smaller side of size $s>0$ must have $2\min(s,4)+2$ or more edges.
Thus cuts of sizes four, six and eight isolate at most one, two and three vertices, in that order.

Delete one vertex from each of two graphs. Match their four loose ends by a bijection of your choice.
Repeat at a surviving vertex of your choice. There is no limit on the number of joins.

One initial graph can instead be a [balanced join](../BalancedTurns/README.md) of two shores.
Use four distinct ends on each shore, two of each class.
Each of the two bipartite completions on each shore must have girth eight or more and satisfy the cut bound.

The [formal definition](Pieces.lean) reverses the construction. It identifies one piece at a time by contraction of the other shore.
Edges that become loops retain their names but have no effect on the piece.

* The [joined graph is bipartite](Bipartite.lean) and its [minimum cut is four](Cuts.lean).
* Mark two distinct edges at each vertex of the **joined** graph.
  One [list of connected even spanning walks](Walks.lean) uses each edge at most two times in each walk.
  Each marked pair has odd total use in two thirds of the walks.
  Each edge has mean use at most $799/1200$.
* For [one Euler circuit](Tours.lean), one list of sets of changes works for all nonnegative prices and all column choices.
  The mean cheaper color cost with doubled connectors is at most $799/1200$ times the total price.
* The [repair budget](Budget.lean) of $199/1200$ for each edge also permits [more substitutions](../PortStars/Uniform.lean).
  For the original quartic point it gives the cost ratio $1+2(199/1200)=799/600$.
  This operation preserves the cost bound if each new block meets the local test. It has no turn guarantee.

The cut bounds apply to the pieces. The joined graph can have large shores at cuts of size four.

## The tour bound

A rotation specifies two visits at each vertex and the successor of each visit.
The number of circuits has no upper limit. Join the two visits by a path with zero or more steps.
The edges of the rotation are the cap edges. They join distinct paths.

The [tour theorem](Tours.lean) fixes a positive integer $m$ from the rotation alone.
For each such collection of paths that covers the cities, there is a list of $2400m$ tours.
The list works for all symmetric metrics. Let $H$ denote the sum of the step costs and $W$ the sum of the cap costs.
For the point with cost $c\cdot x=H+W/2$, the mean tour cost is at most

$$
\frac43 H+\frac{799}{1200}W
=\frac43 c\cdot x-\frac{W}{1200}.
$$

Before shortcuts, each step occurs $3200m$ times. Each cap edge occurs at most $1598m$ times.
The multiplier can increase at a join. The saving on each cap edge stays the same.

## Four states at a cut

Use a [matching on the split graph](../BipartiteMarks.lean) to get a two-factor $X$ with one edge of each marked pair.
Select $X$ on the joined graph.
In each piece the degree in $X$ is two away from the contracted vertex.

Sum the degrees on each side of its bipartition. Each edge contributes one unit to each sum.
Apply this count to $X$ and to all the edges.
The [missing degree](Balance.lean) at the contracted vertex must be two.
The two contractions have the same reference split at the four edges.

A sample consists of two complementary even edge sets. Use red for one set and blue for the other.
Each vertex has one of four states up to color exchange.
The [single piece list](Cores.lean) gives separation probability $800/1200$ across the reference split and $680/1200$ in each pair.

Fix one edge and count its separations from the other three.
A nonconstant state contributes two separations. The constant state contributes none.
This determines the frequency of the constant state. Each equality count then determines one split frequency.

| State | Frequency |
| --- | ---: |
| All four equal | $60/1200$ |
| The two pairs of the reference split | $460/1200$ |
| First other split | $340/1200$ |
| Second other split | $340/1200$ |

Repeat lists to a common length. [Match the samples](Match.lean) in each state.
[Exchange the two colors](Alignment.lean) in individual samples to make all four edges agree.
All separation counts and the sum of the two repair costs stay unchanged.

## Why the repair budget survives

Let $P$ be the set of paid edges. All other edges are free.
For each color add the free edges and count the components minus one.
Let $d(P)$ be the sum of these two deficits. A single distribution must work for each $P$.

The [mixture for one piece](../TurnMix/README.md) has mean deficit at most $199|P|/1200$.
The proof of the [stronger estimate](Reserve.lean) uses the same distribution.

$$
|P|\ge5\quad\Longrightarrow\quad
\mathbb E\,d(P)\le \frac{199}{1200}(|P|-4).
$$

The [two thresholds](Labels.lean) count components of the six factors that meet free parts of size four or more.
For a uniform proper coloring, this gives a [charge](Discount.lean) of one for each such part with one unit off the total.
The charges for parts of sizes one, two and three are $17/60$, $8/15$ and $23/30$.
Use this with the [fixed factor estimate](../TurnMix/Special.lean) and the [uniform even estimate](../FactorSwaps/SixLevels.lean).
If the largest free part omits at most two vertices, [each factor connects](Small.lean) with the free edges.
The estimate here uses $|P|\ge5$.

Delete the root of the piece to insert. Let $T$ be its four edges.
For one color $Y$, write $r$ for its deficit and $r'$ for its deficit after deletion.
Each interior component with an edge of $Y$ to the root has two or more such edges, by parity.
The [deletion inequality](Erase.lean) is

$$
2r'(P)+2\le 2r(P\cup T)+|Y\cap T|.
$$

The two contact counts sum to four.
Thus the sum of the deficits after deletion is at most $d(P\cup T)$.
For nonempty internal $P$, the stronger estimate pays for the four edges of $T$.
For empty $P$ the free edges connect the interior.

At each [join](Splice.lean) charge the internal edges to the open piece and all other edges to the other graph.
The [sum of the ranks](Paint.lean) bounds the new rank. The two charges use disjoint edge sets.
[Induction](Pieces.lean) keeps the state frequencies and the allowance at each depth.
Select [integral repairs](Walks.lean) only after the last join. The repairs keep the same parity at each turn.

## A family with large shores

**Written construction.** Use the incidence graph of the points and lines of the projective plane over the field of three elements.
The points are the one-dimensional subspaces of the three-dimensional space. The lines are the planes through zero.
There are 13 of each, with four incidences at each vertex.

Two distinct points determine a unique line.
Thus the graph has no cycle of length below six.

For the incidence matrix $M$, counting common lines gives $MM^\top=3I+J$, with $J$ the matrix of ones.
The adjacency matrix has eigenvalues $4,-4,\sqrt3,-\sqrt3$ from the two signs of each singular value.
Subtract the mean from the indicator of the smaller shore and apply the Laplacian to this vector.
For $6\le s\le13$ this gives the following lower bound on the cut size.

$$
(4-\sqrt3)\frac{s(26-s)}{26}\ge (4-\sqrt3)\frac{120}{26}>10.
$$

For $1\le s\le5$ the shore induces a forest. Its boundary has $4s-2(s-1)=2s+2$ or more edges.
Thus this graph is a piece.

Join copies in a chain, with distinct vertices for the two joins at an internal copy.
A chain of $k$ pieces has $24k+2$ vertices. Each of the $k-1$ joins gives a cut of size four with large shores.
A central cut has two sides of unbounded size. The hypotheses for a single piece exclude all these chains for $k>1$.

## A limit of agreement at the root

[Two specified laws on copies of the complete graph on five vertices](../Complementary.md#why-the-rank-test-deletes-the-root) have the same root frequencies.
Each law meets the rank bound before deletion of the root.
[All couplings](../RootRankLoss.lean) that respect the ports violate that bound on the joined graph.
The example permits other laws on this graph.
The open piece estimate above controls the cost after deletion.

A four-edge cut with two ports in each class of the same connected bipartite shore does not give a bipartite contraction there.
[Two temporary edges](../BalancedTurns/README.md) handle one such cut under the completion hypotheses above.
The proof leaves two balanced joins in the same piece open. It also leaves large shores at six-edge cuts inside a piece open.
With a different [internal cut test](../LinkPairs/README.md), twelve walks suffice across an unlimited number of balanced joins.
The walks can use an edge two times. The [connected subset condition](../ParityCutTours.lean) excludes that operation.
