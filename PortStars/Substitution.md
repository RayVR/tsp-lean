# Substitution with a repair budget on each edge

[Exact test](Rates.lean) · [Initial graphs](Seeds.lean) · [Local tests](README.md#local-tests) · [Half-integral four thirds](../FourThirds.md)

## The exact test

**Lean proof.** Let $G$ be a finite loopless quartic multigraph of minimum cut four.
Partition the cities into nonempty blocks. Contract each block to a vertex of $Q$.
Keep the [links](Links.lean) between blocks and remove loops.

A row is an even edge set. Count isolated vertices as components.

Assign each edge $e$ a capacity $b_e$.
Use a finite probability distribution on pairs of complementary rows $X,\bar X$.
For each set $P$ of paid edges, add all unpaid edges to each row.
Let $d_P(X)$ be the sum of the two new component counts minus two.
The [budget test](../CycleMixtures/Budget.lean) requires one distribution with

$$
\mathbb E\,d_P(X)\le \sum_{e\in P} b_e\qquad\text{for each }P.
$$

* [Contraction](Contraction.lean) preserves all link capacities. This direction only needs a connected graph and a partition.
* [Expansion](Substitution.lean) preserves them if each block has the [internal response](../SixBlocks/Response.lean).
  In each block require $6\sum_{e\in H} b_e\ge |H|-1$ for each nonempty set $H$ of internal edges.

Use one of the [local tests](README.md#local-tests) in each block.
At capacity $1/6$ on each edge, **the budget test holds on $G$ if and only if it holds on $Q$**.
This equivalence applies to complementary rows with repairs. It gives a sufficient condition for the tour bound.

The distribution on $Q$ can include disconnected rows and arbitrary probabilities.
The quotient need not have degree four for the exact test.

## Why the link capacities stay fixed

For contraction, restrict each sample to the links.
At each block, the sum of the degrees of a row counts each internal edge two times.
The restricted row is even. Pay only for links.
All internal edges are free. Contraction can only decrease the component counts, even for disconnected blocks.

For expansion, give the links of [one sample](OnePair.lean) the same colors three times.
The three choices of internal colors give pairs $Y_1,Y_2,Y_3$.
Write $P_L$ for the paid links and $k_i$ for the number of paid edges inside block $i$.
The [rank estimate](../SixBlocks/Lift.lean) gives

$$
\frac13\sum_{j=1}^3 d_P(Y_j)
\le d_{P_L}(X)+\frac16\sum_i\max(0,k_i-1).
$$

Make these choices before the selection of $P$.
Use the mean for the initial distribution. The initial link capacities pay the first term.
Each new block pays its own term. An internal edge in each block can have capacity zero if the others have capacity $1/6$.

Write $\rho(H)$ for the minimum nonnegative uniform capacity of a connected even graph $H$.
The minimum exists by compactness of the finite probability simplex.
Large capacities suffice since the count is bounded and the empty paid set costs zero.
For blocks with the internal response, the two directions imply

$$
\rho(Q)\le\rho(G)\le\max\left(\{\rho(Q)\}\cup
\left\{\frac{m_i-1}{6m_i}:m_i>0\right\}\right),
$$

where $m_i$ counts internal edges of block $i$.
This numerical consequence is a written deduction.

## A strict margin at each depth

**[Lean proof](Rates.lean).** Start with a quartic quotient of minimum cut four with a budget at $b=(m-1)/(6m)$.
Here $m$ is a positive integer. Replace selected vertices by blocks that satisfy the local tests.
Keep four edges at each new vertex. Unchanged vertices give singleton blocks.

Each new block has at most $m$ internal edges. For a four-port block on $s$ cities this means $2s-2\le m$.

The [output](Uniform.lean) again has minimum cut four and passes at the **same** capacity.
This gives the bound at all finite depths.
Only the initial graph needs the coloring and girth hypotheses.

Give each edge weight one half to form $x$.
On two or more cities, $x$ satisfies the subtour constraints.
For each start, one finite distribution of tours works for all symmetric metrics $c$, with

$$
\mathbb E\,c(T)\le\left(\frac43-\frac1{3m}\right)c^\top x .
$$

The [four initial estimates](Seeds.lean) use a proper edge coloring with four colors.
A bipartition suffices. The one-edge saving gives the size limits in the table.

| Hypotheses on the initial graph | Internal edges $m$ | Cities at four ports | Ratio at each depth |
| --- | ---: | ---: | ---: |
| [Girth six and large cuts of size ten or more](../FactorSwaps/SixFactors.md) | 112 | 57 | $149/112$ |
| [Girth six and the boundary sum at scale ten](../ShoreSums/README.md) | 1000 | 501 | $1333/1000$ |
| [Girth eight and the boundary sum at scale nine](../ShoreSums/NineExits.md) | 762 | 382 | $3047/2286$ |
| [Girth eight and large cuts of size eight or more](../FactorContacts/GirthEight.md) | 4072 | 2037 | $5429/4072$ |

A larger $m$ is also possible at its own ratio. Increase the initial capacity accordingly.
At $1/6$ there is no size limit.

## A family with nested four-edge cuts

**Written application.** Use the incidence graph of the [symplectic quadrangle](https://www.math.wm.edu/~eswartz/Lee_HonoursThesis.pdf#page=25) $W(3,3)$.
In a four-dimensional vector space over $\mathbb F_3$, use a nondegenerate alternating form.
The points are the one-dimensional subspaces. The lines are the totally isotropic two-dimensional subspaces.

There are 40 points. Each point $p$ has four lines, from the four points of $p^\perp/p$.
Each line has four points. Thus there are 40 lines.

Two points share at most one line. Three pairwise orthogonal points lie on a line since the maximum isotropic dimension is two.
Thus the bipartite graph has girth eight or more.

Let $A$ be the adjacency matrix on collinear points, of degree twelve.
Two collinear points have two common neighbors. Two noncollinear points have four, from the orthogonal complement of their span.
Thus $A^2=8I-2A+4J$, where $J$ has all entries one.

For the incidence matrix $N$, $NN^\top=4I+A$.
On the orthogonal complement of the constant vector, $A$ has eigenvalues in $\{2,-4\}$.
Thus the second adjacency eigenvalue of the incidence graph is at most $\sqrt6$.

For a smaller side of size $12\le s\le40$, the cut size has lower bound $(4-\sqrt6)s(1-s/80)>15$.
Apply the Laplacian to the indicator minus its mean. All cut sizes are even.

For $8\le s\le11$, a forest has $2s+2$ exits or more.
If the side contains a cycle, select a shortest cycle of length $a=8$ or $10$.
It has no chord. Each other vertex has at most one neighbor on it, since two contacts give a cycle of length at most seven.

The other $h=s-a\le3$ vertices form a forest.
There are at most $s+\max(0,h-1)$ internal edges. This gives sixteen exits or more.
For $s<8$ the forest bound applies.

The graph thus satisfies the first initial estimate.
Delete a point to form a block with 79 cities, four ports and 156 internal edges.

Two port cities have distance six or more inside the block.
For a smaller side of size at most six, each tree contains at most one port.
The internal cut has size $2s+1$ or more.
For size seven, the initial sixteen exits lose at most four. The same estimate applies above seven.
Thus the block satisfies the separation test.

Use $m=156$ and replace vertices by this block in all port orders.
The ratio is at most $4/3-1/468$, independently of the depth.
One can always expand a vertex inside the preceding block.
Each expansion adds a new nontrivial cut of size four, which the initial graph tests exclude.

## A limit on arbitrary prescribed colors

The [exact turn theorem](../TurnMix/README.md) controls the frequency of the two equal colors in the example below.
It permits simultaneous path expansions of a bipartite quartic graph with the stated small sides.

**Written obstruction.** Use two cities with a double edge between them and two ports at each.
Prescribe blue on all four ports. The internal edges must have the same color by parity.

One color misses the internal cut in each pair.
For the paid set of the two internal edges, the local pair deficit is one or more.
The available budget is only $2/6$.

Thus a universal internal response fails even without a spare edge.
A global distribution can work. The other blocks can connect the two cities through their ports.
The next question is how to coordinate the colors on a double edge with the quotient law.
