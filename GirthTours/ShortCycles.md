# A sparse set of edges can pay for short cycles

[Two tour bounds](ShortCycles.lean) · [General test](Cover.lean) · [Large girth](README.md) · [Expander test](../ExpanderTours.md)

## A tour theorem with squares

**[Lean proof](ShortCycles.lean).** Use a loopless graph of degree and minimum cut $2d$ on $n\ge2$ cities.
Let $x$ have weight $1/d$ on each edge copy.
For each cut the smaller side has at most $K$ times the cut size in vertices.
Select a set $R$ of edges with at most $b$ incidences at each city.
The graph after deletion of $R$ can be disconnected.

* If $R$ meets all cycles of length at most six, require
  $d\ge5$, $46b+1\le d$ and $16K\le(d-b)^2$.
  A list of $6d$ tours gives mean cost at most $(4/3)c^\top x$.
* For an integer $L\ge2$, let $R$ meet all cycles of length at most $2L$.
  Require $2L\le d$, $2Lb\le d$ and $4KL(d-1)\le(d-b)^L$.
  A list of $Ld$ tours gives mean cost at most $(1+2/L)c^\top x$.

Each list works for all symmetric metrics.
Only the girth test deletes the selected edges.
The proof retains the full graph for the degree, expansion, cut and cost tests.

## A single budget for two kinds of components

**[Lean proof](Cover.lean).** Let $m\ge3$ be a lower bound on girth after deletion.
Use $b\le d$, $m+b\le d+2$ and positive integers $t,L$.
The [width test](Widths.lean) requires

$$
 2t+2m+mb\le 2dm,\quad 2r<m,\quad
 2Kt\le (d-b)^r+2\sum_{j<r}(d-b)^j.
$$

Each cut with $m$ or more cities on each side has $2t$ or more edges.
To see this, use the [minimum shore proof](README.md#why-expansion-suffices) in the full graph.
At order $m$, the retained graph has at most $m$ internal edges and the deleted edges have at most $mb$ internal ends.
At larger orders a minimum shore with boundary below $2t$ has minimum internal degree $d+1$ or more.
After deletion the tree count applies with degree $d+1-b$.

Partition the full graph into $d$ factors $X_i$ of degree two.
Select a set $P$ of paid edges.
Let $a_i$ count the components of $X_i\cup(E\setminus P)$ minus one.
Select a largest component in each row. Count all other components.

* At order $m$ or more, the complement also has $m$ or more cities.
  The component has $2t$ or more exits in $P\setminus X_i$.
* A smaller component contains a cycle of $X_i$, hence an edge of $R\cap X_i$.
  The retained graph there is a forest. Each endpoint has at most $m-2$ retained internal edges and $b$ deleted edges.
  Thus each endpoint has $d$ or more incident edges in $P$.

Let $D$ be the vertices with paid degree $d$ or more.
Let $B_i$ count the ends of $R\cap X_i$ in $D$.
The [two counts](Charges.lean) give

$$
 2t a_i\le 2|P\setminus X_i|+t B_i.
$$

The key saving comes from the [sum for all factors](Endpoints.lean).
The set $D$ is common to all rows. Each selected edge belongs to a single row.
Consequently $d|D|\le2|P|$ and $\sum_i B_i\le b|D|$.
Each edge belongs to $d-1$ factor complements. Thus

$$
 td\sum_i a_i\le \big(d(d-1)+tb\big)|P|.
$$

If $L(d(d-1)+tb)\le td$, [integral repairs](../RepairLaw.lean) suffice for $L$ copies of each factor.
Each edge has $L$ initial uses and at most two additional uses.
Metric shortcuts give the stated tour bound.
The first theorem uses $(L,m,r,t)=(6,7,3,7(d-1)-4b)$.
The second uses $m=2L+1$, $r=L$ and $t=2L(d-1)$.

## Squares at all cities

**Written family.** Select $L\ge6$ and an odd prime $q=2d-3$ with $d\ge4L$.
Use a sufficiently large bipartite [Ramanujan graph](https://www.cs.ubc.ca/sites/default/files/tr/1991/TR-91-11.pdf#page=16) $H$ of degree $h=q+1$ and girth above $2L$.
For Theorem 4.13(b), take the minimal polynomial of a primitive element in a large extension field of even degree.
This element generates the full multiplicative group. It is a nonsquare and lies in no proper subfield.

The Laplacian gap is $h-2\sqrt q$ or more.
For a cut with smaller side $s$, its indicator minus its mean gives $|\delta|\ge(h-2\sqrt q)s/2$.
This bound gives $|\delta|\ge h$ at $s\ge3$ for this range of $q$.
One or two vertices give the same lower bound by simplicity.

Use four copies of $H$. At each vertex join the four copies in a square.
The new edges form $R$ with $b=2$.
Each edge in a copy of $H$ completes a square with its copy in an adjacent layer.

A cut that splits two or more copies has size $2h$ or more.
A cut that splits one copy has a nonconstant square. This gives two more exits.
A nontrivial cut that splits no copy uses two or more edges of each square.
Thus the minimum cut is $h+2=2d$.

The Laplacian of the Cartesian product is the sum of the two Laplacians on the two coordinates.
Tensor products of eigenvectors give the sums of the eigenvalues.
The smaller positive gap is two, from the square. Thus $K=1$ suffices.
Since $4L\le d$, the second theorem applies.
The ratio approaches one as $L$ increases even though each edge belongs to a square.

## A dense obstruction to deletion

**Written obstruction.** The [uniform reduction](../MetricBounds.md#a-single-positive-edge-weight-on-a-bipartite-graph) uses complete bipartite regions with $2d$ ports and $2d-1$ centers.
After deletion of at most $b$ edges at each city, two ports retain $2d-1-2b$ or more common centers.
If $b<d-1$, two common centers give a square.
The two sufficient conditions above cannot apply to these regions.

For the [two cyclic orders](../ExpanderTours.md#the-graph-and-its-projections), select a region away from the root.
Its internal edges remain intact in each copy.
The deletion hypothesis fails. This gives no lower bound on tour cost.

The [replacement proof](Logarithmic.md) permits a different region with large girth.
Even without the dense regions the tour ratio can stay near four thirds.
This construction has no common expansion bound.
