# Tour costs at each even degree

[Tour theorem](Expanders.lean) · [Girth six and the limit](Limits.lean) · [Full expander test](../ExpanderTours.md)

## One threshold for all degrees

**[Lean proof](Limits.lean).** Select an integer $K\ge1$ and a real $\varepsilon>0$.
One girth threshold gives ratio at most $1+\varepsilon$ at each even degree $2d\ge4$.

Use a graph on $n\ge2$ cities of degree and minimum cut $2d$.
The subtour point $x$ has weight $1/d$ on each edge.
For each shore $A$ require

$$
 \min(|A|,n-|A|)\le K|\delta(A)|.
$$

A single list of tours works for each symmetric metric. The graph need not be bipartite.

At degree four, [three walks with exact turns](../StableTrees/README.md) also permit expansion of each path to arbitrary length.
This result uses a different threshold and gives ratio four thirds after path expansion.

For variable $K$, [logarithmic girth](Logarithmic.md) permits all ratios between one and four thirds at degree four.
The [Lean lower bound](Logarithmic.lean) uses a [graph existence result](Logarithmic.md#the-graph-input) from the literature.

**[Finite bound](Expanders.lean).** Let $L\ge3$ be a lower bound on the girth.
Select an integer $r\ge0$ such that

$$
 2r<L,\qquad K\cdot 2L(d-1)\le R_r(d)=d^r+2\sum_{j=0}^{r-1}d^j.
$$

For each start, $ndL$ tours have mean cost at most
$(1+2/L-2/n)c^\top x$.
At girth six take $r=2$. The [condition](Limits.lean) $12K\le d+3$ suffices for $4/3-2/n$.

There is a second choice. Select a set $Z$ of at most $L(d-1)$ edges.
A list of $dL$ tours has mean cost at most

$$
 (1+2/L)c^\top x-\frac{2}{dL}\sum_{uv\in Z}c(u,v).
$$

The second list can change with $Z$. Select the metric after the tours.

## Why expansion suffices

Put $t=L(d-1)$. Suppose that a cut has size below $2t$ and each side has $L$ cities or more.
In the smaller side select a set $A$ of minimum order with $L$ cities or more and boundary size below $2t$.

* A set of $L$ cities has [at most $L$ edges](Density.lean).
  Delete each city in turn. The graph after each deletion is a forest with at most $L-2$ edges.
  Each edge survives $L-2$ deletions. Thus $A$ has more than $L$ cities.
* Each city of $A$ has $d+1$ or more neighbors in $A$.
  With a lower degree its deletion cannot increase the number of exits.
* A [tree of radius $r$](../GirthPrice/Growth.lean) inside $A$ has $R_r(d)$ vertices or more.
  The first level has $d+1$ vertices or more. Each new level grows by a factor of $d$ or more.
  A repeated vertex would give a cycle of length at most $2r$.

Expansion bounds the smaller side by less than $2Kt$. This contradicts the tree count.
A cut that misses a spanning factor of degree two has a cycle on each side.
Thus [each such cut](Expansion.lean) has $2t$ edges or more.

For the uniform limit, $d^2\ge4(d-1)$ gives $d^r\ge2^r(d-1)$ for $r\ge2$.
Use $L=2r+1$ with $2^r\ge2LK$ and $2/L\le\varepsilon$.
This choice is independent of $d$.

## How the factors share the cost

[Partition the edges](../RegularFactorPrice.lean) into $d$ factors $X_i$ of degree two.
Use a balanced orientation and a proper edge coloring of the bipartite graph of tails and heads.

For each set $P$ of paid edges, let $a_i$ count the components of $X_i\cup(E\setminus P)$ minus one.
If $a_i>0$, each component has $2t$ exits or more. Each exit belongs to $P\setminus X_i$.
A double count gives

$$
 t(a_i+1)\le |P\setminus X_i|.
$$

Each row can exclude $t$ edges in its complement, also when $a_i=0$.
Each edge belongs to $d-1$ complements.
The [sum for the rows](Rows.lean) gives $L\sum_i a_i\le |P\setminus Z|$.
In fact it suffices that $|Z\setminus X_i|\le t$ for each $i$.

For equal savings, use $|P\setminus X_i|\le n(d-1)$ in the same count.
The spare $t$ edges cover a fraction $L/n$. Thus

$$
 nL\sum_i a_i\le (n-L)|P|.
$$

[Integral repair packing](../RepairLaw.lean) assigns connectors with these capacities.
Use two copies of each connector and metric shortcuts to get the [two lists](Tours.lean).

## A limit at girth six

**Written obstruction to the width argument.** At arbitrarily large $d$, girth six and expansion with some fixed $K$ need not give width $12(d-1)$.
The example has a cut that misses a factor. It leaves the tour inequality open.

Select an odd prime $q$ and set $k=q+1=2d$.
Use two copies of the point and line incidence graph of the projective plane $\mathrm{PG}(2,q)$.
Points and lines are the subspaces of dimensions one and two of $\mathbb F_q^3$.

Each class has $q^2+q+1$ vertices. Each vertex has degree $k$.
Two distinct points determine one line. Two distinct lines meet in one point. Thus there is no square.

The minimum cut is $k$. Between two points use the path through their common line.
Pair the other $k-1$ lines through the first point with those through the second.
Each pair gives a path through its intersection. The $k$ paths are edge-disjoint.

Duality gives the same paths between lines. A cut between the two full classes contains all edges.

Partition the edges of one copy into perfect matchings. Use the same decomposition on the other copy.
Select $d$ edges of one matching. For each selected edge interchange the line ends of the two copies.
The $k$ links form a matching.

A square across the copies would use two links.
The two internal edges for two distinct selected edges would then form a square with the two selected edges in the initial graph.
For a single selected edge its two copies are absent. Thus the graph has no square.

A cut that splits each copy keeps $k-d$ or more internal edges from each copy.
If only one copy splits, the two links for each removed edge cover its contribution.
If the copies stay intact, the nontrivial cut has $k$ links.
Thus the minimum cut remains $k$. The order bound gives $K=2k$.

Two untouched matchings give a factor that misses all links, but $k<12(d-1)$.

The obstruction persists at unbounded orders for each such degree.
Apply the [two cyclic orders](../ExpanderTours.md#two-cyclic-orders) at a root in the first copy.
The construction gives a fixed expansion constant for that base graph.

The projection is locally bijective. A cycle projects to a closed walk without direct reversal.
This walk contains a cycle. Thus the girth cannot decrease.

The inverse image of the factor misses the boundary of each intact second copy.

## The open implication

The [expander reduction](../ExpanderTours.lean) permits squares and each fixed $K$ at each degree.
The degree threshold at girth six depends on $K$.
The limit theorem allows each $K$ but requires a girth threshold that depends on it.
A [sparse set of edges](ShortCycles.md) can cover short cycles, even with a square through each edge.
The unrestricted bound remains open.
At degree four the [six-factor proof](../FactorSwaps/SixFactors.md) permits overlapping six-cycles under different cut conditions.
