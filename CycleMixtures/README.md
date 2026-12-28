# Long factors and uniform even subgraphs

For large girth at a fixed expansion rate the [sum for all factors](../GirthTours/README.md) gives a ratio near one.
It applies at each even degree of four or more. Here the cycle lengths refer only to the selected factors.

## The tour bound

**[Lean theorem with exit counts](Lengths.lean).** Use a loopless quartic multigraph of minimum cut four on two or more cities.
The point $x$ has weight one half on each edge copy.
Split the edges into two spanning factors of degree two.
Let $L\ge10$ bound the cycle lengths from below in each factor.

Let $s$ denote the number of cities on the smaller side of a cut.
Use these limits.

| Cut size | Bound | Maximum $s$ at $L=12$ |
| --- | --- | --- |
| 4 | $s\le1$ | 1 |
| 6 | $38s\le16L-23$ | 4 |
| 8 | $38s\le28L-64$ | 7 |
| 10 or more | None | No limit |

For each start, one distribution of tours works for each symmetric metric $c$.
The mean cost is at most

$$
\frac{67L-202}{51L-160}\,c^\top x
=\left(\frac43-\frac{3L-34}{3(51L-160)}\right)c^\top x.
$$

At **$L=12$** this gives **$301/226=4/3-1/678$**.
The two factors can have short cycles in their union.
A ten-edge cut can cross other cuts and have repeated endpoints.
The theorem also applies to graphs with odd cycles.
A [path substitution](#the-same-ratio-after-substitution) preserves the ratio at each depth.

## How the exit count decreases the charge

Select the paid edges $P$. The components of the other edges are the **free parts**.
Add all free edges to each factor. Each new component $A$ contains $L$ or more cities.

For one factor $X$ and a free part $B$ in $A$, let $e_X(B)$ count the factor edges that leave $B$.
Charge this part

$$
 \frac{1}{L}\min\{|B|,\,L-\min(5,e_X(B)/2)\}.
$$

**Each component receives one unit or more.**
If each part pays its size divided by $L$, the size of the component suffices.
After a discount the charge is one half or more.
Thus two such parts suffice.

Suppose only $B$ has a discount.
Each factor edge that leaves $B$ has its other end in $A\setminus B$.
Each city in this difference supplies at most two ends. Thus the other parts supply $e_X(B)/(2L)$ units or more.
This covers the full discount.

**The two charges together.** Select a largest free part as the root. Omit the component of the root in each row.
For each other part $B$ the sum of the two charges is at most

$$
\min\{2|B|/L,\,2-5/L\}.
$$

The first bound follows from the size of the part.
At width ten or more the sum of the exit counts is ten or more. The total discount is $5/L$ or more.
Below width ten, $B$ is a smaller side because the root has the maximum number of cities.
The size limits give $|B|\le L-5/2$.
This proves the [combined bound](Exits.lean).

**The mixture.** Give the uniform even law probability $a$.
Give the pair of factors the remaining probability.
Use the parameters

$$
a=\frac{32L-160}{51L-160},\qquad b=\frac{8L-21}{51L-160}.
$$

At a cut of size $2k$ the [price test](Profile.lean) becomes

$$
2(32L-160)2^{-k}+38\min\{L-5/2,s\}\le k(8L-21).
$$

The size limits suffice at $k=2,3,4$.
At $k=5$ equality holds if $s\ge L-5/2$. For larger $k$ the left side cannot increase.
The [minimum cut argument](Levels.lean) below gives the tour ratio $1+2b$.

For $L=12$ the uniform law has probability $56/113$ and the factor pair has probability $57/113$.
Each free part has a single charge for the pair. Either factor can miss cuts of size ten.

### Why the length estimate stops at twelve

With the stated charges, a lower bound of ten on the cycle lengths gives two incompatible requirements.
Use the target $b=1/6$. A singleton and a cut of size ten with ten or more cities on each side give

$$
a/2+(1-a)/5\le1/3,\qquad a/16+3(1-a)/2\le5/6.
$$

The first gives $a\le4/9$. The second gives $a\ge32/69>4/9$.
The [ring with five links in each gap](../TenCutTours.md#why-the-choice-matters) has the two cut sizes.
Its long cycles also permit a larger value of $L$.
The conflict applies to the estimates at $L=10$ only.
It leaves open a proof with the actual component counts or a different choice of factors.

The [color exchange theorem](../FactorSwaps/README.md) resolves this issue for girth ten with a proper four-coloring and the specified small cut bounds.
The [frequency of a shortest cycle](../FactorSwaps/Frequency.lean) limits the mean weight, and parity increases the discount.
The [six-factor proof](../FactorSwaps/SixFactors.md) permits girth six with the same cut limits.
It uses a [joint count](../FactorSwaps/Families.lean) in place of the cap of three halves on one pair.
A single prescribed pair need not attain that mean.

## Unequal lower bounds on length

**[Lean theorem](Lengths.lean).** Let `G` be a loopless quartic multigraph of minimum cut four on two or more cities.
Give each edge copy weight `1/2` to form the subtour point $x$.
Let the edges split into two spanning factors of degree two.
Use lower bounds $p,q>0$ on the cycle lengths in the first and second factor. Select a real $L\ge 3$ with

$$
\frac1p+\frac1q\le\frac2L .
$$

On each cut, let $s$ be the number of cities on the smaller side.
Use these [size bounds](Profile.lean).

| Cut size | Bound | Maximum $s$ at $L=25$ |
| --- | --- | --- |
| 4 | $s\le1$ | 1 |
| 6 | $38s\le16L+17$ | 10 |
| 8 | $38s\le28L+6$ | 18 |
| 10 or more | None | No limit |

For each start, one finite distribution of tours works for each symmetric metric $c$.
Its mean cost is at most

$$
\frac{67L-82}{51L-80}\,c^\top x
=\left(\frac43-\frac{3L-74}{3(51L-80)}\right)c^\top x .
$$

Thus two factors with minimum cycle length 25 or more give **$1593/1195=4/3-1/3585$**.
The two length bounds can differ. For example, 20 and 34 suffice at $L=25$.
The margin is independent of the number of cities.

The graph can have short cycles that use edges of each factor.
Ten-edge cuts can cross and have repeated endpoints.
The [distinct ends theorem](../TenCutBoundaries.md) has a different advantage.
It gives twelve tours without a length condition on the factors.

If the graph has girth $L$ or more, the [factorization theorem](../QuarticFactors.lean) supplies the two factors.
A component of a factor with $h$ cities spans $h$ or more edges.
The [girth corollary](Lengths.lean) uses this count directly. Parallel edges give a cycle of length two.

## Weights on the components

An even row is an edge set of even degree at each city. Count isolated cities as components.
In a quartic graph the complement of an even row is even.

Use a finite law on complementary pairs of even rows.
The [budget on each edge](Budget.lean) can also serve as input for [repeated substitution](../PortStars/Substitution.md).
The rows need no connectivity before the repairs.
For each pair give each city nonnegative weights $u$ for the first row and $v$ for the second.
Each component must have total weight one or more in its row.
These weights mark the pair.
Let $w(z)$ bound $\mathbb E[u(z)+v(z)]$ at each city $z$.
For a set $S$, write $w(S)$ for the sum of these bounds.

**[Lean theorem](Tours.lean).** With probability $a\in[0,1]$ select a uniform even edge set and its complement.
With probability $1-a$ sample a marked pair. Select one row of the pair uniformly.
Let $b\ge0$. For each nontrivial cut of size $2k$ use

$$
 2a\,2^{-k}+(1-a)\min\{2,w(S),w(V\setminus S)\}\le b k .
$$

The tour ratio is at most $1+2b$. The same choices of $a,b,w$ must work for each cut.

### Proof of the repair budget

Select a set $P$ of paid edges. All other edges are free.
Contract the components of the free edges. Select a part $R$ of maximum weight $w$.
For each other part $A$ let $2k_A$ be the minimum cut size between $A$ and $R$ in this quotient.

Count the components of each row after addition of the free edges. Subtract one for each row.

* For the uniform row, the [root estimate](../RootCycleBound.lean) bounds the expected count by $\sum_{A\ne R}2^{-k_A}$.
  Its complement has the same law.
* For a marked row, each component away from $R$ contains a component of the initial row.
  It has weight one or more. Thus the sum of $\min(1,u(A))$ for its parts is one or more.
  Repeat with $v$ for the other row.
  In [expectation](Average.lean), the two rows together cost at most $\min(2,w(A))$ for each part away from $R$.

Each side of a cut between $A$ and $R$ has weight $w(A)$ or more.
Apply the [cut test](Levels.lean) at a minimum such cut.
The two expected counts together cost at most $b k_A$ for each part after the mixture.

The boundary of $A$ has $2k_A$ or more edges. Each paid edge contributes to at most two boundaries.
Thus $\sum_{A\ne R}k_A\le |P|$.
The expected count for the selected row is at most $b|P|/2$ for **each** paid set.

The [connector theorem](../DiamondTours.lean) supplies repairs with probability at most $b/2$ for each edge.
Each edge has probability $1/2$ by complementation.
Use two copies of each repair edge. This gives a connected even walk with mean use at most $1/2+b$ for each edge.
Metric shortcuts give the stated tour bound.

### Constants

Set $w(z)=2/L$ at all cities. Use the probabilities and rates

$$
 a=\frac{32L-80}{51L-80},\qquad b=\frac{8L-1}{51L-80}.
$$

For the [marked law](Profile.lean) the cut test becomes

$$
 2(32L-80)2^{-k}+38\min(L,s)\le k(8L-1).
$$

At $k=2,3,4$ the size bounds suffice. At $k=5$ equality holds for $s\ge L$.
For larger $k$ the left side can only decrease while the right side increases.

For [one pair](Lengths.lean), constant weights $1/p$ and $1/q$ cover the components in each row.
For a distribution, only the mean bound is necessary.
At $L=74/3$ this permits $3/37$ for each city and gives four thirds.

## The expander case

**[Lean theorem](Expansion.lean).** Let $s\le K|\delta(S)|$ on every cut.
Let $L,K,r$ be nonnegative integers with

$$
6+2r\le L,\qquad 8K<4+3^r.
$$

Girth $L$ or more suffices for the first bound if $L\ge10$, and for the second bound in the full range.
For example, $L=12$ and $r=3$ permit $K\le3$ and give $301/226$.
For example, $L=25$ and $r=9$ permit $K\le2460$.

Indeed, the smaller shore at width at most eight has at most $8K$ cities.
Each connected component of this shore has boundary at most eight.
A component with five or more cities has size $4+3^r$ or more by the [growth estimate](../GirthPrice/Growth.lean).
The smaller components are trees by girth.
Thus the boundary has $2s+2$ or more edges. This implies all three size bounds.

For each fixed expansion parameter some finite girth suffices for a strict margin.
The [expander reduction](../ExpanderTours.md) permits arbitrarily many short cycles.
The general bound is open.

## The same ratio after substitution

**[Lean theorem](Insertion.lean).** Start with a [certificate](Witness.lean) for one marked pair with $a\le4b$.
The constants above satisfy this inequality.

Replace selected edges by links to pairs of pins of a new block.
Use a [passage](../TripleLines/Passage.lean) for the two colors of the marked pair.
For each color, the block joins the specified pin pairs. Each new city reaches a pin of that color.
The internal edges and links give degree two per color at each new city.

Assign labels to the block. Count the pin pairs and the internal edges whose ends differ in label.
For each assignment the first count must be at most the second.
Edge-disjoint paths for the pairs suffice for this last test.
Use a loopless result of minimum cut four.

Extend all vertex weights by zero. Each new row component meets an initial city and includes a component of the initial row.
Thus the [weights cover the new components](Transfer.lean).
For the [exit certificate](Exits.lean), give each new free part the discounts of its initial cities.
A set closed under a new color restricts to a set closed under the initial color.
All weights on that set and on its difference with the part stay the same.
Thus the initial discount remains valid even when the new exit count differs.
For each cut that separates initial cities, its restriction has the same two side weights and at most as many boundary edges.
For each other cut the smaller weight is zero. The inequality $a/2\le 2b$ suffices.

Sample the uniform even set on the **new** graph.
The same $a,b$ work at every depth, even if the initial size bounds cease to hold.

### Two insertions that prevent the joint coloring test

Select three edges that do not all have the same color. Add a copy of $K_{3,3}$ with opposite pins.
The [internal paths](../TripleLines/Insertion.lean) use one spanning path for the minority color and two paths for the majority color.
The new links keep their colors. Repeat on the three links at one end.

The [series theorem](Series.lean) preserves the initial ratio.
The two blocks and the old cities give three even shores of width six.
Thus no proper four-coloring meets [the two cubic tests](../ThreeLines.md#the-expander-test).
The proof of the ratio uses no proper coloring on the initial graph.

The [chain of eight odd blocks](../OddRings/README.md#insertion-in-a-given-graph) also preserves the ratio.
Choose three edges that use the two colors of the factor pair.
The new graph can violate the minimum cut condition alone in a cubic complement of each proper coloring.
The [Lean proof](../OddRings/Tours.lean) preserves the bits on the new end links.

**Written existence argument.** There are arbitrarily large simple bipartite examples with $K\le103$ and ratio at most $1593/1195$.
Use the [four random matchings](../ThreeLines.md#initial-graphs-of-unbounded-order).
Count all cycles of length two through 24 in the same factorial moment argument.
There are finitely many color patterns at each fixed moment.

Disjoint cycles give the product limit. Every overlap of distinct cycles has a component with more edges than vertices.
Its contribution is $O(1/m)$ when there are $m$ vertices per class.
Thus the probability of girth 25 or more has a positive limit.
The expansion and small cut estimates in that argument apply.

Pair the four matchings into two factors.
Select three disjoint edges with at least one from each factor and orient them from left to right.
Apply the two insertions. The [expansion proof](../TripleLines/Expanders.lean) increases $K$ by at most three.
The result is simple and bipartite. Each cut with two or more cities on each side has size six or more.

## Why the pair matters

**Written example.** Use an even number $m\ge26$ of layers, each with cities indexed by $j$ modulo three.
Join $(i,j)$ to $(i+1,j+1)$ and $(i+1,j-1)$, with the layer index modulo $m$.
The graph is simple, bipartite and quartic.

Each gap between consecutive layers is a six-cycle.
A cut of width at most eight crosses at most four gaps. Each of these gaps contributes two or more exits.
Each layer with one or two selected cities affects the two adjacent gaps. There are at most three such layers.

All other layers must agree. For layer counts $x,y$, the gap contributes $2|x-y|$ exits or more.
A full layer and an empty layer thus imply twelve or more exits.

After complementation if necessary, only the partial layers contain selected cities.
A nonempty selection affects two or more gaps. Thus the minimum cut is four.

At width four only one layer can be partial. Two selected cities in it give eight exits.
At widths six and eight the smaller shore has at most six cities.
All size bounds hold at $L=25$.

* Use alternate gaps for the first factor and all other gaps for the second.
  A six-cycle has capacity only $12/25$ with the bound $2/25$ for each city.
  The component requires a full unit.
* Use all edges of shift $+1$ in the first factor and all edges of shift $-1$ in the second.
  Each cycle has length $m$ or more. This pair meets the bound.

This obstruction applies to one prescribed pair.
The open question is how to select the rows and their weights together on graphs with short cycles.
