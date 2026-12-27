# Eight-edge cuts and common component labels

[Tour theorem](Tours.lean) · [Label count](LabelRank.lean) · [Half-integral conjecture](../FourThirds.md)

## The result

**Lean proof.** Let $G$ be a quartic graph on $n\ge2$ cities.
Each cut with four or more cities on each side must have eight or more edges.
Use one of these hypotheses.

* The graph is bipartite and has girth ten or more.
* The graph has girth four or more and a proper edge coloring in four colors.
  In this coloring each cycle in two colors has length ten or more.

Give each edge weight one half to form the subtour point $x$.
For each start, one finite distribution of tours satisfies

$$
\mathbb E[c(T)]\le
\left(\frac{607}{456}-\frac{151}{456n}\right)c^\top x
=\left(\frac43-\frac1{456}-\frac{151}{456n}\right)c^\top x
$$

for all symmetric metrics $c$.
The cuts of size eight can cross. There is no limit on the number of disjoint shores.
No upper bound of twelve tours follows.

The [five-shore proof](../FactorSwaps/EightCuts.md) permits shorter cycles in two colors.
Its [six-leaf obstruction](../FactorSwaps/EightCuts.md#the-limit-of-this-estimate) applies to the estimate for arbitrary disjoint sets.
The new proof covers those graphs.
The [girth-eight theorem](GirthEight.md) also permits two-color cycles of length eight.
It uses all proper colorings and has a smaller margin.

**Written family.** Use the same [tree of blocks](../FactorSwaps/EightCuts.md#arbitrary-depth-and-five-leaves) with maximum degree three.
The number of leaves can be arbitrarily large.
The proof there needs only the degree bound to limit the deletions at each block.
The cycles have more than ten edges. Each leaf block has eight exits.
Thus the number of disjoint cyclic shores has no fixed limit.

## The count that changes the cut condition

Select a proper coloring as above and a set $D$ of free edges.
The free parts are the components of $D$. Count the isolated vertices.
Let $L$ be the union of the $m$ free parts with four or more cities.
Write $o=n-|L|$.

For each of the six unordered color pairs $i$, add its edges to $D$.
The label $\ell_i(v)$ is the component of $v$ in this row.
Let $c_i$ count all components of the row.
The [six rows](Rows.lean) satisfy

$$
80\sum_i c_i \le 240m+240+54o.
$$

The [mean excess](Average.lean) for the three complementary pairs is at most

$$
\frac13\sum_i(c_i-1)\le m-1+\frac9{40}o.
$$

A large free part thus costs one, independent of its boundary size.
The discount of one pays for a selected root part.

## Merge groups with common labels

Group the vertices of $L$ by their free parts.
For a partition into $b$ groups, let $S$ count distinct pairs of group and component label, summed over the six rows.
Initially $b=m$ and $S=6m$.
Let $N$ count all components that meet $L$, with one count for each row. Thus $N\le S$.

Use thresholds $6,4,3,2$ in this order.
At threshold $t$, select $r>1$ groups.
Let $d$ count the rows in which two different selected groups have a common label.
If $2d\ge t(r-1)$, [merge them](Merge.lean).
The merge removes $r-1$ groups and saves $d$ or more labels.
Repeat until no such choice remains.

Write $b_t$ for the number of groups then.
Add the four inequalities for the decreases of $2S$. This gives

$$
2N\le 6m+2b_6+b_4+b_3+2b_2.
$$

Each edge in $L$ identifies labels in three rows.
Thus its ends have the same group even at threshold six.

## Extend the groups across the boundary

An edge from a vertex $v\notin L$ to a vertex of $L$ is a contact.
Write $p=p(v)$ for the number of contacts.
At threshold $t$, add each vertex with $p\ge t$ to the group of its contacts.

**[One group for each vertex](Stars.lean).** Let the contacts lead to $r>1$ groups.
For each contact there are $r-1$ or more contacts to other groups.
Each such pair gives a common component label in the row of its two colors.

A proper coloring counts each row at most two times.
Thus $2d\ge p(r-1)\ge t(r-1)$, contrary to the end of the merges.

**[No edge between regions](Regions.lean).** The extended groups form regions with union $W_t$.
For two adjacent added vertices, the two sets of contact colors omit the color of their common edge.
They have $2t-3$ or more common colors.
Each gives a row that joins their contacts across the edge.
Since $2(2t-3)\ge t$ for $t\ge2$, the two groups agree.

Each region contains a full large part. If there are two or more regions, each cut has eight or more edges.
All these cuts together use only the boundary of $W_t$.
An external vertex with three or more edges to one region saves two or more edges on its cut.
Add all such vertices to that region for this cut test.
Each other region keeps a large part in the complement.
The [result](RegionCuts.lean) is

$$
8 b_t+2a_t\le 8+|\delta(W_t)|,
$$

where $a_t$ counts these additions. The extra eight covers one region.
For one region the reduction alone gives $2a_t\le|\delta(W_t)|$.

## Two estimates at threshold two

For each $v\notin L$, set $s_t(p)=p$ if $p<t$, and $s_t(p)=4-p$ if $p\ge t$.
The [boundary](Boundary.lean) of $W_t$ costs at most the sum of these values.
A vertex $v\notin L$ is high if $p\ge2$.
For a vertex with $p<2$, let $h$ count its edges to high vertices.
The boundary of $W_2$ also equals the sum of $p+h$ for these low vertices.

For $p=1$, let $r$ count the edges to high vertices that also have this contact color.
If $r\ge2$, the two-edge paths through the high vertices give [one addition](Rebates.lean) at threshold two.
In fact, each high vertex has the group of the single contact.
Write $j=1$ if $p=1$ and $r\ge2$. Set $j=0$ for all other values.

Multiply the bound on $2N$ by 40. Use the group cuts at all four thresholds.
Use weights three and seven on the two estimates for the boundary of $W_2$.
The [label bound](LabelRank.lean) becomes

$$
80N\le 240m+240+\sum_{v\notin L}
\left(10s_6+5s_4+5s_3+3s_2+7\,\mathbf1_{p<2}(p+h)-20j\right).
$$

## Components that miss all large parts

Let $z$ count the rows in which the component of a specified vertex misses $L$.
Each such component contains ten or more vertices.
Charge eight units for each vertex in each such row.
The [total local charge](VertexFee.lean) is at most 54.

| Contacts $p$ | Boundary charge before the addition | Bound on $z$ |
| ---: | ---: | ---: |
| 0 | $7h$ | $6-h$ |
| 1 | $30+7h$ | $2z\le 2(3-h)+r$ |
| 2 | $46$ | $1$ |
| 3 | $53$ | $0$ |
| 4 | $40$ | $0$ |

Each pair in the count $z$ omits each contact color. This gives the last three bounds.
For the first two rows of the table, count the [two edges](Missed.lean) of each pair at the vertex.
An edge to a high vertex can occur in only one of these pairs.

For $p=1$ such an occurrence needs a common contact color.
With no common color the pair must omit three or more colors.
Each other edge that is not a contact occurs at most $3-p$ times.

For $p=1$ and $r\le1$, the four values $h=0,1,2,3$ give charges at most $54,53,52,51$.
For $r\ge2$ subtract 20 and use $z\le2$.
This proves the count for all six rows.

## The tour bound

Use the uniform even law with probability $22/57$.
Share the remaining probability equally between the three complementary pairs.
Select a largest free part as the root.
The [uniform law](../FactorSwaps/SixLevels.lean) charges a singleton at most $1/2$ and a pair at most $1/4$.
It charges each larger part at most $1/8$.
The pairs cost at most $9/40$ for each vertex of a small part and one for each large part.
The two estimates omit the root.

The [mixed charge](Mixture.lean) on a nonroot part with $d$ exits is at most $151d/1824$.
The singleton and a large part with eight exits give equality in these estimates.

The root boundary is $1/n$ or more of the sum of the boundaries.
Each paid edge occurs at most two times in that sum.
Thus the mean excess is at most $151(1-1/n)|E\setminus D|/912$ for each $D$.
The [repair and shortcut theorem](../CycleMixtures/Tours.lean) gives the stated ratio.
