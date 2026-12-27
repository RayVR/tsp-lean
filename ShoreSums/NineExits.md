# Nine exits for each additional shore

[Tour theorem](NineTours.lean) · [Quotient test](Spanning.lean) · [First boundary sum](README.md) · [Half-integral conjecture](../FourThirds.md)

## The result

**Lean proof.** Let $G$ be a quartic graph of girth eight or more on two or more vertices.
Use a proper edge coloring with four colors. A bipartition suffices.

For a family of $m$ disjoint sets of four or more vertices, let $T$ be the sum of their cut sizes.
Let $o$ count the vertices that the sets omit.
Use this condition for each such family.

$$
9(m-1)\le T+\frac{o}{12}.
$$

Give each edge weight one half to form $x$.
For each start, one finite distribution of tours satisfies

$$
\mathbb E[c(T_{\rm tour})]\le
\frac{3047}{2286}c^\top x=\left(\frac43-\frac1{2286}\right)c^\top x
$$

for all symmetric metrics $c$.

Three disjoint shores with six exits can cover all vertices.
Then $9(m-1)=18=T$.
The [first sum](README.md) fails for this partition.
The new theorem uses a larger girth and a weaker requirement on the cuts.

## A network of triangles

**[Lean proof](Spanning.lean).** Partition the graph into blocks.
Let the quotient have nine connected spanning edge sets. Count repetitions.
Each link can occur at most two times.
Each partition of the quotient into $k$ classes then has $9(k-1)/2$ or more links between classes.

For a block of order $n$ with $d$ links, use $60d\le540+n$.
For a set of $s\le n/2$ vertices in this block, count its internal exits $i$ and its link ends $p$.
The [local condition](Reserve.lean) is

$$
60(i-p)\ge108\min(5,s)+s.
$$

The [strict majority argument](README.md#a-test-on-the-quotient) gives the boundary sum in the result.

**Written family.** Start with a triangle. Add each new triangle at one existing vertex. Give it two new vertices.
Replace each side of each triangle by three parallel links.
For each triangle use nine trees of two links each.

Omit each side in three of the trees.
On each side use each of its three links two times.
For each index from one to nine, the union of its trees spans the quotient and is connected.

Use the [large bipartite blocks](README.md#trees-with-six-exits-and-six-cycles) without the six-cycles.
Limit each quotient vertex to two triangles. The number of triangles has no fixed limit.

For each triangle delete three edges of color zero at each of its vertices.
In a cyclic order send two left ends to the next block and one to the previous block.
Join these ends to the right ends there. Give the links color zero.

Distinct exposed ends have distance 500 or more in each block after deletion.
Thus the graph is bipartite and quartic with girth above eight.
For $s<200$ the forest estimate gives $i-p\ge2s$.
For $s\ge200$ the initial cut has more than $0.26s$ edges.
At most six edges disappear and $p\le12$.
Thus $i-p\ge0.26s-18>9+s/60$.

A cut that splits a block has three or more internal edges.
A nontrivial cut of full blocks has six or more links.
Evenness gives minimum cut four in the full graph.
This verifies the hypotheses.

With $a$ triangles, the partition into $2a+1$ blocks has boundary sum $18a$.
It gives equality in the new test and fails the first sum for all $a\ge1$.
Each block in only one triangle has six exits.
Each block in two triangles has twelve.
Thus the [six-port theorem](../SixBlocks/README.md) does not apply to this partition for $a>1$.

## The charge for a vertex

Select the free edge set $D$.
Let $L$ be the union of the $m$ free parts of order four or more.
Use $T$ and $o$ for this family.
For each proper coloring, count the components in its six two-color rows after addition of $D$.
Let $N$ count only the components that meet $L$, with one count for each row.

The [four thresholds](../FactorContacts/LabelRank.lean) give

$$
2N\le6m+2b_6+b_4+b_3+2b_2,
$$

where $b_t$ counts the groups at threshold $t$.
For $v\notin L$ let $p$ count its edges to $L$.
A vertex in $L^c$ is high if it has two or more edges to $L$.
Let $h$ count the edges from $v$ to high vertices.

Set $s_t=p$ for $p<t$ and $s_t=4-p$ for $p\ge t$.
Set $u=p+h$ for $p<2$ and zero for $p\ge2$.
At the last threshold the [boundary](../FactorContacts/Boundary.lean) has two upper bounds, $\sum s_2$ and $\sum u$.
Use the weights $17/32$ and $15/32$.
Apply the new boundary sum to the regions at each threshold and to the large free parts.
The [result](NineRank.lean) is

$$
1440(N-6)\le480T+5\sum_{v\notin L}C(v)+80o,
\qquad
C=16(2s_6+s_4+s_3)+17s_2+15u.
$$

Let $F(v)$ be the total [cycle charge](../FactorContacts/MeanWeights.lean) for rows at $v$ that miss $L$.
Each such component receives 80 units or more.
The [local bound](NineCost.lean) for the mean of $5C+18F$ is 990.

| Contacts | Bound on $F$ | Reason |
| ---: | ---: | --- |
| 0 | $60-10h$ | Each edge to a high vertex excludes two row occurrences. |
| 1 | $10\lfloor(6-h)/2\rfloor$ | An edge to a high vertex excludes one or more occurrences. |
| 2 | $10$ | Only the pair of the two other colors can miss. |
| 3 or 4 | $0$ | Each pair has a contact color. |

For $p+h\le1$, use the mean bounds of 54 and 27 at zero and one contact.
Subtract six units for each available row that meets $L$.
The maximum of 990 occurs at $p=1,h=2$ and at $p=2$.
This equality gives the weights of the last two boundary estimates.

## The mixture

Divide by $3\cdot1440$ to get the [mean pair excess](NineMean.lean).
It is at most $T/9+107o/432$.
The [uniform even law](Level.lean) costs $T/36$ on the large parts.
It costs $1/2$ for a singleton and $1/4$ for a part of order two or three, plus $o/432$ in total.

Use the uniform law with probability $85/254$.
Use the complementary factors of a uniform proper coloring for the rest.

Each free part pays at most $761/9144$ times its cut size.
Equality holds for singletons and for the coefficients of the large cuts.
Each paid edge supplies at most two incidences.
The [repair theorem](../CycleMixtures/Tours.lean) gives the result.

## Four parts with six exits

**Written obstruction.** Four sets with six exits each can partition the graph.
Use four blocks and two links between each two blocks.
Delete three edges at each block and join one left end to a right end in each other block.
The same internal estimates give minimum cut four and girth above eight.
Here $T=24<27=9(m-1)$ and $o=0$.

The [six-port theorem](../SixBlocks/README.md) covers this example.
For $s\le5$ a set with no port has $2s+2$ or more internal exits.
With a port, $i\ge2s+p\ge2s+1$. For $s\ge6$ the estimates above give $i\ge12$.
The quotient has minimum cut six.
The failure concerns the boundary sum alone.

The [reserve construction](../PortStars/README.md#arbitrary-quotient-degrees) gives twelve tours when many such quotients share one vertex.
The common vertex has unbounded degree. The blocks have stronger internal cut bounds.
