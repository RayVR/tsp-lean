# Five disjoint shores with eight exits

[Lean theorem](EightTours.lean) · [Six factors](SixFactors.md) · [Half-integral conjecture](../FourThirds.md)

## The cut condition

**Lean proof.** Use a quartic graph on $n\ge2$ cities with girth six or more and a proper edge coloring in four colors.
A bipartite graph has such a coloring.
Use the cuts with four or more cities on each side.

* Each such cut has eight or more edges.
* For the cuts of size eight, a family of pairwise disjoint shores has size at most five.

Each side of a cut is a shore. The second condition counts disjoint shores, even when their cut edges coincide.
Nested cuts can have arbitrary depth.
There is no restriction on intersections of six-cycles or on cuts of size ten or more.

Let $x$ give each edge weight one half. For each start there is one finite distribution of tours with mean cost at most

$$
\left(\frac{1397}{1048}-\frac{13}{1048n}\right)c^\top x
=\left(\frac43-\frac1{3144}-\frac{13}{1048n}\right)c^\top x
$$

for all symmetric metrics $c$.
The [ten-edge result](SixFactors.md) gives a larger margin if each cut in the test has ten or more edges.
The [twelve-tour theorem](../GirthPrice/Packing.lean) permits two disjoint cyclic shores with at most eleven exits.
The theorem here permits arbitrarily many disjoint shores with ten exits. It gives no limit of twelve tours.

## Six disjoint layers

Use the [joint count](SixFactors.md#uncross-the-sets-of-large-parts) for the six factors.
After uncrossing, let $H_i$ be the set at index $i$.
Each set contains a free part of size four or more.
Each city belongs to at most six sets.

**[Layer lemma](Layers.lean).** Count each strict superset as a predecessor.
For equal sets use the order of their indices.
Give each set the number of its predecessors, with the set itself included.
A city in the set belongs to each predecessor. Thus the number is at most six.

Two sets that meet have comparable positions and different numbers unless their indices agree.
Thus each of the six layers consists of disjoint sets.

For each $H_i$ add the cities in $V\setminus L$ with three or more edges to $H_i$.
Here $L$ is the union of the large free parts.
One city cannot have three edges to each of two disjoint sets.
Thus the new sets in each layer remain disjoint.

## The sum in one layer

**[Packing lemma](Packing.lean).** Let $\mathcal F$ be a disjoint family of sets with four or more cities each.
Write $d(B)$ for the number of edges in the cut of $B$.
Then

$$
10|\mathcal F|\le 10+\sum_{B\in\mathcal F}d(B).
$$

For one set the constant ten suffices.
For two or more sets the complement of each contains four or more cities.
Each cut has even size.
Only shores with eight exits have a deficit. Each costs two. Thus at most ten units suffice.

The six layers thus cost at most sixty units in total above the sum of their boundaries.
This gives the [same component bound](LargeRows.lean) as at width ten.
The [factor charges](SixAverage.lean) remain unchanged.

## The price of the uniform law

The minimum cut from a nonroot part to a largest part can have size eight.
For a part of size $s$ the [level](SixLevels.lean) is $\min(s,3)+1$.
The uniform pair charge for a large part increases from $1/16$ to $1/8$.
Use the uniform even law with probability $26/131$. Use complementary factors in a uniform proper coloring for the rest.

| Size | Uniform pair | Factor pair | Minimum cut size |
| ---: | ---: | ---: | ---: |
| 1 | $1/2$ | $7/24$ | 4 |
| 2 | $1/4$ | $8/15$ | 6 |
| 3 | $1/8$ | $23/30$ | 8 |
| 4 or more | $1/8$ | $d/10$ | 8 |

The mixture costs at most $349d/4192$ on a nonroot part with boundary size $d$.
The singleton and a large part with eight exits give equality in the estimates.
At the root only the factor term applies. Its cost is at most $336d/4192$.
The [root calculation](SixPrice.lean) gives a mean repair price of at most

$$
\left(\frac{349}{2096}-\frac{13}{2096n}\right)|E\setminus D|
$$

for each set $D$ of free edges.
The [tour bound](EightTours.lean) follows by the same repair theorem.

## Arbitrary depth and five leaves

**Written construction.** Use a finite tree with five leaves.
Subdivide its edges as many times as necessary.
Use one large quartic bipartite Ramanujan graph of girth above 120 for each tree vertex.
[Morgenstern, Theorem 4.13(b)](https://www.cs.ubc.ca/sites/default/files/tr/1991/TR-91-11.pdf#page=14) supplies the graphs.
Use the [degree four choice](../TenCutTours.md#arbitrarily-many-disjoint-cyclic-shores).

At a tree vertex of degree $t$, delete $4t$ edges of one perfect matching.
Choose edges at mutual distances above 120. This is possible because $t\le5$ and balls of fixed radius have bounded size.
Give each tree neighbor four of the deleted edges.
For each tree edge join the four left ends at each block to the four right ends at the other.
Thus eight links replace each tree edge.

Each block has distances of 120 or more between distinct ports after deletion.
This holds for former mates by the girth bound.
The graph is bipartite and quartic. A cycle that uses a link must contain a path in a block between distinct ports.

Select a cut of size at most eight.
In each block of order $N$ the smaller side has at most 104 cities.
In fact, for $105\le s\le N/2$ the initial boundary satisfies

$$
d\ge(4-2\sqrt3)s(1-s/N)>28.
$$

Deletion removes at most twenty edges.
Thus each block has a strict majority side. Its minority is a forest, with at most one port in each tree.

Move each minority tree to the majority side.
A tree on $s$ cities with $p\le1$ ports has $2s+2-p$ internal exits.
At most $p$ links can enter the cut. The move decreases the cut by $2s$ or more.

If all majorities agree, the other shore is a forest.
Its trees in different blocks can only form disjoint pairs through links.
A nonempty forest with $s$ cities in a quartic graph has $2s+2$ or more exits.
Thus the shore has at most three cities.

If two majorities differ, a tree edge costs eight links after the moves.
Thus no move was necessary. The cut comes from one tree edge.
Each shore of such a cut contains a leaf block.
The five leaf blocks give five disjoint shores, and no sixth disjoint shore is possible.
The number of cuts increases without a bound with subdivision.

## The limit of this estimate

**Written obstruction.** The same construction works with a tree with six leaves and maximum degree three.
The six disjoint leaf blocks have total boundary $48$.
The inequality in the packing lemma gives $60\le10+48$, a contradiction.

This excludes the general disjoint family estimate on these graphs.
The test ignores which sets can occur together in a layer of a coloring.
The [proof with common component labels](../FactorContacts/README.md) covers this family for arbitrarily many leaves.
The [second extension](../FactorContacts/GirthEight.md) also covers girth eight without a bound on disjoint shores.
At girth six, the tour inequality with unrestricted eight-edge cuts remains open.
