# Pfaffian signs and planarity from six perfect matchings

[One cover for nine matchings](CommonClasses.md) · [Positive signs](MatchingPlanarity.md) · [Sources](research/Literature.md#signs-and-pfaffian-braces)

Let `G` be a finite connected cubic bipartite multigraph. Give the two sides `A,B` fixed orders.
Each perfect matching gives a permutation from the positions of `A` to those of `B`.

A **balanced list** has six perfect matchings. Each edge occurs two times.
A matching can occur more than one time. The sign of the list is the product of the six permutation signs.
This product is independent of the two orders.

A cycle double cover **generates** a list if each matching complement is a symmetric difference of classes of that cover.
Classes are even edge sets. Each edge occurs in two distinct classes. There is no limit on the number of classes.

**Two tests.** The quantifier in each test applies to all balanced lists.

| Property of `G` | Equivalent condition |
| --- | --- |
| Pfaffian | Each balanced list has positive sign. |
| Planar | For each balanced list some cycle double cover generates the list. |

A graph here is Pfaffian if signs on its edges make all terms of the bipartite determinant have the same sign.
Multiply the permutation sign of each matching by the signs of its edges.
The result must be constant. Parallel copies have equal signs in such a choice.

**Proof status.** The two equivalences have written proofs.
Lean proves that [generation implies positive sign](MatchingSigns.lean), with the local pair order as part of the data.
The [proof for Pfaffian graphs](MatchingPlanarity.md) completes the planarity test.
No assertion of priority follows from these results.

For example, on `K₃,₃` the six permutations give a negative list.
Two copies of one three-edge-coloring give a positive list that a single cover generates.
There is a third possibility. On the Heawood graph all lists have positive sign and [some list has no such cover](MatchingPlanarity.md#the-heawood-graph).

## Why generation implies positive sign

At a vertex, the three edges partition the six matching indices into pairs.
Select an order of the pairs. Put the two entries of each pair in increasing order.
Let `ε(v)` be the inversion parity of this sequence. A change of block order has even sign since each block has size two.

The product of the six signs is `(−1)` to the power `Σ ε(v)`.
To see this, order the six incidences at each vertex by matching index.
The bijection from the left incidences to the right ones has the product sign.
In fact a change to index order first uses the same permutation on each side.

Put the incidences in local pair order on each side. The bijection then permutes blocks of size two without internal changes.
Thus its sign in these orders is positive, which gives the formula.
The [permutation proof](MatchingSigns.lean) uses [the count of inversions between pairs](PairPermutation.lean).

### A bilinear form on the class names

Use one bit for each matching complement.
Give each class a name with six bits. A bit is one if the specified symmetric difference uses the class.
On an edge `e` the two names have sum `d(e)` equal to the complement of its index pair.
All bit sums are modulo two.

Use the form
```text
B(p,q) = Σ_{i<j} p_i q_j.
```

For each edge, `B(d,d) = 0` since `d` has four ones and there are six pairs.
Thus `B(d,p)` has the same value for the two class names `p` of an edge.

At a cubic vertex the three pairs of classes form a triangle by even incidence.
Write its names as `p, p+d, p+e`. Here `d,e` are the differences on two of the edges.
The sum of the three edge bits is

```text
B(d,p) + B(e,p) + B(d+e,p+e) = B(d,e).
```

Write `X,Y,Z` for the index pairs of the three incident edges as indicator vectors.
Take `d = Y+Z` and `e = X+Z`. Then

```text
B(d,e) = B(Y,X) + B(Z,X) + B(Y,Z) + 1 = ε(v) + 1.
```

The first three terms count inversions in block order `X,Z,Y`. The last term is `B(Z,Z)`.

Sum at all vertices. Each edge bit occurs two times. The number of vertices is even by cubicity.
Thus `Σ ε(v) = 0` modulo two. This proves positivity.

The [local sign theorem](ClassSigns.lean) holds on arbitrary cubic graphs.
The [general parity test](ClassObstruction.lean) can use a different function on each edge.
Each function must agree on the two classes of its edge.
The three functions at each vertex must sum to zero on each class.

## Small cuts

A cubic bipartite graph has no bridge. On each shore the difference of the two degree sums is divisible by three.
It is also the difference of the numbers of cut edges from the two colors.

At a cut of size two the terminals on each side have opposite colors.
Close each shore by one edge between its terminals.
If there is no cut of size two, use a nontrivial cut of size three when one exists.
All cut edges on each shore then have their ends in the same color.
Close each shore by a new vertex with the three incident edges.

These closures are smaller connected cubic bipartite graphs.
If the two closures are planar, their drawings join along the removed edges or stars.
For three incidences a reflection reverses the cyclic order.
Thus a nonplanar graph has a nonplanar closure.

### Matching lists and class names

At a cut of size two a matching uses zero or two cut edges by color balance.
If it uses two, use the closing edge on each shore.
At a cut of size three a matching uses one cut edge. Keep it at each new vertex.

A balanced list on one closure extends to the full graph.
Use two copies of one edge coloring on the other closure.
Order the six matchings to agree on the closing edge or on each of the three star edges.
A single edge has two indices. The three pairs at a star partition the six indices. Thus such an order exists.

Generation on the full graph implies generation on each closure.
Each class uses an even number of cut edges.
At a cut of size two the class pairs coincide on the two edges. Give this pair to the closing edge.
At a cut of size three keep the pairs at the new vertex. These assignments keep the six complement bits on the closure.

The sign of a full list is the product of the signs on the two closures.
In the local inversion formula each vertex of the full graph keeps its term.
The two new vertices for a cut of size three have the same index pairs. Their two terms cancel.
Thus an extension by two copies of an edge coloring keeps the sign.

### Pfaffian signs

Pfaffian signs on the two closures give Pfaffian signs on the full graph.
For a cut of size two, order the first shore before the second on each side of the bipartition.
If a matching uses the cut edges, the two right partners exchange positions relative to the closed matchings.
Use the negative product of the two closing signs on one cut edge and sign `+1` on the other.

For a cut of size three let the first shore have one more left than right vertex.
In its closure put the new right vertex last. In the other closure put the new left vertex first.

The full permutation is the composition of the two closed permutations on blocks that overlap at one position.
The first permutation sends the selected left terminal to that position. The second sends it to the selected right terminal.
Thus the permutation signs multiply. Give each cut edge the product of its two signs in the closures.

These formulas give a constant signed term for all matchings.
Thus a non-Pfaffian graph has a non-Pfaffian closure.

## The remaining graphs are braces

A graph on two vertices is planar and Pfaffian.
In larger graphs a parallel pair gives a cut of size two.
After the reductions the graph is simple, has minimum cut three and has no nontrivial cut of size three.

It is a **brace**. Each matching of size at most two extends to a perfect matching.
Indeed for a nonempty subset `S` of the left side with `|S| ≤ |A| − 2`, the neighbor set has size `≥ |S| + 2`.
Each edge at `S` goes to its neighbors. The boundary of `S` and its neighbors has size `3(|N(S)| − |S|)`.
A smaller neighbor set would give a disconnection or a nontrivial cut of size three.

After deletion of the ends of two disjoint edges the neighbor bound gives Hall's condition.
A single edge extends by bipartite edge coloring. This proves the brace property.

## A star in a conformal subdivision

By [Little's theorem](https://arxiv.org/pdf/2202.11641#page=13) a non-Pfaffian brace contains a conformal subdivision of `K₃,₃` with all nine paths of odd length.
Here **conformal** means that the vertex complement has a perfect matching.
The next argument uses the tight cut around a subdivided star as in [Giannopoulou and Wiederrecht, Lemmas 5.7 and 5.8](https://arxiv.org/pdf/2110.02013#page=34).

**Star lemma.** In a cubic graph after the reductions, a conformal odd subdivision can have a branch vertex with all three incident paths of length one.

Select a row branch `t` of such a subdivision. Minimize the **sum of the three lengths at `t`** with this branch fixed.
Write `r,s` for the other rows, `a,b,c` for the column branches and `K` for the subdivision.
Rows belong to `A`. Let `S` contain `t` and the internal vertices of its three paths.
It has one more vertex of `A` than of `B`.

### An alternating path out of the star

Use a perfect matching of `G − V(K)`. Orient its edges from `A` to `B`.
Orient all other edges off `K` from `B` to `A`.

Start at the vertices of `S ∩ B`. Add to `S` the vertices off `K` reachable by a directed path with interior off `K`.
This gives a set `W`. The added vertices come in matching pairs.

First let all such paths to `V(K) ∩ A` end in `S`.
Then all neighbors of `W ∩ B` belong to `W`.
In fact the two neighbors of each initial vertex along its segment belong to `S`.
The exterior vertices in `W` have their matching partners in `W`. All other edges from these `B` vertices point to reachable vertices.

Thus the boundary has size `3(|W ∩ A| − |W ∩ B|) = 3`.
Five branches belong to the complement of `W`. Hence `W` is a singleton, as required.

### The two path changes

For a contradiction, let a directed path `R` join `w ∈ S ∩ B` to `x ∈ A ∩ (V(K) − S)`.
Use a simple path with interior off `K`. Its length is odd. The exterior matching pairs its internal vertices.
The vertex `x` must be internal to a segment since a branch has no spare edge.

Use the notation `ta` for the segment from `t` to `a` and `tw` for its initial part.
By symmetry `w` lies on `ta` and `x` lies on a segment of row `r`.

* If `x` lies on `ra`, replace column `a` by `w`.
  Use `tw`, `rx` followed by `R` from `x` to `w`, and `sa` followed by `aw`.
  Omit the part `xa` of `ra`.
* If `x` lies on `rb`, omit `ra`. Replace row `r` by `x` and column `a` by `w`.
  Use `tw` and `sa` followed by `aw`. The three paths from `x` are `R` from `x` to `w`, `xb` and `xr` followed by `rc`.

Keep all unaffected segments. The new paths have distinct interiors and opposite colors at their ends.
The omitted part has odd length. Thus its internal vertices have a matching.
The exterior matching covers all vertices off `K ∪ R` in pairs. Thus the new subdivision is conformal.

Only `ta` changes at `t`. The shorter part `tw` replaces it.
This contradicts the choice of the sum and proves the star lemma.

## Three lists with negative sign product

For this proof only the segment `ta` needs length one.
Let `P₁,P₂,P₃` be the even paths from `r` to `t` through `a,b,c`.
Let `Q_i` have signs `+1,−1,+1,…` in this order on `P_i` and zero elsewhere.
Write

```text
D = Q₁ − Q₂,     E = Q₂ − Q₃,     F = Q₁ − Q₃ = D + E.
```

These are signed alternating cycles. Each cycle is conformal.
For example, off `P₁ ∪ P₂` match `s` to `c` by alternate edges of `sc`.
Match the internal vertices of `sa,sb,rc,tc` within each segment. Use the perfect matching off the subdivision.
The other two cycles have the same construction.

For `D,F` select perfect matchings `M_D,M_F` that use the negative edges of their cycles.
Then `M_D + D` and `M_F + F` are perfect matchings.
For a third matching `N` use these edges.

* Use the odd positions of `P₂` and the even positions of `P₃`.
* Use the even positions of `P₁` before its last edge `at`.
* Use the odd positions on `sa`. Match the interiors of `sb,sc` and use the exterior matching.

The first two choices cover all vertices of the three paths other than `a`.
The set `N − E` is a perfect matching. Also `N` has no positive edge of `D`.
Consequently `1 − N − D` has nonnegative entries and degree two. Here `1` is the vector of all edges.

Use bipartite edge coloring to split each of `1 − M_D, 1 − M_F, 1 − N − D` into two perfect matchings.
Denote these pairs of matchings by `L,H,J` in this order.
Form these three lists of six, where a pair supplies two entries.

| List | Matching entries | Total |
| --- | --- | --- |
| First | `M_D, L, M_F, H` | `2` |
| Second | `M_D + D, L, N, J` | `2` |
| Third | `M_F + F, H, N − E, J` | `2` |

Each total is two on each edge by `F = D + E`.
In the product of the three signs the contributions of `L,H,J` cancel.
Each of the other three pairs of permutations differs by a flip of one alternating cycle.
A cycle of length `2k` changes the sign by `(−1)^(k−1)` since it permutes `k` partners cyclically.

Thus the total exponent is `|P₁| + |P₂| + |P₃| − 3`. It is odd.
One of the lists has negative sign.
By the cut argument this holds on each connected non-Pfaffian cubic bipartite multigraph.

On a Pfaffian graph multiply the constant signed terms of six matchings of a balanced list.
Each edge sign occurs two times and the constant occurs six times.
Thus the permutation product is positive. This proves the first test.

It also proves the second test on non-Pfaffian graphs.
The [proof for positive signs](MatchingPlanarity.md) needs a different obstruction.
On a [brace with twelve vertices](TaitFlips.md#a-limit-of-the-kempe-test) the negative list cannot come from two Tait colorings.
There is still a pair of colorings with no cover.
