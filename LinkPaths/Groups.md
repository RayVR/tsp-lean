# Distinct colors within groups of links

A path needs two different classes at each new city. The class names are free.
This choice gives [twelve tours](GroupTours.lean) for three arbitrary disjoint triples of links.
The [test for fixed colors](README.md#connected-classes-with-prescribed-colors) gives two arbitrary triples with prescribed permutations.
The distinction is the order of the choices.

## The tour bound

Use the [six-port blocks and paths](README.md#the-path-theorem). Use minimum cut six on the graph of blocks.
Select disjoint groups of two or three links. For $p$ pairs and $t$ triples require

$$p+2t\le6.$$

Each new city is a meeting of two distinct links from one group.
Each link contributes two edges there. Adjacent new cities must use different unordered pairs of links.

**[Lean theorem](GroupTours.lean).** These hypotheses suffice without a class assignment as input.
With six choices in each block, twelve fixed tours give the same bound and reserve as the path theorem.
The [local count](Meetings.lean) converts the different colors to different omissions.
An edge between two new cities belongs to a link they share. Thus their groups coincide.

A triple can supply more than two new cities.
For example, use meetings of the pairs $ab,bc,ca$ in this cyclic order for a list of arbitrary length.
On each link visit its meetings in list order.
Two successive visits on one link always have different partners.

## Separation by exchange

Let a graph have a partition of its edges into $k$ connected spanning classes.
Prescribe $m$ pairs of edges, with no edge in two pairs.
The edges of a pair can be far apart.

**[Lean theorem](PairCounts.lean).** There is a partition that gives distinct classes to the edges of each pair if

$$
2m\le(k-1)\min(k,4).
$$

This gives one pair at $k=2$, three at $k=3$ and $2k-2$ at $k\ge4$.
The initial partition suffices without a cut bound.

### Proof

Use induction on $m$. Suppose no partition separates all pairs.
Select a partition that separates all but one pair. Let $a$ be the color of its two edges.

Draw one auxiliary edge between colors for each separated pair. Allow parallel edges.
Write $d_b$ for the degree of $b$ and $n_{ab}$ for the number of edges between $a$ and $b$.

For each $b\ne a$, [move](ChangePair.lean) one edge of the equal pair from $a$ to $b$.
Also move the $a$ edge in each pair with colors $a,b$.
The [exchange theorem](Exchange.lean) specifies which edges leave $a$.
Some edges of $b$ return to $a$. No other classes change.

Only the former $a,b$ pairs can fail. Each failure has color $b$.
Thus $n_{ab}\ge1$.

* If $n_{ab}\ge2$, then $n_{ab}+d_b\ge4$.
* If $n_{ab}=1$, the new partition has one failure of color $b$.
  Apply the preceding argument to that failure. Each $c$ other than $a,b$ must occur with $b$.
  No new $b,c$ pair can result from the exchange. Thus $d_b\ge k-1$ in the initial partition.

Add the bounds for $b\ne a$. The counts $n_{ab}$ supply the omitted degree $d_a$.
Thus $2(m-1)\ge(k-1)\min(k,4)$, a contradiction.

**Matroid consequence, written proof.** The proof only uses multiple symmetric exchange.
For a ground set partitioned into $k$ bases of one matroid, [Greene's theorem](https://doi.org/10.2307/2038987) gives the same move.
Thus the same bound suffices to give distinct classes to the edges of prescribed pairs in a partition into bases.
The [source comparison](../research/Literature.md#three-lines-and-the-six-factor-deficits) gives the scope of the related conjecture.

## A reserve for larger groups

**[Lean theorem](Groups.lean).** Use minimum cut $2k$ or more.
Let the disjoint groups have sizes $s_1,\ldots,s_n$ between two and $k$.
A connected spanning partition with distinct colors in each group exists if

$$
\sum_j (s_j-2)\le k,\qquad
2\sum_j(s_j-1)\le 2k+(k-1)\min(k,4).
$$

Keep one edge of each group. Keep a second edge in $r=\max(0,\sum_j(s_j-1)-k)$ groups.
The first bound gives $r\le n$. The second gives the bound for $r$ pairs.
Put the other marked edges in reserve. Their number is at most $k$.

The graph [without the reserve](Reserve.lean) has a partition into $k$ connected spanning classes.
Charge one unit at each end of each reserved edge in the [cut test](README.md#connected-classes-with-prescribed-colors).
[Separate the pairs](Disjoint.lean). The [remaining colors](Fill.lean) suffice for the reserved edges of each group.

## Eight triples can prevent a connected partition

**Written obstruction at arbitrary order.** Use a loopless six-regular graph of minimum cut six with four or more vertices.
For example, use a cycle with three copies of each edge.
Replace each vertex by four vertices $v,A,B,C$. Use the triangle $ABC$ and two copies of each spoke from $v$.
Attach two of the six link ends at each rim vertex.

The graph is six-regular. A cut that splits no copy has the initial width.
A split copy has internal width six or more unless it isolates one rim vertex on one side in that copy.
Then the width is four. Two split copies thus suffice for the cut bound.

For one split of width four, move the exceptional vertex to the other side.
If the resulting cut is nonconstant, at most two external exits changed.
If it is constant, the initial cut isolates that rim vertex. Thus the minimum cut is six.

At each of four copies mark the following two disjoint groups.

* The two spokes to $A$ and the edge $BC$.
* The two spokes to $B$ and the edge $AC$.

Suppose all marked groups have three distinct colors.
In each marked copy one or more colors contain a cycle.
To see why, consider three forests in that copy.
The nine edges then give three trees with three edges each.
Each color has one edge in each group. Thus it has one edge in the unmarked third group.

Edges from different groups meet. Three such edges in a tree form a star.
Let $n_A,n_B,n_C$ count the stars at the three rim vertices.
The three rim edges require

$$n_A+n_B=n_A+n_C=n_B+n_C=1.$$

No integers satisfy these equations.
The example uses the doubled spokes from [Hörsch, Kaiser and Kriesell, Section 2.4](https://arxiv.org/pdf/2206.10322#page=8).

The four copies give four edge-disjoint cycles, each of a single color.
A partition into three connected classes on $N$ vertices has only three edges more than three spanning trees.
It has $3N$ edges and needs $3(N-1)$.
Thus no such class partition exists. [Two connected colors in each order](Orders.md) give twelve tours for these triples.
A [common matching](TwoTriples.md) of two arbitrary triples in each piece suffices for the tour bound.
