# Twelve tours with no upper bound on the number of ports

[Tour theorem](Tours.lean) · [Extension of the colors](Extension.lean) · [Repair cost](Spokes.lean) · [Six ports](../SixBlocks/README.md) · [Half-integral four thirds](../FourThirds.md)

## The result

**Lean proof.** Use a loopless graph with four edges at each city and two or more cities.
Count each parallel edge. Partition the cities into blocks.
A link is an edge between two blocks. Each end of a link is a port.

* Each block passes one of the [local tests](#local-tests).
* Contract the blocks. Partition the links into two closed trails that each visit all blocks.
  [Three disjoint connected spanning sets](../SixBlocks/Tours.lean) suffice.
  [Minimum cut six](Tours.lean) also suffices.

The quotient can have arbitrarily many cuts of size four. The blocks can contain odd cycles.
No edge coloring of the input is necessary.

Give each edge copy weight one half to form $x$.
The [cut proof](Cuts.lean) gives minimum cut four. Thus $x$ satisfies the subtour constraints.
Select zero or one internal edge in each block. Let $R$ be the union of the links and these edges.
Write $c(A)$ for the sum of the costs of the edge copies in $A$.

For each start city, [twelve tours](Tours.lean) have mean cost at most

$$
\frac43 c^\top x - \frac16 c(R)
$$

for **all symmetric metrics** $c$.
If each block contains at most $m$ internal edges, with $m\ge1$, one list of $12m$ tours gives

$$
\left(\frac43-\frac{1}{3m}\right)c^\top x -
\frac{m-1}{6m}c(\text{links}).
$$

## Local tests

For a vertex set $A$, let $\delta(A)$ be its cut in the full graph.
For $A\subseteq S$, let $i_S(A)$ count edges from $A$ to $S\setminus A$.
Use this [separation test](../SixBlocks/Separation.lean) on a nonempty set $S$.

$$
i_S(A)\ge\min(12,2|A|+1)
\qquad(0<|A|\le |S\setminus A|,\ A\subseteq S).
$$

A block $B$ can use one row of the table.

| Ports | Test |
| --- | --- |
| Four at one city | A single city suffices. |
| Four | [Separation on the block](Four.lean) and six or more cities. |
| Six | [Separation on the block](../SixBlocks/Response.lean). |
| Even $t\ge4$ | [Separation on a core](Response.lean) and the reserves below. |

In the last row select a nonempty core $S\subseteq B$.
Each city of $B\setminus S$ has three or more edges to $S$.
Select three disjoint sets of cities in $B\setminus S$.
Each such set $U$ must satisfy

$$
|U|=t/2-1,\qquad
|\delta(A)|\ge 2+2|A\cap U|
\quad(\varnothing\ne A\subseteq B).
$$

The exit test counts internal edges and links.
Apply it to each reserve. The same three reserves suffice for all boundary prescriptions.

## A matching for each even prescription

**[Lean proof](Extension.lean).** For one reserve $U$, prescribe a color at each link.
The number of red links must be even.
The extension gives even red degree in $B$ and red degree two in $B\setminus U$.
Only the reserve and exit tests enter this step. No core or separation test enters it.

Use the [matching graph](../SixBlocks/Chips.lean) with two seats at each city and one tip at each internal edge end.
Give each red port a tip. At a city of $U$, [use all local pairs](../SixBlocks/SeatColors.lean).
A matching with no unmatched chips gives the required colors.

For a contradiction, let the graph have no perfect matching. Use disjoint odd sets with no edges between them.
Maximize the sum of their sizes plus their number.
Break ties in favor of more sets. By [Tutte's criterion](../SixBlocks/Tutte.lean) the maximum exceeds the board size by two or more.

A city is mixed if a set contains a seat and a tip there.
Let $A_1,\ldots,A_k$ be the nonempty sets of mixed cities of the individual odd sets.
These sets are disjoint. Let $D$ consist of the cities of $U$ outside them.

At a reserve city all covered chips belong to a single odd set.
If a tip occurs there, the set contains one or two seats.
If it had no seats, the addition of the two seats would increase the maximum.

Without a tip, the city has one covered seat.
With no covered seat, a new singleton would increase the maximum.
With two covered seats, remove the two seats from the set. Use one as a new singleton.
This would increase the number of sets at the same value, in contradiction to the tie rule.

Thus each city of $D$ [saves four units](Seats.lean) in the [odd set count](../SixBlocks/EdgeCharge.lean).
After omission of nonnegative terms, this gives

$$
4+4|D|+\sum_{i=1}^k (|\delta(A_i)|-2)\le t.
$$

The exit test gives a lower bound of $4+4|D|+2(|U|-|D|)=t+2+2|D|$.
This contradiction proves the extension.

For four ports, [each specified city](Four.lean) is a valid reserve in a quartic graph of minimum cut four.
This choice requires no internal cut condition. The cost bound uses separation.

## The common repair budget

**[Lean proof](Response.lean).** Prescribe three even color choices at the ports.
Use one reserve for each choice. This gives six rows, one for each choice and color.

Select a paid set $P$. In each row label the cities of the block.
Labels must agree across each internal edge of that color and each unpaid internal edge.
Let $D_B$ be the sum of the numbers of labels on $B$ in the six rows, minus six.
Let $P_B$ be the set of paid internal edges.

* In the core, each row has degree two at each city, with edges to the exterior in the count.
  The [label count](Core.lean) gives $2D_S\le\max(0,|P_S|-1)$.
* At an exterior city a new label requires [three or more paid edges](Spokes.lean) to the core.
  None can have the row color. Even degree forces degree zero in that row.
  Each city can have degree zero in at most one row.
  These edge sets are pairwise disjoint and disjoint from $P_S$.

Consequently $2D_B\le\max(0,|P_B|-1)$ simultaneously for all paid sets.
The [rank estimate](../SixBlocks/Lift.lean) adds these costs to the quotient cost.
It also applies to disconnected rows on the quotient.
For the two spanning trails the quotient cost is zero.

[Repeated substitution](Substitution.md) allows a distribution on disconnected pairs on the quotient.
Each link keeps its repair capacity. Each block pays for its own internal edges.
At one sixth the [exact test](Rates.lean) also works in reverse.

## Arbitrary quotient degrees

**Written family.** Start with a finite loopless network of minimum cut six and even degrees.
Use two or more vertices. The same construction works with two complementary closed spanning trails in place of the cut bound.

At each vertex of degree $t$, set $r=100t$.
Use a sufficiently large bipartite quartic Ramanujan graph of order $n$ and girth above $2r+4$.
[Morgenstern, Theorem 4.13(b)](https://www.cs.ubc.ca/sites/default/files/tr/1991/TR-91-11.pdf#page=14) supplies this family.
Select $t/2$ edges and $3(t/2-1)$ cities.
Require distance above $2r+4$ between distinct selections.
For fixed $t$, each selection removes a bounded number of choices.

Remove the selected edges. Use the exposed ends for the links in arbitrary order.
Put the selected cities in three equal reserves. The other cities form the core.

For a smaller side of size $s\ge r$, the initial cut size has lower bound
$(4-2\sqrt3)s(1-s/n)>s/4$.
Deletion of the selected edges and cities costs at most $t/2+4\cdot3(t/2-1)$ edges.
The remainder exceeds $t$ and exceeds twelve.
The same estimate applies to a smaller side in the core, since $s\le n/2$.

For $0<|A|<r$ the induced forest gives $|\delta(A)|\ge2|A|+2$.
If $C=B\setminus A$ has size below $r$, it contains at most $|C|$ ports.
Hence $|\delta(A)|\ge t+|\delta(C)|-2|C|\ge t$.
These bounds prove the reserve test.

For a smaller core side of size $s<r$, its forest has $c$ trees.
Each tree has at most one incidence to a deleted city or a link.
Two different selections would be too close.
Two incidences from the same selection would give a short cycle in the initial graph.
Thus $i_S(A)\ge 4s-2(s-c)-c=2s+c$ for this side $A$.
This proves separation.

Two choices illustrate the range of the quotient.

* Take $a$ copies of the complete graph on four vertices with each edge doubled.
  Identify one vertex of each copy. Each nontrivial cut has six or more edges. The common vertex has degree $6a$.
  The $3a+1$ blocks have total boundary $24a<27a$.
  Thus the [nine-exit sum](../ShoreSums/NineExits.md) fails on the block partition.
* Replace each edge of a tree on two or more vertices by four links. Split each bundle two and two.
  Each color gives a closed spanning trail. Each tree edge gives a four-edge cut of the full graph.
  A star gives unbounded maximum degree and an unbounded number of these cuts.

## What remains open

The degree extension alone gives no connectivity guarantee.
[Two prescribed red links at one city](../SixBlocks/README.md#why-two-boundary-colors-do-not-suffice) can prevent a common internal repair.
The three independent choices of exceptional cities resolve [a second obstruction](../SixBlocks/README.md#why-the-interiors-must-have-a-choice).

The open step is to cover blocks without a separated core.
The general half-integral and metric conjectures remain open.
