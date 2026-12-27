# Exact turns and the cost of connections

[Half-integral conjecture](../FourThirds.md) · [Euler circuit test](../CheaperColor.md) · [Six factors](../FactorSwaps/SixFactors.md)

## The theorem

**Lean proof.** Let $G$ be a bipartite quartic graph on four or more vertices.
For each cut with smaller side of size $s>0$, use the lower bound $2\min(s,4)+2$ on its size.
A four-edge cut isolates one vertex. A six-edge cut isolates at most two. An eight-edge cut isolates at most three.

Mark two distinct edges at each vertex.
There is one [list of connected even spanning walks](Bipartite.lean) with these properties.

* Each walk uses each edge at most two times.
* The mean use of each edge is at most $799/1200$.
* At **each** vertex the total use of its two marked edges is odd in two thirds of the walks.

Let $m$ be the number of even edge subsets times the number of proper edge colorings with four named colors.
The list has $2400m$ walks. This bound on the list size can be large.
The multiplier is independent of the marks.

The [four-edge join theorem](../TurnJoins/README.md) gives the same turn and edge frequencies for a tree of these pieces.
The multiplier can increase. Only the pieces need the cut bounds.

On [one Euler circuit](Changes.lean), mark the two edges of the first visit to each vertex.
The vertices with odd total use give a set of changes in each walk.
The same list of sets works for **all** column choices and all nonnegative edge prices.
The mean price of the cheaper color, with its doubled connectors, is at most $799/1200$ times the total price.
The [general test](../EulerChangeBound.lean) permits a different list for each price table and a coefficient of $800/1200$.

## Paths with zero or more steps

Replace each vertex by a path with one visit at each end.
A path with zero steps gives two visits at one city.
The cap edges join consecutive visits on a collection of circuits.
The [rotation theorem](Rotation.lean) puts no limit on the number of circuits.
After contraction of the paths, the cap edges must satisfy the graph hypotheses above.

Let $H$ be the total price of the path steps and $W$ the total price of the cap edges.
The point has cost $c\cdot x=H+W/2$.
The same [list of tours](Tours.lean) for all symmetric metrics has mean cost at most

$$
\frac43 H+\frac{799}{1200} W
=\frac43 c\cdot x-\frac{W}{1200}.
$$

The [lift](../PortLoadTours.lean) uses the path one time at an odd turn and two times at an even turn.
This gives $3200m$ traversals of each step before shortcuts.
It also permits paths with zero steps in the [eighteen-tour bound](../TreeCapTours.lean).

For disjoint simple paths, each path of positive length gives a chain of doubled edges in $2x$.
The two endpoints of each doubled edge form a shore with four exits.
Thus the unmarked bound on the contracted graph alone does not cover the new graphs.
There is no uniform improvement in the ratio from this estimate when $W$ is small relative to $H$.

## Three distributions

Select a spanning 2-factor $X$. Its complement is also a 2-factor.
A turn pairs one edge of $X$ with one edge of its complement at the same vertex.
The same [walk list](Rows.lean) works for all four choices at each vertex.

Use a graph with girth six or more, a proper edge coloring with four colors and the cut bounds.
With these cut bounds, a bipartition implies the other two properties.
A [matching after a split](../BipartiteMarks.lean) gives $X$ with one edge of each marked pair.

Use an even subset and its complement in each sample.

| Choice of the subset | Probability | Probability of a change at an allowed turn |
| --- | ---: | ---: |
| Uniform even subset | $1/5$ | $1/2$ |
| $X$ | $1/10$ | $1$ |
| First two colors of a uniform proper coloring | $7/10$ | $2/3$ |

For the first line, symmetric difference with $X$ reverses the change bit.
For the last line, four of the six color pairs contain one of two specified colors and omit the other.
The [mean change probability](Quota.lean) is $2/3$.
Doubled repairs keep all these bits.

## The cost of a prescribed factor

Select a free edge set $D$. The other edges have unit price.
Write $C(Y)$ for the number of components of $Y\cup D$.
The cost of a pair before the choice of connectors is $C(X)+C(E\setminus X)-2$.

A large part is a component of $D$ with four or more vertices.
Let $L$ be their union, $\ell$ their number and $s$ the number of other vertices.
Let $C_L$ count components after restriction to $L$. Write $q$ for the number of components of the full graph on $L$.
The [rank inequality on the restricted graph](Internal.lean) gives

$$
C_L(X)+C_L(E\setminus X)\le \ell+q.
$$

Let $n$ be a lower bound on the girth.
Each component of a factor with no vertex in $L$ has $n$ or more vertices.
Each exit of the factor from $L$ uses one of the two incidences of a vertex in the complement.
The [contact count](Contacts.lean) gives

$$
2n C(X)+|X\cap\delta(L)|\le 2n C_L(X)+2s.
$$

Add the two inequalities. Let $t\le2n$ bound the cut size from below for sides of four or more vertices.
The $q$ components give the [exit bound](Border.lean) $|\delta(L)|\ge t(q-1)$.
Use $q\le\ell$ for the [bound for a prescribed factor](Special.lean)

$$
2n\big(C(X)+C(E\setminus X)-2\big)\le (4n-t)(\ell-1)+4s.
$$

For $n=6$ and $t=10$, charge $7/6$ for each large part and $1/3$ for each other vertex.
Omit one largest part. This also works when there are no large parts.

## One budget for all prices

Write $d$ for the boundary size of a part.
The [uniform even set](../FactorSwaps/SixLevels.lean) and the prescribed pair omit a largest part.
The [proper colorings](../FactorSwaps/SixAverage.lean) pay for all parts.

| Vertices in the part | Uniform pair | Prescribed pair | Proper coloring | Mixture |
| ---: | ---: | ---: | ---: | ---: |
| 1 | $1/2$ | $1/3$ | $17/60$ | $199/600$ |
| 2 | $1/4$ | $2/3$ | $8/15$ | $49/100$ |
| 3 | $1/8$ | $1$ | $23/30$ | $397/600$ |
| 4 or more | $1/16$ | $7/6$ | $d/10$ | $31/240+7d/100$ |

The [mixture](Price.lean) costs at most $199d/2400$ for each part. This includes the omitted part.
Each paid edge occurs on at most two boundaries.
The total cost is at most $199/1200$ for each paid edge, for **all** free sets.

The [integral list](List.lean) has $1200m$ pairs.
The [packing theorem](Repairs.lean) supplies at most $199m$ doubled repairs for each edge across all rows.
Each pair uses each edge one time before repairs. The total count for each edge is at most $1200m+398m=1598m$.

## What remains open

The [independent changes](../ProofAttempts.md#independent-changes-on-one-euler-circuit) fail on rings of blocks.
The construction here correlates the changes.
It also controls the [double edge with four ports](../PortStars/Substitution.md#a-limit-on-arbitrary-prescribed-colors) by the frequency of equal colors.
A fixed assignment of colors to the ports can cost too much.

A connected walk can use a doubled edge. The proof does not supply [connected even subsets](../ParityCutTours.lean).
[Two temporary edges](../BalancedTurns/README.md) treat one balanced cut of size four.
[A network of blocks](../LinkPairs/README.md) permits many such cuts with a different internal cut test.
Large shores at cuts of size six or eight inside an ordinary piece remain open here.
The coefficient $199/1200$ bounds the cost for the specified distribution. A different distribution can cost less.
