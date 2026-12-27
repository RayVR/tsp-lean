# A balanced four-edge cut

[Tour bound](../TurnJoins/README.md#the-tour-bound) · [One piece](../TurnMix/README.md) · [Half-integral conjecture](../FourThirds.md)

## Theorem

**Lean proof.** Let a bipartite quartic graph have a cut of size four with four distinct ends on each shore.
Each shore has two ends in each class. The links are the four cut edges.

On each shore, delete the links and join the four ends in pairs from opposite classes.
Test the two possible completions on **each** shore.

* The girth is eight or more.
* Each cut with smaller side of size $s>0$ has $2\min(s,4)+2$ or more edges.

The [joined graph](Core.lean) has [minimum cut four](Cuts.lean).
It can then accept [an unlimited number of vertex joins](../TurnJoins/Pieces.lean) with ordinary bipartite pieces.
Each ordinary piece must satisfy the cut bound and have four or more vertices.

After all joins, mark two incident edges at each vertex.
One [list of connected even spanning walks](../TurnJoins/Walks.lean) has these two properties.

* Each marked pair has odd total use in two thirds of the walks.
* Each edge has mean use at most $799/1200$. No walk uses it more than two times.

The same [tour theorem](../TurnJoins/Tours.lean) permits all rotations and path lengths of zero or more steps.
Let $H$ be the cost of all path steps and $W$ the cost of all cap edges.
One list for all symmetric metrics gives mean cost at most

$$
\frac43 H+\frac{799}{1200}W
=\frac43 c^\top x-\frac{W}{1200},
\qquad c^\top x=H+\frac12 W.
$$

The [one-circuit price bound](../CheaperColor.md) and the [pair budget](../TurnJoins/Budget.lean) also apply.

## Why two temporary edges work

Contract the other shore to a single vertex. The new vertex can have neighbors of both classes in a connected shore.
A bipartition then cannot exist. Use two temporary edges.

Select a reference factor $X$ of degree two on the full graph.
It contains one and only one edge of each marked pair.
The [signed degree sum](Match.lean) on a shore vanishes for the full graph and for $X$.

Thus the links in $X$ have equally many ends of each class on this shore.
Pair the ends across classes with equal membership in $X$.
The other shore can use the same pairs because a link joins opposite classes.
The [reference degree](Degree.lean) stays two on each completion.

For each sample, split the edges into two complementary even sets.
Use red and blue for these sets. All counts below use a scale of 1200 samples.
The actual list can have a larger common multiplier.

### Two specified edges

On a bipartite quartic graph of minimum cut four, each pair of distinct edges can have different colors in a proper four-edge coloring.
This [separation result](Color.lean) also holds at smaller girth.

Select an even edge set $Z$ that contains only one of the specified edges.
At each vertex of degree two in $Z$, mark those two edges.
The [split construction](Separate.lean) gives a factor $Y$ of degree two with one mark at each such vertex.
Then $Y\mathbin{\triangle} Z$ also has degree two everywhere.
One of the two factors must give the specified edges different bits.
Split it and its complement into perfect matchings.

Use this coloring on the completion. Give the two temporary edges $a,b$ different colors.
The [three distributions](List.lean) give these counts.

| Red set | Weight in 1200 | Contributions to the number of differences at $a,b$ |
| --- | ---: | ---: |
| Uniform even set | 240 | 120 |
| Reference factor $X$ | 120 | 120 if $X$ separates them, zero if not |
| Two colors of the fixed coloring, uniform on six pairs | 840 | 560 |

The same formula holds for each pair of distinct incident edges.
The count of 680 or 800 applies to the remote comparison and to each turn.
The [fixed coloring estimate](Fixed.lean) uses two-color cycles of length eight or more.

### The cost after deletion

Let $P$ be a set of paid internal edges. All other internal edges are free.
The price of each color is the number of its components after addition of all free edges, less one.
Add the two prices.

If $|P|\ge4$, first count $a,b$ as paid edges in the completion.
The [reserve](../TurnJoins/Reserve.lean) gives total price at most $199(|P|+2)-918$ on the scale of 1200.
In each color, an edge of the color lies on a cycle.
Thus deletion of one such edge preserves the components of that color.
[Deletion of the pair](Delete.lean) can cost at most one unit, and only if their colors agree.
The total is at most

$$
199(|P|+2)-918+(1200-680)=199|P|.
$$

If $|P|\le3$, the free graph lacks at most five edges of the completion.
[Disconnection](Few.lean) can isolate only one vertex. Each incident edge restores connectivity.
The set $P$ contains three or more internal edges at that vertex.
A positive price requires agreement on two of those edges.
The [total price](Short.lean) is at most $520<3\cdot199$.

Thus [the two shores](Expose.lean) meet their internal budgets without any credit from the links.
This deletion theorem permits the independent choice of the reference factor and the two specified edges.

### The cost of the links

Use copies of the lists to get a common length. [Match](Align.lean) equal pairs with equal pairs and unequal pairs with unequal pairs.
If necessary, exchange red and blue on a full sample.
The two shores agree on the two temporary edges. Give each link the color of its pair.

If one link is free, each color can use it.
If all four are paid, a missing color costs at most one more connection.
This can occur at most 520 times. The four links have [allowance](LinkBudget.lean) $4\cdot199=796$.
The [join](Join.lean) keeps the internal budgets and each prescribed turn count.

## A family with no first vertex join

**Written argument.** Use two sufficiently large [quartic bipartite Ramanujan graphs](../ShoreSums/README.md#trees-with-six-exits-and-six-cycles) of girth above 500.
Delete two edges at mutual distance above 500 in each graph.
Balls of fixed radius have bounded size. Thus such choices exist for all sufficiently large orders in this family.

The four exposed ends in each graph have pairwise distance of 500 or more after deletion.
Join the two shores by four links across classes.

The two completions of each shore have girth above 500.
A new cycle uses an internal path between distinct exposed ends.

For a cut with smaller side of size $s\le500$, the induced graph is a forest.
The boundary has $2s+2$ or more edges.
For $s>500$, the spectral bound on the initial graph gives $(4-2\sqrt3)s/2$ or more edges.
Deletion costs at most two. Thus the interior has more than ten.

In the interior, a side of size $2\le s\le500$ has boundary size $2s+2-\min(s,4)$ or more.
For $s=2$, equality at four implies two adjacent exposed ends. Their distance is 500 or more.
Thus only a singleton can have an internal cut below five. Its internal degree is three or four.

A cut that splits the two shores has six or more edges.
If only one shore splits, a cut of size four must split off a singleton in that shore.
When that vertex lies on the side of the intact shore, three or more links cross in addition to its internal boundary.

Thus the balanced cut is the only four-edge cut with two nonsingleton sides.
Each interior is connected. Each contraction has an odd cycle.
This cut fails the cut bound for a single piece. A first vertex join must give two bipartite contractions.

## Scope

One balanced join can occur at the center of the construction.
The proof supplies one comparison of two temporary edges in each completion.
It does not supply the joint law or the deletion budget for two or more such pairs in one piece.
A [global coloring](../LinkPairs/README.md) gives twelve walks across many balanced joins under a different internal cut test.
[Agreement alone](../Complementary.md#why-the-rank-test-deletes-the-root) does not imply the deletion bound.
The general half-integral bound remains open.
