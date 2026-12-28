# Three walks across sparse cuts

[Four thirds](../FourThirds.md) · [Walks](Walks.lean) · [Tours](Tours.lean) · [Topological selection](Selection.lean) · [Expansion](../StableTrees/README.md)

## The theorem

Let $G$ be a nonempty loopless quartic graph with minimum cut four.
Partition its edges into spanning factors $A,B$ of degree two. Select an integer $t\ge2$.
Require four conditions.

* The girth is six or more.
* A cut with four or more vertices on each side has ten or more edges.
* A cut with $t$ or more vertices on each side has sixteen or more edges.
* Each cut between nonempty unions of cycles of $A$ has $M(t)=256\cdot8^{t+1}$ or more edges.

**[Lean theorem](Walks.lean).** Three connected even spanning walks have total use two on each edge.
For each $a\in A,b\in B$, the pair has odd total use in two walks.
This includes pairs with no common vertex.

The two factors can each have arbitrarily many cycles.
A cut of width sixteen can have two arbitrarily large shores.
The large bound $M(t)$ applies only when no edge of $A$ crosses.

**[Three tours](Tours.lean).** Contract the unit paths of a system of cap circuits.
Use alternate cap edges on each circuit for $A$.
Apply the theorem if the contracted graph and the factors satisfy the conditions above.
The paths can have arbitrary lengths, also zero.

Before shortcuts the three walks have total multiplicity $4x$ for unit path edges and half cap edges.
The same three tours have total cost at most $4c\cdot x$ for each symmetric metric $c$.
On one Euler circuit the [three sets of changes](Tours.lean) also work for all nonnegative prices and all column choices.

## The choice of connectors

The first walk uses one copy of $A$ and two copies of each edge in $S\subseteq B$.
The edges of $S$ connect the cycles of $A$.
Delete their ends to form the core. Require two properties for each subset of $S$.

1. The ends of different connectors have disjoint closed neighborhoods of radius one.
2. Each cut of the core has three or more edges. With two or more vertices on each side, require five.

Each subset of an allowed set is also [allowed](Local.lean).
A set $D$ blocks each of its edges. It also blocks each edge that some allowed subset of $D$ forbids.
A single bound must cover all these edges.

**[Selection theorem](Selection.lean).** Assume that each $D$ blocks at most $b|D|$ edges.
Then width $4b$ on cuts that miss $A$ suffices if the empty set is allowed.

To see the factor four, delete a set $T$ of candidate edges.
Let $r$ be the number of remaining components minus one.
If $r>0$, count the exits of the $r+1$ components. Each edge of $T$ contributes at most two.
Thus $|T|\ge2b(r+1)$. No set of size at most $2r-2$ blocks $T$.

The [topological argument](Pivot.lean) permits conflicts of arbitrary size.
Use an unblocked vertex as a pivot.
Remove [minimal faces](Block.lean) that block the pivot until the remaining family is a cone.

The [link of a removed face](Face.lean) needs a lower depth by its size.
Charge the face and the pivot to that decrease. This costs at most two times the size of the face.
The [intersection theorem](../StableTrees/Intersect.lean) gives a set that connects $A$.

## One partition for all subsets

Put in $P$ each edge that touches an end of any edge of $D$.
Then $|P|\le8|D|$.
In $G-P$, split a region at a cut of width at most seven that leaves $t$ or more vertices in each part.
Use the width of the cut in the full graph $G-P$.

Let $m>1$ count the regions of the [partition](Regions.lean).
Each region has sixteen or more exits in $G$.
All edges between regions occur in $P$ or to the cuts of the $m-1$ splits.
Consequently $8m\le |P|+7(m-1)$.
The union $X$ of $P$ and the additional cut edges has size at most $8|P|$, also if $m=1$.

Select an edge $e$ such that its ball of radius $t+1$ in the line graph misses $X$.
The [vertices of the ball](Zone.lean) lie in one region $J$ and exclude the ends of $D$.
Select an allowed subset of $D$. Write $C$ for its core.
Delete the two ends $Z$ of $e$ from $C$.

Assume the new core has a cut between $U$ and $W$ with at most four edges.
In $G-P$, the [sum of the two cut sizes](Split.lean) for $U$ and $W$ is at most $2\cdot4+6$.
The additional edges leave $Z$.
One of the cuts has width at most seven.
Thus one of $U,W$ meets $J$ in less than $t$ vertices.

Use that side. Each [connected component](Pieces.lean) that misses the neighbors of $Z$ retains its initial cut.
Each component that touches $Z$ lies in the ball of radius $t$ about $e$ by [connected growth](../StableTrees/Packing.lean).
All its neighbors are in $C$.
For that component $R$ the cut in the new core has the same size $p$ as in $G-Z$.

The [two cut positions](Local.lean) give
$$
2p+|\delta Z|=|\delta R|+|\delta(R\cup Z)|.
$$
For $|R|\le3$ the two sets on the right induce forests. Hence $p\ge2|R|+1$.
For larger $R$, the two cuts have respective lower bounds eight and four.
If the opposite shore has two or more vertices, the bounds increase to ten and six.
Thus [the new core](Keep.lean) retains the two cut bounds.

All blocked edges have distance at most $t+1$ from $X$.
There are at most $64\cdot8^{t+1}|D|$ such edges.
The [choice theorem](Choose.lean) applies.

## The remaining two walks

The residual graph has one copy of $A$ and two copies of $B\setminus S$.
The removed ends are independent and have degree four.
Each [cut inside the core](Bare.lean) has four or more copies.
At a singleton with three edges, at most two can be in $A$.

Each full cut that splits the core has six or more copies.
For two or more core vertices on each side, use five bare edges and parity.
For [a single core vertex](Singleton.lean), count the ends of the matching on that shore.
Each internal edge touches the core vertex or is in the matching.
The [core theorem](../CoreFour.lean) partitions the residual copies into two connected even sets.

## A fixed cut between large shores

**Written example.** Set $t=7$ and $M=M(7)$.
Start with one [bipartite Cayley graph](../StableTrees/README.md#two-unbounded-cycle-counts) of girth $L>4(M+8)$ and expansion bound four.
Use a graph with more than twelve cycles in each factor.

Select eight edges of $A$ from distinct cycles.
Require distance sixteen or more between ends of different selected edges.
Such a choice exists for large order. Each ball of fixed radius meets only a bounded number of cycles.

In each of $m\ge3$ copies delete these eight edges.
Connect each left end to its partner in the next copy, cyclically.
Keep the new edges in $A$. Each factor retains an unbounded number of cycles as $m$ increases.

A consecutive proper interval of copies has sixteen exits.

A cut that misses $A$ must split some copy.
In that copy each shore has $L$ or more vertices.
Each initial cycle of $A$ remains connected inside its copy, as a path or a cycle.
Expansion gives a lower bound of $L/4-8>M$ internal cut edges after deletion.

Select a nontrivial cut of size below sixteen.
In each copy the minority has size $s$ with $s/4-8<16$. Thus $s<96<L$.
The minority induces a forest in the initial copy.
For $s>0$ it has $2s+2$ or more initial exits and loses at most $s$ to deletion.

Thus $s<14$.
Each tree then meets at most one selected edge.
For $c$ trees the internal exits number $2s+c$ or more.

Assign each copy its majority label. If the labels differ, sixteen or more links cross between the labels.
Minority vertices can cancel at most one link each. The internal exits compensate for all cancellations.

Thus all copies have the same majority.
For $a$ vertices on the minority side, the cut has size $2a+1$ or more.
Parity increases the bound by one. This proves the three cut bounds.

An internal cycle has length $L$ or more.
Between consecutive links a cycle must traverse an internal path.
Different selected edges have distant ends. The two ends of one deleted edge require $L-1$ internal steps or more.
Thus the girth condition holds.

Pair edges from opposite factors into one alternating Euler circuit as in the [expander example](../StableTrees/README.md#two-unbounded-cycle-counts).
The same feasibility argument permits disjoint paths of arbitrary positive lengths.
No common expansion bound holds for the resulting contracted graphs.
An intact cycle of $A$ has a constant number of exits. The required width in the expansion theorem tends to infinity.
Thus the cut criterion there eventually fails for this choice of factors.

## What remains open

The width $M(t)$ is large. The argument also needs width sixteen on cuts with two large shores.
An arbitrary quartic atom can have cuts of size six on each type of shore.
The theorem does not cover these cuts.
