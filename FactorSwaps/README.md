# Two-color cycles and the tour cost

The [six-factor theorem](SixFactors.md) gives the stronger bound $149/112-13/(2800n)$ with the cut limits below.
For a bipartite quartic graph it uses the cut limits alone.
For a graph with a proper edge coloring in four colors it suffices to have girth six or more.
The [proof](SixTours.lean) counts components for all six pairs together.
The [eight-edge extension](EightCuts.md) permits up to five disjoint large shores with eight exits and no limit on their depth.
It uses girth six or more and the same size limits at widths four and six.
The [component label proof](../FactorContacts/README.md) has no limit on disjoint shores at girth ten.
It also suffices to have girth four and one proper coloring with minimum two-color cycle length ten.
The [return path bound](../FactorContacts/GirthEight.md) permits girth eight and a proper four-coloring with the same cut limits.

## The girth ten theorem

**[Lean proof](Tours.lean).** Let $G$ be a quartic graph of minimum cut four and girth ten or more.
Assume $G$ has a proper edge coloring with four colors.
For a bipartite graph the [coloring exists](../OddRings/Family.lean).
Use these limits on the smaller side of each cut.

| Cut size | Maximum number of cities |
| --- | --- |
| 4 | 1 |
| 6 | 2 |
| 8 | 3 |
| 10 or more | No limit |

These limits are equivalent to one condition. A cut with a cycle on each side must have ten edges or more.
In fact, a nonempty forest on $s$ cities has at most $s-1$ edges.
It has $2s+2$ exits or more in a quartic graph.
A side with at most three cities has no cycle at this girth.

Give each edge weight one half to form the subtour point $x$.
For each start, one distribution of tours works for all symmetric metrics $c$.
Its mean cost is at most

$$
\frac{4253}{3190} c^\top x
=\left(\frac43-\frac{1}{9570}\right)c^\top x .
$$

Ten-edge cuts can cross. Their edges can share endpoints.
There is no condition on the cubic graphs after deletion of one color.
The [length bound](../CycleMixtures/README.md) gives a larger margin if each of two complementary factors has minimum cycle length twelve.
The new proof permits ten-cycles in all three pairs of complementary factors.

## A shortest cycle at one vertex

**[Lean proof](Frequency.lean).** Let $n\ge3$. Assume the girth is $n$ or more. Select a city $v$ and a pair of colors.

Use the uniform distribution on proper edge colorings with four colors.
The probability that the two colors give a cycle of length $n$ at $v$ is at most $2/3$.
No cut condition is necessary.

Use colors $0,1,2,3$. Write $A$ for the indicator of a shortest cycle of length $n$ at $v$ in colors $0,1$.
Use $B$ for colors $0,2$.
Exchange colors $0,1$ on their cycle through $v$. Write $B'$ for the new indicator in colors $0,2$.
Then

$$
A+B+B'\le 2 .
$$

Here is the [overlap argument](Overlap.lean).
Assume $A=B=1$. The two cycles share the edge $e$ of color zero at $v$.
All their common edges form a matching.
Assume they also share $f\ne e$.

* Delete $e,f$ from each cycle. In each cycle the two paths each contain one end of $e$ and one end of $f$.
* Pair paths at equal ends of $e$. One pair has at most $n$ vertices in total, with repetitions.
  The paths share a vertex $u$ at $e$. Their union has at most $n-1$ vertices.
* This union must be a forest. The intersection of two paths in a forest is connected.
  The paths share no edge at $u$, and their intersection is $\{u\}$.
* Thus the paths contain opposite ends of $f$. Then $f$ closes a cycle on at most $n-1$ vertices, a contradiction.

The [exchange](Exchange.lean) thus removes only $e$ from the initial cycle of colors $0,2$.
The other edges give a path through all its cities.
A new cycle of length $n$ must use the same cities.
But a shortest cycle has no chord, and the new cycle cannot use $e$.
Thus $B'=0$.

The exchange is an involution. A permutation of the colors also preserves the uniform law.
The three indicators have the same mean, which proves the bound.
The [edge Kempe switch](https://arxiv.org/abs/1803.08423) is classical.
Only one switch in $G$ enters the count.

## Six external cities

Select a set of paid edges. The components of the other edges are the free parts.
Let $X,Y$ be complementary factors of degree two with even cycles.
Assign a minimum weight of $1/12$ to each city in each factor.
Require a total weight of one or more on each cycle in its factor.

For each free part $B$, let $m_X$ count the cities in $V\setminus B$ on cycles of $X$ that meet $B$.
Use the discount $d_X=\min(1/2,m_X/12)$.
Charge the smaller of the weight on $B$ in $X$ and $1-d_X$.
Repeat with $Y$.

**[Each component receives one unit or more](../CycleMixtures/Charges.lean)** after addition of all free edges.
If all parts use the first amount, the cycle weights suffice.
If two parts use the second amount, each gives one half or more.
If only one part $B$ uses it, the other parts in the component include the $m_X$ cities.
Their weights cover the discount.

**[The two charges sum to at most $3/2$](Outside.lean)** at a part with ten exits or more.
Each external city supplies at most two ends for each factor.
Hence $m_X+m_Y\ge5$. The numbers $m_X+|B|$ and $m_Y+|B|$ are even.
Thus $m_X+m_Y\ge6$ and $d_X+d_Y\ge1/2$.

## The cost calculation

Use the two factors of colors $0,1$ and $2,3$ in the uniform coloring.
Give a city weight $1/10$ on a ten-cycle and $1/12$ on a longer cycle.
Each cycle has even length. Thus it receives one unit or more.
The [mean total weight](TenWeights.lean) at each city is at most

$$
2\left(\frac1{12}+\frac{2}{3}\frac1{60}\right)=\frac{17}{90}.
$$

Use the uniform even subgraph with probability $a=148/319$.
With probability $1-a$, select one of the two factors from the random coloring with equal probabilities.
Let $b=1063/6380$. For each cut of size $2k$ with smaller side $s$, the [charge test](Marks.lean) gives

$$
2a\,2^{-k}+(1-a)\min\left\{\frac{17s}{90},\,\frac32\right\}\le bk .
$$

Equality holds for a singleton and for $k=5$ with $s\ge8$.
The limits on $s$ suffice for $k=3,4$.
For $k\ge5$ the left side cannot increase with $k$ if the bound $3/2$ is used.
The [repair theorem](../CycleMixtures/Tours.lean) gives the ratio $1+2b$.

## What fails at girth eight

**Written limit of the estimate.** Assume each cycle longer than eight has length twelve or more. Even then the same frequency estimate gives only

$$
2\left(\frac1{12}+\frac{2}{3}\frac1{24}\right)=\frac29 .
$$

To see the problem, use $b=1/6$.
The singleton test with a weight bound $w$ requires $a/2+(1-a)w\le1/3$.
A large ten-edge cut with charge $3/2$ requires $a\ge32/69$.
Together these estimates require $w\le7/37$.
The value $17/90$ meets this limit by $1/3330$. The value $2/9$ exceeds it.

The calculation concerns upper bounds on the charges.
It gives no graph that requires that much repair.
The [joint count](SixFactors.md#the-local-saving) permits cycles of length six and eight.
It uses a [second frequency bound](SixWeights.lean) and [uncrossing](Uncross.lean).
The price of a large part with ten exits decreases from $3/2$ to one.
Larger six-edge shores remain a separate problem.
