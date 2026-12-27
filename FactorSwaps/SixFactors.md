# Six factors and the cuts of large parts

**[Lean proof](SixTours.lean).** Let $G$ be a bipartite quartic graph on $n\ge2$ cities.
For each cut with smaller side of size $s>0$, let the number of edges be $2\min(s,4)+2$ or more.
Thus a cut of size four isolates one city. A cut of size six isolates at most two.
A cut of size eight isolates at most three.

Ten-edge cuts can cross. Their edges can share endpoints.

Under these hypotheses on the graph after path contraction, [prescribed turns](../TurnMix/README.md) permit paths of zero or more steps.
A third distribution gives the exact change probability at each vertex.
The [common tours](../TurnMix/Tours.lean) save the total cap cost divided by 1200 below four thirds.

Give each edge weight one half to form the subtour point $x$.
For each start, one finite distribution of tours has mean cost at most

$$
\left(\frac{149}{112}-\frac{13}{2800n}\right)c^\top x
=\left(\frac43-\frac1{336}-\frac{13}{2800n}\right)c^\top x
$$

for all symmetric metrics $c$.
The theorem also holds for graphs of girth six or more with a proper edge coloring in four colors.

For a bipartite graph, the [coloring exists](../OddRings/Family.lean).
For $n\ge4$ the [cut condition implies the girth bound](Bipartite.lean).
At smaller orders each factor has only one component.
The [first proof](README.md#the-girth-ten-theorem) needed girth ten.
Here six-cycles can share edges.
The proof gives no limit of twelve tours.

The principal change concerns a large free part.
A count for one complementary pair can charge it $3/2$ at a cut of size ten.
A joint count for [all six factors](ColorPairs.lean) reduces its mean charge to one.
This permits a higher frequency of short cycles.

## The two laws

Select an even edge set $X$ and its complement.
Use the [uniform even set](../RootCycleBound.lean) with probability $a=13/70$.
With the remaining probability select a uniform proper coloring.
Use the edges of colors zero and one for $X$.
Each unordered color pair has the same law by symmetry.
Thus the sum for six factors has mean three times the mean for a complementary pair.

Let $D$ be an arbitrary set of free edges.
The free parts are the components of $D$, with singletons included.
The price of each row is the number of components after addition of $D$, less one.
The [repair theorem](../CycleMixtures/Tours.lean) uses a mean pair price of at most $b_n|E\setminus D|$.
Here $b_n=37/224-13/(5600n)$.
It gives the ratio $1+2b_n$.

## Uncross the sets of large parts

A [large part](LargeParts.lean) has four or more cities. Let $L$ be the union of the large parts.

Select a coloring. Start with all six factors.
For each component $A$ of a factor with $D$ added, keep [the set](LargeRows.lean) $A\cap L$ if nonempty.
Keep repetitions. Each city of $L$ occurs six times.

[Replace](Uncross.lean) two intersecting incomparable sets $H,K$ by $H\setminus K,K\setminus H$.
Each new set is a nonempty union of large parts.
The number of sets stays fixed. The total number of memberships decreases.

For each edge, the number of sets with only one of its ends cannot increase.
Each city has an even decrease in memberships.
Continue until two sets that meet are always nested.

For each resulting set $H$, [add](Adjoin.lean) each city in $V\setminus L$ with three or more edges to $H$.
Each such addition saves two or more boundary edges.
Additions at other cities can only increase this saving.

Select a large part as a root if one exists.
At most six sets contain it. Each other set has four or more cities on each side.
Let $N$ count the initial components that meet $L$.
The new boundary sum is $10N-60$ or more.

## The local saving

An edge between large parts can cross at most six times.
In each of the three factors that contain the edge, the two ends start in one set.
In each other factor the edge crosses at most two boundaries.
An edge inside a large part crosses no boundary.

[Charge](Families.lean) three times the boundary of each large part.
For a city $v\notin L$ let $k$ count its edges to $L$.
The charge covers $3k$ of the initial $6k$ incidences.
For $k\ge3$, the [incidence bound](Incidences.lean) saves $2(k-2)$ or more.

An edge to $L$ is intact if its end in $L$ keeps all six memberships.
Each other edge saves two or more incidences.
Thus it suffices to handle three intact edges.
Their colors are distinct.

For each of their three pairs the factor in those colors connects the two far ends through $v$.
The indexed set for that component contains the two ends.
The three indexed sets meet pairwise. They are nested, with equality permitted.
The two larger sets each contain all three ends. Each saves two or more when it adds $v$.

The remaining charge for $v$ is at most $3k-2\max(0,k-2)$.

## Components without a large part

A [component](SmallRows.lean) disjoint from $L$ also costs ten units.
Use one unit at each city if its size is ten or more.
A smaller component is a single six-cycle or eight-cycle of the factor.
Pay $10/6$ for each city on six-cycles and $10/8$ on eight-cycles.
A [chord](ShortChords.lean) of such a cycle would give a cycle of length at most five.
Thus each free edge in a smaller component belongs to the factor.

If $k>0$, a factor can charge the city here only if it omits all $k$ colors to $L$.

| $k$ | Remaining charge from large parts | Possible factors | Total at most |
| ---: | ---: | ---: | ---: |
| 1 | 3 | 3 | 8 |
| 2 | 6 | 1 | $23/3$ |
| 3 | 7 | 0 | 7 |
| 4 | 8 | 0 | 8 |

In a [free part of size two or three](LightPrices.lean), each city has a free edge.
Thus $k\le3$.
For $k=1$ one of the three factors omits that free edge.
Thus the total is at most $22/3$.
For $k=0$ the three factors that omit the free edge pay at most one each. The total is at most eight.

A free part of size three contains two adjacent free edges.
Only one factor contains the two edges. At $k=0$ this gives at most $5+10/6$ for each city.
The bound is sixteen for a part of size two and twenty-three for a part of size three.

## One exchange at a singleton

For a singleton with $k=0$, use the [joint frequency bound](SixWeights.lean).
For a fixed city let $p_j$ be the probability that a given color pair has a cycle of length $j$ there.
Then

$$
3p_6+p_8\le2.
$$

Use the cycles of colors $01$ and $02$ at that city.
Let the first have length at most eight and the second have length six.
They share the edge of color zero at the city.
Two or more shared edges force an edge of color two between two of them on the six-cycle.
That edge would be a chord of the first cycle.

Exchange colors zero and one on the first cycle.
The exchange removes only one edge from the second cycle.
The path that remains forces the new cycle to contain the same six cities.
Only the missing edge can close this path on six cities, because a six-cycle has no chord.

The [exchange](Exchange.lean) is an involution.
Let $A$ indicate length at most eight in the first pair.
Let $B,B'$ indicate length six in the second pair before and after the exchange.
Then $A+B+B'\le2$.
The mean gives the inequality.

The sum of the mean charges for six factors is at most

$$
6+4p_6+\tfrac32 p_8\le35/4.
$$

Use $3p_6+p_8\le2$ and $p_6+p_8\le1$.
This estimate holds at each specified city.

The [joint count](JointCount.lean) improves the bound from $35/4$ to $17/2$.
It uses the [conflict of two return paths](ReturnConflict.lean) and a smaller charge at lengths twelve and above.
The [current charge](LightPrices.lean) is 102 units of $1/12$ at a singleton.
The table below retains the valid upper bound of $105/360=7/24$ for the mean pair.
The improvement gives a [different tour theorem](../ShoreSums/README.md) with arbitrarily many disjoint shores of width six under a boundary sum.

## The price test

[Divide by thirty](SixAverage.lean) for the mean complementary pair.
Each component costs ten and the six factors give three pairs.
Let $d$ be the boundary size of a part.
Use a [largest part](SixLevels.lean) as the root $R$.
A cut from a nonroot part of size $s$ to $R$ has $2\min(s,4)+2$ edges or more.
Use the table for each nonroot part.

| Size | Uniform pair | Factor pair | Mixture at most |
| ---: | ---: | ---: | ---: |
| 1 | $1/2$ | $7/24$ | $37\cdot 4/448$ |
| 2 | $1/4$ | $8/15$ | $37\cdot 6/448$ |
| 3 | $1/8$ | $23/30$ | $37\cdot 8/448$ |
| 4 or more | $1/16$ | $d/10$ | $37d/448$ |

Each row gives a bound of $37d/448$.
The uniform charge at the root is zero.
Its factor charge after multiplication by $1-a$ is at most $57d_R/700$, even if $d_R<10$.
Thus the [root saves](SixPrice.lean) $13d_R/11200$.

Let $T$ be the sum of the boundary sizes.
With two or more parts, $d_R\ge4$ and $T\le4n\le n d_R$.
For one part, $T=d_R=0$.
Each paid edge gives at most two units to $T$.
Thus the mean pair price is at most

$$
\frac{37T}{448}-\frac{13d_R}{11200}
\le \left(\frac{37}{448}-\frac{13}{11200n}\right)T
\le b_n|E\setminus D|.
$$

The proof uses ten exits after uncrossing, with a total allowance of sixty.
The [layer argument](EightCuts.md) also meets this allowance with up to five disjoint cyclic shores of width eight.
It uses a different probability for the uniform law.
The general half-integral conjecture remains open.
