# Independent switches on two factors of squares

[The two conjectures](../FourThirds.md) · [Prescribed turns](../CheaperColor.md) · [Uniform edge prices](../ThreeLines.md)

## The theorem

**Lean proof.** Let $G$ be a simple quartic graph of minimum cut four on $n$ vertices.
Each cut with two or more vertices on each side has six or more edges.
Partition its edges into two spanning factors $X,\bar X$. Each factor is a union of disjoint squares.

Apply one more test to the [two fixed factors](Atom.lean).
A nonempty proper cut disjoint from $X$ or $\bar X$ has eight or more edges.
Contract the squares of one factor and check minimum cut eight. Repeat with the other factor.

Select at most four edges $Z$. One [list of connected even spanning walks](Walks.lean) gives these bounds.

* Each walk uses each edge at most two times.
* Each edge has mean use at most $2/3$. On $Z$ the limit is $1/2$.
* For **each** pair of distinct edges at each vertex, the total use of the two edges is odd in two thirds of the walks.

The last property holds for all pairs in the same list.
The number of circuits has no limit. Each pair of visits to a vertex can follow a specified order.
Assign a path to each vertex, with one end at each visit. The path can have length zero.
Give each path step weight one and each circuit edge weight one half.

Let $H$ be the total cost of the paths and $W$ the total cost of the circuit edges.
The [same tours](Tours.lean) for all symmetric metrics have mean cost at most

$$
\frac43(H+W/2)-\frac16\sum_{e\in Z}c_e.
$$

[Select each star in turn](Equal.lean). Each edge gets two discounts.
The mean cost is at most

$$
\frac43(H+W/2)-\frac{W}{3n}.
$$

With no path steps the ratio is at most $4/3-2/(3n)$.
For positive lengths the discount applies to $W$.
On one Euler circuit, [one list of sets of changes](Tours.lean) works for all prices and all choices of columns.

The squares occur **after** contraction of the paths.
The [square point theorem](../SquarePoints.md) has square circuits before contraction.
The new proof covers a single circuit of length $2n$ before contraction.

## The mean cost of the switches

At each square select one of its two opposite pairs with equal probabilities. Use independent choices.
Their union $Y$ is a spanning factor of degree two. Its complement has the same law.

Use $X,\bar X$ with probability $1/6$ each. Use $Y$ with probability $2/3$.
Every edge has probability $1/2$.
For two incident edges of one square, only the mixed rows give different colors.
At a turn between squares, the two fixed rows and half of the mixed rows give different colors.
Thus [each turn has probability two thirds](Law.lean).

Select a set $P$ of paid edges. Write $p=|P|$.
For a row $T$, add all free edges and let $d_T$ count the components minus one.
Write $a_T=d_T+1$ if $d_T>0$ and $a_T=0$ for $d_T=0$.
An exit has its ends in two different components.

**Cut sizes.** A shore closed in $Y$ has even size, since $Y$ contains a perfect matching.
If an edge of $\bar Y$ is inside, the two selected edges of its square are inside.
Indeed, these are the two distinct matching edges at its ends.

Thus the edges of $\bar Y$ inside occur in [pairs](Inside.lean).
$\bar Y$ has degree two. Its number of exits from the shore is a multiple of four.
The atom condition gives [eight or more exits](Atom.lean) for each nonempty proper closed shore.

Each row has $4a_T$ or more exits by [double count](Count.lean).
All exits have positive price at the test level. The two fixed factors have disjoint exits.
Consequently, for $b=\max(0,p-4)$,

$$
4(d_X+d_{\bar X})\le b.
$$

**The mixed rows.** Let $g_i$ equal one if square $i$ has an exit in the mixed row, zero if it has none.
A square with an exit has two exits. Hence $2a_Y\le\sum_i g_i$.
If $g_i=1$, the selected edges belong to different components.
The [other choice](Flip.lean) unites them.

Parity proves this property also for rows with free edges.
Each of the two edges that disappear lies in a different cycle of $Y$.

When all four edges of $i$ have a price, the two choices cannot each give an exit.
Condition on all other choices. The mean of $g_i$ is at most $1/2$.

When one or more edges are free, one choice makes all four vertices connected.
This is the open choice. [It can only merge components](Event.lean).
If $g_i=1$ before the switch, $a_Y$ decreases by one or more.

Let $m$ count the fully paid squares and $u$ count paid edges on all other squares.
Select each option on the first group with probability one half. On the second group use the open choice with probability $1-q$.
Let $F(q)$ be the mean of $a_Y$ for these independent choices.

At $q=1$, the total number of exits on the second group is at most $u$. Thus $4F(1)\le m+u$.
Differentiate the expectation one coordinate at a time.
The sum of the expected decreases from forced openings is $qF'(q)$.
Each exit event of the second group gives one such decrease. This gives

$$
4F(q)\le m+2qF'(q).
$$

The [derivative bound](CostCurve.lean) makes $(F(q)-m/4)/q^2$ nondecreasing for positive $q$.
Apply it between $1/2$ and one. The [finite sum inequality](Cube.lean) gives

$$
16F(1/2)\le 4m+u=p.
$$

Pointwise, $4a_Y\le p$ implies $p\,d_Y\le b\,a_Y$.
Thus [the mean deficit](Average.lean) satisfies $16\,\mathbb E d_Y\le b$, also for $p=0$.

**Integral repairs.** The combined mean deficit is at most $b/12$ at each price level.
This bound holds for each subset $P$ with the same law.
Use $12\cdot 2^{n/2}$ rows.

The [integral repair theorem](../RepairLaw.lean) uses no connector in $Z$.
Each other edge serves as a connector in at most one twelfth of the rows.
Use two copies of each connector. This increases the mean use by at most one sixth and preserves all odd counts.

## A family with no girth or expansion requirement

**Written application.** Use a simple bipartite quartic graph $B$ with vertex connectivity four.
Use the edges of $B$ as the vertices of $G$.
At each vertex of $B$, put its four incident edges in an arbitrary cyclic order. Add this square to $G$.
The two vertex classes of $B$ give the two factors.

For example, use the Cartesian product of two even cycles of length four or more.
After deletion of at most three vertices, the intact rows and columns form a connected set.
A surviving vertex has a path to this set along its row or column.
Failure would imply two deleted vertices in its row and two others in its column.

The graph $G$ is simple. A triangle would imply three pairwise incident edges of $B$.
These have a common endpoint since $B$ is bipartite. One square cannot contain a triangle.

For a cut of $G$, a vertex of $B$ is mixed if it meets the two edge classes.
Each mixed vertex contributes two or more edges to the cut.

If each shore has four or more vertices, each edge class in $B$ uses four or more vertices.
At most three mixed vertices would disconnect $B$ after deletion.
Thus the cut has size eight or more.
On smaller shores the absence of triangles gives the bounds four, six and eight.
A factor cannot miss a cut with one to three vertices on one side.

The two cycle counts have no upper bound. Each square has eight exits.
The graph can have arbitrarily slow expansion. No choice of the cyclic orders is necessary.

## The remaining question

Can a six-edge cut miss a fixed factor without loss of the tour bound?
The parity proof covers each mixed row on the atom.
The estimate for the two fixed rows then lacks one unit for each component with six exits.
For longer even cycles a switch can remove two or more edges from one component.
The argument that the switch only combines components then fails.
