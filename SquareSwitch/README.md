# Independent switches on two even factors

[The two conjectures](../FourThirds.md) · [Prescribed turns](../CheaperColor.md) · [Examples](Cuts.md)

## The theorem

For the graph before path expansion, [two square factors on an atom](Hull.md) give a stronger conclusion.
The half point itself belongs to the [tour polytope](Hamilton.lean). No width test on the fixed factors is necessary.

**Lean proof.** Let $G$ be a loopless quartic graph of minimum cut four on $n$ vertices.
Partition its edges into two spanning factors $X,\bar X$ of degree two. Each cycle has even length.

At each cycle, select one of the two alternating matchings. Their union is a mixed row $Y$.
Use one of these [cut tests](Widths.lean). Each test concerns only nonempty proper cuts.

* For each cut that misses a fixed factor or a possible mixed row, require $3s+2l\ge24$.
  Here $s$ counts cut edges on squares and $l$ counts all other cut edges.
* For square factors, require six or more exits on cuts that miss a fixed factor.
  Require twelve or more on cuts that miss a mixed row.
* Use the [general weights](#different-weights-for-each-edge) below.

On a **simple atom** with only squares, width eight for the two fixed factors suffices.
Indeed, each cut with two or more vertices on each side has six or more edges.
The [parity argument](Atom.lean) then gives width eight for all mixed rows.
Contract the squares of one factor and check minimum cut eight. Repeat with the other factor.

The [two families](Cuts.md) include graphs without squares and atoms where a fixed factor misses a six-edge cut.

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

The switches occur **after** contraction of the paths.
The [square point theorem](../SquarePoints.md) has square circuits before contraction.
The new proof covers a single circuit of length $2n$ before contraction.

## Different weights for each edge

Assign two nonnegative rational weights $u_e,w_e$ to each edge. Use these [local rules](Weights.lean).

* Require $u_e\le4$, $w_e\le3$ and $w_e\le h_e=6-u_e$.
* On each switch require $2w_e\le h_e$ on each edge.
  On a square the two inequalities $2w(M)\le h(S)$ can replace this rule.
  Here $S$ is the square and $M$ ranges over its two opposite pairs.
* A cut that misses a fixed factor must have $u$-weight 24 or more.
  A cut that misses a mixed row must have $w$-weight 24 or more.

Lean uses a common integer scale $k$ for these weights and bounds.
The first cut test uses $u=w=3$ on squares and $u=w=2$ on other cycles.
The second uses $u=4,w=2$ on squares. The switch proof permits one bit for a group of cycles in the same factor.

## The mean cost of the switches

Use $X,\bar X$ with probability $1/6$ each. Use $Y$ with probability $2/3$.
Make the choices of matchings independent and fair. The complement of $Y$ has the same law.
Each edge has probability $1/2$.

For two incident edges of one cycle, only the mixed rows give different colors.
At a turn between factors, the two fixed rows and half of the mixed rows give different colors.
Thus [each turn has probability two thirds](Law.lean).

Select a set $P$ of paid edges. Write $p=|P|$, $U=u(P)$ and $H=h(P)=6p-U$.
For a row $T$, add all free edges and let $d_T$ count the components minus one.
Write $a_T=d_T+1$ if $d_T>0$ and $a_T=0$ for $d_T=0$.
An exit has its ends in two different components.

Each component in a disconnected row has exit weight 24 or more.
Each exit is paid. The two fixed factors have disjoint exit sets.
Thus [a count on the components](Count.lean) gives

$$
12(a_X+a_{\bar X})\le U,\qquad 12 a_Y\le\sum_i g_i\le w(P)\le\min(H,3p).
$$

Here $g_i$ is the total mixed weight of the exits on switch $i$. Put $p_i=h(P\cap S_i)$ for its edge set $S_i$.

**The two choices.** First use a switch with $2w_e\le h_e$ on each edge.
The sets of exits for the two choices are disjoint. Thus two times the sum of the two charges is at most $p_i$.
This bound also holds on a fully paid square.

If one choice has an exit, the other [unites all four ends](Flip.lean).
The exits can use only the opposite pair. Its weight suffices.

Put these switches in a set $D$.
Each other switch is a square with a free edge.
Select the matching that omits this free edge. This is the open choice.

It [can only merge components](Event.lean). When an exit disappears, $a_Y$ decreases by one or more.
Two edges of weight at most three give $g_i\le6$.
Thus the [decrease in $6a_Y$](Charges.lean) covers $g_i$. Also $g_i\le p_i$.

**Averaging.** Write $b=\sum_{i\in D}p_i$ and $t=H-b$.
Keep fair choices on $D$. Elsewhere select the open option with probability $1-q$.
Let $F(q)$ be the expectation of $6a_Y$ for these independent choices.

At $q=1$, the two charge bounds give $8F(1)\le b+4t$.
Differentiate the expectation one coordinate at a time.
The sum of the expected decreases from forced openings is $qF'(q)$.
The charges on $D$ have total mean at most $b/4$. Thus $2F(q)\le b/4+qF'(q)$.

The [derivative bound](CostCurve.lean) makes $(F(q)-b/8)/q^2$ nondecreasing for positive $q$.
Apply it between $1/2$ and one. The [finite sum inequality](Cube.lean) gives

$$
8F(1/2)\le b+t=H,\qquad 48\,\mathbb E a_Y\le H.
$$

**Four spare edges.** For $M=H$ or $M=3p$, the pointwise bound gives $M d_Y\le (M-12)_+ a_Y$.
If the sum of the fixed ranks is positive, $U\ge24$ and $H\ge U/2\ge12$.
Use $M=H$ to obtain

$$
12(d_X+d_{\bar X})+48\,\mathbb E d_Y\le U-12+H-12=6(p-4).
$$

If the fixed ranks vanish, use $M=3p$ and $H\le6p$.
Then $24\,\mathbb E d_Y\le (3p-12)_+$.
These [two estimates](Trim.lean) give the [joint bound](Average.lean) for all paid sets with the same law.

For square factors with weights three, $H=3p$ gives [one sixteenth for each edge outside the reserve](Widths.lean) for the mean mixed rank.

On a simple atom, a shore closed in $Y$ has even size since $Y$ contains a perfect matching.
If an edge of the complement is inside, the two selected edges of its square are inside. They are distinct by simplicity.

Thus edges of the complement inside occur in [pairs](Inside.lean).
The complementary factor has degree two. Thus the exit count is a multiple of four. This proves the parity claim.

**Integral repairs.** The combined mean deficit is at most $(p-4)_+/12$ at each price level.
Use $12\cdot 2^{|I|}$ rows for a switch set $I$.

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

For two square factors on an atom, can the mixed width stay at eight when a fixed factor misses cuts of width six?
On a missed cut with six edges, each fixed weight must equal four.
On a missed cut with eight edges, each mixed weight must equal three.
A common edge would contradict the sum bound of six. This conflict obstructs the weight test.
The mean rank inequality can use information from more than one switch.
