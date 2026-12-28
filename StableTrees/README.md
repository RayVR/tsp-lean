# Three walks for two factors with no cycle limit

[Four thirds](../FourThirds.md) · [Three cycles](../FactorBridges/README.md) · [Expander test](../ExpanderTours.md) · [Three tours](Tours.lean)

## The theorem

Let $G$ be a nonempty loopless graph of degree and minimum cut four.
Partition its edges into two spanning factors $A,B$ of degree two.
For a positive integer $K$, assume

$$
  \min(|U|,|V\setminus U|)\le K|\delta(U)|\qquad(U\subseteq V).
$$

**[Lean proof](Walks.lean).** For each $K$, one girth threshold gives three connected even spanning walks with two properties.

* Each edge has total use two.
* For each $a\in A$ and $b\in B$, two of the three walks have odd total use of the pair.
  The edges can be far apart.

The list can change with the factors. The threshold is uniform.
Each factor can have an arbitrary number of cycles.

For a cap circuit system, use alternate edges on each circuit to define $A$.
Apply the theorem to the graph after path contraction.
The paths can have arbitrary lengths. A path of length zero has one city.
Each path has one traversal in two rows and two traversals in the other row.

Thus the total before metric shortcuts is $4x$ for unit path edges and half cap edges.
The [three fixed tours](Tours.lean) have total cost at most $4c\cdot x$ for each symmetric metric $c$.
The cheapest gives four thirds.

On one Euler circuit, the alternating choice always exists.
The [three sets of changes](Tours.lean) meet the [cheaper color test](../CheaperColor.md) for all nonnegative prices and all column choices.
The graph need not be bipartite.

## A more general cut condition

Set $r=10K+1$ and $w=4\cdot8^{2r+1}$.
The [proof](Walks.lean) also permits these three conditions as an alternative to the girth threshold.

* The girth is four or more. Each cut with two or more vertices on each side has six or more edges.
* Each nontrivial cut with no edge of $A$ has $w$ edges or more.
* Each nontrivial cut with no edge of $B$ has eight or more edges.

Here a nontrivial cut has two nonempty sides.
Girth $4+Kw$ or more suffices for all three tests.
The girth bounds the size of each nonempty union of factor cycles from below.

A [different selection theorem](../SparseCuts/README.md) permits conflicts of arbitrary size.
At girth six it replaces the expansion bound with cut conditions.
For the first test, a shore with fewer vertices than the girth contains no cycle.
The bound is large even for small $K$.

## Selection of connectors

Give edges a symmetric conflict relation without loops.
For $T\subseteq E$, let $d(T)$ count the components of $A\cup(E\setminus T)$ minus one.
This function is nondecreasing and supermodular.

The [selection lemma](Bound.lean) uses a positive integer $k$.
In each nonempty induced conflict graph, some vertex must have degree sum at most $k$ with each neighbor.
If $d(T)\le\lceil|T|/k\rceil$ for each $T$, a conflict-free set $S$ connects $A$.
Remove the edges of $A$ from $S$.

The proof uses the [matroid and simplicial complex method](../research/Literature.md#uniform-covers-and-large-girth).
[Binary chains](Boundary.lean) include the empty face.
Depth $h$ on $T$ means that each cycle on faces of size below $h$ bounds a chain on the allowed faces in $T$.

A [pivot](Conflicts.lean) removes its neighbors one at a time.
Each link requires one less unit of depth. The two open neighborhoods together have at most $k$ vertices.
Thus the depth is no less than $\lceil|T|/k\rceil$.

Use two labels for each edge. One selects the edge and one discards it.
The [intersection lemma](Intersect.lean) gives a conflict-free set of selected edges and a discarded set of deficit zero.
Its [binary Hall argument](Hall.lean) gives one label to each edge.
The [boundary count](Trace.lean) cancels repeated labels modulo two.
The deficit formulation also permits a general family of allowed sets with the requisite depth.

For the [application](Select.lean), forbid two distinct edges at distance at most $2r+1$ in the line graph.
A [ball](Distance.lean) of that radius contains at most $8^{2r+1}$ edges.
Take $k=2\cdot8^{2r+1}$.
If there are two or more components after deletion, each has $2k$ exits or more in $T$.
Each edge contributes to at most two terms. Thus $kd(T)\le|T|$.

## Two walks from the copies that remain

The first walk uses one copy of $A$ and two copies of $S$.
The residual graph $H$ has one copy of $A$ and two of $B\setminus S$.
The [ends of the connectors](Tips.lean) have degree four and form an independent set in $H$.
The other vertices form the core $C$ and have degree six.
The [core theorem](../CoreFour.lean) needs two cut bounds.

**One nearby connector.** For each bound, select a [connected part](Shore.lean) of the smaller shore that contains a core vertex.
Its cut can only decrease. Let $U$ be this part.
A connector touches $U$ if an end belongs to $U$ or has a neighbor in $U$.
Assume at most four exits of $U$ avoid all connector ends.

If $m\ge2$ connectors touch $U$, each [disjoint neighborhood](Packing.lean) contains $r$ or more vertices of $U$.
Indeed, start at radius one. Each step adds a vertex until the neighborhood contains all of $U$.
A neighborhood that contains $U$ excludes a second one.
Each connector accounts for at most eight exits. Thus

$$
  mr\le |U|\le K(4+8m)\le 10Km,
$$

a contradiction. Consequently at most one connector touches $U$.

**Full cut through the core.** A [full cut](Heights.lean) of size below six has size at most four by parity.
Each exit with no connector end has a copy in $H$.
Hence at most one connector touches the part.
A singleton core vertex has degree six.

For a larger part the initial cut has six or more edges. At most one of them disappears.
Parity gives six or more copies.

**Cut inside the core.** Let a [bare cut](Bare.lean) have at most three edges.
Select $U\subseteq C$ as above, with $|U|\le |C\setminus U|$.
Let $P$ contain the two ends of the nearby connector, or no vertices if there is none.
If $b$ counts bare exits of $U$, then

$$
  2b+|\delta_H(P)|=|\delta_H(U)|+|\delta_H(U\cup P)|.
$$

No connector crosses either cut on the right.
If $|U|\ge2$, each has eight or more copies.
A cut of size six must use two or more edges of $B$.
If $|U|=1$ and $|P|=2$, the two lower bounds are six and ten copies.

Three vertices contain at most two edges. Their eight or more exits contain two or more edges in $B$.
With $P$ empty the bare cut equals the full cut.
Since $|\delta_H(P)|\le8$, these bounds give $b\ge4$.

The [partition](Divide.lean) gives the last two walks.
The first walk uses each pair from opposite factors an odd number of times.
The total use of the pair is four. Thus only one other walk has odd use.

## Two unbounded cycle counts

**Written argument.** Use the bipartite Cayley graphs in [Morgenstern, Theorem 4.13(b)](https://www.cs.ubc.ca/sites/default/files/tr/1991/TR-91-11.pdf#page=16).
Take $q=3$ and even degrees $j$ as in the [graph construction](../GirthTours/Logarithmic.md#the-graph-input).
Put $Q=3^j$. The graph has $Q^3-Q$ vertices, degree four and unbounded girth.
The spectral estimate there gives $K=4$ since $2/(4-2\sqrt3)<4$.

Partition the four generators into two inverse-closed pairs.
Each pair consists of a generator and its inverse or two involutions.
An element of $\mathrm{PGL}_2(\mathbb F_Q)$ has order at most $Q+1$.
For distinct eigenvalues the ratio lies in $\mathbb F_Q^\times$ or has norm one from the quadratic extension.
A repeated eigenvalue gives projective order one or three.
Two involutions generate a group of size at most two times the order of their product.

Thus each factor has a minimum of $(Q^3-Q)/(2(Q+1))$ cycles.

Pair opposite factors at each vertex. When two circuits meet, exchange the two partners there to merge them.
Connectivity gives one alternating Euler circuit.
For sufficiently large $j$ the tour theorem applies even after arbitrary path expansion.

For disjoint paths the expanded point is feasible.
A cut that splits no path has the initial cut bound.
Two path crossings have total weight two.
With one path crossing, its ends lie on opposite sides. The cap circuit crosses the cut two or more times. This adds one unit or more.

## Squares through each vertex

**Written application of the cut version.** Start with the same construction at $q=5$.
Use the degree-six graph $D$ before vertex removal.
Its expansion bound $K_0$ is fixed. Its girth tends to infinity.
The [same estimate](../GirthTours/Logarithmic.md#the-graph-input) gives minimum cut six for large $j$.

Partition the generators into three inverse-closed pairs. Each pair gives a factor of degree two.
Orient each factor cycle in one direction.

Replace each vertex of $D$ by a copy of $K_{3,3}$.
Name its sides $u_1,u_2,u_3$ and $v_1,v_2,v_3$.
Each incoming edge uses a different $u$ and each outgoing edge a different $v$.
The result is bipartite and quartic. Each vertex lies on a square and each block has six exits.

In the first factor $A$, connect $u_1$ to $v_3$ by the path

$u_1,v_1,u_2,v_2,u_3,v_3.$

The remaining edges form the paths $u_2,v_3,u_1,v_2$ and $u_3,v_1$.
Assign the second and third pairs of directed edges to these two paths to form $B$.
Each cycle of the three initial factors gives one cycle of $A$ or $B$.
Thus the two cycle counts and the minimum cycle length of the factors all tend to infinity.

**Small cuts.** A split block contributes three or more internal cut edges.
Two split blocks suffice for the six-edge bound. With no split block use the minimum cut of $D$.

With one split block and intact blocks on each side, add the two cuts in $D$ on the intact blocks.
The six links to the split block count one time. Each link between opposite intact blocks counts two times.
Thus three or more links cross between intact blocks.

If all intact blocks lie on one side, let $s$ vertices lie on the other side.
Their $s$ links cross. For $s=2$ the internal cut has four or more edges.
For $s\ge3$ the internal cut has three or more edges.
Only singleton shores have cut size four.

**Expansion.** Let $b$ be the cut size. In each block assign all vertices to the side of a majority.
Resolve ties arbitrarily. This moves at most $b$ vertices, since each split block moves at most three.

The cut in $D$ has at most $2b$ links.
Thus one side after the change has at most $2K_0b$ blocks.
Each block has six vertices. Before the change this side had at most $(12K_0+1)b$ vertices.

Use $K=12K_0+1$. Each nonempty union of factor cycles has more than $Kw$ vertices for sufficiently large $j$.
The same holds for its complement when nonempty. Thus the two factor width tests hold.

These graphs have a six-edge shore of size six at each block.
They do not satisfy the [small side test](../TurnMix/README.md) even though the three walks exist.

## Limits

The [unmarked bound near one](../GirthTours/README.md) concerns the graph before path expansion.
The three walks meet each specified turn quota and permit expansion of each path.
The expanded graph can have arbitrarily small expansion even for a fixed initial $K$.

The [three-cycle proof](../FactorBridges/README.md) needs no large cut bound for either factor.
Narrow cuts without an edge of the first factor remain a problem for many cycles.
The [360-vertex obstruction](../BipartiteWalks.md#the-threshold) uses proper four-edge cuts.
On that simple bipartite quartic graph three walks are impossible.
The half-integral conjecture permits a longer list.
