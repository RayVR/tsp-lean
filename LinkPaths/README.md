# Twelve tours with adjacent cities on the links

The [independent set theorem](../SixBlocks/README.md#independent-external-cities) allows distant links to meet at a new city.
Its count can count two charges on one edge when two new cities are adjacent.
A choice of three connected classes separates the two charges.

## The path theorem

**[Lean proof](Network.lean).** Start with a loopless six-regular graph on two or more vertices.
Its edges are the links. Partition them into three classes, each connected and spanning.
A class can have many links at one vertex.

* Replace vertex $i$ by a [block with six ports](../SixBlocks/README.md#one-repair-edge-in-each-complementary-pair).
  The degrees with the ports must be four.
  Require $k_i\ge6$ choices with distinct repair edges for each split of two and four.
  Select a reserve of $k_i-6$ edges or less in the block.
* Replace each link by a path with the same ends. Use its class on all segments.
  The paths use distinct edges. Each new city has two edges from each of two distinct classes.
  Adjacent new cities must omit different classes.
  The [route conditions](Routes.lean) and [degree test](Turns.lean) specify the hypotheses.

Write $G$ for the resulting quartic graph and $x$ for half its edge multiplicities.
Let $S$ contain the links with no new city and the reserved internal edges.
The point $x$ satisfies the subtour constraints.
For each start there are twelve tours with the same bound for each symmetric metric $c$.

$$
\frac1{12}\sum_{j=1}^{12} c(T_j)
\le \frac43 c^\top x-\frac16\sum_{e\in S}c_e.
$$

The construction permits parallel edges. It needs no cut test on $G$.
The [block examples](../SixBlocks/README.md#which-small-blocks-occur) on six, eight and nine cities have reserves of two, six and three edges.

### Where adjacent cities can occur

Select three distinct links $a,b,c$. Make $a$ meet $b$ at one new city.
Make $b$ meet $c$ at the next new city. Only $b$ joins the two cities.

Use three different classes on these links. The first city omits the class of $c$. The second omits the class of $a$.

With minimum cut six on the initial graph, this applies to **each choice of two disjoint triples**.
There is no condition on ends or orientation. Each class has two of the six links.
The [prescription theorem](Prescribed.lean) below supplies the classes.

The class names need no prescription for the [group theorem](Groups.md).
At minimum cut six it permits three disjoint triples or six pairs, and mixtures at the same count.
[Eight triples](Groups.md#eight-triples-can-prevent-a-connected-partition) can prevent the class partition.
On that family [two connected colors in each order](Orders.md) still give twelve tours.
The [matching theorem](TwoTriples.md) adds two arbitrary disjoint triples in each replacement across a six-edge cut.
Keep all initial groups through all layers. The twelve tours still suffice.
Alternatively [form new triples](Crossings.md) from exposed links across all layers.
The initial network can expose nine links and each piece can expose [six links](../SixMarks/README.md).
One common partition permits [five links](../FiveMarks/README.md) in each piece.

The number of new cities has no fixed limit.
Select a spanning tree in one of the three connected classes.
Select disjoint triples of its links. Give each triple three distinct classes.
The [one color test](#one-color-tests-all-prescriptions) gives a connected extension.

A chain of links with classes in cyclic order can have a city at each successive meeting.
On each internal link join its two meetings by one edge.

### Why there is only one charge per edge

Use three [cyclic orders](Classes.lean) of the classes. In order $r$, class $r+1$ has bit one and class $r+2$ has bit zero, modulo three.
Use class $r$ to correct parity. Each bit gives a connected even set of links.

Use two copies of each order with the same link bits. The blocks can use different choices in each copy.
[Hall's theorem](../SixBlocks/Choices.lean) assigns distinct internal repairs that exclude the reserve.

Give each path the bit of its link. After the internal repairs, each row connects all initial cities.
A new city misses a row only if one of its two classes is the parity class.
The missing bit identifies the omitted class.
Use the two edges of the parity class at this city, one per copy of the order.

Only the order for the class of an edge can use it for a repair. The edge has the same bit in the two copies.
If the two ends require it, they miss the same bit. Thus they omit the same class.
This contradicts the condition on adjacent cities.

Thus the [repair edge](Assignments.lean) connects a missed city to a city in the row. No other row uses that edge for repair.

The [restoration proof](Connections.lean) preserves parity and connectivity after repairs.
Before repairs each edge has six copies. A repair adds two copies.
This gives eight uses at most, and only six on $S$. Metric shortcuts give the stated savings.

## Connected classes with prescribed colors

For a nonempty finite graph $H$, let $M$ be a set of marked edges.
Give each marked edge a prescribed color from a set of $k\ge1$ colors.
An extension assigns one color to each remaining edge. Each color must connect all vertices.
This differs from a proper edge coloring.

**[Cut test in Lean](Extension.lean).** Give the vertices nonnegative integer charges $q(v)$ of total at most $2k$.
For each nonempty proper shore $U$, require

$$
|\delta(U)\setminus M|
+\big|\{c(e):e\in\delta(U)\cap M\}\big|
+\sum_{v\in U}q(v)\ \ge\ 2k .
$$

Then an extension exists. With minimum cut $2k$ or more, the test has two useful consequences.

* **[Repetitions](Repeats.lean).** Keep one representative for each prescribed color. Allow $k$ other marks or less.
  Charge the two ends of each other mark. Each repetition on a cut has a charge on each side.
  Two marks for each color suffice.
* **[Unmarked cuts](Extension.lean).** Keep $2k-1$ unmarked edges or more on each cut.
  Use zero charges. A cut with less than $2k$ unmarked edges has a marked edge.

For the paths use $k=3$. Marks are necessary only on links with new cities.
A [balanced orientation](Classes.lean) with minimum cut six gives a different option.
The three outgoing links at each vertex can have three distinct classes simultaneously.

### Proof of the cut test

Select a set $P$ of paid edges. Give each vertex one label for each color.
Each color label agrees across its own marks and on all edges in the complement of $P$.
Group vertices by their full vectors of labels. Let $t$ be the number of parts and $n_i$ the number of labels in coordinate $i$.
One part needs no repairs.

For $t>1$, sum the cut test on the parts.
Unmarked exits contribute at most $2|P\setminus M|$. For color $i$, a part with a marked exit shares its label with a different part.
Of $s$ parts with one label, $2(s-1)$ or less can have such an exit.
This gives the [count](Fibers.lean) $2(t-n_i)$ for color $i$ as an upper bound.
Thus

$$
2kt\le 2|P\setminus M|+2\sum_i(t-n_i)+2k,
\qquad \sum_i(n_i-1)\le |P\setminus M|.
$$

The [last inequality](CutCounts.lean) for all prices and labels gives disjoint completions by the [integral repair theorem](../RepairLaw.lean).
Give each remaining edge an arbitrary color.

### One color tests all prescriptions

**[Lean equivalence](Universal.lean).** No minimum cut assumption is necessary.
All prescriptions on $M$ extend if and only if an extension exists with all of $M$ in one fixed color.
Thus each subset of one class in a connected partition can receive arbitrary colors.
The other edges can change colors.

For a given $P$, let $d(A)$ count components minus one with $A$ and the complement of $P$ free.
[Supermodularity](../BridgeExchange.lean) gives

$$
d(A)+d(B)\le d(\varnothing)+d(A\cup B).
$$

Thus concentration in one class maximizes the total deficit simultaneously for all $P$.
An extension with all marks in one class covers this sum with the unmarked edges of $P$.
The [integral packing theorem](../RepairPack.lean) then gives an extension of each prescription.

The equivalence tests **all** prescriptions. A specified prescription can work if the constant one fails.

## Sharpness of the two thresholds

These written counterexamples apply to extensions of fixed colors. The tour question stays open.

### One more repetition

For $k\ge2$ use the complete bipartite graph with $2k$ vertices on each side.
Its minimum cut is $2k$. For fixed counts on one side, the cut size is affine in the other count.
The two endpoints give the bound after exclusion of the empty and full shores.

Mark all edges at one vertex. Use $k-1$ distinct colors.
There are $k+1$ repetitions. The omitted color isolates this vertex.
On the same marks a prescription that assigns two edges to each color extends.

### A decrease of one unmarked exit

Choose $k\ge2$ and an odd $m>k$. Use a cycle with $2m$ vertices.
Replace each cycle edge by $k-1$ unmarked edges. Add two marked edges between each antipodal pair.
Give all marks the same color.

The unmarked minimum cut is $2k-2$. Four or more changes of side around the cycle give at least $4(k-1)\ge2k$ exits.
Two changes give a proper interval. The smaller side separates an antipodal pair, which adds two exits.
Thus the full graph has minimum cut $2k$.

Each other color requires $2m-1$ unmarked edges. The marked color must join $m$ pairs. This requires $m-1$ additional edges or more.
Total demand exceeds the $2m(k-1)$ unmarked edges by $m-k$.

**Simple regular examples.** Replace each vertex by a complete bipartite block with sides of sizes $2k$ and $2k-1$.
Use each vertex on the larger side for one external edge. The larger sides alternate between the two bipartition classes.

The odd value of $m$ puts antipodes on opposite sides. All internal edges are unmarked.
This graph is simple, bipartite and $2k$-regular.

Each split block has $2k-1$ internal exits or more.
Equality isolates one vertex of the larger side in that block.
The count for $a,b$ vertices from the two sides is $(2k-1)a+2kb-2ab$.
If the two sides split, the four corners of the range give a minimum of $4k-3$.

If two blocks split, their internal exits suffice.
If only one splits at equality, one or more external edges cross.
If none cross, all other blocks are on one side by connectivity of the remaining cycle path.
All ports of the split block must then be on that side.

Cuts that split no block retain their initial widths. Contraction of the blocks sends each extension to an extension on the cycle.
Thus the same two cut thresholds and the failure persist.

### Equal omissions can exhaust seven edges

**Written obstruction for fixed rows.** Use two blocks with six parallel links between them.
Give each class two links. Call the classes $A,B,C$.
Use the path construction with three links in classes $B,A,B$, in that order.
Each of the two adjacent cities omits $C$.

In the order with parity class $A$, give $A$ the bit of $B$.
In the order with parity class $B$, give $B$ the bit of $A$.
These choices give connected even rows on the quotient. Each row has two or four links.
Use two copies of each order.

In four rows the two new cities are isolated before repairs.
Each such row requires two repairs on their seven incident edges.
Eight repairs exceed the capacity of seven. This excludes these fixed rows even with arbitrary repair choices.
Give the three paths distinct classes to apply the theorem on the same graph.

## Scope

The [source notes](../research/Literature.md#three-lines-and-the-six-factor-deficits) compare the packing results.
The [more general theorem](Orders.md#what-the-path-proof-needs) allows different partitions in the three orders.
For a matching of adjacent pairs, a sufficient condition gives each triple of links three distinct classes.
Can arbitrary pairs give the tour bound without a class hypothesis?
