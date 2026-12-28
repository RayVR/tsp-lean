# Two families for the weighted switch theorem

[Tour theorem](README.md) · [Cut weights](Weights.lean) · [Two cut tests](Widths.lean)

These are written applications. The implications from the cut tests to the tours have Lean proofs.

## The incidence construction

Start with a simple bipartite graph $B$ with even degrees of four or more.
The vertices of $G$ are the edges of $B$. At each vertex of $B$, put its incident edges in a cyclic order.
Use the consecutive pairs as edges of $G$. The two classes of $B$ give two factors in the simple quartic graph $G$.

A cut of $G$ colors the edges of $B$ red and blue. Use each color.

A vertex of $B$ is mixed if it meets each color.
Each mixed vertex contributes two or more changes of color to the cut size.
A cut that misses a fixed factor has no mixed vertex in one class.
A cut that misses a mixed row has an even count of each color at **each** vertex of $B$.
Indeed, each selected pair at that vertex has one common color.

## Arbitrarily long cycles in each factor

For each odd prime $p\ge5$, use the incidence graph of points and lines in the projective plane of $\mathbb F_p$.
Each degree is $p+1$. Two distinct points have one common line. Thus the graph has girth six or more.

Deletion of at most five vertices leaves it connected.
A point and a line with no incidence have $p+1$ paths of length three with disjoint interiors.
Use the lines through the point and their distinct intersections with the given line.
Each surviving point thus has a path to each surviving line.

If a cut of $G$ has at most five mixed vertices, all other vertices of $B$ have the same color by connectivity.
The second color occurs only on edges between mixed vertices.
Thus it occurs on a nonempty forest. A leaf has odd degree in this color. Each mixed row meets the cut.

For a missed fixed row all mixed vertices would be in one class. No such edge would exist.

Each tree with an edge has two or more vertices. Thus each cut has size four or more.

Consequently all missed cuts have size twelve or more. Use weight two in the [common test](Widths.lean).
The cyclic orders are arbitrary. The lengths and numbers of cycles in each factor tend to infinity.

There is no square in $G$. A square that uses multiple local cycles would give a closed trail of length at most four in $B$.
To see this, contract each run of consecutive steps at one vertex of $B$. The changes of vertex use distinct edges of $B$.

## A six-edge cut that misses a fixed factor

Here each degree of $B$ is four. Each factor of $G$ has only squares.
The [atom test at width eight](Atom.lean) fails on the specified factors.
The [six and twelve test](Widths.lean) succeeds.

Use two large disjoint simple bipartite quartic graphs $B_1,B_2$ of girth more than 600.
In each graph the smaller shore of each cut must have at most four times the cut size.
Such graphs exist by [Morgenstern, Theorem 4.13(b)](https://www.cs.ubc.ca/sites/default/files/tr/1991/TR-91-11.pdf#page=16)
and the [expansion estimate](../StableTrees/README.md#two-unbounded-cycle-counts).

* In $B_1$ remove one right vertex $r$. Keep its four left neighbors for the join.
* In $B_2$ choose three right vertices $s,t,u$ at pairwise distances more than 500.
  Large order suffices, since each ball of radius 500 has bounded size.
  Remove two edges at $s$ and one each at $t,u$. Join their four left ends to a new right vertex $z$.
* Join the four left neighbors of $r$ to $s,s,t,u$ in this order. This gives $B$.
  Put the two new edges at $s$ adjacent to each other in its cyclic order.

Write $C_1=B_1-r$. Write $C_2$ for $B_2$ without the four removed edges, before insertion of $z$.
In each $C_j$ distinct ends of removed edges have distance more than 490.
Indeed, a shorter path would contradict the distance condition or close a short cycle with one or two removed edges.

### The fixed rows

The graph $B$ stays connected after deletion of a set $W$ of at most two vertices.
For a component of $C_j-W$ of at most half the initial order, the initial boundary has size at most twelve.
The four removed edges and the edges to $W$ give this bound. Thus the component has at most 48 vertices.
It is a tree and has $2a+2$ exits for $a$ vertices.

Each member of $W$ in $C_j$ accounts for at most one exit by girth.
The distance bound permits only one vertex of this tree on a removed edge.
Only $s$ can have two removed edges.

Thus the only possible small component is $s$ alone. All other surviving vertices in each $C_j$ form one large component.
If $s$ is isolated, the two deletions are its neighbors in $C_2$. It joins $C_1$, as do $t,u$.
If $s$ is absent or belongs to the large component, the four links contain a matching of size three. One or more links survive.

If $z$ survives, two or more of its neighbors survive in the large component of $C_2$.

With at most two mixed vertices, one color can occur only on the edge between them.
This gives minimum cut four in $G$ and six or more exits on each cut with two or more vertices on each side.
A fixed row cannot miss a singleton cut.

Color the edges of $C_1$ and the four links red, and all others blue.
The left factor misses this cut. Only $s,t,u$ are mixed, each with two changes. The width is six.

### The mixed rows

For a contradiction let a mixed row miss a cut of width below twelve. At most five vertices of $B$ are mixed.
In each $C_j$ give each vertex the majority color of its incident edges there. Resolve ties arbitrarily.
In $B_1$ give $r$ a color of choice.

The cut between the vertex colors in each $B_j$ has size at most $4+2\cdot5=14$.
Each edge with unlike end colors is removed or disagrees at one end with its local majority.

Thus the smaller vertex class has size at most 56.
At most $4\cdot56+2\cdot5=234$ edges of $C_j$ have the minority color.
They form a forest. Each leaf must be on a removed edge. Each color has even degree in $B$.
A nonempty tree would link two such vertices at distance at most 234, a contradiction.

Thus each $C_j$ is monochromatic. The edges at $z$ must have the color of $C_2$ by parity at their left ends.
All four links must have the color of $C_1$.
Parity at $t$ forces the two colors to agree. This contradicts a nonempty proper cut.
All cuts missed by mixed rows thus have width twelve or more.
