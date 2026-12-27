# Five marks on three spanning trees

## The sharp bound

**[Lean theorem](../LinkPaths/Coordination.lean).** Select a finite family of finite multigraphs. Each graph must contain three edge-disjoint spanning trees.
Mark at most five edges in each graph. Form disjoint groups of at most three marked edges each.
The members of a group can come from different graphs.

One coloring of all edges with three colors meets two conditions.

* Each color connects and spans each graph.
* Each group has distinct colors.

The bound of five is [sharp](#why-six-can-fail), even for one graph and two groups.
For $k$ connected colors the [general bound](../LinkPaths/Crossings.md#one-more-mark-than-colors) is $k+1$ marks in each graph.
The improvement at three colors uses the binary equations for connectivity.

## Use in the tour theorem

A [six-edge piece](../LinkPaths/Expose.lean) has degree six with the six port ends included.
Count internal exits and port ends for each nonempty proper set of vertices.
The sum must be six or more. These conditions supply three disjoint spanning trees on the internal links.

Each piece can expose five specified internal links for [groups across cuts](../LinkPaths/Crossings.md#the-result).
Such a piece can occur at all depths. Other pieces can retain an internal triple and expose three links.
The choice of groups can follow all the replacements.

Apply the [block and path hypotheses](../LinkPaths/README.md#the-path-theorem).
Two links from a group meet at each new city. Adjacent new cities use different pairs.
The [same twelve tours](../LinkPaths/GroupTours.lean) work for all symmetric metrics.
The saving on the unchanged links and the reserve in the blocks apply.

## A binary test for connected colors

[Assign a direction](Binary.lean) $a_e\in\mathbb F_2^3$ to each edge.
For a function $F$ from the vertices to $\mathbb F_2^3$, impose the equations

$$
a_e\cdot(F(u)+F(v))=0 \qquad (e=uv).
$$

The system has full rank if all solutions are constant.
For the three coordinate directions this condition means that each color connects and spans the graph.
For each basis $T_0,T_1,T_2$ the same conclusion follows by use of its dual basis.

Start with a system of full rank. On the marked edges the directions belong to a chosen basis.
Each unmarked edge can receive a direction from this basis without loss of full rank.

To prove this, delete one equation at $uv$. If all solutions stay constant, each basis direction works.

If a nonconstant solution exists, each such solution gives the value one in the deleted equation.
The sum of two such solutions is constant. All have the same nonzero difference at $uv$.
One basis direction detects this difference. Use that direction and repeat.
This argument also permits redundant equations.

## Sixteen binary coefficients

[Balance the five marks](Ordering.lean) in the initial connected classes.
The numbers are $2,2,1$. Number the marks from zero to four with initial colors $0,0,1,1,2$.
Keep the coordinate directions for the unmarked edges. Retain only their equations for the moment.

Let $d_j$ be the vector difference at mark $j$.
Let $x_j$ be its entry in the initial color.
If $x_0=x_1=0$, the first coordinate of $F$ is constant by connectivity of its initial class.
Thus the first coordinate of each difference is a [linear form](Forms.lean) in $x_0,x_1$.
This also holds if the two observations are dependent. Apply the same argument to the other classes.

The [projection](Projection.lean) has the form

$$
\begin{pmatrix}
x_0 & q_0 & c_0 x_4\\
x_1 & q_1 & c_1 x_4\\
p_2 & x_2 & c_2 x_4\\
p_3 & x_3 & c_3 x_4\\
p_4 & q_4 & x_4
\end{pmatrix}.
$$

Each $p$ uses $x_0,x_1$. Each $q$ uses $x_2,x_3$.
There are $6+6+4=16$ binary coefficients, independent of graph size.

For a proposed sequence $w$ of colors, find a basis $T$ such that

$$
\bigl(\forall j,\ T_{w(j)}\cdot d_j(x)=0\bigr)\quad\Longrightarrow\quad x=0.
$$

Test all $x$ in the five-dimensional space. This includes each possible observation from a solution.
Success gives full rank. The [extension](Binary.lean) then supplies the required partition with colors $w$ on the marks.

## One choice of parts before the colors

For each graph choose one of these [local arrangements](Shapes.lean).
Each part needs distinct colors.

| Sizes of parts | Number of arrangements | Auxiliary positions | Required equality patterns for each arrangement |
|---|---:|---|---:|
| $3,2$ | 10 | None | 6 |
| $2,2,1$ | 15 | One for each part, with three distinct colors | 8 |

For sizes $3,2$ the two marks of the smaller part must match different marks of the larger part.
For sizes $2,2,1$ the two pairs omit different colors.
The auxiliary position of the singleton has the common color of the two pairs.
Thus the singleton must match a mark in a different part.

There are fifteen patterns with two pairs and a singleton if the names of the colors do not count.
The [finite test](Profiles.lean) proves that each coefficient list admits one arrangement that works for **all** its required patterns.
Each pattern can have its own basis. The arrangement must stay fixed.

Six [bases](Directions.lean) suffice. Represent a vector by the sum of its coordinate weights $1,2,4$.

$$
(3,5,2),\ (3,6,1),\ (5,3,2),\ (6,3,1),\ (7,3,2),\ (7,3,6).
$$

For each pattern and basis, test all 31 nonzero inputs $x$.
For each coefficient list, one [bit](Cube.lean) records success.
For each pattern, form the union of the sets of lists that pass for the six bases.
For each arrangement, form the intersection for its required patterns.

Form the union for all arrangements.
The Lean kernel verifies that the result contains all 65,536 lists.
No bound on the number of vertices enters this check.

## Simultaneous choice across graphs

[Make a bipartite multigraph](../LinkPaths/Auxiliary.lean).
Its left vertices are the local parts. Its right vertices are the prescribed groups.
Each mark joins its part to its group. Give each ungrouped mark a private right vertex.
For the second arrangement, join the three auxiliary positions to one private right vertex for that graph.

The maximum degree is at most three. A proper edge coloring gives the required labels on each side.
The [local theorem](Theorem.lean) extends those labels to each graph.
The [exchange lemma](../LinkPaths/Split.lean) permits each refinement of the equality classes.
The [composition theorem](../LinkPaths/Coordination.lean) keeps the local choices independent until the external groups are known.

## Why six can fail

**[Lean proof](Sharp.lean).** Use the [four-vertex example of Hörsch, Kaiser and Kriesell](https://arxiv.org/pdf/2206.10322#page=8).
Use a triangle and join its center to each corner by two parallel spokes.
Make three triples. Each contains a pair of spokes and the opposite rim edge.
Mark the first two triples and require distinct colors in each.

The graph admits three disjoint spanning trees. Assume that a connected partition meets the two requirements.
Each color must have three edges. Its edges from the first two triples meet. Thus they miss a vertex.
Thus each color needs one edge of the third triple.

A tree with one edge from each triple has zero or two rim edges.
One rim edge leaves the opposite corner isolated. Three isolate the center.
The three trees cannot divide an odd number of rim edges into even counts.
The formal proof fixes the names of the colors on the first triple and checks vertex incidence.

This obstruction concerns **one partition**. The [two-triple theorem](../LinkPaths/TwoTriples.md) permits a different partition for each omitted pair.
The [six-mark theorem](../SixMarks/README.md) gives this freedom for groups across cuts.
See the [source comparisons](../research/Literature.md#groups-of-marked-edges).
