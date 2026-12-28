# The tour hull on two square factors

[Half points](../FourThirds.md) · [Switch theorem](README.md) · [Exact description](Hull.lean) · [Tours](Hamilton.lean)

## The theorem

**Lean proof.** Use a simple quartic graph $G$ of minimum cut four on four or more vertices.
Each cut with two or more vertices on each side must have six or more edges.
Partition the edges into two spanning factors of degree two. Each factor has only squares.

The point with weight one half on each edge of $G$ belongs to the **symmetric tour polytope**.
For some positive integer $q$, one list of $2q$ Hamiltonian cycles uses each edge $q$ times.
For each signed symmetric cost table the mean tour cost equals the cost of the point.
No triangle inequality or metric shortcut is necessary.
A six-edge cut can miss a fixed factor.

Select one opposite pair from each square to form a mixed row.
A [stronger statement](Prescribe.lean) permits the choice of a matching on two or fewer specified squares.
Each row uses those matchings. All other squares have exact half frequencies for each matching.
The two specified squares can be disjoint.

## The exact polytope

The [partition test](Hull.lean) applies on a loopless quartic multigraph of minimum cut four with two square factors.
Number the opposite pairs zero and one on each square.
Use a vector $x$ in the unit cube. Its entry $x_i$ gives the probability of choice one on square $i$.

Start with an arbitrary choice $A$ of the squares that use pair one. Partition the vertices into $r$ classes.
Each edge of the initial row must stay in one class.
A square is a contact if it meets two classes.
At a contact the two edges of the other matching run between the same two classes.
Define $p_i(A)=1-x_i$ on $A$ and $p_i(A)=x_i$ elsewhere.

Then $x$ is a mixture of choices that give Hamiltonian cycles if and only if each such partition satisfies

$$
  \sum_{i\text{ a contact}}p_i(A)\ \ge\ r-1.
$$

**Necessity.** A [single edge at each contact](Contacts.lean) represents the two parallel links between its classes.
Each connected row needs changes at $r-1$ or more contacts. Expectation gives the inequality.

**Sufficiency.** Give the switches arbitrary signed prices.
Use the cheaper matching at each square to define $A$.
The cost increase there is the absolute price.
The sum of these costs with coefficients $p_i(A)$ is the difference between the target cost and the cost of $A$.

Put capacity $p_i(A)$ on one edge of the opposite matching of square $i$.
The partition condition and the [connection lemma](../JointFee.lean) give a set of edges that connects the initial row.
Its cost is at most the sum with these coefficients.

A [subset of the available switches](Connect.lean) suffices.
As long as the row has two or more components, some available square connects two of them.
A change there [merges the components](Flip.lean) and preserves all previous connections.
Thus a connected row has [cost at most the target](Price.lean). Separation gives the result.
For rational targets the [integer load theorem](Bias.lean) gives equal row weights.

## The margin on an atom

In a partition with two or more classes, each class has [eight or more exits](Atom.lean).
Each contact gives two exits at each of two classes. Thus there are $2r$ or more contacts.
At the fair point the left side is $r$ or more.
Thus the partition conditions hold in the [closed region](Bias.lean)

$$
  0\le x_i\le1,\qquad \sum_i |x_i-1/2|\le1 .
$$

This proves the claim on two specified choices.
At the center, the two incident squares at a vertex each supply one edge.
[The cycle theorem](../CycleTours.lean) gives the cost identity for all signed symmetric costs.
This proves [tour membership](Hamilton.lean) for the half point.

## Scope

The probability that two incident edges of the same square have different bits is one in a mixed row.
For an edge from each of two squares, the probability also depends on their joint law.
The marginal polytope alone does not prescribe all these joint laws.
For arbitrary path expansions the [weighted switch theorem](README.md) uses further cut hypotheses and permits doubled connectors.
