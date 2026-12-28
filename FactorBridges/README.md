# Three walks from a factor with at most three cycles

[Metric target](../FourThirds.md) · [Port quotas](../CheaperColor.md) · [First walk](../Complementary.md#three-tours-with-a-prescribed-first-tour)

## The theorem

Let a loopless quartic graph on four or more vertices have minimum cut four.
Require six or more edges on each cut with two or more vertices on each side.
Partition the edges into two factors of degree two, $A$ and $B$.
Suppose $A$ has at most three cycles. The number of cycles of $B$ is arbitrary.

The [three walks](Walks.lean) have these properties.

* Each walk is connected, spans all vertices and has even degrees.
* Each edge has total multiplicity two.
* For **each** $a\in A$ and $b\in B$, two of the three walks have odd total use of $a$ and $b$.
  This includes edges with no common vertex.

The graph can have odd cycles. There is no restriction on cuts of size six or eight.
A single list works for each of the two ways to pair edges from opposite factors at each vertex.

## Cost for a half-integral point

Use a system of cap circuits and paths as in the [port construction](../PortLoadTours.lean).
Contract the paths. A path can have only one city.
Select alternate cap edges on each circuit to form $A$.
Apply the graph theorem if the contracted graph and $A$ meet its hypotheses.

Each turn pairs one edge from each factor.
Thus each path has one traversal in two walks and two traversals in the other walk.
Each cap edge has two traversals in total.
For the point $x$ with unit path weights and half cap weights, the total before shortcuts is $4x$.
Count all occurrences when paths or edges coincide.

The [three fixed tours](Tours.lean) have total cost at most $4c\cdot x$ for each symmetric metric $c$.
The cheapest tour has cost at most $(4/3)c\cdot x$.
On a single circuit, the same proof gives three sets of changes for the [cheaper color test](../EulerChangeBound.lean).
The list works at all nonnegative prices.

## Why two connectors suffice

The first walk uses one copy of $A$ and two copies of a set $K\subseteq B$.
Select a set $K$ of at most two [connectors](Connectors.lean) to connect $A$.
For two connectors, let the first one join $u$ and $v$.
Let $w$ be the other neighbor of $u$ in $B$.

The remaining cut separates complete cycles of $A$.
It has six or more edges, all in $B$.
The three vertices $u,v,w$ meet at most five distinct edges of $B$ because $uv$ occurs at each of its ends.
Select the second connector clear of all three vertices.
The four ends are distinct. In $B\setminus K$, no edge joins $u$ to another end.

## The residual graph

Let $T$ be the set of connector ends.
The residual graph $H$ has one copy of $A$ and two copies of $B\setminus K$.
For each shore $U$, the [cut identity](Residual.lean) gives

$$
|\delta_H(U)|+2|K\cap\delta(U)|=|\delta(U)|+|B\cap\delta(U)|.
$$

The degrees are four on $T$ and six elsewhere.
Each nontrivial cut has four or more edges.
If each shore has two or more vertices, equality requires two connectors on the cut.
Thus each side of such a cut has two ends.

For at most one connector, [three disjoint spanning trees](../SpareCover.lean) give a partition into two connected even spanning sets.
For two connectors, the [four-vertex lemma](FourTips.lean) gives this partition directly.
The [projection of copies](Multiplicity.lean) gives the other two walks.
For each pair from opposite factors the total use in the first walk is odd.
The total across all walks is four. Thus exactly one other walk has odd total use.

## Why four ends are possible

Delete $u$ for the [core theorem](../CoreFour.lean). Mark the three other ends.
For a partition of the core into two nonempty sets $U,W$, let $d$ count the edges between them.
Then $2d+4=|\delta_H(U)|+|\delta_H(W)|$.

* Without a mark in $U$, each full cut has size six or more. Hence $d\ge4$.
  Each extension of $U$ has cut size six or more.
* With one mark in $U$, a full cut of size six or more gives $d\ge3$.
  A smaller full cut implies that $U$ is a singleton. At most one of its four edges goes to $u$. Thus $d\ge3$.
* With two or more marks, the two full cuts give $d\ge2$.

These are the required bounds for the core theorem.
All steps of the tour theorem have Lean proofs.

## Limit of the construction

For $n$ vertices and two connectors, $H$ has $3n-4$ edges.
Three disjoint spanning trees need $3n-3$.
The positions of the four ends permit a proof without the third tree.

A [separate selection theorem](../StableTrees/README.md) permits unbounded cycle counts under cut and expansion hypotheses.
The first walk still doubles the connectors. The new choice keeps four edges on each cut of the core.

A [simple bipartite example](../BipartiteWalks.md#the-threshold) with proper four-edge cuts rules out three walks on all quartic supports.
The half-integral conjecture permits a longer list.
