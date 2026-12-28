# Complementary even subgraphs

[Proof guide](README.md) · [Results by question](Results.md) · [Proof attempts](ProofAttempts.md) · [Bipartite graphs](Results.md#which-bipartite-result-applies)

| Question | Entry point | Status |
| --- | --- | --- |
| What would prove the half-integral bound? | [Two price inequalities](#the-two-price-inequalities) | Open on arbitrary atoms. [Four root distributions](#four-root-distributions-suffice) handle the four-edge cuts. |
| How can the prices be bounded? | [Connected colors](#two-connected-colors-before-deletion) or [independent labels](#independent-component-labels-before-deletion) | Either condition suffices on each atom. |
| Where does the bipartite construction stop? | [Connected overlap](#connected-overlap-on-every-bipartite-atom) | [A larger partition](#limits-of-the-two-connectivity-tests) can fail even when all two-part tests pass. |
| What is sufficient for the bipartite case? | [Two trails](#two-trails-along-the-first-cycles) | One trail of each second color suffices. Existence for all first factors remains open. |
| Can all four mixed classes be disconnected? | [Two parity matrices](#parity-matrices-for-the-two-mixed-rows) | Yes. The two tests can certify independence on the same choice. |
| How small can the overlap be? | [Tree test](#a-tree-and-a-parity-correction) and [finite checks](#minimum-size-and-minimality-by-inclusion) | [Three boundary paths](#three-boundary-paths) can rule out every minimal overlap for a fixed first factor. |
| How many colorings can be necessary? | [Five colorings can fail](#five-colorings-can-fail-without-prescribed-pairs) | Even with no prescribed pairs, a simple bipartite graph can require at least six. |
| Which graphs have direct price bounds? | [Cubic line graphs](#prices-on-cubic-line-graphs) and [cubic networks](#connected-colors-on-cubic-networks) | Check the conditions on the root and the core. |
| Do the size and rank bounds suffice? | [A sharp cut example](#why-the-cycle-space-matters) | Incidence matrices with the same bounds can require a factor close to `3/2`. |
| How does rank control repair costs? | [Partition ranks](#a-rank-bound-without-an-order) | The bound controls both colors at once. |
| Can three walks suffice? | [One factor with at most three cycles](FactorBridges/README.md) or [a prescribed first tour](#three-tours-with-a-prescribed-first-tour) | On a quartic atom the first result controls all pairs from opposite factors. [Three can fail](BipartiteWalks.md) in general. |
| Which calculations are separate from Lean? | [Exact checks](#exact-checks) | These results concern specific inputs. |

In a 4-regular, 4-edge-connected loopless multigraph, give each edge copy weight one half.
These weights give a [subtour point](RegularGraphPoint.lean).
The [uniform reduction](UniformLift.lean) relates this class to the half-integral four-thirds problem.

The [bipartite ring](#a-bipartite-ring-with-48-cities) shows why degree zero and degree four matter.
At the same prices, each complementary pair of 2-factors costs more than the repair budget.
A distribution of even subgraphs satisfies the budget for all prices.

These results use the same connector budget.

- [Twelve tours of equal weight](QuarticWide.lean) suffice if each cut between cycles has size twelve or more.
  For a specified pair of 2-factors, only the cuts that miss a factor matter.
- [One sixth is sharp](InflationSharp.lean) for [cubic graphs with triangles and doubled paths](CubicInflation.lean).
  The result holds for all connected, bridgeless, loopless cubic multigraphs. Each path can have a different positive length.
  Select a core edge. The two triangles at its ends need zero connector budget.
- [Four-edge cuts](#a-cut-with-four-edges) have a common test for the two shores.
  The test permits [recursive substitution](#recursive-substitution) into cubic graphs with triangles.

The general connector bound and the half-integral conjecture remain open.
The [finite calculations](#exact-checks) use integer checks and independent lower bounds. They are external to Lean.
The product of two cycles below is also a direct count.

## Three tours with a prescribed first tour

Let `x` be a half-integral subtour point.
Select a Hamiltonian cycle `y` in its support.
Mark at most three vertices.
Each shore of a tight cut that `y` crosses four times must contain a mark.
The number of such cuts can be arbitrary.
For example, two marks suffice if one can select one shore per such cut to obtain a nested family.

If these marks exist, [three fixed tours](FirstTour.lean) have total cost at most `4(c·x)` for each symmetric metric `c`.
The first tour has incidence vector `y`.
No optimality assumption on `x` is necessary.
If each tight cut isolates one vertex, each support tour qualifies.

### The remaining edge copies

Remove `y` from `4x` to get the multigraph `H = 4x − y`.
The [half-integral support bound](FirstTour.lean) gives `y ≤ 2x`.
Thus `H` has integer multiplicities and a minimum cut of four or more.
A cut has size four if and only if its weight in `x` is two and its weight in `y` is four.
Each vertex has degree six in `H`.
Thus the other cuts have six or more edges.

Give each mark a charge of two.
For a partition into `m ≥ 2` parts, add the charge of each part to its cut size.
Each sum is six or more.
The charges total at most six, and each edge between parts contributes two.
Thus `3(m − 1)` or more edges join different parts.

The [partition bound](SpareCover.lean) supplies three disjoint connected spanning edge sets `A, B, C`.
Select a subset of `C` with the same odd vertices as `A`.
Its union with `A` is even and connected.
The complement is even and contains `B`.
A shortcut of each Euler walk gives the two other tours.
The proof also applies when `4x − y` has nonnegative integer entries, minimum cut four or more, and the same marks on four-edge cuts.

With no four-edge cuts in `H`, the table `H/3` is a subtour point.
Then `x = (y + 3(H/3))/4`.
Thus if `x` is extreme, `x = y`.
The marks allow fractional extreme points.

With no marks the [one-path proof](OnePath.md) gives a prescribed omission at the root.
Its [boundary responses](ReserveJoin.lean) also apply to quotients at arbitrary depth.
This use on a quotient needs no support tour of the full graph.
The [tree law](PathFrequency.lean) tests cuts of size six as well.
The [one-repeat proof](OneRepeat.md) allows a single failure of the four-edge test at a repeated vertex.
It places the reserve on the other vertices and gives three rows for each request.

For example, take two triangles `a₀a₁a₂` and `b₀b₁b₂` of weight one half and three unit edges `aᵢbᵢ`.
Each triangle that a cut divides contributes one.
Apart from singletons and their complements, the only tight shores are unit pairs and their complements.
The cycle `a₀a₁a₂b₂b₁b₀a₀` omits only the middle unit edge.
One mark in that pair and one in the complement suffice.

The point is extreme because the zero and unit entries are at their bounds.
The degree equations then determine each triangle entry.

### A first walk that can visit a vertex again

Let `G` be a multigraph with minimum cut four or more.
Select a connected even spanning edge set `X`.
Mark at most three vertices.
Each shore of a four-edge cut contained in `X` must have a mark.
The [walk version](SpareWalk.lean) applies the same proof to `2G − X`.
The total cost of three fixed tours is at most the cost of two copies of `G`.

Suppose that `G` is loopless and quartic and each four-edge cut isolates a vertex.
It suffices that at most three vertices have degree four in `X`.
Mark those vertices. If there is only one, add a second mark elsewhere.
Each other vertex has degree two in `X`.
The proof does not supply such an `X` in general.

### First walks at atomic optima

Fix a loopless graph `G` on the cities and a start city.
An atomic optimum here is a real subtour point that minimizes the given symmetric metric.
Each tight cut must have a side of size one. The support of the point must contain `G`.

The [vertex price test](FirstWalkPrices.lean) is a condition on `G` alone.
For each nonnegative price vector `p`, find a connected even spanning edge set `X` of maximum degree four.
Write `I(X)` for the vertices of degree four. The test is

```text
3 p(I(X)) ≤ p(V).
```

The set `X` can depend on the prices. Its complement has no cut condition.
Two vertices of `I(X)` can be adjacent.

In a quartic graph the omitted edges are disjoint cycles.
In that case the cycles must cover two thirds or more of the vertex price and leave a connected complement.

**Conclusion.** A single list of `3k` tours for some `k > 0` has mean cost at most `4/3` times the optimum.
The same list works for all of the atomic optima above, even if the point and metric change together.

The [integer load theorem](IntegralLoads.lean) gives a list of `3k` first walks.
Each city has degree four in at most `k` walks. This also implies the price test by an average.
The [price formula](AtomicPrices.lean) gives cost `p(u)+p(v)` on each edge of `G` and objective `2p(V)`.
Each walk costs `2p(V)+2p(I(X))`. Its shortcut is a tour for all metrics.
Thus the sum of tour costs is at most `8k p(V)`.

The price test remains open for general simple quartic graphs with six or more edges across each nontrivial cut.
It gives no bound here for metrics at which the point is suboptimal.
Under the [independence and core cut conditions](FourCutWalk.lean), `independent_equal_tours` gives the [equal tour condition](MatchedTours.lean) with `k=1`.
That conclusion holds for all symmetric metrics against the point with weight one half per edge copy.
It prescribes no odd incidence quotas at the ports.

## A first walk with no limit on the number of double visits

Use a loopless quartic multigraph `G` and a connected even spanning edge set `X`.
Let `I` be the set of vertices of degree four in `X`. Put `K = V ∖ I`.
An Euler circuit of `X` visits each vertex of `I` two times.
Let `H = 2G − X`. Count its edge copies with two ends in `K`.

The [three-tour bound](CoreWalk.lean) uses these conditions.

- The set `K` is nonempty.
- No edge joins two vertices of `I`.
- For each nonempty proper subset of `K`, five or more copies connect it to the rest of `K`.

The three fixed tours have total cost at most the cost of two copies of `G` for each symmetric metric.
At each vertex in `I`, select two incident edges of `H` for red and the other two for blue.
Each selection is possible before shortcuts.

The number of vertices in `I` has no fixed upper bound.
In contrast, three disjoint spanning trees of `H` need `3|V| − 3` edges.
The graph has only `3|V| − |I|` edges.
Thus four double visits prevent that construction for the same first walk.

### Why five free edges suffice

Let `H` be even. Set the colors of two disjoint sets of edges to red and blue.
All free edges have their two ends in `K`.
Each color has even degree on `V ∖ K` and connects all vertices with the free edges.
The free edges cross each cut of `K` five or more times.
The [extension theorem](CoreColor.lean) divides all edges into two connected even spanning sets with the initial colors.

The proof needs three disjoint sets of free edges.
The first two complete the red and blue connections.
The third connects `K` for a parity correction.
For each set of available edges, the [rank proof](CoreRank.lean) uses the common refinement of the three component partitions on `K`.
Write `m` for its size and `mᵢ` for the three component counts.

Suppose that five free edges leave one part.
One of the colors must connect this part to a different part.
If neither color does, extend the part to a union of red components. Do the same for blue.
The two extensions differ only on `V ∖ K`, where each color has even degree.
Thus the common cut on `K` has even parity on the free edges, a contradiction.

For each color, at most `2(m − mᵢ)` parts share a component with a different part.
Indeed, a group of `j ≥ 2` such parts reduces the count by `j − 1 ≥ j/2`.
Let `P` be the free edges that are unavailable.
Each free edge between parts belongs to `P` and contributes two.
For `m ≥ 2` this gives

```text
6m ≤ 2|P| + 2 Σᵢ (m − mᵢ).
```

Thus `Σᵢ (mᵢ − 1) ≤ |P|`. For `m = 1` this holds directly.
This is the rank condition for the three disjoint sets.
Use a subset of the third set to make red even. The complement is blue and even.

### A family with unbounded repetitions

Use a cycle of `4t` vertices and the matching of opposite vertices, for `t ≥ 3`.
Add `t` new vertices.
Each new vertex has four edges to the cycle. Each cycle vertex has one new edge.

Use a cyclic order on the new vertices.
Partition the matching edges into pairs. Give one pair to each consecutive pair of new vertices.
Connect one end of each edge to the first vertex and the other end to the second vertex.
Thus the matching and the new edges give a connected first walk `X`.

In the residual graph on `K`, the cycle edges have two copies and the matching edges have one.
Each cut with only two cycle edges separates two intervals.
Each vertex of the smaller interval has its opposite partner in the other interval.
Thus each cut has five or more copies.

The proof does not give a first walk for all graphs. A smaller residual cut can prevent this construction.

## A local bipartition for a minimal first walk

Let `X` be a connected even spanning edge set in a loopless quartic graph `G`.
Use a minimal such set. No proper subset is a connected even spanning edge set.
Successive deletions from a first walk give a minimal one.

Let `I` contain the vertices of degree four in `X`. Put `K = V ∖ I`.
A full vertex is a vertex of `I` with no neighbor in the core `K`.
Assume the graph of edges incident to full vertices is bipartite.

The test holds if `G[I]` is bipartite. It also holds if the full vertices are an independent set.
If each vertex of `I` has a neighbor in `K`, the test puts no restriction on odd cycles in `G[I]`.

**Exit theorem.** [Each color connects the vertices of `I` to the core](BipartiteFirstWalk.lean).
There is a division of the edges incident to `I` into red and blue.
Each vertex of `I` has two edges of each color.
Each nonempty subset of `I` has an edge of each color to its complement.
This conclusion uses no lower bound on core cuts.

**Tour bound.** Put `H = 2G − X`. The exit theorem forces `K` to be nonempty.
Give its vertices at most three marks in total.

For each nonempty proper subset `U` of `K`, count the edges of its cut in `H[K]` with multiplicity.
Let `d` be this count and let `a` be the number of marks in `U`. Use the test

```
d + 2a ≥ 5.
```

One side has at most one mark. Thus each core cut has size three or more.

Then [three fixed tours](BipartiteFirstWalk.lean) have total cost at most the cost of two copies of `G` for each symmetric metric.
This gives four thirds for the point with weight one half on each edge.
The theorem also permits some vertices of degree four in `X` in the core.
The same test must hold for this choice.

The cut test includes cuts that divide an omitted cycle.
The theorem for a forest in the next section avoids those tests.
No proof gives a suitable first walk in general.

### Why the order exists

The [removal theorem](RemovableEdges.lean) applies to each finite connected loopless multigraph.
Let a nonempty set `J` induce a graph of minimum degree three or more.
Removal of some nonempty even edge set in `J` preserves connectivity.

First, a graph with `m ≥ n > 0` edges and `n` vertices has a nonempty even edge set.
Record degree parity for each edge subset at all but one vertex.
Two different subsets give the same record. The degree sum is even, so the last parity also agrees.
Their symmetric difference works.

For all removals of nonempty even edge sets `F` in `J`, maximize the size of a component `S` of the remainder.
If `S` misses a vertex, all edges of its cut belong to `F`. Select one such edge `e`.
Add to `F` all edges in `J ∖ S`.

In this union, each incident vertex in `S` has degree two or more.
Each incident vertex in `J ∖ S` has degree three or more. The edge `e` has one end there.
Thus the union has more edges than incident vertices.

Discard `e` from the union. The count supplies a nonempty even subset.
Its removal preserves the connections in `S` and restores `e`.
This contradicts maximality.

Apply the result to `X`. Removal of an even set preserves parity.
Thus each nonempty induced subgraph of `X` has a vertex of degree at most two.

### How the two colors connect to the core

Remove a [vertex of degree at most two](PortSigns.lean) from the current graph on `I`.
Continue until the graph is empty. Use the order from the last removal to the first.
Each vertex `v` has at most two edges to predecessors. Let `D(v)` be this set.

Give each vertex a bit `p(v)`. For an internal edge with ends `u` before `v`, use these signs on the two ends.

* The sign at `v` is `p(v)`.
* The sign at `u` is `1 − p(v)`.

The [parity test](BipartiteFirstWalk.lean) specifies an even number of positive signs at each full vertex.
The stated bipartition suffices. Use its two sides as the bits.
Then all four signs at each full vertex equal its bit.
At each other vertex of `I`, select signs on edges to the core to make the count even.

At each vertex, [pair the four edges](PortSigns.lean) by equal signs.
Keep the edges of `D(v)` in one pair. This is possible because they have the same sign.
Each sign gives [a matching on the edge set](BipartiteExits.lean).
The two ends of an internal edge have opposite signs.
A [common coloring of two matchings](TwinOrientation.lean) gives opposite colors to the members of each pair.

For a nonempty subset of `I`, let `v` be its last vertex. Each edge from `v` into the subset belongs to `D(v)`.
The other pair supplies an exit of each color.

This gives two linear forests on `I`.
For a related result, see [Basavaraju, Bishnu, Francis and Pattanayak, Theorem 7](https://arxiv.org/pdf/2007.06066).
Here the colors also prescribe the edges to `K`.
The [rank bound](JointRank.lean) with the marks supplies the two connections and the parity correction on the core.

### An unbounded number of triangles on the vertices with two visits

This example on paper shows the difference for a specified first walk.
Start with `r ≥ 4` disjoint triangles on `m = 3r` vertices. Number the vertices in consecutive triples from zero.
Add three rows of new vertices `aᵢ, bᵢ, cᵢ`, one column for each triangle vertex `i`.
Let the permutation `s` cycle the first vertices of all the triangles. Set `s(i) = i` on all other vertices.

* Use the triangle edges and the paths `i — aᵢ — bᵢ — cᵢ — s(i)` for `X`.
* Add a cycle `D` through the three rows in order, from left to right in each row.

The graph is simple and quartic. The walk `X` connects the triangles through their first vertices.
Each edge on an added path is necessary because it touches a vertex of degree two in `X`.
Parity then permits deletion only of complete triangles. Each such deletion disconnects a path. Thus `X` is minimal.

Use the three rows as `K`. There are no full vertices.
The graph `(2G − X)[K]` has two copies of `D` and the paths `aᵢ — bᵢ — cᵢ`.

A cut with only two edges of `D` gives two intervals.
Neither interval is a union of complete columns, because the column order repeats three times.
Thus a split column adds a path edge. Thus the core cut bound holds with no marks.

If the graph on the complement of the core is bipartite, the core must meet each triangle.
Each such vertex has degree four in `2G − X`. Its singleton cut needs a mark.
Three marks cannot cover all the triangles. This argument applies to the specified walk only.

**Cut sizes.** Each cut with two or more vertices on each side has size six or more.
If all rows are on one side, count two edges for each triangle vertex on the other side.
Two such vertices also have two or more triangle edges to the complement.

If the cut divides the rows, `D` and `X` each cross two or more times.
A cut of size four must give two intervals of `D`.
For intervals of length three or more, three or more columns split.
The shorter interval meets three distinct columns and cannot contain a complete column.
Their three paths each contribute an edge of `X`, which contradicts the size of the cut.

Let `h ≤ 2` be the size of the shorter interval. Let `j` count the triangle vertices on that side.
The interval alone gives a cut of size `2h + 2`.
The triangle vertices alone give a cut of size `b ≥ 2j`, with `b = 4` for `j = 1`.

Each row vertex has at most one triangle neighbor. Thus the combined cut has size `≥ 2h + 2 + b − 2h`.
For `j > 0`, this gives six or more. Only a singleton can give a cut of size four.

**Vertex connectivity.** Remove three vertices. With at most one removal in the rows, the cycle connects all remaining row vertices.
Each remaining triangle vertex has a row neighbor.

Suppose two or three removals occur in the rows. A complete column retains all three row vertices.
All complete columns belong to one component.
For two complete columns, a row segment joins them unless all three rows have a removal between them.
Then all removals are between them. A link from one row end to the next row start joins the two sides.

An interval of the remaining cycle that misses this component uses only damaged columns.
For an interval of length two or more, count the first four consecutive positions from the removed left endpoint.
These give four distinct damaged columns, a contradiction.
A singleton also needs three damaged columns. Thus the remaining row vertices stay connected after two row removals.
Each remaining triangle has two or more vertices and a connection to the rows.

With three row removals, at most two singleton intervals are possible.
Each triangle has six distinct row neighbors. Thus it connects to the component.
This also connects each remaining vertex of rows `a` and `c`.

A singleton interval in row `b` has two removed neighbors on `D`. One or more of its column neighbors remain.
Thus the graph stays connected.

### A bipartite family where the visits cannot give one circuit

This example has a proof on paper.
The graph is bipartite. The three-tour theorem applies to a specified first walk.
But the pairs of edges of the same color give an unbounded number of circuits for that walk.

**Construction.** Use an even number `q ≥ 2` of groups, with indices `i = 0,…,q−1` modulo `q`.
Each group has two vertices `u,v` and three vertices `w₁,w₂,w₃`.
Connect each of `u,v` to each of the three `w` vertices.
The set `I` contains these five vertices from each group.

In each group, add the three cycles `wⱼ aⱼ bⱼ cⱼ wⱼ`.
Connect `v` of group `i` to `u` of the next group by the path `v P Q u`.
The set `K` contains the eleven new vertices from each group. This gives the first walk `X`.

Give `u,v,aⱼ,cⱼ,Q` the parity of the group index. Give the other vertices the opposite parity.
Use one cycle `D` on `K` with this order of rows.

```
a₁ a₂ a₃ P b₁ b₂ b₃ Q c₁ c₂ c₃
```

In each row, use the applicable vertex from each group in cyclic order of the group index.
Start at index zero or one to give the first vertex parity zero.
Each row ends at parity one. Thus `G = X + D` is bipartite.
Consecutive rows belong to different paths of `X[K]`, also at the return to the start.
The graph is simple and quartic with `16q` vertices.

**Hypotheses.** The first walk is connected and even.
A smaller first walk could delete only edges in `I`. Each vertex of `K` needs its two edges.
A nonempty even deletion in `I` removes the two edges at some `wⱼ` to `u,v`.
This separates its four-cycle and proves minimality.

The core has two copies of `D` and one copy of the paths of `X[K]`.
A core cut below five would divide `D` at two edges and cross no path.
The three `a` rows then have the same membership sequence as the three `c` rows.

Two copies of a nonconstant sequence in cyclic order give four or more changes.
Thus all the `a,b,c` vertices must be on one side.
A path `P Q` on the other side would give two separated intervals.
This proves the core bound without marks.

**Cuts in the full graph.** Each cut with two or more vertices on each side has size six or more.
If one side lies in `I`, count its cut edges in each group.
For `s` vertices from `u,v` and `t` from the three `w` vertices, the contribution is `4(s+t) − 2st`.
The sum is six or more for two or more vertices.

If each side meets `K`, a cut of size below six must use two edges of `D` and two of `X`.
In each group, `u,v` must be on the same side because three disjoint paths connect them.
If different groups use different sides, two paths between groups use the two cut edges of `X`.
Then the `a` and `c` rows give two copies of a nonconstant sequence.

Let all groups have `u,v` on the same side.
A `w` on the other side uses the two cut edges of `X` to `u,v`.
Thus that side contains only the four-cycle at `w`.
Its three core vertices are not consecutive on `D`.

If no `w` is there, each path of `X[K]` that meets that side needs two cut edges of `X`.
Thus the other side lies in a single path of `X[K]`.
No two of its vertices are consecutive on `D`. Only a singleton is possible.

This also gives four-vertex connectivity.
After deletion of at most three vertices, each component of a disconnected remainder would have two or more vertices by simplicity.
Each would need six cut edges. Thus there would be two components and three deleted vertices.

Each deleted vertex would have two neighbors in each component.
Three or more in one component would lower its cut below six on addition of that vertex.
In a quartic bipartite graph, count the cut endpoints in a shore by bipartition side.
The difference is divisible by four, since internal edges contribute equally to the two degree sums.
Here the two counts would be even with sum six. Their difference cannot be divisible by four.

**Circuits of the visits.** Give each edge incident to `I` one color.
Use two red edges and two blue edges at each vertex of `I`.
Pair edges of the same color at vertices of `I`. Pair the two edges at each vertex of `K`.
If a four-cycle at a `w` closes on itself, it gives a circuit in its group.

In a group without such a circuit, the two edges from each `w` to `u,v` have opposite colors.
The trail from `u` to `v` through that `w` then includes its four-cycle.
Of the three trails, two start with the same color at `u`.
Those two also end with the same color at `v`.
At each end the two edges of that color must be a pair. This gives a circuit in the group.

Each group forces one or more circuits. Another circuit uses edges between groups.
The theorem uses the colors to connect each vertex to the core. The core supplies the other connections.

## A test on unions of cycles

Let `X` be a connected even spanning edge set in a loopless quartic multigraph `G`.
Let `I` be the set of vertices of degree four in `X`.
The hypothesis is that `G[I]` is a forest. The set `K = V ∖ I` must be nonempty.
Thus the vertices with two visits can be adjacent.
The omitted edges `D = E ∖ X` give disjoint cycles on `K`.

The [stronger theorem](OmittedCuts.lean) permits these cycles to supply the necessary connections.
Contract each cycle in `G[K]`.
If the resulting graph has minimum cut five or more, three fixed tours suffice for the four-thirds bound.
No condition applies to cuts that divide a cycle.

There is also a version with marks.
Put at most three marks on vertices of the contracted graph. A vertex can have more than one mark.
For each nonempty proper shore of the contracted graph, let `d` be its cut size and `a` its number of marks.
The conditions are `d > 0` and `d + 2a ≥ 5`.
The same mark can count for different shores.

For a single cycle `D` there are no cuts to test.

It suffices that `D` meets each cycle of `G` and the graph stays connected after removal of the edges of `D`.
The first walk uses the other edges. The proof gives the two other walks.

### How to select the two colors

Write `A` for the edges of `X` with two ends in `K`.
At each vertex of `I`, divide the four incident edges into two pairs.
Each pair represents one visit. An edge can connect two visits in `I`.

The [first exchange](LocalVisits.lean) selects the pairs before they have colors.
Give each visit a binary label. The two labels at a vertex of `K` must agree.
The labels at the ends of each edge of `X` must also agree.
Select the pairs to minimize the number of such label assignments.

If the two labels at a vertex of `I` differ, exchange one edge from each visit there.
Each new assignment must give the same label to the two visits there.

To see this, multiply the initial and new labels in the field with two elements.
Use the initial pair at each end to select the two factors.
The sum of products at all edge ends is zero.
Each pair gives two equal terms. At a vertex of `K` the degree is even. Its two labels agree.

Only the two exchanged edges can give a nonzero term.
Their sum equals the product of the two label differences at the vertex.
Thus the new difference is zero. Each new assignment also works for the initial pairs.
The initial assignment fails after the exchange. This contradicts minimality.

All labels agree by connectivity of `X`.

The [color selection](PairedVisits.lean) gives each vertex of `I` one red and one blue visit.
An edge in `G[I]` can have different colors at its two ends.
Each such edge is a bridge of the forest.
Exchange the colors on one side of that bridge.
This corrects the edge and preserves agreement on all other edges of the forest.

Each path of one color through `I` gives a link between vertices of `K`.
The links and `A` connect `K`. Two components would give a nonconstant label assignment.

### Why a cut of size four can suffice

The free edges in `K` are `A` and two copies of `D`.
Use the common refinement of the three partitions in the rank proof.
Each of its `m ≥ 2` parts has a red label, a blue label and a third label.

For each part, add two for each mark to its free cut size.
The result is four or more. Equality requires four free edges, no mark and no edge of `A` in the cut.
A cut that divides a cycle has four or more copies from `D` alone.

Group parts by common red or blue labels, with transitive closure.
The [joint rank estimate](JointRank.lean) uses two facts about a group of `t` parts.

- The number of red labels plus the number of blue labels is at most `t + 1`.
  Add one part at a time. After the first part, each new part shares a label with a previous part.
- A proper group has a total of `4t + 2` or more after the marks.
  No link crosses the cut of its union. Thus its cut must contain an edge of `A`.
  Thus the sum exceeds `4t`. The sum is even by parity on the union.

Let `q` be the number of groups. Let `p` count free edges between parts.
With two or more groups, the sum gives `2p + 6 ≥ 4m + 2q`.
The three label counts total at most `2m + q`.
Thus their sum minus three is at most `p`, as necessary for the three connections.

With one group, the label sum is at most `2m + 1`.
If there is a mark, the total exceeds `4m` and is even. If there are no marks, `2p ≥ 4m`.
Each case gives the same rank condition.

The theorem does not prove that each graph has a suitable first walk.
Possible obstacles include small cuts between unions of cycles and cycles of vertices with double visits.

## Three connections at core cut size four

The [connection theorem](CoreReserve.lean) applies to a graph `H` and a nonempty set `K` of vertices.
Use three cut bounds.

- Each nonempty proper shore has four or more edges in its cut.
- If each side contains a vertex of `K`, the cut size is six or more.
- In the induced graph `H[K]`, each nonempty proper shore has four or more edges in its cut.

Then two disjoint edge sets connect all vertices.
A third edge set in `H[K]` connects `K` and has no edge in the first two sets.
The proof does not prescribe pairs of edges at a vertex.

### Proof by two partitions

Delete a set `P` of edges. Let the components of the remaining graph give `m` parts.
The two connections on all vertices use `2(m − 1)` or more edges from `P`.
Delete the same edges in `H[K]`. The core connection needs `k − 1` edges if this gives `k` parts.
The [packing theorem](RepairPack.lean) needs only `2(m − 1) + k − 1 ≤ |P|` for each `P`.

For each part `U` of the first partition, let `t` count its parts of the second partition.
Count the edges of its cut that are not in the core.
Add the sizes of the `t` core cuts in `H[K]`.

- If `t ≥ 2`, the core cuts give `4t ≥ 4 + 2t` or more.
- If `t = 1` and a core vertex is not in `U`, the full cut of `U` gives six or more.
- If `t = 0`, the full cut size is four or more.

Only the part that contains a fixed core vertex can have a deficit. That deficit is at most six.
Each edge in the count belongs to `P` and counts at most two times.
Thus `4m + 2k ≤ 2|P| + 6`, as necessary.

### Application to the first walk

Use the loopless quartic graph `G`, first walk `X` and omitted cycles `D` from the preceding section.
Keep the sets `I,K` and require `K` to be nonempty.
The graph `G` must have minimum cut four or more.
Each cut with two or more vertices on each side must have size six or more.
In `G[K]`, contract the cycles of `D`. Require cut size four or more on each nonempty proper shore of this graph.

Take `H = G + D`. Each vertex of `K` has degree six in `H`.
This gives the required cut bound when one side has only one vertex of `K` and no other vertex.
Each cut of the core that divides a cycle of `D` has four or more copies from that cycle.
The other core cuts satisfy the hypothesis on the contracted graph.
Thus the [three connections exist](StarReserve.lean), even if vertices of `I` are adjacent.

For independent `I`, one more condition on the two spanning sets suffices for the four-thirds bound.
Each of these sets must have degree at most two at each vertex of `I`.
[Complete the red set](CoreWalk.lean) to degree two at these vertices without use of blue edges or core edges.
Use a subset of the third connection to make red even on `K`.
Give all other unused edges to blue.
This gives two connected even spanning sets that partition `H`. Together with `X` they use each edge of `G` two times.

The connection theorem alone gives no degree bound.
The [conditional theorem](StarReserve.lean) uses such a bound.
The construction below selects the pairs when the vertices of `I` are independent.

## Choose the visits at core cut size four

**Tour theorem.** Let `G` be a loopless quartic multigraph with minimum cut four.
Let each cut with two or more vertices on each side have six or more edges.
Let `X` be a connected even spanning edge set.
Let `I` be the set of the vertices of degree four in `X`. Put `K = V ∖ I` and `D = E ∖ X`.

Let `I` be independent and `K` nonempty.
Contract each cycle of `D` in `G[K]`.
Each nonempty proper shore in the contracted graph must have four or more edges in its cut.

Then [three fixed tours](FourCutWalk.lean) have total cost `≤ 2c(G)` for each symmetric metric `c`.
Thus, for edge weights one half, their mean cost is at most four thirds of the fractional cost.
The first walk uses `X`. The proof selects the other two walks without the costs.
No order on `I` is necessary.

There is no fixed limit on the number of double visits.
The existence of a suitable first walk in general remains open.
The theorem does not apply to arbitrary nontrivial four-edge cuts.

### Two colors on the remaining copies

The [partition theorem](CoreFour.lean) applies to an even multigraph `H`.
Let `I` be the complement of a nonempty core `K`. Its vertices are independent. Each has degree four.

Each cut between vertices of `K` has six or more edges in `H`.
Its restriction to `H[K]` has four or more.
Then the edges of `H` partition into two connected even spanning sets.

For the tour theorem, take `H = G + D`.
The [cut estimate](StarReserve.lean) gives the six edges in `H`.
A core cut that divides a cycle of `D` has four or more edges from the two copies of this cycle.
The other core cuts satisfy the hypothesis on the contracted graph.
Thus the two walks and `X` use two copies of each edge in `G`.
Shortcuts give the three tours.

### How to select the pairs

Write `F` for the edge set of `H[K]`. Select a root in `K`.
A nonempty shore in `K` is tight if it does not contain the root and its cut in `F` has size four.
[Submodularity](MarkedShores.lean) gives a tight union and intersection for two tight shores that intersect.

Each vertex in `I` has four spokes. The four endpoints in `K` can repeat.
A tight shore [separates endpoints of some star](CoreShore.lean).
If it does not, put each star on the side of its endpoints. The resulting cut in `H` has only four edges.

Group core vertices into atoms by membership in the tight shores.
The number of endpoints in a tight shore is even by parity in `H`.
The [parity lemma](ShoreParity.lean) gives an even number in each atom, with multiplicities.
The four spokes connect each star to the atoms of its endpoints.

At each star, [pair the endpoints](PortOrder.lean) into a red link and a blue link.
Select pairs that preserve each component on the atoms.
For existence, [minimize the number of Boolean functions](PortSwitch.lean) that agree on each link.
If one such function separates the two links of a star, exchange two endpoints there.
The function ceases to agree on each link.
Parity applied to pairs of Boolean values shows that no new function qualifies.

### A shore that prevents a sum of labels

Initially all components are available.
Select an inclusion-maximal tight shore `S` disjoint from the excluded components.
Select a component `Q` in which `S` separates endpoints of a star.

Preserve the components and [minimize the number of stars](PortExchange.lean) with a link across `S`.
Some link in `Q` crosses `S`. Write `e` for this link and `f` for its partner.
The claim is that one choice of colors at this star prevents this representation on `Q`.

```text
1_S = a + b
a has equal integer values at both ends of each red link.
b has equal integer values at both ends of each blue link.
```

Suppose that the two choices give representations. Subtract the two red functions to get `d`.
This function agrees along each other link.
Its values differ by one across `e`.

Each value of `d` has even multiplicity on the four endpoints.
Thus `f` also crosses `S`. The changes of `d` on the two links from `S` to its complement have opposite signs.

Replace the links by one link on each side of `S`.
Let `h` be a Boolean function that agrees on the new links and all unchanged links.
Each value pair `(h,d)` has even multiplicity on the four endpoints.
The two endpoints of each `d` value are on opposite sides.
Thus the Boolean function agrees on all four endpoints.

The new links preserve connectivity and one fewer star crosses `S`.
This contradicts minimality and proves the [claim](PortSwitch.lean).

Exclude all atoms of `Q` and repeat.
Each step fixes only the pairs and colors in the selected component.
The [selection theorem](ShoreChoice.lean) combines these choices.

### The rank estimate

Each color must connect the core with its links and some edges of `F`.
A third set of edges of `F` must connect the core for a parity correction.
These three sets of core edges must be disjoint.

Use the common refinement of the three component partitions in the [rank test](CoreColor.lean).
Let `p` be the number of parts. For `p = 1` all three label counts are one.
Let `p ≥ 2`.

Group parts by common red or blue labels, with transitive closure.
For a group of `t` parts, the two label counts sum to at most `t + 1`.
At equality, [each integer function](LinkedValues.lean) on the parts is a sum of a red and a blue label function.

Suppose that all parts of the group are tight.
Each part is a union of atoms. No link crosses the boundary of the group.
Thus the group includes each component on the atoms that it meets.
Use the first such component selected in the construction.
If no such component exists, the tight parts remain available at termination, a contradiction.

At that step each part of the group was disjoint from the excluded components.
Each part that intersects `S` lies in `S`, by maximality and the union rule.

Thus `1_S` is constant on each part of the group.
Equality gives the representation that the choice on `Q` prevents.
Thus the [two label counts](ShoreClasses.lean) sum to at most `t` in this group.

For each other group, the sum of the core cut sizes is even.
Indeed, no link crosses its boundary, and `H` is even.
If one part has five or more core cut edges, the sum is `4t + 2` or more.
This supplies one unit of rank.

The root accounts for at most one exceptional group.
The third label count is at most `p`.

Let `b` count the groups that contain a part with core cut size five or more.
The sum of cut sizes gives `2p+b` or more core edges between parts.
The first two label counts sum to at most `p+b+1`.
The three label counts, each decreased by one, sum to at most `2p+b−2`.

The [rank bound](ShoreRanks.lean) gives all three connections.
A subset of the third set corrects red parity. The complement is blue and even.

### Marks on the core

The more general theorem `core_four_marked` puts one to three marks on the core, with repetitions permitted.
Write `d` for the core cut size and `a` for the number of marks in a nonempty proper core shore.

* Require `d ≥ 4` or `d + 2a ≥ 5`.
* If `a = 0`, require five or more edges in each cut of `H` that extends this core cut.

The tight shores have `d = 4` and no marks.
The [marked tour bound](FourCutWalk.lean) uses these tests on `2G − X`.

### Why the choice of visits matters

This example has a proof on paper. The general Lean theorems above apply to its three connections.
For each integer `q ≥ 4`, the example has `14q` vertices.
For one choice of visits, all assignments of colors prevent the three connections.
A change of visits permits the three connections and the tour bound on the same graph.

**Construction.** Put `h = 2q`. Use `4q` columns with indices modulo `4q`.
Column `j` is a triangle on `xⱼ, yⱼ, zⱼ`. Let `D` contain the triangle edges only.

Between column `j` and column `j+1`, put two edges in `A`.
The first letter of a pair is in column `j`. The second is in column `j+1`.

| Index | Pairs |
| --- | --- |
| `j < h` even | `yz, zz` |
| `j < h` odd | `yx, xz` |
| `j ≥ h` | `yx, zz` |

For each even `a < h`, use a group of four columns `a,b,c,d`, where `b = a+1`, `c = a+h` and `d = b+h`.
Add one vertex with edges to the four `x` vertices of this group.
Add one more with edges to the four `y` vertices.
Let `I` be the set of these new vertices. Each vertex of the graph has degree four.
Take `X = E ∖ D`.

First use visits `ac, bd` at the vertex for `x` and `cb, da` at the vertex for `y`.
For example, `ac` connects the two edges from the new vertex to `x[a]` and `x[c]`.
These visits give one circuit of `X`.
To check this, replace the visits by links. For each group the circuit has the segment

```
z[a] z[b] y[a] y[d] x[d+1] x[b+1] y[b] y[c] x[d] x[b] z[b+1].
```

Read these segments in order of `a`. The path from `z[h]` through the remaining `z` vertices ends at `z[0]`.
Each core vertex occurs one time before the return to the start.

**Cut sizes.** In `G[K]`, contraction of the triangles gives a cycle with two copies of each edge.
Thus the minimum cut after contraction is four.
In `G`, examine the cuts with core vertices on each side.

- If the cut divides two or more triangles, four or more triangle edges cross. The circuit adds two or more.
- If the cut divides no triangle and has size below six, there are two transitions between columns.
  They use four edges of `A`. Thus no edge at `I` can cross, because each cut size is even.
  Each group must stay on one side. A nonconstant sequence with period `h` has four or more transitions in `4q` columns.
- If the cut divides one triangle and has size four, only two edges of `X` cross.
  If two full columns differ in side, there is exactly one transition between full columns.
  It uses two edges of `A`.
  Thus no edge at `I` crosses. Each group has a common side on its full columns.
  The first and last full columns in the path of `4q−1` full columns would be on different sides.
  Each has a copy on its own side at distance `h` along the path.
  This needs two or more transitions, a contradiction.
  Thus all full columns are on one side.
  Each core vertex on the other side gives two edges of `X` before inclusion of vertices of `I`.
  Each vertex of `I` has at most one neighbor there. Its inclusion adds two or more edges to that cut.
  Hence that shore is a singleton.

For a shore in `I`, each vertex has four cut edges. This proves the cut bounds for the application.

**Failure for the initial visits.** Give one visit each color at each vertex of `I`.
The four links of a group form a cycle `a,c,b,d,a` with opposite edges of different colors.
If `ac` and `cb` have the same color, merge columns `a,b` into one part. If their colors differ, merge `c,d`.
In each case, each color gives two parallel links between parts of the group.

This partition has `3q` parts. There are `6q` edges of `A` between parts.
All copies of `D` in the spare graph are internal to the parts.
The links of each color can reduce the component count by only `q`.
Thus a necessary inequality for three disjoint connections is

```
6q + q + q ≥ 3(3q − 1).
```

The deficit is `q − 3 > 0`.
The argument applies only to the three connections for these visits. An even partition is possible.

**A choice that works.** Use red `ac` and blue `bd` at the vertex for `x`.
Change the visits at the vertex for `y` to red `ab` and blue `cd`.
This reverses `y[d] x[d+1] x[b+1] y[b]` in the displayed segment. The circuit still visits each core vertex once.
Use one of the two edges at each column boundary for the third connection.
Give the other edge at boundary `a,b` to blue and the one at `c,d` to red.
Red and blue each connect the four columns of the group.

Give the other edge after `b` to red and the one after `d` to blue.
Each color thus connects the groups in cyclic order.

In each triangle, divide the six edge copies into three paths of length two.
Use a different omitted side for each path. This completes the three disjoint connections.
Each color has degree two on `I`, as necessary for [the parity correction](StarReserve.lean).

## A choice at each three-edge star

Let `X` be a connected even edge set that spans a graph `G` with two or more vertices.
Use one copy of each edge of `G` and a second copy of each edge of `E(G) ∖ X`.
Call this graph `H`. Its edge set is even.

The [three-tour theorem](ClawWalks.lean) uses the data below on `H`.
There is no limit on the number of stars of each color.

* Select disjoint fixed red and blue edge sets.
  Give each star three other edges from its center to outer vertices.
  The stars have distinct centers and disjoint edges. No outer vertex is a center.

* Each star has one initial color. No fixed edge of that color crosses the cut of its center.
  The fixed edges and the stars of each color must connect all vertices.

* All other edges are free.
  For each star `i`, select free edges `Dᵢ` that connect its three outer vertices.
  No selected edge can cross the cut of a center.
  Select a subset `Qᵢ ⊆ Dᵢ` that connects two of these vertices.

* Order the stars. If `i` precedes `j`, then `Qᵢ` and `Dⱼ` must be disjoint.
  Lean tests each nonempty subset of stars.
  Some index `i` in that subset must have `Qᵢ` disjoint from each other `Dⱼ` in it.

* Temporarily change the color of all three edges at each star.
  All vertices of odd red degree must then be in one component of the graph of free edges.
  This test can use the same free edges as the previous test.

The [partition theorem](ClawPair.lean) divides `H` into two connected even edge sets.
With `X`, they use two copies of each edge of `G`.
After shortcuts, the same three tours have total cost bounded by `2c(G)` for each symmetric metric.
For a quartic graph with edge weight one half, the mean cost is at most four thirds of the fractional cost.

For example, suppose that two disjoint spanning trees use all four edges of each vertex off a core.
Suppose also that no edge connects two vertices off the core.
At each vertex with a three-to-one split, use the three edges of the same color as a star.
Keep all other tree edges fixed.

A two-to-two split stays even. A three-to-one split becomes zero-to-four in the temporary colors.
Thus a free connection on the core suffices for the odd vertices.
The theorem also requires the specified order of the stars.

### How the stars can use common edges

The sets `Dᵢ` can overlap.
For example, put two outer vertices of each star on the left of a bridge in the free graph and one on the right.
Use disjoint paths on the left for the sets `Qᵢ`.
Connect each third vertex across the bridge. Use no edge of the other paths.
Each set `Dᵢ` needs the bridge, and each order satisfies the test.

A tree with three outer vertices `a, b, c` and two stars on those same three vertices shows the limit.
Each set `Dᵢ` must contain the subtree that connects `a, b, c`.
There is no first star.
The failure applies only to this choice of free edges.
The example does not exclude other choices of trees or other proofs of connectivity.

### Why two legs suffice

First [correct parity](FreeCorrection.lean) with the free edges in the temporary colors.
The free edges connect all vertices of odd red degree.
Thus each cut without a free edge has an even number of red edges.
The blue complement is also even.

For each star, [three disjoint edge sets](ThreePaths.lean) connect the three outer vertices to a common vertex.
The first two sets use only edges of `Qᵢ`.
Add the star edge at each outer vertex to its set.
This gives three legs from the center to the common vertex.
Each leg has odd boundary at its two ends and even boundary elsewhere.

One leg retains its colors. The other two change colors.
This preserves parity and restores two star edges to their initial color.

For each color, start with a connected set of fixed edges and initial stars.
Process the stars in the specified order.
Remove the three arms from the connected set for the initial color of the star.
Use only edges of this color from the three arms and the first two legs to restore connectivity.
The [local argument](ArmChoice.lean) guarantees such a choice.

Suppose that all three choices give a disconnected graph.
For each omitted arm `j`, select a nonempty shore `Uⱼ` away from the center.
The new color must miss its cut.
Only arm `j` can cross this cut in the previous graph.
It must cross because that graph was connected.

The three shores partition the vertices other than the center.
Each component after removal of the three arms contains an outer vertex and has the same shore labels as that vertex.

For each of the first two legs `j`, select an edge other than its arm.
If choice `j` uses it, its endpoints agree on label `j`.
Otherwise, the two other choices use it. Its endpoints agree on the two other shore labels.
The edge cannot cross the cut of the center.
Thus its endpoints also agree on label `j`.

Only the arm crosses shore `j` on that leg.
Parity puts the common vertex in the first two shores. This contradicts disjointness.

The [induction](PriorityLegs.lean) keeps a connected set for each color.
These connections use no free edge from a star that remains in the list.
Free edges of the third leg can change color again.

With disjoint sets `Dᵢ`, each color can [select its legs independently](ColorLegs.lean).
For disjoint sets, the [two selections](DisjointLegs.lean) also work for each odd number of legs from three up.
The legs must have the specified common ends.

### When all parity corrections connect the graph

Let `R` be the fixed edges of one color and `T` the free edges.
Use all even sets `Y` with `R ⊆ Y ⊆ R ∪ T`.
The [cut test](ForcedBorder.lean) is necessary and sufficient for all such sets to be connected.

For each nontrivial cut `δ(U)` with no edge of `R`, there must be a cut `δ(W)` with

* an odd number of edges of `R` and
* `T ∩ δ(W) ⊆ δ(U)`.

Parity then forces a free edge of `δ(U)` into `Y`.
Conversely, if there is no such witness, remove the free edges of `δ(U)`.
Each cut with no free edge left has even red size.
A parity correction now gives a disconnected even set.
This argument concerns all corrections. Existence of a correction also needs the parity test on cuts with no free edges.

The [single-vertex test](TripleOddWalk.lean) uses only witnesses `W` of size one.
The star theorem above selects a correction that keeps the graph connected.

## Connections and parity on different vertex sets

The parity correction can connect vertices that the first edge set omits.
[PartitionJoin](PartitionJoin.lean) proves the cost bound for two lists of edges.
[FractionalShore](FractionalShore.lean) gives the result below on one list without loops.

Select vertex sets `K ⊆ W ⊆ V` with `W` nonempty. Give each edge two weights, `x` and `z`.

* The first weight is in `[0,1]` and has support in `W`.
  For each partition of `W` into `p` parts, the weight between parts must be `≥ p − 1`.
  Each vertex of `W ∖ K` has weight two on its incident edges.
  No positive edge of `x` joins two such vertices.
* The second weight is nonnegative. Each cut that splits `K` must have weight `≥ 2` for `z`.
  Each vertex in `V ∖ W` has weight four on its incident edges.
  No positive edge of `z` joins two vertices in `V ∖ W`.

For each symmetric metric, a tour costs at most the price of `x + z/2`.
First [round the connection](SlotRound.lean) on `W` with no increase in cost.
Keep degree two on `W ∖ K`. Thus all odd vertices lie in `K`.

The [parity correction](CoverJoin.lean) costs at most half the price of `z`.
Each vertex in `V ∖ W` has [two copies](CopyMatching.lean).
The copies have no internal weight. The matching pairs each copy with a copy of a vertex in `W`.
Thus the correction also connects those vertices to the walk.

### Two links between two cycles

Let the graph be quartic with minimum cut four. Select a connected even set `X` that spans the graph.
The vertices of degree four in `X` must be independent.
Let `K` be the set of other vertices.
Let the omitted edges `D = E ∖ X` be two cycles on `K`.
The graph must have two or more direct links between the cycles.

[CyclePairTour](CyclePairTour.lean) gives the four-thirds bound for the half-integral point.

Reserve two links `R`. Use edge sets as indicator vectors.
Set `W = V`, `x = (E − R)/2` and `z = D + R`.
For each partition with `p ≥ 2`, the cuts of the parts count `≥ 4p` incidences.
After removal of the links, the number of edges between parts is `≥ 2p − 2`.

A cut that splits `K` crosses a cycle in two or more edges or separates the two cycles and crosses the two links.
[TwoLinkReserve](TwoLinkReserve.lean) applies the cost bound.
One walk on `X` and two copies of the new budget give `X + 2x + z = 2E`.
The cheaper tour costs at most two thirds of the total edge price.

### A mean on many sets of omitted edges

Use a distribution on connected even sets `Xᵢ` that span the graph.
Let `y` be their mean edge use.
Select a nonempty set `W` that contains the ends of all omitted edges.
The vertices in `V ∖ W` must be independent and have degree four.

Set `K = W` and `z = y`.
Each nontrivial cut has mean use `≥ 2`. Vertices in `V ∖ W` have mean degree four.
For target weights `b`, select a connection budget `x` on `W` as above with `x + y ≤ 2b`.
[MeanOmissions](MeanOmissions.lean) gives a tour at cost at most `4/3` times the price of `b`.

One walk costs at most the price of `y`.
The other bound uses `x + y/2`. The [weighted mean](WalkAverage.lean) with weights one and two proves the claim.

For `b = 1/2` on each edge, set `x = E − y`.
For each partition of `W` into `p` parts, test that the mean number of omitted edges between parts is `≥ p − 1`.
No individual set of omitted edges needs to connect `W`.

[OmissionCuts](OmissionCuts.lean) gives a sufficient test with one cut at a time.
Give each vertex of `W` an allowance, with total at most two.
On each shore that splits `W`, add its allowance to the mean number of omitted edges across the cut.
The sum must be `≥ 2` on each side.
[ShoreDensity](ShoreDensity.lean) sums these inequalities for the parts.

The proof uses a distribution that satisfies the test. It gives no rule to find one for all quartic graphs of minimum cut four.

### Example with unbounded numbers of cycles

The example below is a direct calculation. The Lean theorem is the general cut test above.

Let `m ≥ 3` be odd. Use a ring with `2m` positions. Put two vertices at each position.
A matching `M` joins the two vertices at each position.

On each row of the ring, use two more matchings.
The matching `A` joins positions `2j` and `2j + 1`. The matching `B` joins `2j` and `2j − 1`.
All positions are modulo `2m`.

For each `j` modulo `m`, add a vertex with edges to the four vertices at `2j` and `2j + 3`.
Let `S` be all these edges. The graph `M + A + B + S` is simple and quartic.
Use `W` for the original two rows.

Give `S + A` and `S + B` equal probability. Each set is even.
On the added vertices, the first connects indices at distance one. The second connects indices at distance two.
Since `m` is odd, each walk connects the graph.

Each set omits `m` disjoint squares. The mean of the omissions is `M + (A + B)/2`.

For a cut of `W` that splits two or more pairs of `M`, the pairs supply weight `≥ 2`.
If the cut splits one pair, each shore has odd size. Thus a row cycle crosses the cut and supplies the other unit.
If the cut splits no pair, each row cycle supplies weight one or more.
Thus the test holds with zero allowance.

## Four walks can share the cost of two more tours

Start with four connected even spanning edge sets `Cᵢ` in the same graph `G`.
Let `Bᵢ = E ∖ Cᵢ`.
Collect the four sets `Bᵢ` in a multigraph `H`. Count each copy.

If each nonempty proper cut has six or more edges in `H`, [six fixed tours](FourComplements.lean) suffice.
Their total cost is at most the cost of four copies of `G` for each symmetric metric.
This gives the four-thirds bound when the subtour point is half of `G`.

Indeed, the four sets `Cᵢ` and `H` use each edge four times.
Thus `H` is even.
The [partition and parity argument](SpareCover.lean) gives two tours from `H`.
The four initial walks supply the other tours.
The proof permits cuts of size four in `H` if at most three marks meet each shore of each such cut.

In an even graph, it suffices that `Bᵢ ∪ Bⱼ` is connected and spanning for each pair of distinct indices.
Then at most one `Bᵢ` misses a cut.
Each of the other three sets crosses it two or more times.
In a quartic graph, the four initial walks can have different sets of vertices of degree four.
No two of these walks can have degree four at the same vertex with this pair condition.

## A test with lengths from a laminar family

The [length test](LaminarOmission.lean) permits a different walk for each family of cuts.
Use a loopless graph `G` on `n ≥ 3` vertices.
Set `α = 3/2 − 1/n`.

Select a root vertex. Give the cuts nonnegative integer weights of total `L`.
For each cut, use the shore that excludes the root.
The shores of positive weight must be disjoint or nested in pairs.

Give each edge the sum of the weights of the cuts that it crosses.
Write `d(A)` for the total of these lengths on an edge set `A`.
A witness is necessary only if `d(E) < 3αL`.
For each such family, find a set `B` with the two properties below.

- The complement `E ∖ B` is even, connected and spanning.
- The length satisfies `d(B) ≥ αL`.

If the test succeeds, each symmetric metric has a tour of cost at most two thirds of the total graph cost.

### Why the length test suffices

Allow one row of weight `1/3` on all edges and one indicator row for each eligible `B`.
The first row supplies the required length when `d(E) ≥ 3αL`.
For integer prices, use one cut copy for each unit of weight.
[Uncross the cuts](FreeUncross.lean) to get a laminar family with the same total weight.
This step cannot increase a length.
Thus one row reaches `αL` for the initial prices.

Integer prices suffice by approximation.
A strict failure for real prices would have a positive gap for the finite set of rows.
Scale the prices and round down to keep that gap.
[Finite duality](JointRankLaw.lean) gives one mixture of rows with mean edge vector `b` and minimum cut weight `α` or more.

Let `W` be the total graph cost in a specified metric.
If some eligible `B` costs one third of `W` or more, use its complement.
If no such set exists, `b` costs at most one third of `W`.
The [weighted cut bound](WeightedTourBudget.lean) gives a tour at a cost of at most two times the cost of `b`.

### A restriction on the cut weights

The minimum cut must have four or more edges.
Cuts with two or more vertices on each shore must have six or more edges.
Let `s` be the total weight of the cuts that isolate one vertex.
Then `d(E) ≥ 4s + 6(L − s)`.
Thus [each family that needs a witness](LaminarOmission.lean) satisfies

```text
s > (3/4 + 3/(2n)) L.
```

In a quartic graph, each eligible `B` is a set of vertex-disjoint cycles.
For example, if the graph has a Hamiltonian cycle, use its complement as `B`.
Then `d(B) ≥ 2s > αL`.
The construction for all such quartic graphs without a Hamiltonian cycle remains open.

### Why the restriction on the larger shores matters

This direct count gives a limit of the length test.
Join two triangles by three disjoint rails of thirteen double segments each.
Use a different triangle vertex for each rail end.
This is a [rail instance](RailHull.lean) with `n = 42` and a known four-thirds bound.
Give each of the 36 internal vertices a singleton price of one. Use a triangle vertex as the root.

Then `L = 36`, `d(E) = 144` and `α = 31/21`.
Thus `d(E) < 3αL`.
In each connected even complement, the segment counts have constant parity along each rail.
The cut around one triangle implies that one or more rails have even counts.
On that rail, two segments with count zero would disconnect the vertices between them.

Thus `B` can touch at most two internal vertices on that rail and at most 24 on the other two.
The degree of `B` at each vertex is at most two.
Thus `d(B) ≤ 52 < αL`.
This graph has four-edge cuts around internal rail intervals. The example does not apply to the six-edge condition on larger shores.

## One price test for all metrics

Color each edge red or blue. Each vertex must have even degree in each color.
One color can have degree zero or four at a vertex. Let `S` be the red set.
A connector set `H` must make each of `S ∪ H` and `Sᶜ ∪ H` connected.

The [price theorem](ComplementaryPrice.lean) applies to a finite connected graph with even degrees.
For each edge give a budget `b(e)`. These two tests are equivalent.

1. For each price vector `w ≥ 0`, some coloring and connector set satisfy `w(H) ≤ Σ_e b(e) w(e)`.
2. One distribution of colorings satisfies the joint partition inequalities below.

For a set `P` of edges, put

```
k(S,P) = number of components of S ∪ (E ∖ P), including isolated vertices
f(S,P) = k(S,P) + k(Sᶜ,P) − 2.
```

The inequalities are `E[f(S,P)] ≤ Σ_{e in P} b(e)` for all `P`.
The [joint rank theorem](JointRankLaw.lean) then gives a distribution of connectors.
The mean use of each edge in the two repairs together is at most its budget.
Delete redundant repair edges of the same color.

For fixed colors, the minimum price of `H` is the sum of two spanning tree costs.
Contract the red edges for the first tree and the blue edges for the second tree.
The trees use disjoint edge sets. Kruskal's rule gives the minimum price as a sum of terms
`(tᵢ − tᵢ₋₁) f(S,Pᵢ)` for the distinct positive prices in increasing order.
Here `t₀ = 0` and `Pᵢ = {e | w(e) ≥ tᵢ}`.
One coloring must cover all these levels for a given price vector.

Select a color with probability one half. Use its edges one time and its repair edges two times.
The resulting walk has even degrees and spans the graph.
The mean multiplicity on edge `e` is at most `1/2 + b(e)`.
At `b(e) = 1/6`, this gives `2/3` before shortcuts.
The [tour theorem](ColorTour.lean) gives one distribution of Hamiltonian tours for all symmetric metrics.

With `h` colors, the [same argument](ColorPartitionBudget.lean) gives mean load at most `(1 + 2 b(e))/h`.
Each vertex must have even degree in each color. The connector budget counts all colors together.
At degree `2h` the target budget is one sixth.

## Why the cycle space matters

The minimum price of a connected even walk has a rank formula.
A rank bound and total unimodularity alone do not give four thirds in this formula.
A family of bipartite incidence matrices gives ratios that tend to `3/2`.

### An exact price formula

Let `G` be a connected quartic graph with minimum cut four.
Use a nonnegative price `w(e)` for each edge copy. Write `W = w(E)`.
Use a binary matrix with a basis of the cycle space of `G` as its rows.
The row space consists of the incidence vectors of even edge sets.

For a set of columns `S`, let `r(S)` be its rank.
Let `c(G−S)` count all components. Count each isolated vertex.
Restriction to `S` has kernel the cycle space of `G−S`. Subtract the two dimensions to get

```
r(S) = |S| + 1 − c(G−S).
```

The columns of `F` are independent if and only if `G−F` is connected.
The all-ones vector belongs to the row space.
There are `2r(E)−2` columns.
Each set `S` of two or more columns satisfies `|S| ≤ 2r(S)−2`.
If `G−S` has two or more components, each component has a boundary of size four or more.
Count the edges of `S` at each end.

Select a row-space vector with support `P` and an independent set `F ⊆ P`.
The minimum price of a connected even spanning multigraph equals

```
W − max (2w(F) − w(P)).
```

Use one copy of each edge in `E−P` and two copies of each edge in `P−F`.
For the reverse implication, replace each positive multiplicity by one or two with the same parity.
Let `P` be the set of edges with even multiplicity. Let `F` be the set of edges with zero multiplicity.
The quartic degrees give the required parity, and connectivity gives independence.
Thus four thirds against the half-edge point `W/2` requires a saving of `W/3` or more.

### The sharp cut example

Replace the cycle matrix by a binary vertex-edge incidence matrix.
The supports of the row-space vectors are cuts. Independent edge sets are forests.
Use `s ≥ 2` terminals and two hubs. Connect each hub to all terminals.
For each ordered pair of different terminals add one middle vertex adjacent to the two terminals.
The two orders give two different middle vertices.

This simple bipartite graph has `s²+2` vertices, `2s²` edges and incidence rank `s²+1`.
The bipartition gives the all-ones word.
The incidence matrix is totally unimodular over the integers.

Multiply each row on one side by `−1`. In each square minor, expand on a column with at most one nonzero entry.
If each column has two entries, the sum of the rows is zero.

The same rank bounds hold.
An induced graph with `a` terminals, `h` hubs and `b` middle vertices contains at most `ah+2b` edges.
For `a ≥ 2` this is at most `2(a+h+b)−4`, since `h ≤ 2`.
For at most one terminal the graph is a forest. This gives the same bound on three or more vertices.

Apply the bound to each component of an arbitrary set of two or more edges.
A component with one edge contributes rank one. Two such components supply the required deficit of two.
At unit prices the maximum saving is

```
max {2|F| − |P| : P a cut, F a forest in P} = floor((s+1)²/2).
```

**Upper bound.** Color the terminals in two classes of sizes `a,b`, with `a+b=s`.
Let `t` be the number of middle vertices incident to the forest.
Write `d` for the number of cut edges at hubs.
Each of the `t` vertices contributes two cut edges unless its terminals have different colors.
There are `2ab` such ordered pairs. Thus `|P| ≥ 2t−2ab+d`.

Divide the terminals, hubs and these `t` middle vertices into two groups.
Each group contains the terminals of one color and the hubs and middle vertices of the other color.
Each forest edge stays in a group.
If the two groups are nonempty, `|F| ≤ s+t`.

Hubs of opposite colors give `d=s` and a saving of at most `2ab+s`.
Hubs of the same color as the first class give `d=2b` and a saving of at most `2a(b+1)`.
Each bound is at most `floor((s+1)²/2)`.
If one group is empty, then `ab=0`, `d=2s` and `|F| ≤ s+t+1`. The saving is at most two.

**Construction.** Set `a=floor((s+1)/2)`. Give the two hubs the color of the first class.

- Use a tree of `b+1` cut edges between the hubs and the second class.
- Select a terminal `r` in the first class. For each other member `i`, use the two edges at the middle vertex of `(r,i)`.
  Give that middle vertex the opposite color. These paths give a subdivided star.
- For each ordered pair in different classes, use its unique cut edge.
  At all remaining middle vertices use the common color of their terminals.

The forest has `b+1+2(a−1)+2ab` edges. The cut has `2b+2(a−1)+2ab` edges.
The saving is `2a(b+1)`, as required.
Lean proves [the upper bound](GraphicRankLimit.lean) and [the construction and sparsity bound](GraphicCut.lean).
The ratio against half the total price is `2−floor((s+1)²/2)/s²`.
It is more than four thirds for `s ≥ 7` and tends to three halves.

### A cut probability determines the limit

Let `J` be a finite simple graph with one or more edges.
Use its `s` vertices as terminals. Keep the two hubs.
For each edge of `J` use `k ≥ 1` middle vertices.
The same size and rank calculations apply with `k|E(J)|` middle vertices.

Let `α` be the largest possible minimum edge separation probability of a random cut of `J`.
Let `ρ` be the largest ratio in the price formula for nonnegative prices with positive sum. Then

```
2 − α − 2(s−1)/k ≤ ρ ≤ 2 − α.
```

For the upper bound, sample an optimal cut of the terminals.
Give the hubs opposite colors in random order.
Each middle vertex uses the color of a random endpoint with equal probabilities.
The resulting cut is a forest of two stars with more leaves.
Each edge occurs with probability `α/2` or more. Set `F` equal to the cut.

For the lower bound, finite minimax gives nonnegative prices on `J` of sum one with maximum cut price `α`.
For each edge of `J`, give its price to each edge at its `k` middle vertices.
Give hub edges price zero. The total price is `2k`.
Middle vertices between different colors can save at most `kα` in total.

A middle vertex between equal colors can give a positive saving only if its two edges belong to `F`.
These two-edge paths give a forest on the terminals after suppression.
At most `s−1` paths can occur. Their total saving is at most `2(s−1)`.
This proves the bounds.

### Why this example does not disprove the tour bound

Delete the hub columns. Contract one column at each middle vertex.
The remaining row supports are cuts of `J` with repetitions.
For the complete graph on `s ≥ 5` terminals, no cut distribution can separate each edge with probability `2/3` or more.
Each cut separates at most `floor(s²/4)` of the `s(s−1)/2` pairs.

A cycle matrix has a different property after each sequence of column deletions and contractions.
One distribution on the row space can use each nonzero column with probability `2/3` or more.

- To contract a column, set its coordinate to zero before projection. In the cycle space this deletes a graph edge.
- To delete a column, project without a constraint. In the graph this contracts a nonloop edge.
  Each even edge set after contraction lifts with a unique value of the deleted bit.
  This bit restores parity at the two ends. Projection at a loop removes the loop.
- Remove all bridges. Each bridge has zero in all vectors. The remaining graph is bridgeless.
  Let `T` be its odd-degree vertices. Each cut with an odd number of vertices of `T` has odd size.
  Its size is three or more.
- Thus one third on each edge satisfies the [join inequalities](TerminalJoin.lean).
  In a distribution of joins with these means, remove the edges of odd join multiplicity from the graph.
  Each remainder is even, and each edge remains with probability `2/3` or more.
  For parallel edges select a random copy with equal probabilities for each occurrence in the join.
  Include loops in each remainder.

The arguments about cycle spaces and the limit for general `J` are separate mathematical proofs.
The example rules out the rank and size hypotheses alone, even with a totally unimodular matrix.
The construction of a sufficiently large saving for all quartic cycle spaces remains open.

## Ordered tests of vertex pairs

A pair test can use the connections from all tests of lower rank.
The order is fixed before the sample is known. Each graph can have a different order.

Start with a connected set of vertex pairs. The graph need not have an edge between the two vertices of a pair.
Give each pair a natural number as its rank. Select a random set of edges.

- For each pair, use the sampled edges and all pairs of lower rank.
- Count one miss if the two vertices are in different components.
- Include all pairs of that rank in subsequent tests, also after a miss.

A miss is equivalent to a cut with two properties.
The cut contains no sampled edge. The pair has minimum rank across that cut.
Equal ranks are possible. One rank for all pairs gives the [test without contractions](ReliableRank.lean).

### From the tests to every partition

Let `t` be an upper bound on the miss probability of each pair.
[One bound](FirstPairs.lean) applies to every partition into `m` parts.
Contract the parts and keep the sampled edges. The mean number of components minus one is at most `(m−1)t`.

**Proof.** Connect the parts with a tree of pairs of minimum total rank.
Each cut of the parts has a pair of minimum rank in this tree.
If a tree has no such pair, one exchange decreases the total rank.

If no sampled edge crosses that cut, this tree pair counts as a miss.
Thus the missed pairs of the tree connect the components of the sample after contraction.
There are at most `m−1` tests in the tree. An expectation gives the result.

This proof uses one order for all samples. The tree in the proof can change with the partition.
No independence between tests is necessary.

## A rank bound without an order

Use a partition of the vertices into `m` parts. Contract each part.
For a sample `S`, let `r(S)` be the number of components after contraction minus one.
Include isolated parts. The [rank condition](FirstPairs.lean) is

```text
E[r(S)] ≤ t(m − 1)    for every partition.
```

The ordered tests imply this condition. The cost proofs below use only the condition.
In Lean, a label map specifies the parts. In each state, a second map has equal values on each part and on both ends of each sampled edge.
A different label for each component gives the maximum possible count.
The common refinement of all second maps gives the partition for the [repair theorem](JointRankLaw.lean).

### Cost for real subtour points

Let `x` be a real subtour point on `n ≥ 2` cities.
Use a distribution of even edge sets with mean undirected multiplicities `M`.
The two orders of a pair can supply two copies.
The isolated vertices count as components.

For each partition into `m ≥ 2` parts, the subtour constraints give a total weight of `m` or more between parts.
As `m−1 ≤ (1−1/n)m`, the connection budget `t(1−1/n)x` suffices.
Use each repair edge two times. The [tour theorem](FirstReal.lean) gives one distribution of tours for all symmetric metrics, with

```
mean cost ≤ c·M + 2t(1−1/n)c·x.
```

At `t = 1/6` and `M = x`, the factor is `4/3 − 1/(3n)`.
At a metric optimum, it suffices that `M` uses the support of `x` and has weight at most two on each tight cut.
The [price theorem](TightPooled.lean) then gives `c·M ≤ c·x`.
The same tour distribution works for all symmetric metrics that have this optimum.

### Partitions into even colors

Use a multigraph with a minimum cut size of `2d` or more, where `d ≥ 1`.
In each sample, partition the edges into `d` even sets.
For each partition, sum the ranks of all colors. The mean of the sum must be at most `d(m−1)/6`.

Select a uniform color. Its mean multiplicity is `1/d` on each edge.
The [graph theorem](FirstGraph.lean) gives the factor `4/3 − 1/(3n)` against this vector for all symmetric metrics.
For two colors, the limit on their mean total rank is `(m−1)/3`.

For two colors, the [rank bound requires a minimum cut of four](FirstGraph.lean).
On a smaller cut, at most one color can cross in each sample because both counts are even.
The other color has rank one on the partition into two shores. This exceeds the limit of one third.

A construction of such laws on all quartic graphs of minimum cut four remains open.

## A matrix test for the rank bound

Use `i` for the sample index. Use a real matrix `A` with `d` rows and one column for each set.
Give each vertex a real label `fᵢ` for each sample. Each edge of sample `i` must have equal labels in `fᵢ` at its ends.
The [matrix test](LabelMatrix.lean) is the implication

```text
If each sum ∑ᵢ Aⱼᵢ fᵢ is constant on the vertices, each fᵢ is constant.
```

This is a linear system. Set one label in each sample to zero at the same vertex.
The test asks if the kernel is zero.

**Rank bound.** Contract a partition into `m` parts. Use equal labels in each part.
In each sample, the component of the specified vertex has label zero. Each other component has one free label.

The matrix sends these labels to `d` functions on the parts. Each function vanishes on the specified part.
The [dimension inequality](LabelRank.lean) gives

```text
∑ᵢ (number of components in sample i after contraction − 1) ≤ d(m − 1).
```

If each sample has weight at most `w`, the rank limit is `t = dw`.
The same matrix works for all partitions.

**Comparison with an order.** Let `d` be a limit on the number of misses in each ordered pair test.
Use a Vandermonde matrix with `d` rows. At a pair of minimum rank, only the missed samples can have different labels at the ends.
The columns for these samples are linearly independent. Thus all differences vanish.

Induction on the pair rank gives the matrix test. Equal ranks are possible.

### Six colors on two finite planes

For each prime `p ≥ 7`, use two copies of the plane `𝔽ₚ²`.
Connect each point in the first copy to its four translates in the second copy.
Use translations by `(a,a²)` for `a = 0,1,2,4`.
The [graph](SlopeGraph.lean) has `2p²` vertices.

Use the three divisions of the four translations into pairs, with equal probabilities.
Each division gives two complementary colors. Each color has degree two at each vertex.
Two different edges at a vertex have different colors with probability `2/3`.

For translations `a,b`, components on the first plane are lines of slope `a+b`.
The six slopes are distinct. A sum of six component labels can be constant only if all six labels are constant.
To see this, sum along each line of one slope. Each other slope contributes the same total on all these lines.

Thus the one-row matrix of ones passes. Each column has weight `1/3` before the fair choice of a color.

**Strict difference.** The [proof](SlopeLaw.lean) gives the rank bound and all the marks for the same distribution.
For each pair of different vertices, three or more colors put the vertices in different components.
Thus the first test of such a pair misses three or more colors.
The ordered test permits at most one. This excludes all orders for these three divisions.

The argument applies only to the specified distribution on this graph.

## The dual test with prices on partitions

For a partition `P` into `k(P)` parts, identify the vertices in each part.
For one color, the [defect](DefectPrice.lean) is the number of components after this identification minus one.
Include isolated parts in the count. Write `D(x,P)` for the sum of the two defects in a division `x` into colors.

These statements are equivalent for a finite graph with a nonempty vertex set.

- A distribution on divisions with red degree even at each vertex has `E D(x,P) ≤ (k(P) − 1)/3` for each partition.
- For each nonnegative price function `w` on partitions, one division with red degree even at each vertex satisfies

```
∑ P, w(P) D(x,P) ≤ ∑ P, w(P) (k(P) − 1)/3.
```

On a four-regular graph the two colors then have even degrees.
The [finite alternative](JointRankLaw.lean) permits a different division for each price function.
The theorem uses vertex maps to specify partitions. Maps with the same fibers have the same defect.
The test includes mixtures of prices on different partitions.

## Prices on vertices

Let the minimum cut of a graph have `2d` or more edges. This includes cuts with a singleton side.
For each set of nonnegative vertex prices, divide the edges into `d` even subgraphs.
Specify one component of each subgraph. Charge the price of a vertex for each specified component that does not contain it.

If the total charge is at most `d/6` times the total vertex price, the [price test](VertexPrice.lean) gives four thirds.
The reference vector gives weight `1/d` to each edge copy.
The division can change with the prices. The resulting distribution of tours works for all symmetric metrics.

**Two colors.** For `d = 2`, it suffices to find a red component and a blue component that together cover all vertices.
Their intersection must have two thirds or more of the total vertex price.
For example, two closed trails that divide the edge set can supply these components.
The price of each vertex on only one trail contributes one time to the charge.

**No common root is necessary.** The [finite alternative](JointRankLaw.lean) gives one distribution with mean charge count at most `d/6` at each vertex.
For a partition into `k ≥ 2` parts, the [mean total defect](ExceptRank.lean) is at most `kd/6`.
The [cut count](FirstGraph.lean) gives `kd` or more edges across the partition.
The budget of one sixth on each edge thus suffices for the [tour theorem](ColorTour.lean).

For two colors this argument uses `k/3`, with no claim of the stronger rank limit `(k − 1)/3`.
The proof does not give a division for all prices on all four-regular graphs of minimum cut four.
A [test for real subtour points](MetricBounds.md#a-component-with-a-price-for-each-omitted-city) also uses edge prices.

## Two colors from an Euler circuit

Use one Euler circuit of a loopless four-regular multigraph.
Each vertex has two positions in the cyclic word.
The graph `Q` has an edge `uv` if the four positions have cyclic order `uvuv`.

Select a nonempty vertex set `D`.
Change color at each position of a vertex in `D` only.
The [color rule](EulerColumns.lean) gives an even degree in each color at each vertex.
An even division has zero or two changes at each vertex.
The rule and color interchange thus give all even divisions.

The [metric test](CheaperColor.md) also includes the empty change set.
It takes the minimum of the two color costs after the addition of doubled connectors.
The test prescribes a change probability of two thirds at each vertex.
[Independence](ProofAttempts.md#independent-changes-on-one-euler-circuit) can violate the bound.

**Common vertices.** A vertex of `D` has edges of the two colors.
For `v ∉ D`, the colors at the two positions differ if and only if `|N_Q(v) ∩ D|` is odd.
Thus the common set is `reach(D) = D ∪ {v | |N_Q(v) ∩ D| is odd}`.

**Connectivity.** Give each vertex a bit `f(v)`. Use the [binary equations](EulerParts.lean)

```
∑_{u ∈ D ∩ N_Q(v)} (f(u) − f(v)) = 0     for each v, modulo two.
```

Each color connects all its vertices if and only if these equations force a constant value on `D`.
The rows in `D` give the binary Laplacian of the induced graph.
For `v ∉ D`, a row with an odd number of terms gives the value of `f(v)`.
A row with an even number of terms can give one more constraint on the bits in `D`.

**Proof.** Use the color `x(p)` of the edge into position `p`.
Let `y` change by `f(v)` at each position of `v ∈ D` and by zero at all other positions.
For color `b`, the equations give equal values of `y − (x − b) f(v)` at the two positions of `v`.

These values also agree across each edge of color `b`.
The difference of the two vertex labels is `f(v)`. Thus connectivity gives a constant value on `D`.

For the other direction, use a bit label `f` constant across each edge of color `b`.
Then `y = (1 + x − b) f` has the specified changes.
The differences between positions of each vertex give the equations above.
Subtract the constant on `D` from the label. Then `y` has zero changes and is zero at each vertex of `D`.
Thus the label is zero at each vertex of color `b`.

**Tour bound.** Let the minimum cut have four or more edges.
For each nonnegative vertex price function, select a set `D` that passes the connectivity test.

If `reach(D)` has two thirds or more of the total price, the [two components](EulerTours.lean) give the vertex price test.

The theorem `half_tours` gives the conditional result for half-integral subtour points with [one Euler circuit](SingleRotation.lean).

### A limit of the two-component test

The proof of this example is only on this page.
Use three blocks. Each block has one vertex `x`, a list `Y` of three vertices and a list `Z` of four vertices.
Use one more vertex `r` and the cyclic word

```
r Y₁ Y₂ Y₃ r B₃ B₂ B₁
Bᵢ = xᵢ reverse(Yᵢ) Zᵢ xᵢ reverse(Zᵢ).
```

Consecutive letters give the edges. The graph has parallel edges and proper cuts of size four.
In `Q` each vertex of `Yᵢ` has neighbors `r,xᵢ`, and each vertex of `Zᵢ` has only neighbor `xᵢ`.
There are no other edges of `Q`.

A cut of size two would put the two shores on disjoint intervals of the word.
That would disconnect `Q`. All cuts have even size. Thus the minimum cut is four.

Give `r` price one. In each block give `x` price zero, each member of `Y` price three and each member of `Z` price two.
The total price is 52. The maximum common price for two connected colors is 34, below the target of 34⅔.

* If `r ∉ D`, a bit constant on each block satisfies all equations for `v ≠ r`.
  The row at `r` gives at most one constraint. Thus at most two blocks can meet `D`.
  If two blocks meet `D`, this row must give a constraint on their bits.
  Its sum of coefficients on `D` must then be even. Thus `r ∉ reach(D)`.
  The common price is at most `2 × 17`.
* If `r ∈ D`, each block loses six or more units of price.
  For `x ∈ D`, at most one member of `Y` can be in `D`.
  The indicator of two such members would solve the equations with different values on `D`.
  The other members have two neighbors in `D` and give no common price.
  For `x ∉ D`, the same argument applies to two members of `Z`. The other members have no neighbors in `D`.
* Equality holds for `D` with `r`, all three vertices `x` and one member of each list `Y`.
  The equations at each `x` and its selected neighbor force equal values on `D`.

**An obstruction with only two prices.** Increase the size of each list `Y` to four. Give the three vertices `x` price zero and all other vertices price one.
The same chord graph argument applies. The total price is 25.

* If `r ∉ D` and only one block meets `D`, the price of `reach(D)` is at most nine.
* If `r ∉ D` and two blocks meet `D`, the price on `reach(D)` is at most 16 and `r` gives zero.
* If `r ∈ D`, each block loses three or more of its eight units.

The previous choice of `D` attains 16, below `50/3`. The graph has nontrivial cuts of size four.

Let two specified components cover all vertices.
Each other component with edges has all its vertices in the opposite specified component.
Give its edges to that color. The degrees stay even and the common vertices of the specified components stay the same.
Thus more components cannot remove this obstruction to the two-component test.

The general rank bound and the four-thirds conjecture remain open.
The example does not apply to simple four-vertex-connected graphs with six or more edges in each nontrivial cut.

## Three even divisions from one Euler circuit

Let `G` be a connected four-regular multigraph on `n ≥ 2` vertices.
Use the chord graph `Q` of an Euler circuit as above.
If `Q` is connected and has maximum degree at most four, one distribution of tours satisfies

```
mean cost ≤ (4/3 − 1/(3n)) × (half the sum of all edge costs in G).
```

The distribution works for all symmetric metrics. Count each parallel edge.
The degree hypothesis applies to `Q`. The conclusion has no hypothesis on a shortest cycle, a matching or the prices.
For a half-integral subtour point, use the graph with `2x(e)` copies of each edge.

**More general hypothesis.** The [construction](ChordGrowth.lean) can start with one vertex.
Add a vertex with a neighbor that has at most three neighbors in the current graph.
The other neighbors of the new vertex can have high degree.
Local complementation is also permitted. This operation changes adjacency between each pair of distinct neighbors of a selected vertex.

The theorem applies if these operations give `Q`.
For a connected graph of maximum degree four, select an edge from the current set to its complement.
The endpoint in the set has at most three neighbors in the set. This gives the next addition.

### The rank test in a field with four elements

Let `A` be the adjacency matrix of `Q`. Use the field with four elements.
Find coefficients `b(u)`, possibly zero, such that only constant labels `f` satisfy the [equations](ChordRows.lean)

```
B_b f(v) = ∑_u A(v,u) b(u) (f(u) − f(v)) = 0    for all v.
```

**Addition.** Keep one or more coefficients nonzero. Give a new vertex `v` coefficient zero.
The previous rows stay the same. If `∑_u A(v,u)b(u) ≠ 0`, the new label must equal the common label.
If the sum is zero, change the coefficient of a neighbor `u` with at most three previous neighbors.

If the sum is zero, some vertex other than `u` has nonzero coefficient.
The identity `∑_i b(i) B_b f(i) = 0` shows that each row with nonzero coefficient is redundant.
After removal of such a row, the remaining rows are independent.
Thus the row at `u` cannot be zero. Some neighbor `r` of `u` has nonzero coefficient.

Replace row `r` by the label at `r`. This gives an invertible matrix `D`.
A change of size `a` at `u` gives `D + a H`, where `H` has at most two nonzero rows.
For a nonzero `a` that gives a singular matrix, `−1/a` is an eigenvalue of `H D⁻¹`.

The image of `H D⁻¹` has dimension at most two. Thus one or more of the three nonzero choices keep the matrix invertible.
This choice also gives a nonzero sum for the new vertex.

**Local complementation.** Let `s` be the adjacency column at `v`, with entry zero at `v`.
Add `s sᵀ` to `A`. Ignore the diagonal.

Subtract `sᵀ b` from `b(v)`.
The new row at `i` is the previous row plus `s(i)` times the row at `v`. The kernel stays the same.

### From the coefficients to tours

Change an edge label `p` by `b(v)` at each of the two visits to vertex `v` on the Euler circuit.
Write `p = x + ω y` with `ω² = 1 + ω` and binary coordinates.
Each of `x, y, x + y` divides the edges into two even subgraphs.

The [edge equations](ChordFlows.lean) `Δh = p Δf` force constant vertex labels `f,h`.
In fact, on the circuit the change in `p f − h` at a visit to `v` is `b(v)f(v)`.
Compare the two visits to each vertex. The differences give the equations `B_b f = 0`.

For each bit `sᵢ` of the three divisions, give each component of each color a binary label.
Let `fᵢ` be the sum of the two labels at each vertex. Let `dᵢ` be its label in color zero.
Then `Δdᵢ = sᵢ Δfᵢ`.
If `f₀ + f₁ + f₂` is constant, set

```
f = f₀ + ω f₁,      h = (d₀ + d₁) + ω (d₀ + d₂).
```

These labels satisfy `Δh = p Δf`. Thus all six initial labels are constant.
For a partition into `m` parts, use labels constant on each part.
The [dimension bound](LabelRank.lean) gives a sum of at most `m − 1` for the six component counts minus one each.
The [three divisions](FlowRank.lean) with equal probabilities give the required mean bound `(m − 1)/3`.
Each color can have more than one component.

The Lean theorem is [`Buildable.tours`](ChordFlows.lean).
The proof does not supply this construction for arbitrary four-regular graphs of minimum cut four.

## Two tests on the components of one division

Use a finite even graph with `n ≥ 2` vertices.
Use binary arithmetic. A flow is a set of edges with even degree at each vertex.
Let `x,y` be the bits of two flows. Color each edge by `x`.
Write `Δf` for the difference of the vertex labels at the ends of an edge.

For each color `a`, test this system of linear equations in three vertex labels.

```
Δu = 0          on color a
Δt = y Δu       on color 1 + a
Δd = y Δt       on color a
```

The condition is that **only constant initial labels** `u` satisfy the system for each choice of `a`.
Each color can have many components.
The [tour theorem](TwoTransfers.lean) give one tour distribution for all symmetric metrics.
Its expected cost is at most `4/3 − 1/(3n)` times the cost of half a copy of each edge.
In a four-regular graph with minimum cut four, these half weights are a subtour point.

### Why two transfers suffice

Use the [independence test](FlowRank.lean) with the three flows `x, y, x+y`.
Let `f₀,f₁,f₂` have constant sum and take labels with

```
Δd₀ = x Δf₀,    Δd₁ = y Δf₁,    Δd₂ = (x+y) Δf₂.
```

Put `f=f₀, r=d₀, q=f₂, h=d₁+d₂, d=d₁`. Then

```
Δr = x Δf,    Δh = x Δq + y Δf,    Δd = y (Δf + Δq).
```

For each color use `u=r+a f` and `t=h+(1+a)q`. These labels satisfy the system because `y²=y`.
Thus `r` and `r+f` are constant. This gives constant `f₀` and `Δf₁=Δf₂`.

Use the same three equations with `f=f₁, r=d₁+d₂, q=0, h=d=d₁`.
This gives constant `f₁` and then constant `f₂`.
Thus the three flows have independent label spaces modulo constants.
The test also implies connectivity. A label constant along each edge satisfies the system with `t=d=0`.

### The second flow from marks

Select a subset of vertices as marks. Each component of each color must contain an even number of marks.
The [boundary lemma](BinaryAvoidance.lean) gives an edge set in each color with the marks as its set of odd vertices.
Their union gives a flow `y`.

For each component of the opposite color, sum `Δt=y Δu` on its edges.
The left side is zero. The right side is the sum of `u` at the marks of that component.
The same argument for `Δd=y Δt` gives zero sum of `t` on the marks of each initial component.
The [mark tests](MarkedTransfers.lean) can use the first constraint alone or the two constraints together.

In a matrix `M`, use one row for each component of color zero.
Use one column for each component of color one.
Each entry is the parity of the marks in the intersection.
If `M` and its transpose have only constants in their kernels, the first constraint suffices for the two colors.

All row and column sums vanish. Thus the equivalent test is a square matrix of order `r` and rank `r−1`.

The theorem `DetectsMarks.tours` needs only the first flow and these marks.
For unequal component counts, the last equation can imply constant labels.

### An example with unequal numbers of cycles

This family and the checks of its hypotheses are on this page only.
Let `r ≥ 13` and `k ≥ 0`. Make a bipartite multigraph with `r` rows and `r+k` columns. Start the indices at zero.

* Use one copy of each cell in the first four rows or first four columns.
* Use one copy of each cell `(i,i)` for `4 ≤ i < r`.
* Add a second copy of `(0,j)` for each column `j ≥ r`.

Each cell copy is a city. Connect the cities in each row in a cycle of color zero.
Connect those in each column in a cycle of color one.
For `1 ≤ i < r`, mark `(i,0), (i,i), (0,i)`. Mark `(0,0)` if `r−1` is odd.

Give a mark to each copy in row zero of a column `j ≥ r`.
Each of these cycles has an even number of marks.

In row zero, put the columns with index `j ≥ r` in increasing order immediately before cell `(0,1)`.
Put their other copies in decreasing order immediately after that cell. Keep all other orders arbitrary.
Copies of one cell are not consecutive in the row. Thus the quartic graph is simple.

**The tests.** For `k=0`, rows one to `r−1` force all column labels to agree with the label of column zero.
Columns one to `r−1` force the same equalities for the row labels. This proves the matrix test.

The incidence graph has no Hamiltonian cycle.
Removal of the first four rows and first four columns leaves `r−4 > 8` disjoint pairs. For a Hamiltonian cycle, eight deletions would give at most eight components.

For `k>0`, the first `r` columns force constant row labels as before.
Start with labels on the columns. The rows other than row zero force all initial `r` column labels to agree.

On row zero, the changes of `y` occur only at the marks, one change at each mark.
The value `t + y u` with the incoming bit changes by `u` at a mark and stays fixed elsewhere.
This follows from the first transfer across each edge.

For a column `j ≥ r`, write `uⱼ` for its label.
The sum of the two values of `t` at its marks equals the sum of `u+uⱼ` on the marks strictly between them.
Indeed, each change of the bit adds one copy of `uⱼ` to the difference between the two incoming terms.
Each other column of index `≥ r` has two or zero marks in this interval.
Only column one contributes. The sum is `u₁+uⱼ`.

The last equation gives zero sum, since each of these columns has only those two marks. Thus all column labels agree, with no bound on `k`.

**Connectivity.** Delete at most three cities. At most one row or column loses two or more cities.
If there is such a cycle, omit it. The other cycles remain connected after the deletions.

The incidence graph then lacks at most three edges, or one node and one edge.
The complete bipartite core on four rows and four columns stays connected in the two cases.
Each other node retains a core neighbor. Each remaining city lies on a retained cycle. This gives four-vertex connectivity.

A cut of size at most four can split at most two cycles.
All unsplit cycles lie on one side because their incidence graph remains connected after removal of at most two nodes.
The other side lies in one cell at the intersection of a split row and a split column.
Two copies there would give four or more row edges and two column edges in the cut.
Thus each nontrivial cut has six or more edges.

The examples use a specified division. A construction for all four-regular graphs with these two connectivity properties remains open.

## Edge partitions into circuits with marked visits

The [circuit theorem](MarkedCircuits.lean) gives the same tour bound `4/3 − 1/(3n)` with a different input.
Use a partition of the edges of a four-regular multigraph into closed trails.
The circuits have no length limit. A vertex has two visits, possibly in the same circuit.

### Input

Give each vertex a value `s(v)` in the field with four elements.
A nonzero value marks each of its two visits.
Use the following conditions.

* Each circuit has a mark. The sum of the values at its visits is zero.
* Connect the marked vertices on each circuit that has at most three marked visits.
  These connections must connect all marked vertices.
* Give the edges initial values `p` with change `s(v)` at each visit to `v`.
  Use two distinct possible offsets on each circuit with three marked visits. Use one fixed offset on each other circuit.
  An offset adds the same value to all edges of the circuit.
* At each unmarked vertex, the two visits must have different incoming values for all permitted choices of offsets.

The zero sum permits the initial edge values by addition along each circuit.
A circuit with two marks has two equal nonzero values at the marks.
A circuit with three marks uses the three distinct nonzero values.
A circuit with more marks can supply edges of the graph, but it supplies no connections in the second condition.

### Why the offset choices work together

Let `aᵢ` be the offset on circuit `i`. Use the edge equation `Δh = (p + aᵢ) Δf`.
Write `Sᵢ(f)` for the sum of `s(v) f(v)` at all visits on this circuit.
For a second choice `b` and solution `g,k`, the [two identities](CircuitOffsets.lean) are

```
Sᵢ(f) = 0,      ∑ᵢ (aᵢ − bᵢ) Sᵢ(fg) = 0.
```

At a visit with incoming edge value `p`, the quantity `(p + aᵢ) f − h` changes by `s(v) f(v)`.
Its total change gives the first identity.
For the second identity, sum the changes of the product of the two quantities.
All terms that depend only on the vertex occur two times and cancel in characteristic two.

On a circuit with two marked visits, the first identity gives equal labels there.
On a circuit with three marked visits, write their weights as `u,v,w` and their labels as `f₁,f₂,f₃`.
Elimination of the third label gives

```
Sᵢ(fg) = −(uv/w) (f₁ − f₂) (g₁ − g₂).
```

This product is nonzero if and only if each solution has unequal labels at the first two marks.

**Selection.** Consider one circuit with two permitted offsets.
Consider solutions with equal labels on the marks of each other circuit with two available choices.
At most one of the two offsets can give unequal labels on the selected circuit.
Two such solutions would give one nonzero term in the second identity. All fixed offsets have difference zero.

Select a value that excludes this event. Apply induction to the other circuits.
Their equal labels force equal labels on the selected circuit.
This argument selects one vector for all solutions of the edge equations.

**Conclusion.** All marked vertices have one common label `f₀`.
Thus `(p + aᵢ)(f − f₀) − h` is constant on each circuit.
The connections at the marks give the same constant for all circuits.

The two distinct incoming values at each unmarked vertex force `f = f₀` there.
Thus `h` is also constant. The [binary flows](ChordFlows.lean) give the tour distribution.

### An example with long circuits

Use two spanning 2-factors that partition the edges.
Make a bipartite multigraph with their cycles as vertices.
Each city connects the two cycles at that city.
Let this multigraph have a Hamiltonian cycle. Give a mark to the cities that correspond to its edges.

Use change one at each mark. On each cycle of the first factor, use the two values `0,1` on the arcs between marks.
Use `ω,1 + ω` on the second factor. The two sets are disjoint.
Each circuit has two marked visits, and the Hamiltonian cycle connects the marks.
This verifies the input conditions by hand.

### Limit of the field equations

This argument is on this page only.
Use a connected simple cubic graph with no proper edge coloring in three colors. The graph must stay connected after deletion of each single vertex.
Replace each vertex by a triangle, with one corner for each incident edge.
Replace each edge by a path of three double segments between its two corners.

The new graph is four-regular. All cuts have even size.
A cut of size two would split one triangle or one double segment.
The first option contradicts connectivity after vertex deletion. The second requires a bridge in the cubic graph.

Suppose the field equations give only constant solutions.
The four incident edge labels at each vertex sum to zero.
Thus the sum on a double segment stays constant along the path.
At each triangle the three path sums add to zero.

If all path sums are nonzero, they give a proper edge coloring in three colors.
Thus one path has sum zero, with equal labels on the two copies of each segment.
Use labels `f,h` that vanish outside its two internal vertices.
The three segments give only three homogeneous equations in four unknowns.
A nonzero solution contradicts the hypothesis.

This example has nontrivial cuts of size four.
The obstruction applies to the field equations. The general rank bound remains open.

## Successive choices of circuit offsets

[Successive restriction of linear forms](CircuitElimination.lean) gives the same tour bound `4/3 − 1/(3n)`.
One scalar can change the values on two or more circuits.
A circuit with four or more marks can give equal labels.
Each choice can change the set of permitted values for the next choice.

### How to check a sequence

Use the circuit partition, changes `s`, and initial values `p` from the preceding section.
Each circuit must have one or more marks.
Start with all legal offsets `a`. At an unmarked vertex, the two incoming values after the offsets must differ.

Use the [space](CircuitTests.lean) of pairs `x = (f,u)`.
Here `f` gives labels to vertices and `u` gives labels to visits.
If `R` gives the next visit and `e` is a visit at vertex `v`, require

```
u(R e) − u(e) = s(v) f(v).
```

Use `P` for this space. Select a vector `z` with one field value for each circuit.
At each vertex let `i,j` be the circuits of its two visits. For `x = (f,u)` and `y = (g,w)`, use

```
d(v) = s(v) (z(i) + z(j)),
B(x,y) = ∑ᵥ d(v) f(v) g(v).
```

1. Calculate the radical `Q` of `B` on `P`. It is the set of vectors `x` in `P` with `B(x,y) = 0` for all `y` in `P`.
2. Set `r = dim P − dim Q`. Keep an offset `a` if more than `r` scalars `t` give legal offsets `a + tz`.
   For an alternating form `B` on `P`, more than `r/2` scalars suffice.
3. Use `Q` as the new space and the offsets that remain as the new legal set. Repeat with a different direction.

Stop when each vector in the space has constant `f` on the marked vertices.
The legal set must stay nonempty. The proof selects actual offsets from the last restriction to the first.
The condition has no tour or cost variable.

### How many choices suffice

Let `m` count the vertices with `d(v) ≠ 0`. For example, a shift of one group of circuits counts only marks across its boundary.
The [rank estimate](OffsetRank.lean) is `r ≤ max(0, m − 2)`.
The sum of `d(v)` is zero. Each `f` satisfies `∑ᵥ d(v) f(v) = 0` by the equation for `u`.
Thus one can subtract a common label and recover one more label by the equation.

If all nonzero values of `d` agree, the square of the equation gives `B(x,x) = 0`.

| Number of legal scalars | Maximum sufficient count of affected marks for arbitrary changes | With equal nonzero changes |
| --- | ---: | ---: |
| 1 | 2 | 2 |
| 2 | 3 | 4 |
| 3 | 4 | 6 |
| 4 | 5 | 8 |

These are sufficient counts. The rank test can accept larger sets.

### Proof of the choice rule

Write `L(e)` for the incoming value at visit `e` after the offsets.
Use the form

```
A(x,y) = ∑ₑ (L(e) f(v) − u(e)) s(v) g(v).
```

The form is symmetric on the initial space. Sum the changes of `u w` around each circuit.
The remaining product of the two changes occurs two times at each vertex and vanishes in characteristic two.
A change by `tz` replaces `A` by `A + tB`.

If `f` is constant on the marks, then `A(x,y) = 0` for all `y`.
In the formula for `A`, replace `f` by its common value.
The first factor is then constant on each circuit. The second factor sums to zero there.

Use induction. On `Q`, each vector in the kernel of the restricted form has constant labels on the marks.

For each scalar that fails on `P`, select a vector `xₜ` in the kernel of `A + tB` that violates the conclusion.
The functionals `B(xₜ,·)` on `P` are nonzero and [linearly independent](OffsetPencil.lean).

To see this, restrict `x` to the space with `A(x,Q) = 0`.
On this space the map `B(x,·) ↦ −A(x,·)` gives a unique output for each input.
In fact, zero input gives `x ∈ Q`, then constant labels on the marks, then zero output.
Extend the map linearly. The functionals for distinct bad scalars are eigenvectors for distinct eigenvalues.
There are at most `r` of them.

Symmetry gives `B(xₜ,xᵤ) = 0` for distinct scalars.
For alternating `B`, this holds also at equal scalars.
The vectors are independent modulo the radical and orthogonal to their span. Thus the span has dimension at most `r/2` modulo the radical.

A solution of the edge equations gives `u(e) = L(e) f(v) − h(v)`.
This gives a vector in the kernel of `A` because each vertex occurs two times.
The label `f` is constant on the marks.
A label constant on each circuit's marks also survives each restriction. Thus the circuits agree at the marks.
The two incoming values at each unmarked vertex then give constant labels everywhere.

The sequence must give constant labels at the marks.
The existence of such a sequence for all simple four-regular graphs with nontrivial cut size six or more remains open.

## Expected components from cuts to a root

Let `H` be a finite multigraph with even degrees. Loops and parallel edges are permitted.
Let `X` have the uniform distribution on the edge sets with even degree at each vertex.
The component count `c(X)` includes isolated vertices.

Select a root `r` and a nonnegative integer `k(v)` for each vertex.
Each cut between `v` and `r` must have `2k(v)` or more edges.
The [root theorem](RootCycleBound.lean) gives

```text
E[c(X) − 1] ≤ ∑_{v ≠ r} 2^(−k(v)).
```

At minimum cut `2k` the upper bound is `(n − 1)/2ᵏ`.
The levels can differ between vertices.

### Removal of a vertex

Select an active vertex `v ≠ r` of minimum level `m`. An active vertex has a nonloop edge.
Set the level at `v` to zero. Its degree without loops is `2d`.
[Replace a pair of edges](EvenPairing.lean) at `v` by one edge between the other ends and one loop at `v`.
Give the new edge between the other ends a mark.

Continue until the vertex is isolated.

At each step, [some pair](RootCutLevels.lean) preserves the other cut requirements.
For a first edge, use the tight sets that contain its other end and exclude `v`.
The union of two such sets is tight. The edge from their intersection to the exterior gives a strict inequality for the two differences.

A maximal such set cannot contain all other ends. If it did, the set with `v` would have the same demand and a smaller cut.
Thus some second edge has its other end in none of these sets.

### The component count

At each step count only components that avoid `v` and all active marked edges.
[The new uniform flow](EqualFlow.lean) induces the initial uniform flow conditional on equality of the two values.
The new loop supplies one free bit.

Select a component that qualifies for the count.
If some flow with this component has unequal values, set its values on the component to zero.
Add this fixed flow to each such unequal flow. This gives a distinct flow with equal values.

The component and its eligibility stay the same. Thus the equality condition cannot decrease its probability.
The [mean count](CleanComponents.lean) cannot decrease after the replacement.

The initial count is `c(X) − 1`. The end count omits the isolated vertex and each component with an active mark.
Thus it is at most `c(X') − 2` for the new graph unless all marks are inactive.

### Cost of the exceptional event

Suppose `m ≥ 1`. Each nonempty cut has `2m` or more edges.
Delete the nonloop edges at `v`. Each fragment of its initial component other than `{v}` uses `2m` or more of the deleted edges.
There are at most `d/m ≤ d − m + 1` such fragments.
Thus the [binary flow count](BinaryAvoidance.lean) bounds the initial probability of no active nonloop edge at `v` by `2^(1−d−m)`.

Let the event require inactive marks and inactive nonloop edges at `v`.
Its probability can increase by a factor of at most two per pair.
Parity forces the last two values to agree. The resulting probability is at most `2^(−m)`.
For `m = 0` the same bound follows from probability at most one.
Induction gives the sum for all nonroot vertices.

## Two distributions on the same graph

[Uniform even subgraphs and marked pairs](CycleMixtures/README.md) share a repair allowance at every price level.
Use the [minimum cut to the heaviest free component](CycleMixtures/Levels.lean) to charge both distributions.
One marked pair of long factors gives a [strict margin](CycleMixtures/Lengths.lean) at length 25 under the small cut bounds.
A [fixed pair of short cycles](CycleMixtures/README.md#why-the-pair-matters) can exceed the vertex allowance on the same graph as a successful pair.

The [six-factor proof](FactorSwaps/SixFactors.md) uses a uniform proper coloring and counts the components of all six factors together.
It gives [one allowance](FactorSwaps/SixPrice.lean) for each set of free edges.
For bipartite quartic graphs the [tour bound](FactorSwaps/SixTours.lean) uses only the small side limits at widths four, six and eight.

## A uniform even edge set at minimum cut six

Let `H` be a finite multigraph on `n ≥ 1` vertices.
Each nonempty proper cut has an even size of six or more.
Select `X` with the uniform distribution on the edge sets with even degree at each vertex.
Count each isolated vertex as a component of `(V,X)`.
The [root bound](RootCycleBound.lean) gives `(n − 1)/8` for the mean excess.
An independent [proof by contraction and edge probabilities](UniformCycleBound.lean) gives the weaker estimate

```text
E[c(X) − 1] ≤ (n − 1)/6.
```

The graph can have parallel edges, loops and cuts of size six.
The proof uses the same distribution for all cuts.

### Consequence for the quartic partition test

Let `G` be connected with even degrees. Each cut with two or more vertices on each side must have six or more edges.
Let `P` be the priced edges and `D = E ∖ P` the free edges.
Each vertex must have a free edge to a different vertex.

Contract the `m` components of `D`. On each side of a proper cut in the quotient there are two or more vertices of `G`.
The [contraction proof](FreeComponents.lean) gives the probability that a specified set of nonloop edges in the quotient has no active edge.
These probabilities determine the distribution on nonloop edges. Thus the root bound applies to the quotient.
Complementation preserves the uniform distribution.
Thus the [two colors](CoveredParity.lean) satisfy

```text
E[c(X ∪ D) + c((E ∖ X) ∪ D) − 2] ≤ (m − 1)/4.
```

For `m ≥ 2`, the cuts of the parts use `6m` or more edge ends. Thus `3(m − 1) ≤ |P|`, also for `m = 1`.
Each edge has probability one half in `X`.
The [parity test](ParityBudget.lean) permits a different label map for each state. Its left side is at most

```text
|P|/2 + 2(m − 1)/8 ≤ 7|P|/12 < 2|P|/3    for |P| > 0.
```

The condition on the free edges matters. A singleton in a quartic graph can give a cut of size four in the quotient.
This estimate alone does not give the four-thirds bound for all quartic graphs.

### A test that permits singleton parts

Let `G` be a connected quartic graph. Each cut with two or more vertices on each side has size six or more.
Let `D = E ∖ P` have `s` singleton components and `b` larger components.
In the quotient, [use a larger part as the root](SingletonCuts.lean) if one exists.
A singleton has level two. A larger part has level three because each cut between two larger parts has size six or more.

The [mean excess and parity bounds](SingletonParity.lean) use the same uniform distribution for each price set.

```text
E[c(X ∪ D) − 1] ≤ (2s + b − 1)/8
E[c(X ∪ D) + c((E ∖ X) ∪ D) − 2] ≤ (2s + b − 1)/4
```

The root removes a term of size one eighth or more.
Thus the parity test at `2|P|/3` holds if `3(2s + b − 1) ≤ 2|P|`.
Each of these two conditions suffices.

- The part counts satisfy `2s ≤ 3(b + 1)`.
- No edge joins two distinct singleton parts.

For three or more parts, the sum of the cut sizes gives `4s + 6b ≤ 2|P|`.
This proves the bound on the counts. For independent singletons, the disjoint singleton cuts also give `4s ≤ |P|`.
This covers the range `2s > 3(b + 1)`.
The proof examines one and two parts first because the complement of a larger part can have size one.

A violation of the price test for this distribution thus requires many singleton parts and an edge between two of them.
This includes `D = ∅`. These bounds do not give a distribution for all price sets.

### Dense free components at a maximum

Use a connected quartic graph on four or more vertices. Each cut with two or more vertices on each side has size six or more.
Let `X` be a uniform even edge set. For free edges `D`, put `p = |E ∖ D|`.
Write `c` for the number of components, with isolated vertices.

Maximize `12 E[c(X ∪ D) − 1] − p`. Select a maximizer with a minimum number of free edges.
A positive maximum [requires all these conditions](DensePriceTours.lean).

- Each free component contains all the edges between its vertices.
- At most `3t − 4` edges connect different parts in each group of `t ≥ 2` free parts.
- A free component on `a ≥ 2` vertices has `3a/2` or more internal edges.
  Each proper nonempty subset of `u` vertices touches strictly more than `3u/2` of those edges.
- For `s` singleton components and `b` larger components, `2p + 3 < 3(2s + b)` and `2s > 3(b + 1)`.
  Some edge connects two singletons.

The partition test uses these constraints for each metric.

**The two-edge limit.** An edge in a free component has no effect on the component count.
If three edges join the same two components, make all three free.
The count can decrease by at most one. It can decrease only if `X` contains none of the three edges.

Removal of three edges preserves connectivity. Thus the probability of this event is one eighth.
The [increase at the maximum](FreeMaximum.lean) would be `3 − 12/8 > 0` or more.

**Internal density.** Each vertex is isolated in `X` with probability one eighth.
In one free component, remove all free edges that touch a specified subset.
Each vertex in the subset that is isolated in `X` becomes a singleton component.

If the subset is proper, one other vertex remains in the initial component.
Thus the mean count increases by `u/8` or more. Minimality of the free set gives the strict bound.

For the full component, subtract one if each vertex in it is isolated in `X`.
This event has probability at most `1/32`. Two stars contain seven or more distinct edges.
Require one empty star. Exclude two edges of the second star outside the first.

The [star deletion lemma](StarFrequency.lean) and the binary flow count give the probability.
The [loss in price units](IdlePrice.lean) is at most `12/32 < 1/2`. Thus the integer bound is `≥ 3a/2`.

### A density bound for each group of free parts

Select `t ≥ 2` free parts at a maximum. Let `U` be their union.
The [group bound](PriceSparsity.lean) is

```
Σ |δ(A)| + 8 ≤ |δ(U)| + 6t,
```

The sum includes each selected part once.
Each edge between the parts contributes two to the sum and zero to the cut of the union.
Thus at most `3t − 4` edges connect different parts. If each part has a cut of six or more edges, the union has a cut of eight or more.

**Rank bound.** Let `F` be a nonempty set of priced edges.
Let `r(F)` be the decrease in the number of free components when all edges of `F` become free.
The proof gives `|F| < 3r(F)`. Edges between the selected parts can decrease the count by at most `t − 1`.
This gives the group bound.

Suppose `|F| ≥ 3r(F)`. Select such a set of minimum size.
For each `T ⊆ F`, the complement in `F` has `3(r(F) − r(T))` edges or more.
The [integral repair theorem](FreeSpan.lean) gives three disjoint subsets of `F`.
Each subset makes all the connections of `F` with the free edges.

Let `A, B, C` denote the three sets. The removal of `A ∪ B` preserves connectivity because `C` supplies the same connections.
Thus the [binary flow count](FreeComponents.lean) gives equal probability to each pattern on `A ∪ B`.

**Strict inequality.** Write `m(S) = c(D ∪ S)`.
The component count satisfies `m(S) + m(T) ≤ m(S ∩ T) + m(S ∪ T)`.
For a fixed subset of `A`, pair each subset of `B` with its complement in `B`.
The mean excess above `m(F)` is at most half the initial excess.
The same bound on the first set gives at most `r(F)/4` in total.

Select one edge `e` of `A`. At most one other edge connects the same two free parts.
If `B` contains such an edge, exchange `B` and `C`.
Split `B` into the edges that touch the first part and the other edges.
The first subset misses the second part. The other subset misses the first part.

Thus `e` decreases each count. The sum decreases by two or more.
The upper bound on that sum decreases by only one when the fixed subset of `A` changes from empty to `{e}`.
This gives a [strict mean bound](SpanAverage.lean).

The other active edges can only decrease the number of merges that `F` makes.
Thus the mean loss in components is strictly less than `r(F)/4`.
The price score increases by more than `|F| − 3r(F) ≥ 0`. This contradicts maximality.

The bound applies at each maximum, even if the score is zero.
The probability estimate for the uniform law remains open.

### A test on small components

Select a free set `D` that meets the preceding conditions. Select a positive integer `k`.
For a component `A` of `X ∪ D`, let `u` and `v` count the singleton and larger free parts in it.
A component with only one vertex has zero deficit.
For other components, the [deficit](ComponentDebt.lean) is

```
max(0, 8k − 8u − kv).
```

Thus only components with `u < k` and `v ≤ 7` can contribute. A large free part can have arbitrarily many vertices.
Let `F` be the mean sum of the deficits.
It equals the sum of the deficits times the individual component probabilities.
The [tour theorem](DensePriceTours.lean) needs one choice of `k` for each free set with

```
3 ((k + 7)s + kb + F) ≤ 2kp + 24k.
```

**Proof.** Charge `8k` for each component.
Each singleton free part supplies eight units, or `8k` units if it is isolated in `X`.

The mean is `k + 7`. Each larger free part supplies `k` units.
The test includes the remaining deficit. The inequality gives `12 E[c(X ∪ D) − 1] ≤ p`.
Thus no positive maximum exists.

Complementation gives the same mean for the second color.
The connector theorem supplies one mixture of tours at four thirds for all symmetric metrics.

**A consequence for girth 21 or more.** Use a loopless graph in which each set of two to twenty vertices induces fewer edges than vertices.
Take `k = 21`. If a component contains only singleton free parts, it is a component of `X`.
If the component has an edge, its degree sum forces 21 or more vertices.

Thus it has zero deficit. Each component that contains a large part has a deficit of at most `147` units.
The [total deficit](LongDebt.lean) is at most `147b` in each sample.

For each free set in the test, add the cut sizes of its larger parts.
If each sum is `24(b − 1)` or more, the tour bound holds.
Each sum plus `4s` is at most `2p`. This gives `2s + 12b ≤ p + 12`, as required.

A violation at this girth needs two or more large free parts.
The cut sum is a sufficient condition. The general small component estimate remains open.

### The square of a cycle

This calculation has no Lean proof here.
Use the graph on `n ≥ 7` vertices with steps one and two modulo `n`.
Each cut with two or more vertices on each side has size six or more.
To see this, set `aᵢ = 1` for a change of side from `i` to `i + 1`. Use zero for no change.
The cut size is the sum of the number of ones in `a` and the number of changes in `a`.

If `a` has two ones, they are nonconsecutive and give four changes.
If it has four or more ones and a zero, there are two or more changes.
If all bits are one, the cut size is `n`.

Use independent fair bits `t,z₀,…,zₙ₋₁`. The selected edges have bit one in this table.

| Edge | Bit modulo two |
| --- | --- |
| `i, i + 2` | `zᵢ` |
| `i, i + 1` | `t + zᵢ₋₁ + zᵢ` |

The parity equations give a common `t` on the edges of step one.
Each even edge set has a unique representation. Thus the law is uniform.
For each value of `t`, vertex `i` is isolated if and only if `zᵢ₋₂ = zᵢ = 0` and `zᵢ₋₁ = t`.
This event has probability `1/8`.

For `t = 0`, use the symmetric difference of the triangles on `i,i+1,i+2` with `zᵢ = 1`.
A run of ones with a zero at each end gives a connected subgraph.
On the integer interval before reduction modulo `n`, the edges of step two give two paths.
The two end edges of step one connect the paths.

Runs with one zero between them share a vertex. Two consecutive zeros give disjoint groups.
Thus, if `z` contains `00`, the number of nontrivial components equals the number of cyclic occurrences of `001`.
Without `00` there is one nontrivial component, with one exception.
For all ones and even `n`, the edges of step two give two cycles.

For `t = 1`, each gap between consecutive vertices has one or three selected edges across it.
Count a step of length two at each of its two gaps.
Each nontrivial component must cross each gap.

If a nontrivial component does not cross a gap, start the cyclic order at that gap.
By parity, the first vertex `i` of this component must have the two edges to `i+1,i+2`.
The bit table then gives `zᵢ₋₁ = 1`. This connects `i−1` to `i+1`, a contradiction.

If a gap has only one selected edge, that edge belongs to each nontrivial component.
If each gap has three selected edges, all edges are active and the graph is connected.
Thus `t = 1` gives a single nontrivial component.

Let `a(n)` count binary words of length `n` with no cyclic occurrence of `00`, with positions fixed.
The mean number of occurrences of `001` is `n/8`.
The exact mean excess is

```text
E[c(X) − 1] = 3n/16 − 1/2 + (a(n) + 1[n even])/2^(n+1).
```

For `n ≥ 24` this exceeds the budget `|E|/12 = n/6` at `P = E`.
Thus the uniform law fails. The edges of step one give a Hamiltonian cycle.

### Contraction and small shores

Write `c_X(U)` for the number of components of the induced graph on `U`.
The [binary flow count](BinaryAvoidance.lean) gives an exact probability for each set `D` of nonloop edges.

```text
Pr[X ∩ D = ∅] = 2^(c(E ∖ D) − 1 − |D|).
```

The independent proof of the estimate `(n − 1)/6` needs only this identity and a probability distribution.
[Contraction of a connected set](ComponentContraction.lean) preserves the two conditions.
The decrease in the component count is at most `c_X(U) − 1`.
Thus a smallest violation must satisfy `E[c_X(U) − 1] > (|U| − 1)/6` on each connected set of size two or more.
For three parallel edges, the probability of no active edge is at most one eighth.
This [excludes the pair](InternalAvoidance.lean) and gives the lower bound of eight on cuts of pairs.

For a proper shore of size `k ≤ 8`, the [lower bound on cut size](SmallShoreWidth.lean) is `b(k)`.

| k | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| b(k) | 6 | 8 | 10 | 10 | 10 | 10 | 10 | 8 |

For the induction, let the cut have size `d < b(k)` at `U`.
Each shore is connected. Two components would give twelve or more cut edges.
Let `A ⊂ U` be a candidate component of size `j ≤ k/2`. Let `a` of the exterior edges end in `A`.
The cut between the two parts of `U` has size `L = max(b(j) − a, b(k−j) − (d−a))` or more.

[Deletion of these edges](InternalCutLoss.lean) can give components on the second side with no edge to the exterior.
Each such component uses six or more deleted edges.
If there is only one and `a < d`, a move to the first side decreases each cut size by six or more.
The probability that `A` is a component is at most `2^([a = 0 or a = d] − L)`.
For a pair, multiply by `3/4`, since the pair must have an active edge.

Give weight one to a component smaller than half the shore. Give weight one half to a component of half the size.
The sum bounds `c_X(U) − 1` from above.
The [integer calculation](SmallCutScores.lean) tests each sorted list of exterior edge counts with sum `d`.
For each list the mean is at most `(k − 1)/6`, a contradiction.

### Comparison with independent edges

Select a second edge set `Y` with independent retention probability `3/13`.
Use `p_X(U)` and `p_Y(U)` for the probabilities that `U` is a component.
For each nonempty proper set of size `k`, the [comparison](ComponentProbability.lean) gives

```text
(1 − k/9) p_X(U) ≤ (k/30) p_Y(U) + [k = 1]/45.
```

For `k ≥ 9`, the left side is nonpositive.
For `k = 1`, use the cut size and the formula for empty edge sets.
For `2 ≤ k ≤ 8`, use the smaller of six and the minimum internal cut size as `m`.
If `m < 2`, then `p_X(U) = 0`. For `m ≥ 2`, the bound is

```text
p_X(U) ≤ 2^(⌊d/6⌋ − d) h(m),
h(m) = 1 − 2^(1−m) for m < 6,    h(6) = 1.
```

The first factor bounds the probability of no exterior edges.
Deletion of an internal cut increases the number of components by one or more. This gives the factor `h(m)`.

For the lower bound on `p_Y(U)`, let `q` be the absence probability.
With `i` parts in the shore, `rᵢ` or more edges can merge two parts, where

```text
rᵢ = max(⌈im/2⌉, 3i + min(2,k−i) − d/2).
```

Let `Fᵢ(q)` be the probability of at most `i` components on the shore.
The [derivative formula](PivotalEdges.lean) gives `−q Fᵢ₋₁′ ≥ rᵢ(Fᵢ − Fᵢ₋₁)`.
Start at `Fₖ = 1`. The [scalar comparison](PercolationRates.lean) uses equality at each stage to give a polynomial lower bound.
For one component, multiply the [result](PercolationBound.lean) by `q^d` for the absence of the exterior edges.

At `q = 10/13`, the [exact rational test](RateComparison.lean) covers each even `d` from `b(k)` through `4k`.
Above `4k` the rates stay constant. Each increase of two in `d` reduces the upper bound by half or more.
The lower bound retains a factor of `(10/13)² > 1/2`.

Add the comparisons for all proper nonempty sets. The sizes of the components of each sample sum to `n`.
For each vertex the three terms total `1/9 + 1/30 + 1/45 = 1/6`.
For `n ≥ 2`, the full vertex set contributes at most `max(0, 1 − n/9) ≤ 5/6`.
This gives the component theorem. For `n = 1`, the excess is zero.

## A triangle switch for all price sets

Use a connected quartic graph with four or more vertices.
Require six or more edges on each cut with two or more vertices on each side.
Start with a uniform even edge set `X`. The two colors are `X` and its complement.

Select a set `S` of vertices.
For each `v ∈ S`, use four distinct vertices `v,u,z,t` and the five edges
`vu,vz,uz,vt,ut`. The triangle to change is `vuz`.

**Test.** All four edges at `v` have one color. Edge `ut` has that color. Edge `uz` has the other color.

**Change.** Exchange the colors on the three edges of `vuz`.
In the color of `uz`, the path `uvz` replaces that edge and attaches the isolated vertex `v`.
In the other color, the path `vtu` replaces `vu`. The path `vtuz` replaces `vz`.

Thus the [change](DiamondSwitch.lean) preserves all previous connections of each color and all degree parities.
The change is independent of the set `D` of free edges.
If `D` has no edge across the cut of `v`, the total component count decreases by one or more units.

The [test probability](StarFrequency.lean) is `1/16`.
After removal of `v`, the other vertices stay connected even after removal of two more edges.
In fact, for a partition of these vertices into two nonempty sets, their cut sizes sum to ten or more.
The four edges at `v` contribute four to this sum. Three or more edges connect the two sets.

Thus a specified color misses the four edges at `v` with probability `1/8`.
If it must also miss `ut`, the probability is `1/16`. If it must also miss `uz`, the probability is `1/32`.
The difference gives `1/32` for one choice of color. The two choices are disjoint.

### Simultaneous tests

For each ordered pair of distinct selected vertices `v,w`, require one of these conditions.

- One edge connects them and the edge opposite `v` in its triangle meets `w`.
  Their tests cannot hold together.
- The three edges to change at `v` are disjoint from the test edges at `w`.

For example, use vertex-disjoint triangles. Two or three vertices of one triangle can use that same triangle.
Apply the change at each vertex that passed its initial test. Each change preserves the other tests that held.

Let `a(D)` count the selected vertices with no edge of `D` across their singleton cuts.
Write `F(X,D) = c(X ∪ D) + c((E ∖ X) ∪ D) − 2`.
The [result](DiamondLaw.lean) gives one map `X ↦ Y` such that for all `D`,

```
E[F(Y,D)] ≤ E[F(X,D)] − a(D)/16.
```

**Four-thirds test.** Write `P = E ∖ D`.
It suffices to show `E[F(X,D)] ≤ |P|/6 + a(D)/16` for each `D`.
Then [one distribution of tours](DiamondTours.lean) works for all symmetric metrics.
Its mean cost is at most four thirds of the objective with weight one half on each edge.

**Cost without the four-thirds test.** For each edge, count its selected endpoints as `j`.
The theorem `diamond_coefficients` gives a distribution of tours with coefficient `3/4 − j/64` on the edge cost.
If all vertices qualify together, the factor is `23/16`.

To see the count, let `s,b` count the singleton and larger components of `D`.
The mean excess after the changes is at most `(2s + b − 1)/4 − a(D)/16`.

Each unselected singleton supplies four unselected endpoints in `P`.
For two or more components, `4s + 6b ≤ 2|P| + 2`.
Thus the sum of `1/4 − j/64` over `P` covers the excess.
One component has excess zero.

### All price sets on the square of a cycle

This argument uses the [binary word calculation](#the-square-of-a-cycle). It is a written proof.
Use consecutive groups of three vertices as disjoint triangles. Leave at most two vertices unselected.

For the first two vertices of each triple, use the preceding vertex as the fourth vertex.
For the last, use the next vertex. Each choice gives the five required edges.

Fix `D` and write `m = s + b`. If `m = 1`, the excess is zero.
For `m ≥ 2`, condition on the bit `t` of the binary word.

- For `t = 0`, order the components of `D` by their minimum vertex.
  For each component after the first, its minimum vertex `i` has predecessor `i−1` in a previous component.
  If `zᵢ₋₂` or `zᵢ₋₁` is one, the run connects these vertices in `X`.
  The only possible exception is the word of all ones.
  Thus the conditional mean of `c(X ∪ D) − 1` is at most `(m−1)(1/4 + 2⁻ⁿ)`.
- For `t = 1`, one component of `X` contains all its nonisolated vertices.
  Each other component of `X ∪ D` contains a part of `D` with an isolated minimum vertex in `X`.
  Thus the conditional mean is at most `m/8`.

Complement symmetry doubles the average of these two bounds.
Use `a(D) ≥ s−2` and `(m−1)2⁻ⁿ ≤ 3/64` for `n ≥ 7`. This gives

```
E[F(Y,D)] ≤ 5s/16 + 3b/8 − 1/8 + 3/64.
```

For `m ≥ 3`, the budget `|P|/6` is `s/3 + b/2` or more.
For `m = 2`, this lower bound can decrease by `1/6`, but `b ≥ 1`. The estimate still suffices.

Thus the new law passes each price test on this family.
The graph has a Hamiltonian cycle. The calculation tests the change of law.
It gives no general bound on the residual excess. A graph without triangles has no such change.

## Independent choices of an endpoint

Start with a set of free edges `X` on a nonempty finite vertex set.
For each index `i`, specify three vertices `aᵢ, xᵢ, yᵢ`.
Choose one of the edges `aᵢxᵢ, aᵢyᵢ` with equal probabilities. Make the choices independently.

Let `r₀` be the number of components of `X` minus one.
Let `r` count the components after the choices, again minus one.
Use an integer `d` between zero and the number of indices and a real number `b`.

**Partition test.** Use a partition into `m` parts that keeps the ends of each edge of `X` together.
Count the indices where `xᵢ` and `yᵢ` belong to different parts.
If this count is `≥ d(m − 1 − b)` for each partition, the [mean bound](AnchorRank.lean) gives

```
E r ≤ b + (r₀ − b) / 2ᵈ.
```

For example, suppose each nontrivial cut that avoids `X` separates four or more pairs `xᵢ,yᵢ`.
For `m > 1` each part contributes four or more incidences. Each separated pair contributes two.
For two or more indices, set `d = 2` and `b = 0`. The mean is at most `r₀ / 4`.

**Proof.** The [price comparison](AnchorAverage.lean) permits arbitrary real prices on the edges for a completion.
Replace each choice by a fair decision to add `xᵢyᵢ` or to add no edge.
This can only increase the mean minimum price of a connected completion.
At unit prices, this price equals the number of components minus one.

For a fixed subset of pairs, each new pair between components reduces this number by one.
Thus the sum of the possible decreases is `≥ d(r − b)`.
The [subset inequality](SubsetLayers.lean) gives the result by a count at each subset size.

The test controls the number of components. A tour application also needs an even edge set.

### A factor of eight from an edge cover

Each cut with two or more vertices on each side has six or more edges.
Let `D` be an edge cover with no loops. Include `D` in `X` and use all edges in the complement of `D` as candidate pairs.
Three or more candidate pairs remain.

Each part of a partition that respects `X` contains the two ends of a cover edge.
For two or more parts, each part gives six or more incidences of candidate pairs across the partition.
The [edge cover theorem](CoverDensity.lean) gives `E r ≤ r₀/8` with `d = 3` and `b = 0`.
The edges of the cover can have common ends.

### Classes with no vertex in the base graph

Let a random set of free pairs `X` satisfy the rank bound `t`.
For each sample, let `M` be a set of vertices that no free pair touches.
Each vertex is in `M` with probability at most `δ`.
The base graph has the vertices in the complement of `M`, with two or more vertices.

For each vertex `v`, specify a candidate pair and use `v` as its anchor.
For `v ∈ M`, the two ends of its pair must be in the base graph.
Four or more candidate pairs must cross each cut that respects `X` and divides the base vertices.

Use a fixed partition into `k` classes. Make the independent choices after the sample.
The [mean bound](AnchorLaw.lean) on the defect is

```
t (k − 1) / 4 + δ max(k − 6, 0) / 8.
```

For `t = 1/2` and `δ = 1/3`, this gives at most `(k − 1)/6`.
If the two colors satisfy this test, their sum meets the rank limit.
The choices in one color must be independent for this proof. The choices for the two colors can be correlated.

**Reason for the six.** Let `K` count the classes contained in `M`.
First use [one choice for each such class](AnchorClasses.lean). This decreases the initial defect by `K` or more.

For each partition into `m > 1` parts that respects the new set of free pairs, count the remaining pairs across parts.
The count is `≥ 2m − K`.
Use `d = 2` and `b = max(K − 2, 0)/2`.
The correction to one quarter of the initial defect is at most

```
−K/4 + 3 max(K − 2, 0)/8 ≤ max(K − 6, 0)/8.
```

Remove six fixed classes, or all classes if `k < 6`, from the count. Each other class contributes with probability at most `δ` by the bound on one fixed vertex.

## Rank bounds across a vertex separator

Suppose two pieces cover all vertices and have a common vertex.
The [rank theorem](RankSplice.lean) uses three tests with the same coefficient.

- For each piece, use free connections between all separator vertices.
- For the separator, use only the connections that the full graph supplies in each sample.

The same coefficient then holds for the full graph.
A part of the partition can meet the two pieces away from the separator.

First count the labels on the separator.
Identify these labels and count the new labels on the first piece.
Identify all labels on that piece before the last count.
Each identification preserves the equalities that the test needs. No label counts two times.

### Three common vertices

The three common vertices are the ports. The two pieces have disjoint edge sets.
Give each piece a distribution on pairs of complementary colors.
Each piece must have the rank bound with coefficient `1/3` and [free connections between ports](ThreeParity.lean).
In each sample, the two colors have odd degree at the same two ports and even degree at all other vertices.
The third port has the same distribution on the two pieces.

Select one color on the first piece and the other color on the second.
Record a failure if the specified color does not connect all three ports in its piece.
Add the two failure probabilities, with these limits.

- For each port, the sum for failures with that third port is at most `1/3`. Use unconditional probabilities.
- The sum for all failures is at most `2/3`.

The [joint distribution](ThreeGlue.lean) matches the two choices of the third port.
Each degree in the union is even in each color.
Parity connects the two odd ports in each color on each piece.
Thus only the third port can stay isolated on the separator.

For two parts on the separator, only a failure at the singleton part can give rank one.
For three parts, all failures count. The [exception bound](RankIsolate.lean) gives the necessary coefficient for each partition.
The [tour theorem](PairBase.lean) then gives the factor `4/3 − 1/(3n)` against half the edge vector for all symmetric metrics.

The result assumes these local distributions. A proof for all quartic graphs with minimum cut four needs more work.

### Complete each piece with a triangle

Add a triangle on the ports of each piece.
Give each completed piece a distribution on two even colors with the rank bound.
At each port the two triangle edges must have different colors with probability `2/3`.
For a marked law, select these two edges as the preferred pair.

The [triangle lemma](TriangleCap.lean) gives two different colors in each sample of positive weight.
The expected number of different pairs is two. No triangle can have more than two.
The edge with the minority color is opposite the third port. Each port has probability `1/3`.

Delete the two triangles. The temporary connections between ports preserve the local rank bounds.
The remaining colors have odd degree at the two ports on the minority edge.
Use opposite names for the two minority colors. The [first theorem](RemoveCaps.lean) then uses the two failure limits above.

**One side suffices.** In this variant, the minority color on the right always connects the three ports after removal of its triangle.
The [second theorem](RemoveCaps.lean) has no failure limits on the left.

Use the left rank bound with its triangle. Parity supplies a path for the minority edge on the left.
The right piece supplies paths for the two other edges.
Thus the full graph supplies all three paths in the necessary colors.

## Rank bounds across a cut with four edges

Contract each shore to a root on the other shore.
Give each of the two smaller graphs a distribution on pairs of even colors.
Use the rank bound `(m−1)/3` for all partitions of each smaller graph, **with the root**.
Three more conditions suffice for the [joint distribution](FourSplice.lean).

- The four cut edges have the same joint distribution of colors on the two sides.
- The four edges have one common color with probability `1/3`.
- For each common color, there are three possible splits into two pairs.
  For each split, add the probabilities that the two shores have this split in the specified color.
  The sum must be at most the probability that all four edges have this color. Use unconditional probabilities.

A split occurs when the two pairs are in different components after removal of the root.
The proof permits other components with no port.
A connected shore is not necessary in each sample.

**The root contribution.** Each color has active ports at its cut edges.
Temporarily connect all active ports of a color on the first shore.
The [rank bound](ActivePorts.lean) on this shore follows from the bound with the root.
Give the root its own part. This increases the rank limit by `1/3`.

If a color has an active port, give the root the label of that port.
If the color has no active port, the root is isolated and contributes one to the rank of that color.
The mean contribution from isolation is `1/3`. It cancels the increase in the limit.

**Actual connections.** Parity connects the active ports of a color that uses two cut edges.
For four active ports, parity permits at most one split on each shore.
The [mass inequalities](MatchedClasses.lean) give a joint distribution with no common split.
Thus paths in the union supply all the temporary connections.

Use the [separator theorem](RankSplice.lean) on the first shore and the graph after its contraction.
The full graph has the same rank bound as the two smaller graphs.
Each shore keeps its distribution, with the colors on all incident cut edges.
The [tour bound](PairBase.lean) is `4/3 − 1/(3n)` against half the edge vector.

The proof also gives a rank test on cuts of arbitrary size if the active ports have the necessary connections.
The stated probability of isolation is necessary for the cancellation. It does not apply if each color always uses two cut edges.

## A vertex split with two parallel edges

Start with a four-regular graph with a minimum cut of four.
At each vertex, mark two different edges of its star.
The [marked condition](PairFold.lean) requires a distribution for each choice of marks.
Different choices can use different distributions.

- Each edge has one of two colors. Each color has even degree at each vertex.
- The two marked edges have different colors with probability `2/3`.
- For each pair at the same vertex, this probability is at most `2/3`.
- For each partition into `m` parts, the mean total rank of the two colors is at most `(m−1)/3`.

A vertex can have all four edges of the same color.
The marks limit the probability of this event to `1/3`.

**Split theorem.** Replace a vertex by two vertices. Give each new vertex two of the initial edges.
Add two parallel edges between the new vertices.

The [split theorem](PairLift.lean) gives a marked distribution for the new graph if the initial graph has this property.
Each choice of new marks is possible. The initial edges keep their joint distribution.

### Choice of colors

Write `a,b` and `c,d` for the initial edges at the two ends. Write `r,s` for the new edges.
Mark `a,b` before the split. Even parity gives `a XOR b = c XOR d` for the colors.
Set `s = r XOR a XOR b`. This gives even parity at the two new vertices.

Let `p` be the probability that `a` and `c` differ. Use a fair bit for `r` when they differ.
When they agree, give `r` the opposite color with probability

```text
(2/3 − p/2) / (1 − p).
```

The [probability calculation](PairRates.lean) uses `p ≤ 2/3`.
The pairs `a,r` and `c,r` each differ with probability `2/3`.
The same holds for `a,b`, `c,d` and `r,s`.

For three bits, the sum of the three pair differences is at most two.
Thus each of `b,r` and `d,r` has difference probability at most `2/3`.
Opposite pairs in an even star have equal differences.
The [choice of names](PairSides.lean) on each side gives the required rates for the two new marks.

### Cost of the split

Use any partition of the new graph. If the two vertices are in one part, the rank stays constant.
If the vertices have different parts, merge these parts. This decreases the partition rank by one.
Apply the initial bound to the smaller partition.

After the split, each color has at most one more component.
A color that contains `r` or `s` gains none.
With probability `2/3`, the two colors each contain one of the edges.
In all other outcomes, the increase is at most one.
Thus the mean increase in total rank is at most `1/3`.

### Consequence for half-integral points

Two vertices with four parallel edges give a [base case](PairBase.lean).
Use the three divisions into pairs with equal probabilities.
Each sequence of these splits gives a graph with a marked distribution.

For the reverse direction, start with a quartic graph of minimum cut four and more than two vertices.
Merge the ends of a parallel pair.
The cut of these two vertices gives a limit of two edges between them.
The merge preserves degree four and the minimum cut bound after the removal of loops.

The [reduction to simple graphs](PairCore.lean) applies to each half-integral subtour point on `n ≥ 2` vertices.
It suffices to construct marked distributions on simple four-regular graphs with minimum cut four and at most `n` vertices.
This hypothesis gives one tour distribution with factor `4/3 − 1/(3n)` for all symmetric metrics.
The construction on all simple graphs remains open. The marked condition is sufficient. Its necessity for four thirds is unknown.

## Four root distributions suffice

The [conditional theorem](MarkedAtoms.lean) reduces the half-integral bound to one open statement.
Use a simple four-regular graph with a minimum cut of four.
Each cut with two or more vertices on each side must have six or more edges.
Select a root. Mark two different incident edges at each other vertex.

**Open statement.** For each choice of root and marks, construct four distributions of even color pairs.

Identify two patterns at the root if an exchange of colors takes one to the other.
There are four states. State zero has one color on all four edges.
In state `j`, the edge at port zero has the same color as the edge at port `j` and no other.
Each distribution omits one state and gives mass `1/3` to each other state.

- At each other vertex, the two marked edges must have different colors with probability `2/3`.
  Each other pair at that vertex has separation probability at most `2/3`.
- Delete the root and its incident edges for the rank test only.
- For each partition of the other vertices into `m` parts, contract each part.
  Count the components of each color, with isolated parts in the count.
  The sum of the two counts minus two must have mean at most `(m−1)/3`.

Compare the root conditions with the [degree block tests](DegreeCuts.md#ordered-tests-in-a-degree-block).
Record the probabilities that port zero differs from ports one, two and three.
The new vectors are `(2,2,2)/3` and the three permutations of `(2,1,1)/3`.
Each of the last three is the midpoint of two permutations of `(2,2,0)/3`.
The new theorem uses the midpoint only.

### Why the distributions fit across the cut

Contract the selected shore to a root on the exterior side. Keep all exterior marks.
Use the three possible root marks in the [marked condition](PairFold.lean) on the contraction.

Let `p₀,p₁,p₂,p₃` be the state probabilities.
For root mark `0,j`, the sum `p₀+pⱼ` equals `1/3`.
All three such sums have lower bound `1/3`.
Thus `p₀ ≤ 1/3`, and each pair of nonzero states has total mass at most `2/3`.

If one state `i` has mass above `1/3`, select a second law with root mark `0,i`.
[Mix the two laws](MarkedProfiles.lean) until state `i` has mass `1/3`.
The pair limits give `pⱼ ≤ 1/3` for all four states.
All exterior marks remain exact. The root disappears after the splice.

On the selected shore, give the distribution that omits state `j` the coefficient `1−3pⱼ`.
These four coefficients are nonnegative and sum to one. Each state has the necessary mass.
[Match the samples](MarkedSplice.lean) by state and exchange colors on one side if necessary.
All four edges agree. The exchange preserves the sum of the two ranks and each separation rate.

Start with a partition of the full graph. Take its restriction to the selected shore.
Then identify all parts that meet this shore.
The [two partition sizes minus one add](RankSplice.lean) to the full partition size minus one.
The interior rank test uses no path through the deleted root.
Thus no agreement about connections between four ports is necessary.

### The remaining graphs

First remove loops and apply the [parallel pair reduction](PairCore.lean).
In a simple graph select a smallest shore with two or more vertices and four edges to its complement.
The complement can be a singleton. The selected shore has three or more vertices by simplicity.

Contract the complement. A proper four-edge cut would give a smaller shore.
Parity excludes a cut of size five. A parallel pair would give a proper cut of size four.

The open statement supplies the interior distributions on this simple graph.
The exterior contraction decreases the number of vertices. Induction supplies the marked distribution there.

The hypothesis of `half_tours_of_atoms` applies only to graphs of order at most the initial number of cities `n`.
It gives one tour distribution for all symmetric metrics, with factor `4/3 − 1/(3n)` against the half-integral point.
This is a sufficient condition. Its failure would give no conclusion about the metric conjecture.

### The local probabilities and the cost of isolation

The [local theorem](MarkedIsolation.lean) proves all the root, parity and pair conditions above at the same time.
It applies to every choice of the marks and the omitted state.
One [comparison with each root edge](#two-parts-after-root-deletion) also controls all cuts after root deletion.
The probability of four equal colors is at most `2/9` at all but two nonroot vertices.
At each exception the bound is `1/3`.

Let `s` be the number of nonroot vertices.
Deletion of the root removes at most one edge at each other vertex.
Two edges of each color therefore leave at least one of each color.
A monochrome star gives exactly one isolated vertex across the two color graphs.
The expected number of these isolates is at most `(2s+2)/9`.
For the partition into singletons this leaves `(s−5)/9` of the rank limit before the count of other components minus two.

**Construction.** At each vertex, put the two marked edges first.
Represent the colors by bits. Use two coordinates, the sums modulo two from the first edge to the second and third edges.
Parity determines the last sum. A monochrome star has coordinates `(0,0)`.

The [split graph](MarkedInitial.lean) gives the prescribed root law and the mean `2/3` of the first coordinate.
Use this result also after any change of marks. The construction then controls the second coordinate.

A [switch](MarkedSwitches.lean) adds a binary edge vector that vanishes at the root.
At a selected vertex it changes the first coordinate. At every other vertex it preserves that coordinate.
A test vector has equal bits on the marked pair and equal bits on the other pair at each nonroot vertex.
Call the vertex locked if every test vector that vanishes at the root has four equal bits there.

- If a locked vertex permits a switch at that vertex alone, [change its mark](MarkedChanges.lean).
  Select the other pair test that this switch preserves.
  The set of test vectors that vanish at the root grows strictly, so the recursion terminates.
  To restore the old mark, use the switch to set its first coordinate to one with probability `2/3`.
  This gives monochrome probability `1/9` at that vertex.
  At any other vertex where the switch changes the second coordinate, the bound is `2/9`.
- At termination any two locked vertices permit a joint switch.
  If there are at least three, [reset triples](MarkedTriples.lean) with the same sum modulo two.
  Four of six choices set each selected bit to one for every input.
  This keeps the mean `2/3` even conditional on the root state.
- A test vector can change the second coordinate at all the remaining locked vertices at once.
  To preserve the root law, [exchange colors](MarkedExchange.lean) with probability one half on two allowed states.
  Keep the third state fixed. With the triple reset, the fixed state and equal marked colors have joint probability `1/9`.
  The monochrome probability is at most `(1/3 + 1/9)/2 = 2/9`.
  Without the reset, at most two vertices need the weaker bound.
- At each unlocked vertex, a test vector that vanishes at the root permits a fair change of the second coordinate.
  This gives monochrome probability `1/6` there. It preserves every mark.

**Why the local bounds alone do not imply the rank bound.**
Take two copies of `K₃,₃`. Join corresponding vertices by a perfect matching.
Every proper cut has size at least six.
If it splits both copies, each copy supplies at least three edges.
Otherwise take the side contained in one copy. For sizes two to six, the minimum cut sizes are `6,8,8,8,6`.
Every singleton has cut size four.

In both copies label the two classes by the residues modulo three.
Give each internal edge the difference of its endpoint labels, from the first class to the second.
Choose a uniform residue. Color all edges of that difference and all edges between the copies red.
Color all remaining edges blue.

Each vertex has two edges of each color. Each split has probability `1/3` and every pair has separation `2/3`.
This realizes the local conditions for any root and any marks when the omitted state is zero.
After deletion of the root, contract each copy to one part.
Red connects the two parts and blue never connects them.
The mean deficit is one, above the limit `1/3`.
This refutes the implication for a given distribution.

**The same graph and the same local probabilities can pass.**
Here is a direct calculation. Use two classes of six vertices, each numbered zero to five.
Join indices in the same group of three or with equal residues modulo three.
The following perfect matchings partition the edges. Each row gives the six image indices.

| Matching | Images |
|---|---|
| A | 0 1 2 3 5 4 |
| B | 1 2 0 4 3 5 |
| C | 2 4 5 0 1 3 |
| D | 3 0 1 5 4 2 |

Choose uniformly between `AB, AC, AD` as the red edges. Use the other two matchings for blue.
Each vertex sees each split once. The unions `AC, AD, BC, BD` are Hamiltonian cycles.
The union `AB` has two cycles of length six. The union `CD` has cycles of lengths four and eight.

Deletion of any root preserves the component count in each union.
Only `AB` and `CD` can contribute to the deficit. Each contributes at most one.
For three or more parts, the sum of two is within the limit before division by three.
For two parts, a contribution requires the partition of that union into its two components.
Their smaller sizes after deletion are five for `AB` and three or four for `CD`.
The partitions differ. Thus at most one union contributes, as required.
The two calculations on this graph are separate from the Lean proof of the local theorem.

### Finite test of the root distributions

The [enumeration](experiments/marked_roots.py) uses one graph, root and omission from each isomorphism class.
Opposite pairs give the same condition. Thus each other vertex has three choices of mark.
The program tests all choices together when one distribution satisfies more than one choice of marks.
It uses the stronger [ordered test](PairFold.lean) on internal edges.

A numerical linear program selects the weights. Integer arithmetic checks each certificate after a common scale change.

| Vertices | Graphs | Root and omission cases | Choices with marks | Certificates |
|---:|---:|---:|---:|---:|
| 5 | 1 | 2 | 162 | 2 |
| 6 | 1 | 3 | 729 | 12 |
| 7 | 2 | 9 | 6,561 | 10 |
| 8 | 5 | 33 | 72,171 | 124 |
| 9 | 14 | 158 | 1,036,638 | 271 |
| 10 | 49 | 919 | 18,088,677 | 2,777 |

All 19,204,938 choices had certificates in this run.
Lean checks the reduction only. The program checks the finite cases.
The number of certificates can change with the solutions of the linear programs.

```sh
uv run --no-project --with networkx --with scipy python experiments/marked_roots.py
```

### Why the rank test deletes the root

The rank tests **with the two roots present** do not suffice for the splice.
The [counterexample](RootRankLoss.lean) uses two copies of the complete graph on `0,a,b,c,d`.
Use vertex zero as the root. Give each of the three rows probability `1/3`.
The edges outside the red cycle are blue.

| Red cycle | Red neighbors of the root | Isolated red vertices |
|---|---|---|
| `0 a b 0` | `a,b` | `c,d` |
| `0 b d c 0` | `b,c` | `a` |
| `0 a d c 0` | `a,c` | `b` |

Mark the edges to zero and to `c` at each of `a,b,d`.
At `c`, mark the edges to zero and to `a`.
The marks have separation `2/3`. All pairs have separation at most `2/3`.
The three root splits occur once each. Each color has two contacts in every row.

Blue connects each copy. Red connects all vertices except the isolates in the table.
In each partition, a part adds to the deficit only if each vertex in it has no red edge.
This can occur in at most one row and never for the part with the root.
Thus the sum of the three deficits is at most `m−1` for `m` parts.

Delete the roots. Join the corresponding vertices of the two copies by four edges.
Agreement at the contacts forces the same row on each side, even if either side can exchange colors.
For the eight singleton parts the isolates alone give deficits of four, two and two.
Their mean is `8/3`. The limit is `7/3`.

The theorem `no_coupling` also lets each row split its mass.

For the [exact turn law](TurnJoins/README.md), four spare edges pay for the [rank test after deletion](TurnJoins/Law.lean).
The [join](TurnJoins/Splice.lean) uses the full test on one side and the interior test on the other.

The [exact join test](JoinPacking.lean) requires each component to reach a contact.
An isolated red vertex has no red contact. Thus the example violates that hypothesis.
It rules out the direct replacement of the internal rank bound by the two full rank bounds.
A rule with separate bounds on components away from the contacts remains possible.
The [finite test](#finite-test-of-the-root-distributions) finds other laws on the same two copies.

### A marked law gives a split cover on the same graph

Give each of `n` vertices two ports. Fix a permutation `R` of all `2n` ports.
Each port gives an edge from its vertex to the vertex of its image under `R`.
Assume that there are no loops and that each nonempty proper set has at least four edges in its cut.
Mark the two edges at the first port of each vertex.

The [split theorem](MarkedSplitCover.lean) uses one distribution of even colorings for these marks.
Apply the rank bound `(m−1)/3` on each partition into `m` parts.
Each mark must have separation `2/3` or more. No upper bounds on other pairs are necessary.

For some positive integer `k`, the theorem gives `3k` connected even spanning multigraphs on these edges.
Each edge has multiplicity zero, one or two in each multigraph.

* At each mark, at least `2k` multigraphs have odd multiplicity on exactly one of its two edges.
* Each edge has mean multiplicity at most `2/3 − 1/(6n)`.
* The multigraphs occur in pairs. Each edge has odd multiplicity in exactly one member of each pair.

In particular, `Marked.split_cover` gives a [split cover](SplitSuffices.lean) for this same permutation.
The proof does not need a marked law on any other graph.

To see the saving, remove a set `P` of edges. Put the ends of each remaining edge in the same part.
For `m ≥ 2` parts, the cut bound gives `2m ≤ |P|`. Also `m ≤ n`. Thus

```text
(m−1)/3 ≤ (n−1)|P|/(6n).
```

The [joint rank criterion](JointRankLaw.lean) bounds the mean number of repairs per edge across both colors by `(n−1)/(6n)`.
Use one table for the repairs and the indicators of equal colors at the marks.
The [integer bound](IntegralLoads.lean) permits `6nq` rows of equal weight for some positive integer `q`.
Each edge then has at most `(n−1)q` repairs. Each mark has equal colors in at most `2nq` rows.

Each row gives two multigraphs. Use one copy of each edge in its own color.
For each necessary repair in the other color, use two copies. This preserves parity.
The total use of each edge is at most `6nq + 2(n−1)q`. Take `k = 4nq`.

### Three even colorings can fail on a simple graph

Consider the line graph of the Petersen graph. Its 15 vertices are the Petersen edges.
Each Petersen vertex gives a triangle. At each label, mark the pair of edges from one of its two triangles.

This [simple quartic graph](PetersenSplits.lean) has six or more edges across each cut with two or more vertices on each side.
The [cut proof](MarkedMatchings.lean) applies to the line graph of each simple cubic graph with edge connectivity of three or more.

Give each triangle the majority side of its labels. Each split triangle contributes two cut edges.
If the majorities differ, three or more edges of the cubic graph join opposite majorities.
Each such edge gives a minority label at one end.

If the majority is constant, two or more labels have the other side.
Each of those labels gives two minority incidences. Each split triangle has only one minority incidence.

In each even coloring, the agreement of the two edges at a label is the same in its two triangles.
Each triangle has one or more agreements. Each mark has agreement probability at most `1/3`.
Thus each triangle has just one agreement in each sample of positive weight.
The labels of agreement give a perfect matching of the cubic graph. Each label has probability exactly `1/3`.

On Petersen, [each of the six perfect matchings](PetersenMarked.lean) must have mass `1/6`.
Indeed, fix one matching. It has five edges and meets every other matching in one edge.
Its mean intersection size is `5/3 = 1 + 4p`, where `p` is its mass.
Thus even arbitrary weights require six or more samples of positive weight.
For a list of `3k` equal samples, `k` must be even.

Thus the three colorings from two bits and their exclusive or fail even before the rank test.
An exchange of colors leaves each agreement unchanged.
The obstruction also applies to the root law that omits the monochromatic state.
The three other states give separation `2/3` at each prescribed root pair.
A law with more samples and the rank test without marks on this line graph remain open.

### Five colorings can fail without prescribed pairs

**Result.** For each integer `n ≥ 2`, take the simple bipartite quartic graph on `120(n+1)` vertices from [the construction below](BipartiteDemand.lean).
Its minimum cut has size four.
Use at most five even colorings with arbitrary probabilities. Specify no pairs.

- The [rank bound](#a-rank-bound-without-an-order) implies `n ≤ 7`.
- A common repair allowance `b` on each edge implies `5nb ≥ n − 2`.

Thus at `n = 8`, the rank test fails on 1,080 vertices.
At `n = 13`, the repair test needs `b ≥ 11/65 > 1/6` on 1,680 vertices.
The lower bound tends to `1/5`.

The [proof](PetersenAgreement.lean) gives a necessary number of positive rows.
Each row specifies two complementary colors. Different repairs for one row do not increase the count.

**Construction.** Start with a quartic multigraph in [port notation](RankRails.lean).
At each vertex, put one pair of incident edges at one end of a path and the other pair at the opposite end.
Each of the `n` steps of the path has two copies.
Replace each path vertex by the [eight-vertex bipartite graph](CompactUniformLift.lean).

[Contraction](ProjectColors.lean) preserves parity, the rank test and the repair allowance on each external edge.
The two projections keep the probability of each row.

**The path estimate.** Fix one path. Let `A` be the probability of equal colors at the first pair.
By parity, this agreement implies equal colors on the two copies of each step.
Give each internal vertex its own part. Put all other vertices in one part.

The partition has `n` parts. On a row with agreement, each step can merge two parts for at most one color.
Thus the sum of the two component counts minus two is `2(n − 1) − n = n − 2` or more.
The [rank test](RailDemand.lean) gives `(n − 2)A ≤ (n − 1)/3`.

For the repair test, put a unit price on the `2n` path edges only.
Each component after the first needs one connection. Thus `(n − 2)A ≤ 2nb`.

**Why five rows fail.** Use the 15 vertices of the Petersen line graph. The pairs come from its triangles.
Each two even colorings have a common pair with equal colors in each row.
If no such pair exists, use the two colorings and their exclusive or.
Each pair has different colors in two rows. This contradicts the [Petersen parity condition](PetersenMarked.lean).

Write `M` for the largest agreement probability and `p` for the largest row probability.
Then `p ≥ 1/5` and `M ≥ p`. Each other row has probability at most `M − p`.
Hence `1 ≤ p + 4(M − p)`, which gives `M ≥ 2/5`.
The two bounds on `A` give the result.

These graphs have proper four-edge cuts around the eight-vertex blocks.
A fixed bound of five rows fails after all substitutions.
The existence of a law with six or more rows and the [price inequalities on atoms](#the-two-price-inequalities) remain open.

### Six samples without triangles

The lower bound of six samples persists on a [triangle-free graph](PetersenBlocks.lean).
It is simple and quartic. Each cut with two or more vertices on each side has six or more edges.

At each Petersen vertex, take one copy of `K₄,₄`.
Subdivide each of three disjoint edges. Use one new vertex for each incident Petersen edge.
Identify the two subdivision points for each Petersen edge. This gives one shared vertex for each edge.
The graph has `10·8 + 15 = 95` vertices and `10·19 = 190` edges.

Each edge has an internal endpoint. Thus a triangle must be in one block.
No edge connects the two neighbors of a subdivision point in that block.
The internal edges give a bipartite graph.

**Cuts.** [The local calculation](BlockCuts.lean) uses the eleven bits of a block.
Each block contributes two or more edges if its three shared vertices split across the cut.
Thus the six-edge bound on the Petersen line graph applies if each side has two or more shared vertices.

* If one side has no shared vertex, each block with one vertex on that side pays four.
  A block with two or more vertices on that side pays six or more.
* If one side has a single shared vertex, the two blocks there pay two or more each.
  Each block with an internal vertex on that side adds two or more edges to its triangle count.

**Parity.** At each shared vertex mark the two edges from one block.
Even degree gives the same test for different colors in the two blocks.
In each block, the three terminal degrees in red have even sum.
Thus zero or two marks differ. The minimum mean is two.
Thus each sample with positive weight has two differences in each block.

The [projection to the ten triangles](BlockProjection.lean) preserves all fifteen tests.
Each law with separation `≥ 2/3` on these marks requires six or more positive samples.
The other marks are arbitrary. This argument uses no rank hypothesis.

Each vertex of a simple cubic graph gives a triangle in its line graph.
Thus a triangle-free atom can fail the three-sample test without a representation as a cubic line graph.
The obstruction comes from the parity equations at the three shared vertices of each block.
Removal of these vertices disconnects the block from the rest of the graph.
[A law with connected colors](#connected-colors-on-cubic-networks) exists on the same graph for all marks.
The question for graphs with vertex connectivity four remains open.

The obstruction limits the number of samples. The four-thirds tour bound remains open in general.

### Limits of direct transfers

**A fixed split at the root.** Take the complete graph on `0,a,b,c,d`.
Join `0a,0b` into one edge and `0c,0d` into another.
Keep the original edge `bc`. At `b` and `c`, mark this edge and the new edge at that vertex.

The [shared edge bound](CutParityObstruction.lean) applies.
If each mark has separation `2/3`, the two new edges have separation at most `2/3`.
In fact, three bits have at most two unequal pairs.
A construction that always gives the new edges opposite colors fails on this input.
The unconditional marks can still hold for a mixture of different splits.

**Port rules.** Consider the regular shore with one vertex, four ports and no internal edges.
The [two price tests](LinkCut.lean) hold with zero cost.
A [connector](OpenShore.lean) also exists if each port has the same number at the root and the child.
Copy each root pattern to the child. The parity sum counts each term twice.
Each [corner](CutParityTriangle.lean) meets the output conditions.

Close the four ports with a common root. This gives two vertices and four parallel edges.
Mark edges zero and one at the child. Omit state two in the [root test](MarkedSplice.lean).
States zero and one keep these edges equal. Only state three separates them.
The separation is `1/3`, below the required `2/3`.

These examples disprove each unrestricted implication to the four marked responses.
The ports have a common endpoint. The question on simple graphs remains open.

**Odd edges of a split cover.** Use the same graph with parallel edges `a,b,c,d`.
Prescribe the split `ab | cd` at both vertices.

Use three walks with edge sets `cd`, `ad` and `bc`.
Each walk is connected and even. The edge totals are `1,1,2,2`.
The pair `ab` has odd incidence in two walks, as [required](LineCore.lean).
If the odd edges are red, `a` and `c` have different colors in all three walks.
This violates the upper bound of `2/3`.

The example rules out that conversion of a given list. A different distribution can work.

## Four prices at a root

[One price test](PriceAtoms.lean) suffices for the half-integral four-thirds bound.
It applies to simple four-regular graphs with six or more edges in each proper cut.
The test remains open on these graphs.
Compare its root requirements with [the degree-cut algorithms](research/Literature.md#degree-cut-algorithms-and-the-root-test).

### The two price inequalities

Select a root. Number the four incident edges at each vertex from zero to three.
Color each edge red or blue. Each red degree must be even.

State zero means that all four colors agree.
In state `i = 1, 2, 3`, edges zero and `i` have one color. The remaining two have the other color.

Give each edge a nonnegative price `w`. Write `W` for their sum.
At each nonroot vertex, give the four states [signed prices](StarPrices.lean) `z` with

```text
z₁ + z₂ + z₃ ≤ 0,
z₀ + 2 median(z₁,z₂,z₃) ≤ 0.
```

For each root state `s`, minimize

```text
Dₛ = min (6 w(H) + sum of selected vertex prices − W).
```

The minimum uses all even colorings with that root state.
After removal of the root, the red edges with `H` must connect all other vertices.
The blue edges with the same `H` must also connect them.
The test needs a feasible extension for each state.
The vector `D` must satisfy the same two inequalities.
Upper bounds for the four costs suffice because the two tests are monotone.

The [bound on minimal cuts](#repairs-on-minimal-cuts) proves the two inequalities if distinct bonds of positive price share no edge.

The two tests are sufficient for the tour bound.
For four or more cities, the atoms are the support graphs of half-integral [degree-cut points](TreeJoins.md#what-a-tree-estimate-controls).
The conclusion here includes the root states and the price of a shared repair.
A bound on the cost of one tour does not supply these data.
If each color connects all vertices after root deletion without a repair, `H = ∅` suffices.

### Exact allowance on small atoms

An atom here is a simple quartic graph. Each cut with two or more vertices on each side has six or more edges.

Divide the state prices by six to use units of repair cost. The new prices `z` satisfy the same two inequalities.
Set the root edge prices to zero. These edges cannot help a repair after root deletion.
A positive price on a root edge only increases the budget.

Let `Fₛ` be the minimum of `w(H) + Σ zᵥ(sᵥ)` in root state `s`.
The allowance `λ*(G)` is the minimum `λ` such that `Fₛ − λW` passes the two tests for all roots and prices.
The target is `1/6`.

The [finite calculation](experiments/atom_prices.py) gives these exact maxima for each order.

| Vertices | Connected quartic graphs | Atoms | Root tests up to symmetry | Maximum allowance |
|---:|---:|---:|---:|---:|
| 5 | 1 | 1 | 2 | 1/18 |
| 6 | 1 | 1 | 3 | 1/12 |
| 7 | 2 | 2 | 9 | 1/21 |
| 8 | 6 | 5 | 33 | 1/18 |
| 9 | 16 | 14 | 158 | 1/18 |
| 10 | 59 | 49 | 919 | 1/16 |
| 11 | 265 | 227 | 6,427 | 1/17 |
| 12 | 1,544 | 1,354 | 50,824 | 1/15 |
| 13 | 10,778 | 9,722 | 447,153 | 4/63 |

The octahedral graph gives the maximum of `1/12`. It uses half the target budget.
The square of the cycle gives the maximum at each order from ten through thirteen.
At orders twelve and thirteen it is the only graph with that value.
At order thirteen, the graph6 code of the maximum is `L?bB@aWrBKEWEW`.
The calculation gives no upper bound for larger orders. A Python program checks the certificates with integers. These numbers have no Lean proof here.

**Upper certificate.** At a nonroot vertex, select a mark `k` from the three splits.
Use `z₀ + 2zᵢ ≤ 0` for each split `i ≠ k`.
Keep the split sum inequality.
The union of the three cones is the allowed price set.

Use total mass three on pairs of an even coloring and a repair.
Let `qᵢ` indicate different colors on ports zero and `i`.
Set the total of `qₖ` to two. The other two totals must be at most two each.
If `xₛ` is the mass of state `s`, then `x₀ + xₖ = 1` and `xᵢ ≥ xₖ` for each other split.
Thus the state masses are a convex combination of these vectors.

- Give mass one to each split.
- Give mass one to state zero and two to one split other than `k`.

The total state price is nonpositive. Use one law for each choice of marks and each root test.

- For the split sum, give mass one to each root split.
- For each omission, give mass one to state zero and distribute mass two between the two remaining splits.
  The two masses can differ.

The maximum permitted repair mass on each edge is `3λ`.
The first root law bounds the split sum. Each other law gives `F₀ + 2 min(Fᵢ,Fⱼ) ≤ 3λW` for its two splits.
Together these bounds give the median inequality.

**Lower certificate.** The program prints the root graph with root zero, edge prices and one triple `a` for each nonroot vertex.
Use lexicographic edge order. Omit the four root edges from the price list. Order each star by its neighbor labels.
Write `s = a₁ + a₂ + a₃`. Set

```text
z₀ = 2s/3,    zᵢ = aᵢ − s/3.
```

At most one entry of `a` is positive. Thus the split sum is zero and `z₀ + 2zᵢ = 2aᵢ` is nonpositive for two or more splits.
For each coloring the selected price is `2s/3 − Σ aᵢ qᵢ`.

The program checks `w(H) ≥ c + Σ aᵢ qᵢ` for all colorings in the root test.
This sum includes the selected root rates with their own coefficients.
Each has total two in that test.

The sum of the three minimum costs has lower bound `3c + 2Σ aᵢ`.
For an omission use the cost in state zero plus two times the smaller allowed split cost.
A bound of `3λW` proves necessity. The four minima from the program output give

```text
max(F₁ + F₂ + F₃, F₀ + 2 median(F₁,F₂,F₃)) / (3W) = λ*(G).
```

**Calculation.** The graph list comes from [nauty](https://pallini.di.uniroma1.it/) 2.9.3.
It tests all proper cuts and uses [orbits of roots and omissions](experiments/degree_cuts.py).
It uses each [even coloring up to color reversal](experiments/complementary.py).
For each color, Kruskal's algorithm connects the components after root deletion.
The two choices use edges of opposite colors. Thus the minimum costs add.

A linear program selects columns. Each column specifies one coloring and its repair.
The [price test](experiments/quartic_prices.py) supplies cheaper columns.

A distribution covers a product of mark sets if it gives equality at each of the listed marks.
If a distribution fails this check, the program can divide a mark set into two disjoint sets. It tests each set.
It checks upper certificates with integer numerators and a common denominator.
If this check fails, it calculates a rational solution of the active equations on the positive support.
The numerical solution selects the equations. The program checks the result against all the required bounds.

It accepts a new maximum only if an integer price certificate gives the same lower bound.

```sh
for n in 5 6 7 8 9 10 11 12 13
do
  geng -cq -d4 -D4 "$n"
done | uv run --no-project --with networkx --with scipy --with sympy python experiments/atom_prices.py
```

### The minimum repair at a monochromatic root

**General lower bound.** Let `G` be a loopless quartic graph on `n ≥ 3` vertices.
Give each of the `2n−4` edges away from the root price one. Set all other prices to zero.
Then [Lean gives](BranchRows/Minimum.lean)

```text
3(2n−4) λ*(G) ≥ 1.
```

To see the reason, give all four root edges the red color.
If no interior edge needs a repair, each color connects the other `n−1` vertices after root deletion.
Red needs `n−2` edges or more. Each blue degree remains even and positive. Thus blue needs `n−1` edges or more.
Their sum is more than `2n−4`.

Thus the monochromatic state costs one or more. The split states cost zero or more.
The median inequality gives the bound.

### Sharp rooted allowance on four blocks

**Result.** An atom with four blocks of six vertices each has `λ*(G) = 1/132`.
This is the minimum possible on 24 vertices. The [lower bound](BranchRows/Minimum.lean) is a Lean theorem.
The proof of sufficiency uses a [finite check with integer arithmetic](experiments/branch_prices.py) and the argument below.

**Graph.** Use four blocks. Block `i` is a complete bipartite graph with three vertices in each class.
Name its vertices `u(i,j)` and `w(i,j)` for the other three block indices `j`.
Join `w(i,j)` to `u(j,i)` for each ordered pair of different blocks.

Each vertex has three internal edges and one link. Each block has two links to each of the other three.

A cut of full blocks has six or eight edges. Each split block contributes three or more internal cut edges.
If only one block splits and the other three disagree, the cut contains four links between full blocks.

If the other three agree, one side lies in a single block. For two to five selected vertices the cut size is `4(a+b)−2ab ≥ 6`,
where `a,b` count the vertices of each class. Thus the graph is an atom.

Block permutations and exchange of the two classes act transitively. Set the root at `u(0,1)`.
The program uses vertex numbers from zero. Each block has three `u` vertices and then three `w` vertices in sequence by index.
The internal edge with the same color as the link identifies the split. Use labels zero, one and two.

**Repair locations.** Let `d(v)` count incident edges after root deletion. Group the first two `w` vertices of block zero together.
Each other `w` vertex has its own group.

For a group `J`, put `D = Σ_{v∈J} d(v)`.
Each edge away from the root has one `w` end. Thus the sum of the values `D` is 44.

* A row with a root split has no monochromatic vertex. Each color connects all vertices after root deletion.
* A row with a monochromatic root has one other monochromatic vertex `v ∈ J`. The root and `v` have red edges only.
  Red connects the graph after root deletion. After deletion of the root and `v`, blue connects all other vertices.
  Each of the `d(v)` edges restores blue connectivity. Select one with probability `1/d(v)`.

**State prices.** For the first inequality each split has probability one third at each vertex.
For a median test, omit one root split. For each `v ∈ J` select a label `p(v)` from one and two with price at most the median.
Such a label exists for all signed prices.

Use total mass three in the group. At the root give mass one to each of the three permitted states.
At all other vertices apart from those in `J`, give mass one to each split. At `v ∈ J` use `t = d(v)/D` and these masses.

| Monochromatic | Split `p(v)` | Each other split |
|---:|---:|---:|
| `t` | `1+t` | `1−t` |

Let `z_M` be the monochromatic price. Let `S` be the sum of the three split prices.
The price at `v` totals `(1−t) S + t(z_M + 2zₚ)`.
It is nonpositive. The program checks 73 mixtures. There is one for the first test and `3(4 + 10·2)` for the median tests.

Give group `J` probability `D/44`. Normalize its mass by three.
For each edge away from the root, its probability of repair is

```text
(D/44) · (d(v)/(3D)) · (1/d(v)) = 1/132.
```

These laws give the two price inequalities after minimization, for all edge prices and all permitted vertex prices.
The lower bound allows all even colorings and all shared repair sets. Thus the two bounds agree even with that freedom.

The [exterior obstruction](ProofAttempts.md#a-fixed-exterior-can-prevent-equal-split-probabilities) explains why the law uses more than one boundary pattern.

```sh
uv run --no-project --python 3.12 --with networkx --with scipy --with sympy python experiments/branch_prices.py
```

### Exact cost of a clean boundary on four blocks

**Written proof with [integer certificates](experiments/branch_prices.py).** Keep the root at $u(0,1)$.
Only blocks two and three have six exits with no edge at the root.
For each row exclude the specified links from the repair set.
This restriction applies to the repair edges. The original colors can use all links.

| Links excluded from repairs | Permitted edges away from the root | Sharp allowance |
| --- | ---: | ---: |
| None | 44 | $1/132$ |
| All exits of one of blocks two and three | 38 | $1/114$ |
| All exits of blocks two and three | 34 | $1/102$ |
| All links | 33 | $1/99$ |

**Lower bound in Lean.** Give all $D$ permitted edges price one and all other edges price zero.
Use zero vertex prices. A monochrome root needs a repair away from the root.
The [median inequality](BranchRows/Minimum.lean) gives $3D\lambda\ge1$.
In particular, a fixed clean cut loses the sharp unrestricted allowance.

**Upper bound.** The same 73 mixtures suffice with a change of group probabilities.
Write $c_v$ for the number of permitted edges at the partner $v$.
Each permitted edge has one partner end. Thus $\sum_v c_v=D$.

Number the partners in block zero by $3,4,5$ as above.
The certificate gives the pair group $\{3,4\}$ and singletons apart from $3,4$.
The permutation of blocks two and three fixes the root. It also gives the pair $\{3,5\}$ and the singleton $\{4\}$.
A permutation can change the split labels. Each partner has two distinct price choices, so at least one is at most the median.

Divide $c_3$ into $a+b$ with $0\le a\le c_4$ and $0\le b\le c_5$.
This is possible if $c_3\le c_4+c_5$.
Each row in the table has this property. The same proof applies to each nonempty set of permitted edges with this property.

* Give groups $\{3,4\}$ and $\{3,5\}$ probabilities $2a/D$ and $2b/D$.
* Give the singletons $4,5$ probabilities $(c_4-a)/D$ and $(c_5-b)/D$.
* Give each other singleton $v$ probability $c_v/D$. Omit groups of probability zero.

In each pair group the partners have equal conditional probability.
Thus each median test puts mass $c_v/(3D)$ on the monochrome partner $v$.
Select one of its $c_v$ permitted edges uniformly.
Each permitted edge has repair probability $1/(3D)$. The vertex price estimates hold in each group separately.

For each clean cut, restrict the resulting rows to its two sides.
The two laws already have a compatible coupling, so the [two excess sums](BoundaryPrices/README.md#the-two-sums) vanish.
The calculation tests the cost of the clean cut restriction. It gives no bound on the cost of a positive split excess in another graph.

### Three interior choices at a six-edge cut

The [flag theorem](BoundaryFlags.md#the-two-prices-on-six-edges) adds prescribed local state laws.
[Two prices](BoundaryPrices/SixFlags.lean) give the exact cost of compatibility at a fixed clean assignment.
A [test across all assignments](BoundaryPrices/Flags.lean) permits a joint choice of the boundary probabilities.
The representative theorem below concerns fixed prices without those marginal conditions.
[One new edge](CutRepairs.md) suffices if a set of new internal edges can resolve a conflict.
The [capacity theorem](BoundaryPrices/OneEdge.lean) tests the remaining budgets after the local repairs.

Set the prices in [the two price inequalities](Complementary.md#the-two-price-inequalities).
Use a shore without the root. Its cut has six edges.
No edge of the cut touches the root or belongs to the shared repair.
Internal repairs can occur on each side.

**Result.** Set the colors of the six edges. Three interior choices suffice for all exteriors.
Two suffice unless all four root edges have the more frequent color of the cut.
The same two choices work for all other root states.

Select the interiors after the prices are known. The result holds for each graph that satisfies `Quartic`.

[The theorem](BoundaryPrices/Six.lean) keeps the same minimum cost against each exterior.
Each valid completion has a replacement at no additional cost.
The replacement keeps parity, all exterior edges and the root state.
After root deletion the same repair connects each color.

**How to select the interiors.** Delete the root. For each color, count the cut edges of the color or the repair as active.
Reject an interior if a component of one repaired color has no active end.

Charge each interior the prices at its vertices and six times the price of its internal repair edges.
The exterior pays for the cut edges. [The addition rule](BoundaryPrices/Glue.lean) holds for signed star prices.

Each color must have a positive even count on the cut. Thus only counts of two and four permit a completion.
Each component of a repaired color in the shore has an even number of ends of that color.
Thus the two ends of the less frequent color are together.
The four other ends are together or split into two pairs.

1. Keep a cheapest interior.
2. If it pairs the four ends, keep a cheapest interior that avoids this pairing, if one exists.
3. Keep a cheapest interior that connects all four ends, if one exists. Omit duplicates.

**Proof.** A binary label is constant on each local component. Set its value at one end to zero.
The set of ends with value one is its [trace](BoundaryPrices/Trace.lean).
The two sides connect if and only if their only shared trace is empty.

A split into two pairs allows [only one nonempty trace](BoundaryPrices/Pairs.lean).
An exterior that permits two different pair traces permits the third by exclusive or.
Thus an exterior that blocks the first two choices blocks all pairings.
Only then can the [third choice](BoundaryPrices/Choices.lean) be necessary.

Such an exterior puts the four ends in different components after root deletion.
By parity, each component has a different edge of that color to the root.
[The root lemma](BoundaryPrices/Root.lean) thus forces all four root edges to have that color.

**Scope.** This is a bound for each color assignment. It does not select a single assignment for all exteriors or price vectors.
The proof gives no estimate for the minimum.
The two inequalities on general atoms remain open.

Buhai, Steurer and Svensson also retain different responses for subsequent use in their
[graphic TSP construction](https://hexagonmath.org/2612.01946v3), Definition 5.2 and Theorem 6.17.
Their approximation compares the output with an optimal tour. The comparison with the subtour LP remains open.

### Why the third choice can be necessary

The [integer check](experiments/three_responses.py) uses three copies of `K₃,₃` in a ring.
Connect the second side of each block to the first side of the next by a matching of size three.
The result is a simple quartic atom.

Use the first block as the interior. Set the same four cut edges to red and the other two to blue.
All four edges at the root in the second block are red. The repair contains no cut edge.

Set all exterior prices to zero. At an interior vertex of scale `a`, the first two internal edges give the price.
Equal colors cost `2a`. Different colors cost `−a`. These prices satisfy [the two tests](PriceEnvelope.lean).

Three exteriors give minimum interior charges of `−30`, `−21` and `−9`.
Each exterior has a unique minimizer. The three minimizers differ.
Thus two interior choices cannot keep each exterior minimum, even on this one atom.

Run `uv run --python 3.12 --with networkx python experiments/three_responses.py`.
The check uses integer prices and tests the two colors on the full graph after root deletion.
It tests internal color and repair masks. It rejects odd color degrees and prices above a known attainable value.
Lean proves sufficiency. The integer check proves necessity on this example.

### One price test for a laminar family

[The composition theorem](BoundaryPrices/Laminar.lean) applies to each laminar family of shores of a quartic graph.
Use the same root and the same prices for the full family. Each shore omits the root.
Each side must contain a vertex after root deletion. The cuts can have different sizes.
The repair can include cut edges.

For each shore, specify the color and repair status of each cut edge.
After root deletion let `a,b` count the active cut edges of the two colors.
An edge in the shared repair counts for each color.
If one count is zero, no completion exists.

This table gives limits on the number of retained interiors for each assignment.
At a six-edge cut let `h` count cut edges in the shared repair.

| Condition | Maximum number sufficient |
| --- | ---: |
| Arbitrary cut, positive active counts | `2^(a+b−2)` |
| Six cut edges, two of one color and four of the other | `4 · 2^h` |
| Six cut edges, one color | `8 · 2^h` |
| Six cut edges away from the root, no cut edge in the repair | `3` |

**Proof of the limits.** A [pair of traces](BoundaryPrices/Product.lean) has one set for each color.
Use a binary vector with a coordinate for each such pair. Give a coordinate value one if the interior has the two traces.
Do the same for the exterior.

The dot product modulo two equals one for a compatible pair of rows.
Only the empty traces occur on the two sides.
If connectivity fails, a shared nonempty trace gives an involution by exclusive or.
It pairs all shared coordinates, and the dot product is zero.

[Linear independence at minimum cost](BoundaryRank.lean) bounds the number of rows by the number of coordinates.
This is the [rank method of Bodlaender, Cygan, Kratsch and Nederlof](https://pure.tue.nl/ws/files/57608658/journaldeterministic_complete.pdf#page=22), Lemmas 3.13 and 3.14.
The product uses one row for the two colors. The repair is the same for each color.

Set one bit to zero for each color. This gives the first limit.
Suppose that all cut edges of one color remain active.
In the trace, the number of those edges is even.
[One more bit](BoundaryPrices/Bits.lean) follows from the others if the color has two or more edges on the cut.
If an edge of this color ends at the root, its absence saves a bit.

The [count for the two colors](BoundaryPrices/Repair.lean) gives the next two limits.
The [three-choice theorem](BoundaryPrices/Six.lean) gives the last limit.

**Composition.** Assemble the [tables](BoundaryPrices/Tables.lean) from the smallest shores to the largest.
[Test each interior](BoundaryPrices/Local.lean) with the prescribed cut data.
Require membership in the tables for each smaller shore in the family that it contains.
Keep the selected interiors. The index contains only cut data.
The entry contains only [interior edges](BoundaryPrices/Restriction.lean).

Start with a full row that satisfies parity and connectivity. Replace its interiors in the same order.
Each replacement keeps the tables for the smaller shores.
Disjoint shores do not change. No replacement increases the total price.

Thus one set of tables keeps the minimum for each root prescription.
The root price test has the same answer with or without the tables.
The bound applies to the number of interiors for one assignment.
It gives no bound on the time to find them or on the minimum price itself.

### Six minority pairs and the last connection

[Two triples](SixPortRepairs.md) select six boundary patterns.
On a clean six-edge cut of an atom with six distinct interior ports, use one visible row of each type.
[Pairwise disjoint repairs](BoundaryPrices/SixRows.lean) then connect the full shore in each color.
The choice of triples uses the [internal cuts of size three](BoundaryPrices/Internal.lean).

[The marked comparisons](SixPorts/PairLaw.lean) admit the same six boundary patterns.
The internal frequencies from that construction [leave a shortfall](SixPortRepairs.md#the-half-edge-shortfall) of half an edge in the mean.
The two proofs do not give one common law for the full repair cost.

The [two-shore theorem](BoundaryPrices/README.md#the-two-sums) includes initial repairs and permits the exterior to complete a split.
Only [two sums across all colorings](BoundaryPrices/Pool.lean) need upper bounds after the initial costs.
For each signed price test, the [selection of three rows](BoundaryPrices/RootTest.lean) also needs the root probabilities and a nonpositive mean vertex charge.
The existence of these local laws remains open.

### Uniform boundary words on a six-edge shore

Let `S` be a loopless multigraph. Six distinct vertices have one external half-edge, or stub, each.
Each vertex has degree four when the count includes stubs.
Each partition into two nonempty sets has three or more internal edges between the sets.
At each vertex, mark two of the four incident edge ends. All such choices are permitted.

A row gives a bit to each edge and stub. Each vertex has an even number of ones.
Let `x` be the six stub bits. Let `dᵥ` be the sum of the two marked bits modulo two.
The complementary pair has the same sum. The other two partitions into pairs give the sums `yᵥ` and `yᵥ + dᵥ`.

[`six_port_law`](SixPorts/Law.lean) gives one finite probability distribution with these properties.

- Each of the 32 even words on the boundary has probability `1/32`.
- At each vertex, the marked bits differ with probability `2/3`.
- The two other pair sums are each one with probability at most `2/3`.

These are unconditional probabilities. The pair bounds need not hold after the choice of a boundary word.
The result controls the vertex prices. The cost of repairs to connect the two colors after root deletion remains open.

**Why three positions suffice.** Let `K` be the intersection of the kernels of all `dᵥ` and put `U = x(K)`.
The [linear relations](SixPorts/Linear.lean) imply that `U` contains its orthogonal complement in the six-dimensional binary space.
Thus `U` has dimension three or more.
The [pivot theorem](SixPorts/Words.lean) selects three stub positions.
Each even boundary word is the sum of a word in `U` and an even word on those three positions.

**The marked pair.** [Split each vertex](SixPorts/Split.lean) into two corners, one for each pair.
A vertical edge connects them. First omit the stubs. In a second graph, connect the three selected stubs to one new vertex.
Each graph is free of bridges.

The [dart theorem](DartMatching.lean) gives a random even edge set with probability `2/3` on each edge.
The [vertical bit](SixPorts/Count.lean) equals `dᵥ`.

At the new vertex, parity and the three edge probabilities give each two-spoke pattern probability `1/3`.
The [mixture](SixPorts/Mix.lean) uses the first graph with probability `1/4` and the second with probability `3/4`.
Each even pivot word has probability `1/4`.
Add an independent uniform element of `K`. The boundary word becomes uniform and the marked comparisons stay the same.

**The other pairs.** A vertex is active if `yᵥ` vanishes on `K`.
At each active vertex, a [switch](SixPorts/Switches.lean) changes only that vertex's marked sum and preserves the boundary.
This switch keeps one of the other pair sums fixed.
If all switches keep that sum fixed, [use it as the initial mark](SixPorts/Sides.lean). At other vertices, use `dᵥ`.

The [mixture](SixPorts/Prices.lean) replaces the active marked sums with independent bits with probability `2/3` of one.
A second uniform draw from `K` gives a fair comparison at each vertex that is not active.
The switch estimates give the two bounds at each active vertex.

### Root prices with six ports at each block

**Theorem.** Use a loopless six-regular multigraph with six or more edges in each nontrivial cut.
Replace each vertex by a copy of `K₃,₃`.
Use an arbitrary bijection from the six incident edges to the six vertices of the block.
Parallel edges in the base are permitted. A block can have six different neighbors.

The [tour theorem for larger blocks](SixBlocks/README.md) uses internal cut bounds that exclude `K₃,₃`.
It gives a strict uniform margin for bounded block orders. Its conclusion concerns tour costs.

The [expansion](BranchRows/SixGraph.lean) is a [simple](BranchRows/SixSimple.lean) quartic atom.
At each root, [`six_rooted`](BranchRows/SixPrices.lean) gives the two price inequalities with allowance `1/6`.
The result includes the rings with three links at each interface and the networks with paired links.

The [joint repair test](CubicLinks/README.md#a-limit-at-four-blocks) for cubic blocks gives a reason to vary these colors.
One color on all twelve links of the four-block graph would require eighteen links for the six fixed factors.
With sufficient links, the [protected star](CubicLinks/Root.lean) gives the split inequality on a network of cubic Kotzig graphs.
There is no condition on the size of the base or on the number of branches.

For `n` vertices of the expansion, [`six_tours`](BranchRows/SixPrices.lean) gives **one tour law for all symmetric metrics**.
Its mean cost is at most `(4/3 − 2/(3n))c·x`.
Here `x` puts one half on each edge of the expansion. The result does not require optimality of `x`.

**The base colors.** Select an even edge set of the base with equal probability for each set. Color this set blue and the other edges red.
Keep this one choice for all blocks. At each block the six bits have even sum.

If the first bit is one, exchange the two colors in the local pattern.
Then four bits specify the other five.

The [base law](BranchRows/StarSix.lean) gives each of the sixteen relative patterns the same probability.
No independence between blocks is necessary. The colors on the links agree at the two ends.

**The block interiors.** Select one of three indices with equal probabilities. Use it in all blocks.
The relative pattern and the index select a [row](BranchRows/SixSamples.lean).
Each of the forty-eight rows thus has probability `1/48` at each block.

Select a [table](BranchRows/SixTables.lean) from the signed prices and the omitted root state.
The [price law](BranchRows/Laws.lean) bounds the mean star charge by zero at each vertex other than the root.
At the root the other three states occur sixteen times each.
The same [checker](BranchRows/Checks.lean) verifies the twelve-row and forty-eight-row tables.

A block without the root connects each color internally after repair.
The root block connects each color to the exterior after root deletion.
[Each internal edge](BranchRows/SixLocal.lean) and each link of the root block occurs in the repair at most eight times in each table.

**The other links.** Remove the root block from the base.
There are [three disjoint connected sets of edges](BranchRows/SixRepair.lean), each of which spans the other blocks.
The [trace estimate](TraceFee.lean) uses zero pair correlations on the base.
It bounds the mean price of the two repairs by one third of the minimum spanning tree price.
The three disjoint sets bound this tree price by one third of the total price of the other links.

Use the union of the repairs for the two colors.
Let `A` be the total price of all internal edges and the links incident to the root block.
Let `B` be the total price of the other links.
The [mean repair price](BranchRows/SixRepairCost.lean) is at most `A/6 + B/9`.
This is at most `(A+B)/6`.

[The two colors connect](BranchRows/SixJoined.lean) after deletion of the root vertex.
A [permutation of the root block](BranchRows/SixRelabel.lean) permits each choice of root.
The four choices of omitted state give [the root price reply](BranchRows/Response.lean).

**Scope.** The even sets of the base have equal probabilities. The even sets of the quartic graph can have different probabilities.
The internal tables use the fact that each vertex has one port.
With two ports at a vertex, [equal probabilities can fail the price test](ProofAttempts.md#equal-probabilities-on-a-six-edge-cut-can-violate-a-vertex-price).
The proof gives no optimum allowance for this class. The bound on general atoms remains open.

### Root prices on cubic networks with paired links

**Theorem.** Let the base be a loopless cubic multigraph with edge connectivity three or more.
Replace each vertex by a copy of `K₃,₃`. Give each of its six vertices one external link.
Group these six vertices in three pairs.

Give one pair to each incident base edge.
Each base edge joins its two pairs by a bijection of choice.

The [resulting graph](BranchRows/Blocks.lean) is an [atom](BranchRows/BlockCuts.lean).
At each root it meets [the two price inequalities](BranchRows/Network.lean) with allowance `1/6`.
This includes arbitrary nonnegative edge prices, signed vertex prices and monochromatic root states.
The two colors use the same repair after deletion of the root.

For `n` vertices, [`blocks_tours`](BranchRows/Network.lean) gives one tour distribution for all symmetric metrics.
Its mean cost is at most `(4/3 − 2/(3n))c·x`, where `x` puts one half on each edge.
The point `x` need not minimize the subtour objective.

**The cuts.** Two split blocks supply six or more internal edges.
A cut of full blocks has two links for each base cut edge.

Suppose that only one block splits. If the other blocks have two labels, give the split block the cheaper label.
At most one incident base edge then crosses. Two or more other base edges cross. These supply four or more links.

The split block contributes three or more internal edges.
If all other blocks have the same label, let `a,b` count vertices of the opposite label in the two classes.
The cut has `4(a+b) − 2ab` edges. This is six or more for `2 ≤ a+b ≤ 5`.

**The links.** Select the block that contains the root.
Use a [cover by perfect matchings](FrameCover.lean) on the base. Each base edge occurs in one third of the rows.
In each row the complement of the matching is a union of disjoint cycles.

After contraction of the cycles, each nontrivial cut has four or more edges.
Indeed, the matching cover has mean one on each three-edge cut. Each matching uses an odd number of these edges.
Thus each matching uses one edge from that cut. The other two edges belong to the cycles.

Do not use the matched edge at the selected block for a connection.
On the contracted graph a partition into `p ≥ 2` parts has `2p − 1` or more available edges.
This gives two disjoint sets of connections. Give one set to each color.

The two links of each matched edge have the same color. For matched edges in no set of connections, the color is free.
Each unmatched base edge has one link of each color. An independent fair bit selects the order.

Each color connects the exterior. **No repair uses a link between exterior blocks.**
Deletion of the designated base vertex leaves its cycle as a path. The excluded edge does not occur in the two sets of connections.
The [frame proof](FrameCover.lean) establishes this for each row.

**The internal edges.** Exchange the color names in a block to put the matched pair in color zero.
There are three choices of the pair and four choices for the two free bits.
The [twelve local patterns](FrameAverage.lean) have equal probability at that block.
Patterns at neighboring blocks share the colors of their links.

The number of pairs across the bipartition is one or three.
The [tables](BranchRows/Tables.lean) cover the two layouts, all root positions and all four choices of an omitted root state.

The [kernel checks](BranchRows/Checks.lean) read 24 hexadecimal digits for each row.
From the low end, nine bits give the internal colors. The next nine and six bits identify internal repairs and link repairs.
The two 36-bit fields give a parent and a height at each position for each color.
A strict decrease in height proves that each path ends at its target.

* In each exterior block, each color connects all six vertices internally after repair.
* In the selected block, the deleted position stands for the contracted exterior.
  Each color connects the five other positions to it. No path uses the deleted vertex.
* Each color degree is even before repairs.
  Each internal edge occurs in at most two of the twelve repairs.
  Only the selected block can charge its links, also in at most two rows for each link.

**The signed prices.** At a vertex other than the root, the link is port zero.
The [price estimate](BranchRows/Laws.lean) selects one other port from the signed prices.
Its color agrees with the link in four rows. Each other port agrees in four or more rows.
Let `Dᵢ` indicate different colors at the link and port `i`.

The [price bound](PriceEnvelope.lean) has the form `a(2−3Dᵢ) + b(3Dⱼ−2)` with `a,b ≥ 0`.
For the selected port `i`, the first term has mean zero. The second term has nonpositive mean.

The table can use the same rows for all choices at all but two positions.

At the root the three selected states occur four times each.
Use one law for each omission.
For each state, select a cheapest row from all four laws.

Each triple of minima has nonpositive sum after subtraction of the budget.
The [root reply](BranchRows/Response.lean) follows. A global exchange of colors realizes the requested orientation.

This result permits branches, parallel base edges and independent twists on the links.
The base need not have a Hamiltonian cycle.
The theorem does not determine the best allowance for these graphs.
A ring with three links at each interface does not have the specified pairs of links.

### Two trees after root deletion

For a partition of the other vertices into `p ≥ 2` parts, the sum of the initial cut sizes is `4p` or more.
The four root edges contribute four. Thus `2p − 2` or more internal edges join different parts.
By the [Nash-Williams–Tutte theorem](https://academic.oup.com/jlms/article-abstract/s1-36/1/445/828412), two disjoint spanning trees exist.
They use all `2n − 4` internal edges.

If one tree is `T` and the internal red set is `R`, the repair `H = R △ T` suffices.
The red graph receives all of `T`. The blue graph receives the other tree.

**A fixed tree pair fails.** Use the complete graph on five vertices.
In a triangle away from the root, mark the two triangle edges at each vertex.
Two triangle edges have the same tree color for each fixed pair.

If these edges have different colors in a sample, `H` contains one or more of them.
The separation probability must be `2/3`. Thus one of the two edges has repair probability `1/3` or more.
A simultaneous color reversal preserves this bound.

**Octahedral graph.** Use the edges below in the stated order.
The two-digit label `uv` means the edge with ends `u,v`.
The first four are the root edges. Each price vector below has integer entries.

```text
edges   02 03 04 05   12 13 14 15 24 25 34 35
w        0  0  0  0    6  6  6  6  6  6  6  6
z₁ = (−2,−2,1,1)     z₂ = z₃ = z₄ = z₅ = (2,2,−1,−1)
```

There are 64 even colorings up to reversal and 45 spanning trees after root deletion.
For each coloring, minimize the price of the blue edges in a spanning tree.
Add the minimum price of the red edges in a second tree and the state prices.
The four minima are `(6,−6,3,3)`. The median test gives `(6 + 2 · 3)/(3 · 48) = 1/12`.

**A variable pair can cost more.** Keep the same edge order. Change the prices to

```text
w        0  0  0  0   21 21 21 21 21  9  9 21
z₁ = (2,−4,−1,5)     z₂ = z₅ = (8,8,−4,−4)
z₃ = (4,10,−8,−2)    z₄ = (4,10,−2,−8)
```

Of the 45 trees, 28 have a tree as complement.
For each coloring, minimize `w(R △ T)` for these 28 choices.
The four minima with state prices are `(20,−22,11,11)`.
The median test needs `42/(3 · 144) = 7/72` or more.
This is more than the unrestricted maximum `1/12` for this graph.

With independent trees for the two colors the minima are `(5,−22,−10,2)`.
The restriction increases the necessary allowance. The `1/6` question stays open for variable pairs.

### One twelfth on the square of a cycle

For each `n ≥ 8`, the square of the cycle has `λ*(G) ≤ 1/12`.
The constant is sharp over this family by the [lower bound](#a-lower-bound-on-the-square-of-a-cycle) below.
This is a bound on the root test. It does not give a new minimum tour cost on a Hamiltonian graph.

The [Lean theorem](BandPrices.lean) `twelve_prices` permits the coefficient twelve for the two price inequalities.
It uses root zero. Rotation puts the selected root at zero.
For nonnegative edge prices, `rooted_prices` gives the hypothesis of the [splice theorem](PriceSplice.lean).
The same repair set works for the two colors after root deletion.

**Four laws.** Number the vertices from `0` to `m = n−1`.
Order the [ports](BandGraph.lean) by the steps `+1,+2,−1,−2`.
For each omitted root state `k`, use [twelve samples](BandLaw.lean) with equal mass.
Each other root state occurs four times.

At each nonroot vertex, each split occurs four times. State zero has mass zero.
Each edge belongs to one repair set. The sets partition the edges.

For each state, select the [cheapest sample](BandAverage.lean) with that state from the four laws.
Deduct `W` from each selected cost. The sum for each triple of states is nonpositive.
Indeed, the law for this triple has nonpositive total vertex price.
The twelve repairs have total price `W` before multiplication by twelve.

The sum for the three splits proves the first inequality.
The sum for state zero and each pair of splits proves the second inequality.
A color exchange then gives the specified root colors.

**Construction.** Select a [word](BandWords.lean) of length `n` on the six labels `0,…,5`.
It uses each label. Each four consecutive positions in the linear order have distinct labels.
The end conditions are as follows.

| Omitted state | First three | Last three | Labels for a blue chord at zero |
|---:|:---:|:---:|:---|
| 0 | 023 | 451 | 0, 1 |
| 1 | 023 | 250 | 0, 1 |
| 2 | 042 | 351 | 0, 1, 2, 3 |
| 3 | 042 | 341 | 0, 1, 2, 3 |

The proof supplies words of lengths eight to eleven. A second copy of the first four positions extends a word by four.

Use two copies of each label `h`.
The [bit](BandBits.lean) `tᵢ` of the chord `(i−1,i+1)` is zero for blue and one for red.

At zero use the table. Elsewhere set `tᵢ = 0` if and only if `h` occurs in position `i−1` or `i`.
Give the short edge `(i,i+1)` bit `tᵢ xor tᵢ₊₁`, with cyclic indices.
Parity follows at each vertex. Four consecutive labels give the [interior split counts](BandLocal.lean).

**Repairs.** If `2 ≤ i ≤ m−2` and `tᵢ = tᵢ₊₁ = 0`, then position `i` has label `h`.
[Give](BandPay.lean) edge `(i,i+1)` to its first copy and edge `(i,i+2)` to its second.
The short edge `(i+1,i+2)` is red. Thus each copy connects the two sides in red.

Give the short edges at positions `1` and `m−1` to different copies of the endpoint label.
This label is four for `k = 3` and zero for `k < 3`.
Put each remaining edge in one set to complete the partition.

The [connectivity proof](BandLinks.lean) tests cuts on vertices `1,…,m`.
In red, a cut change between two consecutive ones implies that each bit on `1,…,m` is one.
But each label occurs. Thus one of those bits is zero.

In blue, every interior zero has two neighbors with different bits.
The blue chord and one blue short edge connect all three vertices.
Thus each cut that avoids its repaired color is constant on `2,…,m−1`.

A change at an end requires the closing chord `(m,1)` to have the tested color.
The two end repairs prevent simultaneous changes. This proves connectivity.

### A lower bound on the square of a cycle

The [square of a cycle](#the-square-of-a-cycle) is an atom for each `n ≥ 7`.
Its allowance satisfies

```text
n even    λ*(G) ≥ (n − 4) / (6(2n − 4))
n odd     λ*(G) ≥ (n − 5) / (6(2n − 5)).
```

The two bounds tend to `1/12`. Thus no smaller constant suffices for all large atoms.
The finite calculation gives equality for `8 ≤ n ≤ 16`.
The proof below gives only the lower bound in general. It is a written proof.

**Colors and prices.** Use the root `0`. Set `N = n − 2`.
The short edge `(i,i+1)` has bit `aᵢ`. The chord `(i,i+2)` has bit `bᵢ`. Use indices modulo `n`.
Color reversal preserves each state and each repair.
Thus the [parity formula](#the-square-of-a-cycle) permits the choice

```text
aᵢ = bᵢ₋₁ xor bᵢ.
```

Use red for one and blue for zero. The bit `bᵢ` indicates different colors on the two forward edges at vertex `i+1`.
In the median test omit the root split that pairs the two short edges.
Give each internal edge price one. For odd `n`, change the price of the short edge `(N−1,N)` to zero.

Select the even indices `I = {2,4,…,2⌊(n−4)/2⌋}`.
At vertex `i+1` for `i ∈ I`, use the state price `bᵢ − 2/3`. All other prices at vertices are zero.
This price has value `−2/3` on state zero and one split, and `1/3` on the other splits.
It satisfies the two inequalities.

**Claim.** For each of the three permitted root states, the repair price is `|{i ∈ I : bᵢ = 0}|` or more.

Delete the root. For odd `n`, contract the free edge and retain parallel edges.
Let `v,e` count the vertices and edges of the result.
Let `h` count the components of the red graph plus the components of the blue graph. Include isolated vertices.

A repair edge joins components of at most one color. It decreases `h` by at most one.
Thus the cost is `h − 2` or more.

The sum of the two cycle space dimensions is `e − 2v + h`.
For even `n`, this equals `h − 2`. For odd `n`, it equals `h − 1`.
Thus an independent set of monochrome cycles gives a lower bound on the repair cost, with a deduction of one for odd `n`.

**Intervals.** Select all indices in `I` with bit zero. Include index zero if `b₀ = 0`.
For even `n`, also include `N` if `b_N = 0`.
Consecutive selected indices `j < k` have distance two or more.
Use short edges with indices `j+1,…,k` and chords with indices `j+1,…,k−1`.

The red edges in this interval have even degree at each vertex.
Indeed, the short edge bits are the differences of consecutive chord bits, with zero at each end of the chord word.
If a red edge occurs, there is a red cycle. If there are no red edges, there is a blue triangle.
Different intervals use disjoint edge sets.

**Odd order.** If there is a last selected index `j`, then `j ≤ N−3`.
Use the short edges and chords with indices `j+1,…,N−2`.
After contraction, each unmerged vertex has even red degree. The degree sum gives even red degree at the merged vertex.

This gives one more cycle. In blue alone, the last short edge and the last chord give a parallel pair.

If `b_N = 0`, the chord with index `N−1` and the short edge with index `N` have the same color.
They give a further parallel pair. These edges are disjoint from all previous cycles.

**Count.** Let `k` count the zeros in `I`, and let `u` count the zeros at indices `0,N`.
For even order, the intervals give `k + u − 1` or more cycles.
For odd order, the intervals and the terminal cycles give `k + u` or more.
After the deduction, the cost is `k + u − 1` or more in each case.

If `u = 0`, the two boundary chords are red.
The omitted split is the only possible root split with these two red chords and two blue short edges.
Thus the closing chord `(n−1,1)` has bit `b_{n−1} = 0`.
It gives one more independent blue cycle, since the preceding cycles omit it.

To check this last cycle, select consecutive ones at positions `p < q` in `b₀,…,b_N`.
Blue edges connect `p+1` to `q+1`.
For distance one use a short edge. For distance two use a chord.
At larger distances use the chords at `p+1` and `q−1` and the blue short path on vertices `p+2,…,q`.

These connections give a blue path from `1` to `n−1` before contraction. Contraction preserves the connection.

This proves the claim. Addition of the state prices gives `Fₛ ≥ |I|/3` for state zero and the two allowed splits.
Thus the median test needs `λW ≥ |I|/3`.
The bounds follow from `W = 2n−4` for even order and `W = 2n−5` for odd order.

### Why one law for all marks can fail

The construction above uses the same law for all choices of nonroot marks.
That restriction fails on some atoms, even with free repairs.

In such a law, each of the three pairs at each nonroot vertex must have separation probability `2/3`.
The three indicators sum to two at a split and zero at a monochrome vertex.
Thus each nonroot vertex must split in each sample of positive mass. Its three splits have equal probability.

On a quartic bipartite graph the two sides have equal size.
The red degrees sum to the same value on the two sides.
If each nonroot red degree is two, the root red degree must also be two.
This excludes each root test that requires monochrome mass `1/3`.

The graph `K₄,₄` is an atom. A smaller shore of size `s = 2,3,4` has at most `⌊s²/4⌋` internal edges.

The octahedral graph gives a second obstruction.
Write its three independent pairs as `{r,h}, A, B`, with root `r`.
Omit the root split that pairs the two vertices of `A` together.
At `h` this same split must occur with probability `1/3`.

After a possible color exchange, the two red edges at `h` go to `A`.
Each of `A` and `B` has total red degree four.
The red edges between them contribute equally to these sums.
Thus the root must send two red edges to `B` and none to `A`.
It has the omitted split, a contradiction.

These obstructions concern only independence from the marks. The exact calculation permits the law to depend on them.

### A parity bound for the three split prices

The [split price theorem](PartPrices.lean) applies to a quartic graph with a proper edge coloring by four colors.
Each triple of colors must connect the graph.
Use the three divisions of the colors into complementary pairs.
Each vertex has three different splits. Thus the sum of its [three state prices](PartColors.lean) is nonpositive.

Delete the root. For a level `t ≥ 0`, let `P` contain the edges with price above `t`.
Give the edges at the root price zero. The edges at or below the level give the connected parts.
Include isolated vertices. Let `m` count the parts and `q` count the parts of even size.

The theorem proves `D₁ + D₂ + D₃ ≤ 0` if each level satisfies

```text
2(m + q − 1) ≤ |P|.
```

The [cut count](PartWidths.lean) gives a necessary condition for failure of this test on an atom.
Some level has an even part with six edges in its cut before root deletion.
Indeed, the sum of the cut sizes is at most `2|P| + 4`.
Each odd part contributes four or more. Each even part contributes eight or more unless its cut has size six.

Each part excludes the root. A perfect matching implies that the number of vertices is even.

A common price on all interior edges passes the test.
The [level theorem](JointFee.lean) permits arbitrary nonnegative prices and ties.

**All prices on a class.** The [binary plane proof](ThreeLines.md) removes the test on `m + q` for a class of proper colorings.
Each union of three colors must have minimum cut three.
If three shores each have width four in that union, none can have width six in the full graph.
The [six deficits](TripleLines/Six.lean) pay for all even parts of width six.
The [reserve](TripleLines/Budget.lean) covers the four edges of the root.
It also survives [recursive joins](TripleLines/Splice.lean) with common colors on the four ports.

The [split inequality](TripleLines/Root.lean) follows for all admissible prices.
The [tour theorem](TripleLines/Tours.lean) also gives a strict ratio for all metrics with one list of `6n` tours.
The [fixed coloring can fail](ThreeLines.md#why-minimum-cut-three-alone-fails) even on a bipartite atom.
A [parity switch](Rungs/Switch.lean) gives [five fourths](Rungs.md) on that entire family without the six-factor test.
The median inequality remains open.

**Proof of the count.** First include the root as a singleton. Write `M = m + 1`.
For one triple of colors, label the components of each pair after contraction of the parts.
Let `a,b,c` be the three label counts. The [three-set bound](PartTriple.lean) gives

```text
2(a + b + c) ≤ M + q + 4.
```

The three edge sets require only a connected union and components of even size in each set.

On the three label sets use functions with values in the field of two elements.
Add their values at each part. The [kernel](PartDimension.lean) has dimension two.
In a relation, each function is constant along the third edge set because the other two functions are constant there.
Connectivity makes all three functions constant, and their sum is zero.

Use the diagonal bilinear form on the parts with each part size modulo two as its coefficient.
The product of two label functions has sum zero on the vertices.
Their two color pairs share a color. On each component of this color the product is constant.

Thus the form vanishes on the image of the addition map.
The [radical](PartOrthogonal.lean) has dimension `q`. Thus the image dimension is at most `(M + q)/2`.

Subtract one from each pair count to get its connection deficit.
Each pair occurs in two triples. The [sum of the six deficits](PartCounts.lean) is at most `M + q − 2`.

Each pair has degree two at the root.
[Removal of the root](PartRoot.lean) preserves the count because its two neighbors stay connected in the pair.
Thus the [interior sum](PartSix.lean) is at most `m + q − 1`.

At each level this sum bounds the necessary repairs across the three divisions.
The [joint repair theorem](InteriorEdgeRank.lean) gives total repair cost at most `W/2` if the level test holds.
The three budgets total `3W`, and each repair has coefficient six.

### Why the choice of four colors matters

The example and the change of colors have direct proofs here. These proofs have no Lean formalization.

Use an even number `b ≥ 6` of disjoint squares, with positions `0,1,2,3` in cyclic order.
On each square give edges `01,23` color A and edges `12,30` color B.
Exchange A and B on one square.
From each square to the next, add an edge of color C from position zero to one.
Add an edge of color D from position two to three. Use cyclic indices for the squares.

This cubic graph is bipartite by position parity. Its minimum cut has size three.
Two split squares contribute four cut edges.
One split square needs a cut edge between squares, since the other squares give a chain.
Without a split square, two or more changes of side contribute two edges each.

Use two copies. Join each vertex to its copy by a vertical edge of the missing color C or D.
The graph is simple, bipartite and quartic. For the two layer sets `U,V`, the cut size is

```text
|δ(U)| + |δ(V)| + |U △ V|.
```

If the two layer sets are nonempty and proper, the first two terms give six or more.
For the other cuts, exchange the shores and layers as necessary to get one empty layer set.
A set of two vertices in the other layer has four cut edges or more there.
Larger sets give six or more in total, even for a full layer.
Thus the graph is an atom.

Each triple connects each layer. Omission of C or D leaves the squares and a ring of links.
With C and D, each choice of A or B gives one cycle through the layer.
The two paths exchange positions an odd number of times, `1` or `b−1`.
Each triple retains vertical edges.

Select a root. Give price one to each horizontal edge that does not touch the root. All other prices are zero.
Then `W = 12b − 3`. Contract the free vertical edges after root deletion.

The layer without the root supplies each base edge. The other layer adds no new connections.

The pair AB has `b` components. Each of AC, AD, BC, BD is a forest of `3b` edges on `4b` vertices.
Each forest is a proper subset of a cycle through the layer. The pair CD has `2b` components.

The six deficits sum to `7b − 6`, which exceeds `W/2`.
An edge can help only the opposite color. A common repair cannot decrease this sum.
Each division has probability `1/3`.

The fixed law has a lower bound on the allowance of `(7b − 6)/(3(12b − 3))`, with limit `7/36`.

**A different coloring on the same graph.** Give all verticals color D and all links between squares color C.
Use A on edges `01,23` and B on edges `12,30` in each square. Exchange A and B in the second layer.

After contraction, AB, AD and BD each have `b` components, one for each square.
In AD and BD the square at the root loses one edge and remains connected.
CD has `2b` components.

AC and BC each connect the graph. They contain the links and omit only one square edge at the root.
The six deficits sum to `5b − 4`. This meets the budget for the same prices.

The first coloring exceeds the budget. The second satisfies it.

### Three matchings and vertex prices

A related repair bound fails even for three fixed perfect matchings with a connected union.
Use vertices `u,v` and three disjoint complete graphs on four vertices.
Color each complete graph by its three perfect matchings.
In block `i`, remove an edge of color `i`. Join one end to `u` and the other to `v` with edges of color `i`.

Give `u,v` price one and all other vertices price zero. The edge price is the sum of the two endpoint prices.

The pair that omits color `i` isolates block `i`.
Each of the other two blocks gives a path from `u` to `v`.
Thus each pair needs a repair of price one. The three repairs cost three against total vertex price two.

In a contraction argument the cheaper edge at a restored vertex can have its two ends in the same component.
It cannot replace a necessary connection. This is an obstruction for the fixed triple on a cubic graph.

### A test before contraction

The [ordered test](FirstPairs.lean) uses previous connections.
A stronger requirement tests each interior edge before contraction.
The probability of different components for the two ends in the opposite color must be at most `1/3`.
Delete the root before this test.

Use the square of the cycle of order twelve, with root zero. Order each star by increasing neighbor number.
Give chords `(i,i+2)`, for `i = 1,…,9`, the prices `8,4,8,2,8,2,8,4,8`.
Give chord `(1,11)` price ten.
All other edges have price zero. Thus `W = 62`.

Let `Q` be the total price of edges with ends in different components of the opposite color. Use these admissible state prices.

```text
vertex       state 0    1    2    3
1                 14  −10   −7   17
2,4,6,8            8   −4  −10   14
3,5,7,9            2   −1   −1    2
10                 8   14  −10   −4
11                14   17   −7  −10
```

Omit root split three. At each other vertex, mark the split with the highest price.
The mark constraints make the expected sum of the selected prices nonpositive.

The integer enumeration has no Lean proof here.
Assign arbitrary bits `bᵢ` to the chords `(i,i+2)`. Give edge `(i,i+1)` the bit `bᵢ₋₁ + bᵢ` modulo two.
The parity equations give these short-edge bits up to a common flip.
A reversal of all colors exchanges the two choices as the chord bits range through all words.

For each of the 4,096 words, count `Q` by a component search in each color.
Add the selected state prices to `3Q`. The four minima in root state order are `64,64,64,10`.
Only the first three states are allowed. Thus `3 E[Q] ≥ 64`.

Some edge has failure probability `≥ 64/(3·62) = 32/93 > 1/3`.
This excludes the simultaneous test before contraction. The ordered test can use previous connections.

## Local constructions for a root

### Paths to two vertices

Delete the root. Select two vertices `a,b` in the remaining graph. They can coincide.
Keep them fixed for each distribution. Each choice of marks and each root test can use a different pair.

At each vertex `v`, mark two incident edges. Read the colors before root deletion.
The probability of different colors on the two edges must be `2/3` or more.

* In each sample, each color on the marked pair at `v` must give a path from `v` to `a` or `b`.
  A path of length zero is permitted. The path cannot contain the root.
* Count the colors with no path from `a` to `b` after root deletion. The mean count must be at most `1/3`.

The [rank theorem](PairAnchors.lean) gives the bound `(m−1)/3` on the mean total deficit for each partition into `m` parts.
For the proof, put the pair `ab` first. Then use the other pairs `av`.
The first pair costs at most `1/3` in the mean.

For each other pair, a unit cost for a color implies no path in that color from `v` to `a` or `b`.
Then the two marks at `v` have the other color. This has probability at most `1/3`.
The [ordered pair theorem](FirstPairs.lean) gives the result.

Keep the parity, root and [two local pair conditions](#a-weaker-partition-test).
The theorem `prices_of_two_vertices` then proves the two price inequalities.
For a general atom the existence of the distributions remains open.

The [integer checks](experiments/anchor_laws.py) cover all 1,653 atoms through order twelve.
Symmetry reduces the count to 58,375 root tests.

The tests use one vertex for the split sum and two distinct vertices for the median.
Each selected vertex has the two colors in each sample.
Each component with an edge contains a selected vertex.
One color or the two colors connect the selected vertices in each sample.

The program uses the same mark sets and rational checks as the [price calculation](#exact-allowance-on-small-atoms).
The only repair edge in this calculation measures a missing connection between the selected vertices.

```sh
for n in 5 6 7 8 9 10 11 12
do
  geng -cq -d4 -D4 "$n"
done | uv run --no-project --with networkx --with scipy --with sympy python experiments/anchor_laws.py
```

### The exact rank test on terminals

Use a finite distribution of colorings. Select a nonempty set of vertices as terminals.
At each nonterminal, the probability of a monochromatic star must equal `1/3`.
Count all the initial edges. Include the edges at the root.

Delete the root for the path test.

For each color and sample, join two terminals if a path of this color connects them.
The path can use nonterminals.

The [full color rank bound](TerminalColors.lean) holds if and only if these two conditions hold.

* In each sample of positive weight, each nonterminal has a path to a terminal in each color on its initial star.
* On the graphs of terminal pairs, each partition into `m` parts has mean total deficit at most `(m−1)/3`.

For one terminal the second test is automatic.
For two terminals, it counts only the colors without a path between them.
The case of monochromatic probability `1/3` at all nonroot vertices has a stronger conclusion.
In each sample of positive weight, each color must connect all nonroot vertices or have no edges except loops.

**Proof.** The [general result](TerminalProjection.lean) permits arbitrary nonnegative state weights and a common isolation allowance `t`.
For the [upper bound](TerminalRank.lean), select one vertex from each part without a terminal.
Only a vertex without a path to a terminal can add a new component label.
Its mean contribution is at most `t`.

For necessity, put each nonterminal in a singleton part.
Each isolated nonterminal keeps a distinct label. In the mean, those labels use the full allowance for the new parts.
Thus the same rank bound applies to the partition of the terminals.

[Add one vertex](TerminalPaths.lean) to the terminals. Use the partition that puts this vertex alone.
A missed path in a different state of positive weight would put the mean above the allowance.

This result applies to `ColorRank`. The weaker price test `EdgeRank` has a different budget for each partition.
The theorem tests a distribution. Existence for arbitrary atoms remains open.

### The minimum allowance at a split root

Write `N` for the number of nonroot vertices. Let `q(v)` be the probability that all edges at `v` have one color.
Use the stars before root deletion and the [edge test](#a-weaker-partition-test) after deletion.
The [limit on the sum](StarAllowance.lean) is

```
Σ_{v ≠ r} q(v) ≤ (N−1)/3 + q(r).
```

For a proof, test the partition into singletons.
The graph after root deletion has [2N−2 edges](EdgeIsolation.lean) between distinct vertices.
Each missing color at a vertex gives a singleton component.
If the color is missing at all nonroot vertices, subtract one from this count.
This can occur for at most one color and only at a monochromatic root.

Select a pair at each nonroot vertex with separation probability at most `2/3`.
Agreement occurs on a monochromatic star or at the split of this pair.
Thus the sum of the probabilities of the selected splits is `1/3 − q(r)` or more.
Thus a law with three uniform splits at the root must use a selected split at some nonroot vertex.

**One terminal.** Select one nonroot vertex `a`. Set `q(v) = 1/3` for each other nonroot vertex.
The [edge and color rank tests](OneTerminal.lean) are equivalent.
The singleton partition suffices for the edge test.
If `q(r) = 0`, each sample of positive weight must have the two colors at `a`.

In fact each nonterminal uses its full allowance in the singleton partition.
If a color at this vertex has no path to `a`, this sample needs one more component label.
This contradicts the total bound. These paths suffice by the [terminal theorem](#the-exact-rank-test-on-terminals).

### The terminal can depend on the marks

The octahedron `K₂,₂,₂` gives a sharp example.
Its parts are `{0,3}, {1,4}, {2,5}`. The root is 0.
At each nonroot vertex, the mark pairs the edges to the same part.
Require separation of each marked pair with probability `2/3` and give each root split probability `1/3`.
Use the one-terminal condition above.

Only vertex 3 can be the terminal.
The following three samples have equal weights. Use blue on all edges without red.

| Red edges | Vertices with one color |
| --- | --- |
| 01, 02, 12, 23, 24, 34 | 2, 5 |
| 02, 05, 13, 15, 24, 34 | None |
| 01, 05, 12, 13, 15, 23 | 1, 4 |

Each color connects its incident vertices after root deletion. Each color has vertex 3 on a path.
The root and vertex 3 have all three splits. At the other vertices the marked split does not occur. Each has one color in one sample.
This gives equality in the limit on the sum.

**Obstruction at a neighbor.** Orient the edges from each part to the next in cyclic order.
Let the terminal be a neighbor of the root.

At each of the four nonterminals, the probability of agreement on the mark is `1/3`.
The monochromatic event uses that full probability. Thus the marked split does not occur in a sample of positive weight.
Red indegree equals red outdegree at each nonterminal.

With probability `2/3` the red degrees also balance at the root, hence at the terminal.
The red count between consecutive parts has a constant value `d`.
The terminal and the root have two colors. Thus `d` is one, two or three.

* For one or three, each part has one monochromatic vertex.
* For two, a part with a monochromatic vertex has two such vertices.
  With none, each color gives a perfect matching between each two consecutive parts.
  The composition of the three matchings gives the identity for one color and a swap for the other.
  Thus one color has two triangles. After root deletion one component has no path to the terminal.

Thus each sample with balance at the root has two or more monochromatic vertices.
In each other sample the root has red indegree two and red outdegree zero, or the converse.
If all stars had two colors, the two red counts at the root part would be one and three.
The part without the root or terminal would have count two on each side, a contradiction.

This gives a lower bound of `(2/3)·2 + 1/3 = 5/3` on the mean count. The limit is `4/3`.

The argument for the octahedron is a direct calculation. The general inequalities have Lean proofs.
The terminal cannot always be a neighbor.

### A free choice of one terminal can fail

Use the [line graph of the triangular prism](PrismStars.lean). Number the prism edges in the order
`aa′, bc, b′c′, ab, cc′, a′b′, ca, bb′, c′a′` from 0 to 8.
Take root 0. Order the four neighbors of each vertex by number.
At vertices 1 through 8, pair the first neighbor with the neighbor in position
`2,2,2,4,2,2,4,2` in vertex order. Positions start at one.

Use the one-terminal condition with uniform root splits and marked separation `2/3`.
In each positive sample, at most one nonroot vertex can have the split of its marked pair.
In fact agreement at a nonterminal uses all its probability on monochromatic stars.
Each color connects its incident vertices through the terminal.

[Ten free bits](PrismStates.lean) suffice to check the 1,024 even edge sets.
For each root split, count the monochromatic nonroot stars.
Keep only samples with the connections and the limit of one marked split.

| Partner of neighbor 3 at the root | Lower bound |
| --- | ---: |
| 5 | 3 |
| 6 | 4 |
| 8 | 1 |

The lower bound on the mean is `8/3`. The seven nonterminals use `7/3`, and the terminal always has the two colors.
This rules out one terminal even with a free choice. The seven equalities are essential to this test.
The [ten cuts](PrismMasks.lean) detect a missing connection in each sample below its lower bound.
The [terminal theorem](PrismShoreTest.lean) excludes these samples. The [contradiction](PrismTerminal.lean) applies to arbitrary nonnegative sample weights.

**With more terminals.** Use root 0 and the same marks for the [test before deletion](#two-connected-colors-before-deletion).
Number the 18 edges from zero in lexicographic order of their endpoint pairs.
Use the three red sets `X,Y,X △ Y` with equal probabilities.

```
X  = {2,3,5,7,8,10,14,15}
Y₆ = {0,2,5,6,8,9,13,16}
Y₈ = {1,3,4,5,8,11,13,16}
```

Take `Y = Y₆` or `Y₈`. Each color has one component on its incident vertices before and after root deletion.
Each marked pair has different colors in two samples. Each root split occurs in one sample.
With `Y₆`, the vertices with two colors in all three samples are `0,1,2,6`. With `Y₈`, they are `0,1,2,8`.

For neighbor `t = 6`, select `Y₈`. For each other neighbor, select `Y₆`.
Then `t` has one color in one sample. This accounts for all agreement on its mark.
Use vertex 1 as the second fixed vertex with two colors.
This positive check uses direct enumeration of the edge lists.

## Connected colors and three samples

### Two connected colors before deletion

Use the [hypothesis](TwoLive.lean) on the full graph. Select adjacent vertices `s,t` in this order.
Mark two distinct incident edges at each vertex. Select a third vertex `a` and a probability law on even red and blue edge sets.
The choice of `a` can change with the marks and with `s,t`. It must stay fixed across the samples.

* In each sample, each color connects all vertices where it occurs. The two colors occur at `s` and `a`.
* At each vertex, the marked edges have different colors with probability `2/3`. Each incident pair has probability `2/3` or less.
* At `t`, agreement on the marked pair requires agreement on all four edges.

[The conditional tour theorem](LivePrices.lean) uses this one hypothesis for simple quartic atoms of order at most `n`.
It gives a tour distribution for each half-integral point with factor `4/3 − 2/(3n)` for all metrics.
Existence of these laws on arbitrary atoms remains open.

**Sum of the split prices.** Use the root for `s`. Select one neighbor for `t`.
The upper bound on pair separation gives a minimum probability of `1/3` for each split.
Thus each has probability `1/3`.

[Deletion of the root](LiveSplit.lean) preserves the connections in each color.
Each vertex with a given color has a path of that color to `a`.

**Median inequality.** Use the root for `t`. Mark its pair for the split to omit.
The star has one color with probability `1/3`. The [two other splits](LiveMedian.lean) share the mass `2/3`.
Give each root edge probability `1/4`. Its other end is `s`.

Select a set `P` of edges. Delete the root. The edges that remain free of charge, those off `P`, give `m` components.
Use these components as parts. For each color, add all its edges between nonroot vertices.
Count the components in excess of one. Add the two counts.

For a fixed choice of `s`, each part without `s` or `a` lacks a color with probability at most `1/3`.
[Two active groups](PortLabels.lean) of one color can occur only when all four root edges have that color.
Each group then has two ports. Three ports in a single part prevent this separation.

[The bound on the mean excess](PortAverage.lean) starts at `(m−1)/3`.
Add `1/3` only if the next two conditions hold.

* The part of `s` contains `a`.
* That part has at most two root ports.

Let `D` count the root edges for which the two conditions hold.
Each such part has two or more vertices. Its complement contains the root and a neighbor of the root.
Thus its cut has six or more edges. The two extra edges pay for one or two selected ports.

[Sum the cut sizes](PortCount.lean) to obtain `4m + D ≤ 2|P| + 4`.
The [uniform mixture](PortMixture.lean) has mean excess at most `(m−1)/3 + D/12 ≤ |P|/6`, as required.

### Two exceptions do not suffice for connected colors

**Result.** In the [connected color law](TwoLive.lean), a mixed star can have equal colors on the marked pair.
Write `X` for this state. Suppose only the two specified vertices `s,a` can have state `X`.
The atom below contradicts this restriction.

For **each** root `s`, the probability of these two conditions together is `1/9` or more.

* The root has two colors and a state different from `X`.
* Two or more other stars have state `X`.

Thus a different second exception in each sample cannot suffice.
This excludes all distributions that select four permitted trails from `s` to `a` and divide them into two pairs.
At an internal mixed vertex each trail pairs a marked edge with an unmarked edge.
Thus such a vertex cannot have state `X`, even if the division depends on the trails.

The full law succeeds on the same marks for all 72 ordered adjacent pairs.
The proof and the explicit construction below are separate from the Lean proofs.

**Array of corners.** Let the edges of a connected quartic graph be positions in a rectangular array.
Each star consists of four positions `uf,ug,vf,vg` of a rectangle. Mark opposite corners `uf,vg`.
The rows and columns give a connected incidence graph. Use `p` rows, `q` columns and `m = p + q − 2` stars.
Suppose `p` is odd and each column has even size.

Each even coloring satisfies `y(uf) = P(u) + Q(f)` for row and column bits with addition modulo two.
Each such sum has even parity on each star.
The kernel of the map from the bits to the colors consists of the two constant assignments, by connectivity.

The image has dimension `p + q − 1 = m + 1`. This is the full cycle dimension, since there are `2m` edges.

Use these names for states. The last column gives the separation of the marked pair.

| State | Change in P | Change in Q | Marked edges differ |
|---|---|---|---|
| 0 | No | No | No |
| K | No | Yes | Yes |
| D | Yes | No | Yes |
| X | Yes | Yes | No |

Use `K,D,X` also for the numbers of stars of each type.
Each color must connect all vertices where it occurs. The root must have two colors.

**Projection onto the rows.** Use an edge `uv` for each rectangle on the row labels.
Keep the edges with `P(u) = P(v)`. Let `r` count the components, with isolated rows.
A spanning forest of these components gives `D + X ≤ m − p + r`.

If `X = 0`, each color stays in one row component.
To see this, two edges of that color at a star stay in the same row or have equal row bits.
One star of type `K` puts the two colors in the same component.
Thus if `K > 0`, all rows belong to one component and `D = 0`.
The argument also applies with rows and columns exchanged.

If `X > 0`, there are two or more row components.
Each color occurs in two or more components at a star of type `X`.
Each component contains a row and thus a corner edge. Its color can go to a different component only at a star of type `X`.

For one color, count its incidences from the component at each star.
This count is odd if and only if the star has type `X` and meets the component.
The sum is even, since each edge contributes two incidences. Thus each component meets two or more such stars.

It follows that `r ≤ X` and `X ≥ 2`. The column count gives the same result.
Thus `D ≤ q − 2` and `K ≤ p − 2`.
Also, `K + X` is even. It counts a cut of the graph on the columns. This graph has even degrees.

The parity of `X` is the sum of `(P(u) + P(v))(Q(f) + Q(g))` on all rectangles.
Each corner product occurs two times. Thus `X` and `K` are even.

**Count for the example.** Each column below follows one cycle. Here `p = 11`, `q = 9` and `m = 18`.
If `X = 0` and the root has type `K`, each color stays in one column component.

The two column bits occur, which gives two column components.
Then `K + D = K ≤ m − q + 2 = 11`. Even parity reduces the bound to 10.
For type `D`, the same argument on the rows gives `K + D = D ≤ m − p + 2 = 9`.

If `X > 0`, the bounds above give `D ≤ 7` and `K ≤ 8` by parity. Thus `K + D ≤ 15`.
Let `b` be the probability that `X > 0` and the root has type `K` or `D`.
Each root split has probability `1/3` or more by the separation bound on the pair it keeps together.
Thus the three root splits have equal mass.
The required separation probability of the marked pairs gives

```text
12 = E[K + D] ≤ (10 + 9 + 15)/3 + 6b.
```

Thus `b ≥ 1/9`. In these samples two or more vertices other than the root have state `X`.

**Construction.** Use rows `b_h, a_i, c_hi` with `h ∈ {0,1}` and `i ∈ {0,1,2}`.
Column entries follow the cyclic lists below. Subscripts on `i` use arithmetic modulo three.

```text
f_hi   b_h       c_h(i+1)   a_i       c_h(i+2)
q_i    a_(i+1)   c_0i       a_(i+2)   c_1i
```

For each consecutive row pair in a column, use one vertex. The two columns with this pair give its four corners.
Write `Bhi` for the pair `b_h,c_hi` and `Ajhi` for `a_j,c_hi`, where `j ≠ i`.
The edge for each corner connects the two vertices that contain it.

The lists give a connected simple quartic graph.
For each row or column, the edges at its positions give a cycle.
Thus a cut gives an even set in the incidence graph of the array.
A nonempty even set has four or more positions. Equality requires a rectangle.
The lists give 18 rectangles, one for each star.
Each such edge set is a star cut. Connectivity determines the two sides up to exchange.
All other nonempty cuts have six or more edges.

**Positive check.** Give equal mass to the two assignments below and their sum.
The table gives the sets with bit one.

| Sample | P | Q |
|---|---|---|
| First | `c00 a2 c10 c11 c12 a1 b1` | `f01 f12 q2 f10 f11` |
| Second | `c01 c11 a0 c12 a1 b1` | `f01 q0 q1 f12 f11` |

The three red edge counts are 13, 20 and 17. In each sample each color connects all vertices where it occurs.

Each marked pair differs in two samples. The vertices with two colors in all samples are

```text
A002 A011 A100 A102 A110 A201 A211 B00
```

Each other vertex has state zero in one sample. Each pair of edges differs zero or two times by the sum rule.
Select `s` from the list and `t` off the list. Select a different vertex of the list for `a`.
These six ordered pairs suffice.

```text
B00 B02    B00 A200    A011 B11    A110 A112    A110 A210    A102 A112
```

Use all permutations of the three indices. Exchange the two layers independently.
The images give all 72 ordered adjacent pairs. The permutations preserve the opposite corners at each star.

### Connected colors on cubic networks

The [connected-color law and the six-sample lower bound](BlockLaw.lean) hold on the same 95-vertex graph.
The lower bound rules out three samples even if the weights can vary.
The connected-color law permits more samples.

**Family.** Start with a nonempty loopless cubic graph with edge connectivity three.
At each core vertex, use a copy of `K₄,₄` with three disjoint edges subdivided.
Assign one subdivision point (port) to each incident core edge.
Identify the two ports of each core edge.

A core with `b` vertices gives `n = 8b + 3b/2` vertices and `19b` edges.
The [cut theorem](BlockCuts.lean) gives degree four and six or more edges on each cut with two or more vertices on each side.

For **each** assignment of marks and **each** ordered adjacent pair `s,t`, the network satisfies the connected-color law.
This gives the [marked rank bound](LiveMarked.lean) and [the prices at each root](LiveRoot.lean).
For the point with weight one half on each edge, one tour distribution works for all symmetric metrics.
Its mean cost is at most `(4/3 − 2/(3n))` times the cost of the point.
The conclusion also applies to metrics where this point is suboptimal.

**Connections.** Select a [perfect matching](FrameCover.lean) from a uniform list of `3k` matchings.
Each edge occurs `k` times. The other edges give a union of disjoint cycles.
By parity and the mean, each matching contains one edge of each three-edge cut.
Thus each cut between unions of cycles has four or more edges.

Use two disjoint sets of matching edges to connect the cycles, one set for each color.
If `s` is a shared vertex, keep its core edge out of the two sets.
Each part of a partition into `m ≥ 2` groups of cycles has four or more edges on its boundary.
Thus `2m − 1` or more edges between groups remain after the reservation.
The [repair theorem](RepairLaw.lean) gives the two connections.

**Colors at the ports.** A matched port has two arms of one color.
Select the same color at the two ends of a matching edge to give each connection its color.
Only a matched edge for `s` has opposite colors at its two ends.

Each unmatched port has an arm of each color.
Use one independent fair bit for each unmatched edge.
At a shared vertex other than `s`, [the rule at the two ends](FramePorts.lean) gives the marked edges different colors.
At `s`, use a second fair bit to select their relative order.
The [pair count](PortAverageBits.lean) gives separation `2/3` for each mark and at most `2/3` for each other pair.

**Local proof.** In each piece, each port has probability `1/3` to be in the matching.
The [two other port bits](FrameAverage.lean) are independent and uniform, also after a color reversal.
This gives twelve rows of equal probability. The global law can have more samples.

[The local condition](FramePatch.lean) has three parts.

* Each color connects all vertices where it occurs in the piece. Each internal vertex has even degree in each color.
* The marked pair at each internal vertex differs in eight rows. No pair differs in more than eight rows.
* At an internal `t`, agreement requires one color on the star.
  The two colors occur at an internal `s` and at one fixed internal vertex distinct from `s,t` in each row.

For the [bipartite piece](BlockFlexible.lean), the [table](MenuChoice.lean) selects a [coloring](MenuColors.lean) for each row.
Each color has a [path certificate](MenuTrace.lean).
The distance decreases along adjacent edges of that color to the first unmatched port.
Lean checks the finite tables and the paths.

The [network theorem](FrameNetwork.lean) works for each piece with the specified ports, even internal degrees and the local condition.
[Paths through the core](FramePaths.lean) connect the local paths of each color.
Existence of this law on general quartic atoms remains open.

### Hamiltonian cycles in the cubic networks

The [cycle criterion](BlockCycles.lean) applies to each nonempty loopless cubic core.
The core can have parallel edges. A Hamiltonian cycle is a connected edge set of degree two at each vertex.
Two parallel edges can give a cycle on two vertices.

The following three conditions are equivalent.

* The core has a Hamiltonian cycle.
* The network has a Hamiltonian cycle.
* Two Hamiltonian cycles partition the edges of the network.

**Projection.** For each shared vertex, count the traversals of the two arms on each side.
The two counts have the same parity in a closed walk.
Select the core edges with odd counts.
The [parity sum in each piece](BlockProjection.lean) gives even degree at each core vertex.

A [passage between pieces](BlockVisits.lean) uses each side.
With one visit per shared vertex, each passage has counts one and one.
Thus the selected edges connect the core.
A positive even degree in a cubic graph is two.

The [same argument](CoreVisits.lean) permits more than one visit to internal vertices.
The [Petersen core](CorePetersen.lean) forces a second visit to some shared vertex in each closed spanning walk.
Thus the network with 95 vertices has no Hamiltonian cycle.

**Lift.** At a core vertex, the two edges of the cycle select two active ports.
The [local table](StripeTable.lean) partitions the 19 edges of the piece into two paths between those ports.
Each path contains all eight internal vertices.
One path also contains the third port.

At the ends of a core edge outside the cycle, the paths through the third port have [opposite colors](StripeLift.lean).
Thus each shared vertex has degree two in each color.
The [connections](StripeConnect.lean) along the core cycle give two Hamiltonian cycles.

The mean cost of the [two fixed tours](CycleTours.lean) equals the cost of the half-edge point.
This equality holds for all symmetric cost tables with zero diagonal.
A single Hamiltonian cycle alone gives no such identity.

### Exact price test on cubic networks

The [tour bound](BlockRatio.lean) for the half-edge point improves to **7/6** for all the cubic networks above.
The [sharp factor for the 95-vertex network](CoreGap.lean) is **16/15**.
The bounds also apply to non-Hamiltonian cores.

Let `β ≥ 0`. The following three statements are [equivalent](CoreCriterion.lean).

1. For each nonnegative edge price `w` on the core, there are two edge sets `A,R`.
   Each degree in `A` is even, `A ∪ R` is connected and spanning, and `w(R) ≤ β w(E)`.
2. One distribution on network tours gives mean cost at most `1 + β` times the half-edge cost for all symmetric metrics.
3. For each positive symmetric metric where the half-edge point is subtour optimal, some tour costs at most `1 + β` times that optimum.

The first statement permits a new pair of sets for each price vector.
The third statement permits a new tour for each metric.
These changes of quantifier preserve the best factor for this family.
The second statement also permits zero distances between distinct vertices.

**Upper bound.** The price of a core edge is the sum of the costs of the four arms at its shared vertex.
Use the [local table](StripeTable.lean) with the edges of `A` as the active ports.
If a piece has no active port, the table gives two cycles.
Each color connects its incident vertices in the piece.
Each shared vertex has degree two in each color.

Each core edge in `A` connects its two pieces in each color.
For each connector in `R`, one more arm on each side suffices for the two colors together.
Select the [less expensive of two arm choices](CoreCharge.lean).
The total charge for the two colors is at most half the price of `R`.
The [complementary price theorem](ColorTour.lean) gives one tour distribution for all metrics.
The mean load is at most `(1 + β)/2` on each arm and `1/2` on each internal edge.

**Lower bound.** Give each shared vertex its core edge price and each internal vertex price zero.
Add `δ > 0` to each vertex price.
A [metric from vertex prices](PricedWalkMetric.lean) has the specified cost on each edge, equal to the sum of the two endpoint prices.
The half-edge point is optimal because these prices give a lower bound on all pairs of distinct vertices.

Each tour gives a [connected even walk](WalkLowerMetric.lean) that costs at most as much as the tour.
Project the walk to the [odd passages](CoreVisits.lean) between pieces.
Use shared vertices with a positive even count on each side for the connectors.
Each such vertex costs [two more incidences](CoreMetric.lean) than its share of the subtour objective.

Thus a tour at factor `1 + β` gives `w(R) ≤ β (w(E) + nδ)`.
A minimum connector price exists because the core is finite.
If that minimum exceeds `β w(E)`, a sufficiently small positive `δ` gives a contradiction.
This proves the first statement.

**The constants.** A [matching cover](CablePrices.lean) gives a matching of price at most one third of the total.
Its complement gives `A`. The matching contains two disjoint sets that each connect the cycles of `A`.
The less expensive set gives `β = 1/6`.

With unit prices on a non-Hamiltonian core, each connector set costs one or more.
Thus `β ≥ 1/|E|`. For Petersen the [thirty choices](PetersenLinks.lean) use the six perfect matchings.
For each matching, each of its five edges can connect the two cycles of the complement.
Each of the fifteen edges serves as a connector in two choices. Thus `β = 1/15` suffices.

On the 95-vertex network, `16/15` is the minimum uniform factor even if all distances must be positive off the diagonal.
With zero distances permitted, unit prices on shared vertices and zero prices elsewhere give a [subtour optimum of 30 and a tour optimum of 32](CoreGap.lean).
For positive distances, [the internal edges make the inequality strict](BlockRatio.lean).
Thus the supremum is `16/15`, and no positive metric attains it at this point.

## Component labels and bipartite atoms

### Independent component labels before deletion

[The two price inequalities](ChargePrices.lean) also follow from a binary test.
Each atom can use this test or the [law with connected colors](#two-connected-colors-before-deletion).
If the choice covers all atoms of order at most `n`, the same tour distribution works for all metrics.
The factor against a half-integral point is `4/3 − 2/(3n)`. Coverage of all atoms remains open.

**Test.** Select an ordered adjacent pair `s,t`. Mark two distinct incident edges at each vertex.
Select even edge sets `X,Y`. The three rows are `X`, `Y` and their symmetric difference.
Each row gives two classes, the selected edges and their complement.
Use these [conditions on the full graph](IndependentTriple.lean) for each choice of the pair and the marks.

* At each vertex, the two marked edges have different bit pairs in `X,Y`.
* The two classes occur at `s` in each row. One row uses only one class at `t`.
* For each of the six classes, assign one bit for each component. Include isolated vertices.
  If the sum modulo two of the six labels is constant across vertices, each label must be constant.

The last condition holds if [each class connects the vertices where it occurs](ConnectedBits.lean).
Use its value at `s` as the reference bit. At each vertex, at most one of the six classes is missing.
The sum gives the missing value.

[One triple on the complete bipartite graph with four vertices on each side](IndependentExample.lean) passes the test.
One class has two disjoint four-cycles. Thus the new test permits more triples.
The same graph could still satisfy the criterion for connected colors with other triples.
Three rows cannot cover the [triangle marks on the Petersen line graph](#three-even-colorings-can-fail-on-a-simple-graph).

**Proof after root deletion.** For a partition of the interior into `m` parts, contract the parts in each class.
Sum the six component counts and subtract six. This sum of deficits counts the free label bits modulo constants.
[The dimension bound](FlatCount.lean) uses the sum of the six labels on each part and at most one more bit.

* A class with two root edges has a path between their other ends after deletion, by parity.
  Only one row can have four edges of one class at the root.
  Its four ends need [at most one comparison](PortBits.lean) to extend the component labels to the root.
* Give each vertex the [parity of its degree in the intersection](RainbowCharge.lean) of `X` and `Y`.
  This bit has sum zero on each component of each class. It equals one at `s`.
  Thus [the other sums give the sum at s](ChargeLabels.lean).
  When the root has a missing class, its label in that class is free.

For the split sum, take `s` as the root. No comparison is necessary. The [deficit bound](ChargeRank.lean) is `m−1`.

For the median, take `t` as the root. If the part of `s` is a singleton, its omitted bit pays for the comparison.
If that part contains three or four root edge ends, no comparison is necessary.
Only a [part with two or more vertices and at most two root edge ends](ChargeAverage.lean) can require one more bit.

Give each root edge probability `1/4`. Use its other end as the second vertex of the ordered pair for the split sum.
For the median, use that end as the first vertex.
[The six-edge cut bound](PortMixture.lean) covers this bit in the mean.
This gives [the rank estimate on interior edges](ChargeEdge.lean) for the twelve rows with equal weights.

**Construction from flows.** The [two tests on edge differences](MarkedRows.lean) suffice for the label condition.
The first flow or the second flow can give the two marked edges different bits at each vertex.

If the first flow does this at each vertex, the [intersection matrix test](#the-second-flow-from-marks) suffices.
Select an even number of vertices on each component of each class of the first flow.
Include `s` and exclude `t`. Use this set for the matrix test.
The second flow then exists.

### Connected overlap on every bipartite atom

Let `G` be a bipartite quartic graph with four or more vertices.
Each cut with two or more vertices on each side must have six or more edges.
Select two distinct vertices `s,t` and two incident edges as marks at each vertex.
[The local construction](SpanningMarks.lean) works for all these choices. The vertices need not be adjacent.

* Split each vertex into the marked pair and the other pair.
  The [bipartite graph of degree two](BipartiteMarks.lean) has an edge coloring with two colors.
  This gives a two-factor `X` with different bits on the two marked edges at each vertex.
* Give each cycle of `X` and each cycle of its complement one node in [the incidence graph](MarkIncidence.lean) `H`.
  Each vertex of `G` gives one edge of `H` between its two cycles. Parallel edges are possible.
* A second even set `Y` gives a set `R` of edges of `H`.
  Put a vertex in `R` if the number of incident edges in [the intersection](FlowOverlap.lean) of `X,Y` is odd.
  These are the vertices with the two colors in each of the three rows `X,Y,X △ Y`.
  A set `R` is possible if and only if it is even at each node of `H`.

**Unconditional part.** For each first factor, there is a connected spanning `R` that contains `s` and excludes `t`.
The proof uses [a cut bound](IncidenceCuts.lean). Each nonconstant cut of `H` has four or more edges.

A cut gives [two vertex labels](OverlapCuts.lean) on `G`, one constant on each cycle of each factor.
The edges across the cut are the vertices where the two labels disagree.
The number of disagreements is even because the cycles have even length.
For a nonconstant label, each side contains a cycle. Its boundary needs six edges in `G`.

If only one label varies, a full cycle of four or more vertices has a disagreement.
If the two labels vary, their boundaries need twelve edges in total.
The boundaries use different factors. Two vertices can supply at most eight edges.

Set aside the two edges `s,t` in `H`. A partition into `m ≥ 2` parts has `2m−2` or more other edges between parts.
The [integral repair theorem](RepairPack.lean) gives [two disjoint connected spanning sets](IncidenceFlow.lean) on those edges.

Add `s` to the first set. Use a subset of the second set to correct the parity at all nodes.
This gives the desired `R`. The [binary boundary theorem](BinaryAvoidance.lean) gives `Y` from `R`.

**Exact remaining test for these rows.** With the first factor and the second set fixed, [independence](RainbowLabels.lean) is equivalent to two conditions.

* The edges of `R` connect all nodes of `H`.
* Give each component of each of the six classes one bit.
  If the sum is constant on `R` modulo two, each label must be constant on `R`.

For necessity, a class missing at a vertex has a free label there.
[Adjust that bit](RainbowTest.lean) at each vertex off `R` to make the total constant everywhere.
A cut of `H` with no edge of `R` across it then gives a label relation on the first two classes.

For sufficiency, the second bit agrees on each pair of the first factor and on the opposite pair at each vertex off `R`.
Consequently a class label constant on `R` has [the same value at all vertices of that class with incident edges](RainbowReach.lean).
At each other vertex, at most one class is missing. The total gives its value.

The open problem is to select `R,Y` with the second condition as well.
For bipartite atoms, a construction for each first factor and adjacent `s,t` suffices for the two root price inequalities.
The assertion about local rows only covers bipartite atoms.

### Four connections and a parity correction

Use the four symbols `A,B,C,D` for the bit pairs `00,01,10,11` of two even edge sets `X,Y`.
The six classes from the three rows are the six pairs of symbols.

**Result.** For each first two-factor `X` of a bipartite atom, select two distinct vertices `s,t`.
There is [a second even set](ThreeSymbols.lean) with `s∈R` and `t∉R` such that each union of three symbols connects the graph.
The same result holds in a simple triangle-free atom with vertex connectivity four. This second family includes nonbipartite graphs.

On a bipartite atom, the two marked edges at each vertex can have different first bits.
This gives the local rows and the full rank bound for partitions into two parts before root deletion.
The two constructions for `Y` have different conclusions. This proof gives no guarantee that `R` connects the graph of cycles.

**Necessity.** Two different symbols on a cut meet five or more classes.
If a cut has a single symbol, three classes have no edge across the cut.
Thus the property is [equivalent](PairCuts.lean) to connectivity of the union of each two distinct classes.
For two parts, the sum of the six component deficits is the number of classes without a cut edge.
This number must be at most one.

The same property follows from independence.
If two classes have no edge across a cut, give each the same nonconstant bit on the two sides. Give the other classes zero.
The sum vanishes, in contradiction to independence.

**Construction.** Give each cycle of the first factor and its complement one node in `H`, as above.
The proof needs four or more edges on each cut of `H`.
For a triangle-free graph with vertex connectivity four, give the two sides of a cut of `H` different colors. Give each edge of `G` the color of its cycle.
This is an even coloring. The [vertices with two colors](MixedOverlap.lean) give the cut of `H`.
The [mixed vertex bound](FourMixed.lean) gives the required four vertices.

Use the [integral repair theorem](RepairPack.lean) with five graphs on the same edge indices.
The graphs can have different vertex sets. Each edge has capacity one.

* For each value `a` of the first bit, use the edges with this value free of charge.
  Select two more sets of edges. Each set must connect the graph with the free edges.
  Give one set second bit zero and the other set second bit one.
* [Split](SplitFlow.lean) each of `s,t` into its two pairs for the first bit. Select a connected set in this graph.

The [five sets](FreeColors.lean) are disjoint. Each first-bit class and each second-bit class give a connected union.
These four unions are the four triples of symbols.
Use the fifth set to correct the second bit.
On the split graph the two copies of `s` must have odd degree. All other vertices must have even degree.
After identification, the second set is even and the two specified overlap bits are correct.

**Proof of the capacity bound.** For a set of edges `P`, charge only the edges of `P`.
Let `m` count the components off `P` and let `u` count those of size one.
Let `d₀,d₁` be the repair ranks when the edges of the indicated first bit are also free.
Let `d′` be the repair rank in the split graph. The necessary sum is `2(d₀+d₁) + d′`.

For each bit, give each component of its free graph one label.
Use different labels for the two bits. There are `d₀+d₁+2` labels.
Each component off `P` has one pair of labels.
Identify the pair on each component of size two or more. This removes at most `m−u` labels.

If more than one label remains, each has four or more edges to other labels in the quotient of `H`.
Only the `u` singletons can supply these edges. Thus at most `u/2` labels remain.
The bound `1+u/2` covers one label as well. This gives the [joint rank bound](FactorRank.lean)

```
2(d₀+d₁) + u ≤ 2(m−1).
```

The two vertex splits give `d′ ≤ m+1`.
For `m≥2`, [the cut count](ProperRank.lean) gives `|P| ≥ 3m−1−u`.
The subtraction of one covers a partition into a singleton and its complement.
Thus `2(d₀+d₁)+d′ ≤ |P|`.
For `m=1`, the first two ranks vanish and `P` itself suffices in the connected split graph.

### Limits of the two connectivity tests

The next two examples have direct proofs here. They have no Lean proof.

**An overlap can prevent a connection.** Use six vertices on each side of a bipartite graph.
With indices from zero to five, the right neighbors of the left vertices in order are

```
0235   0235   0134   1245   1234   0145
```

The graph is quartic. A set of `k` vertices has at most `⌊k²/4⌋` internal edges.
For `2 ≤ k ≤ 6` the cut has six or more edges.

Use the following two cycles for `X`. The third line is the complementary cycle.

```
L0 R0 L1 R3 L4 R2
L2 R1 L3 R5 L5 R4
R0 L2 R3 L0 R5 L1 R2 L3 R4 L4 R1 L5
```

Take `s=L1`, `t=R0` and `R={L1,R2,R1,L5}`.
This set gives two parallel edges from each node of `X` to the complementary node. It is even and connected in `H`.

On each cycle, the second bit changes at the vertices of `R` and nowhere else.
On the complementary cycle, one of its two symbols occurs only on `L1–R2` and `L5–R1`.
Each of these edges has its two ends on the same cycle of `X`.
The union of this symbol with the two symbols of `X` is disconnected for all eight choices of initial bits.

**Even the two conditions together can miss the rank bound.**
Use the [two layers of squares](#why-the-choice-of-four-colors-matters) with `b=8`. Exchange A and B on square zero.
On square two, change the first bit on edge `01` in each layer and on the two vertical edges at positions zero and one.
The change on this cycle keeps the first set even. The horizontal edges change from A to C and the vertical edges from D to B.

The four affected vertices have two edges of B and two of C. All other vertices have all four symbols.
In the first layer of square two, put `s` at position three and `t` at position zero.

Each triple connects the graph after the change.
Omission of A or D only adds edges to the previous triple.
Omission of B keeps the cycle in each layer and some vertical edges.
Without C, each affected square has a path of three edges.

The set `R` excludes only the four affected vertices.
The graph on these remaining vertices is connected. The other squares give a chain in each layer.
The D links connect the remaining positions of square two to this chain. Vertical edges connect the layers.
Each affected vertex has an edge of each first bit to the remaining vertices.
Consequently each cycle of each factor meets `R`, and the edges of `R` connect `H`.

Contract the vertical pairs. The six component counts are

| Pair | AB | AC | AD | BC | BD | CD |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Before the change | 8 | 8 | 8 | 8 | 8 | 16 |
| After the change | 8 | 8 | 9 | 7 | 8 | 15 |

In AB each square stays connected. AC and BD keep their edges after contraction.
AD has one fewer forest edge.
In BC the new edge joins two components. The B edges pair positions `03,12` on square two, and BC has no D links.
In CD the new edge joins two distinct links.
Deletion of `s` or `t` before contraction gives the same counts because the other layer supplies all horizontal edges.

The six deficits total `49`. This exceeds the bound `31` for the partition into 32 parts.
It also exceeds half the horizontal price after root deletion, `(12·8−3)/2 = 46.5`.

This refutes sufficiency for a fixed choice of flows. Other flows or a distribution can give a different result on this graph.

### Two rules for the overlap that fail

These are finite checks with binary arithmetic. They have no Lean proof.
For each graph, select `X` and enumerate the `8,192` even edge sets `Y`.
Keep the `2,048` sets with `s∈R` and `t∉R`.

For each class omit one component indicator, then calculate the rank of the other indicators modulo the constant vector.
Subtract this rank from the number of retained indicators. Let `d(R)` be the minimum difference over all realizations of `R`.
The label test on the full graph holds for some realization if and only if `d(R)=0`.

The two graphs use graph6 format. Number the vertices from zero.
For each edge put the smaller end first. Sort the edges by larger end, then by smaller end.
The rightmost bit has index zero. Use vertex indices for `R`.

**Maximum size can fail.** Use `K??FeYwlBWJ_`, `X=110010010110001101101001` and `(s,t)=(0,7)`.
The unique largest set `R=111101011111` has ten vertices and connects all four nodes.
Eight realizations have five indicators and rank four. Eight have six indicators and rank four.
Thus `d(R)=1`.

Remove vertices 4 and 11. They give parallel edges of `H`.
The smaller set `011101001111` stays connected. The choice `Y=000000110011010100001010` gives independence.

**A fixed cycle basis can fail.** Use `K??FeZor@wF_`, `X=001111000011110011000011` and `(s,t)=(3,10)`.
Start with `R=101100001101` and `d(R)=1`.
The five cycles below form a basis of the cycle space of `H` after removal of `s,t`.

| Cycle `C` | `d(R △ C)` |
| --- | ---: |
| `000000000011` | 1 |
| `100110010000` | 1 |
| `100110100000` | 1 |
| `000101000101` | 2 |
| `101100000001` | 4 |

The basis does not contain the cycle `000000110000`. This cycle gives `R △ C=101100111101` and `d(R △ C)=0`.
Use `Y=101000000101010111001100`.

The initial set misses one node of `H`.
Thus this second example leaves the question for a connected initial set open.

### A tree and a parity correction

Write `h` for the number of nodes of `H`. A **minimal** overlap here is minimal by inclusion.
It contains `s`, omits `t`, is even and connects all nodes.
No proper subset has these properties. A **minimum** overlap has the smallest size.

**Tree theorem in Lean.** The [flow proof](IncidenceFlow.lean) gives four facts about a connected even overlap `R`.

1. Remove `s`. The graph stays connected. Select a spanning tree `T` of the remaining graph.
2. The parity correction `J = R ∖ (T ∪ {s})` has size `|R| − h`.
3. The overlap is minimal if and only if `J` is a forest for each such `T`.
4. Each minimal overlap has at most `2h − 2` edges. Thus its correction has at most `h − 2` edges.

For the third fact, remove a cycle in the correction. The tree keeps the overlap connected.

For the reverse implication, let a smaller connected even subset contain `s`.
Select a tree from that subset after removal of `s`. The difference of the two supports gives a nonzero flow in the correction.

For the size bound, first connect the nodes with at most `h − 1` edges that include the nonloop `s`.
The other edges give a forest with at most `h − 1` edges.

**Exact label test in Lean.** The [correction test](RainbowLabels.lean) applies to each connected even overlap, also to a nonminimal one.
The four **mixed classes** are the two classes of `Y` and the two of `X △ Y`.
Give each component in all six classes one bit.

* The sum of the two first labels gives a cut of `H` on `R`.
  Test only assignments for which this cut has even degree at each node.
* Compare the sum of the six labels at each edge of `J` with its value at `s`.
  If all comparisons give equality, each mixed label must have the same value on `J` as at `s`.

This implication for all label assignments is equivalent to the full label test on `R`.
Extend each mixed label by zero off `R` to obtain a binary flow of `H`.
The bits on `J` and at `s` specify the full flow because a nonzero flow cannot have support in a tree.
Thus equality of the sums extends to `R`. The same argument applies to each mixed label.
Connectivity of `H` on `R` fixes the two first labels.

If `|R| = h`, the correction is empty. Each realization then satisfies the test.

The [existence proof](SpanningMarks.lean) supplies a minimal overlap for each first factor of a bipartite atom.
Each connected even overlap has a tree and a correction. The label test can make a cycle in the correction necessary.
The [boundary path obstruction](#three-boundary-paths) gives an example.

### Minimum size and minimality by inclusion

**Minimum size can fail.** Use `Os_????Boj@[X_WgBKBg?`, edge mask `X=969692051` in decimal and `(s,t)=(5,9)`.
The incidence graph has three nodes on one side and two on the other.
Each of the three needs two or more marks.
There are 24 connected choices with six marks. All have `d(R)=1` after a check of all 32 phases.

A minimal set with eight marks has `d(R)=0`.
Use the first tree `{1,4,6,12}`, edge 5 and the correction `{2,7,13}`.
The second tree `{0,2,7,13}` contains the correction. The [rank check](experiments/overlap_rank.py) verifies this example.

**Finite search.** The table counts each fixed first factor and each ordered adjacent pair of vertices.
The last column requires a minimal overlap with `d(R)=0`. It also requires two disjoint trees of `H` off `s,t`.
The first tree lies in `R`. The second contains the correction.

| Vertices | Bipartite atoms | First factors | Ordered tests | Successes |
| ---: | ---: | ---: | ---: | ---: |
| 8 | 1 | 90 | 2,880 | 2,880 |
| 10 | 1 | 216 | 8,640 | 8,640 |
| 12 | 4 | 2,118 | 101,664 | 101,664 |
| 14 | 13 | 16,416 | 919,296 | 919,296 |
| 16 | 123 | 372,762 | 23,856,768 | 23,856,768 |

The graph inputs came from `geng` through order 14 and `genbg` with `shortg` at order 16.
Keep simple bipartite quartic graphs with six or more edges across each cut between sides of size two or more.
For each first factor, enumerate even supports in the incidence graph by a binary cycle basis.
Test the connected ones by size, with the upper bound `2h − 2` for minimal supports.
For each support, change the second bit at each mark. The initial bit on each first cycle is free.

An independent calculation checked the witnesses, their minimality, the two trees and the binary ranks.
It checked 12,444,624 cases directly. Complementation of the first factor doubles this count because it only permutes classes.
The search with minimum size found 12 failures without the tree restriction and 812 failures with that restriction.
These counts refer to the input graphs. They do not imply a general theorem.

### Three boundary paths

**Obstruction in Lean.** Select a nonconstant union `U` of components of the first color zero.
Let `B` be a shore with two edges of the first color one across its cut. Let `P` contain `U △ B`.
All cut edges of the first color zero must lie on one path of that color with internal vertices in `P`.

Then a connected overlap that passes the label test [must meet `P`](SpanningMarks.lean).
If it contains no point of `P`, the second bit is constant on the path.
The other two cut edges also have equal second bits by parity.
Thus one mixed class has no edge across the cut.
On the overlap, the indicator of `B` in that class equals the first label for `U`.
This contradicts independence.

Three disjoint sets `P` in one parallel class of `H` force three distinct parallel marks.
Remove two other than `s`. This preserves parity and connectivity.
The theorem `RealizesMarks.three_paths` proves that the overlap cannot be minimal.

**An infinite family.** The argument below is a mathematical application of the Lean theorem.
The graph family and its construction have no Lean formalization here.

Use `m ≥ 3` blocks with positions 1 through 10. Indices on blocks are cyclic modulo `m`.
The first factor `X` is the cycle in block order and then position order.
Write `aᵢ` for position `a` in block `i`. The other factor consists of these cycles.

* Each short cycle uses positions `1,6,3,8` in one block.
* One long cycle uses `2ᵢ, 5ᵢ, 10ᵢ₊₁, 7ᵢ, 4ᵢ, 9ᵢ₊₁` for each successive block `i`.

Each edge joins positions of opposite parity. The graph is simple and quartic.
The incidence graph is a star with `m + 2` nodes and parallel edges.

**Cut check.** A cut of size at most four has two or four transitions on `X`.
If the other factor has no transition, one shore is a nonempty union of short cycles.
Its vertices are independent on `X`. Its cut has size eight or more.

If each factor has two transitions, the shore is an interval of `X`.
Only one cycle of the other factor has transitions.

If a short cycle has the transitions, the side without the long cycle has no consecutive vertices on `X`.
That side must be a singleton.

If the long cycle has the transitions, select the side with at most half the short cycles.
With no short cycle, the only possible intervals of size two or more have positions `4,5` or `9,10`.
The vertices in each pair are nonconsecutive on the long cycle.

In the remaining situation, the interval contains a last short cycle in some block `i`.
It contains positions 1 through 8 of that block.
The other shore contains two or more short cycles. Thus it contains positions 9 and 10 of block `i+1`.

The long cycle has a component `7ᵢ,4ᵢ` in the interval apart from `2ᵢ`.
This contradicts two transitions on that cycle. Thus the graph is an atom.

**Sharp number of marks.** Each short cycle needs two or more marks.
For each block, use the short cycle as `U` and positions 1 through 8 as `B`.
The five positions `2ᵢ,5ᵢ,10ᵢ₊₁,7ᵢ,4ᵢ` give `P`.
The four long-cycle edges across the cut occur between `9ᵢ` and `9ᵢ₊₁` along this path.

These `m` sets are disjoint. Thus the long cycle needs `m` or more marks and the count must be even.

The lower bound is `3m` for even `m` and `3m + 1` for odd `m`.
This is more than `2m + 2` for minimal overlaps.
Even two trees and `s` allow only `2m + 3` marks. This also falls short.

For equality, mark positions `1,2,3` in each block.
For odd `m`, also mark position 5 in block zero.
Use `s = 1₀` and `t = 10ₘ₋₁`. Start each cycle with bit zero on its incoming edge at the first listed position.
Change the bit at each mark. The final bits equal the initial bits.

The long-cycle marks have the same cyclic order on the long cycle and on `X`.
Use a walk between two successive long-cycle marks.
At each short cycle, connect positions 1 and 3 by the short arc of the required bit.
This works for each bit because these two positions are the only short-cycle marks.
More explicitly, the walk from `2ᵢ` to `2ᵢ₊₁` has this order.

```
2ᵢ → 1ᵢ → 3ᵢ → 4ᵢ → … → 10ᵢ → 1ᵢ₊₁ → 3ᵢ₊₁ → 2ᵢ₊₁
```

For odd `m`, split the walk for block zero at `5₀`.
All edges of `X` on each walk have one bit.
That bit agrees with the bit on the long arc between the same marks. The bits form the sequence `1,0,1,0,…`.

Thus each class of `X △ Y` connects all long marks. It uses the walk for one bit and the long arc for the other.
Each class of `Y` connects consecutive pairs for one of the two alternating matchings.
In each mixed class, positions 1 and 3 connect to position 2 of their block.

To test a label relation, first use only the long marks.
The first two labels and the two labels of `X △ Y` are constant there.
The two labels of `Y` have constant sum.
At each consecutive pair, one of these labels agrees. Thus the other agrees too.

All four mixed labels are constant on all marks. Connectivity of the incidence graph gives the first two labels.
This proves `d(R)=0`.

**Thirty vertices.** At `m = 3`, ten marks suffice for all 120 ordered adjacent pairs.
The [finite check](experiments/overlap_rank.py) uses six choices and their rotations.
The calculation tests the graph cuts, the boundary paths, the marks and the ranks of the six classes.

```sh
uv run --no-project --python 3.12 --with networkx --with sympy python experiments/overlap_rank.py
```

The obstruction assumes a fixed first factor and a restriction on the overlap.
It gives no counterexample to the unrestricted label test or to the four-thirds conjecture.


### Parity matrices for the two mixed rows

**Sufficient test in Lean.** Use a connected overlap `R`.
For a row `W`, keep the components of its two colors that meet `R`.
Use one side as the rows of a matrix and the other as its columns.
Each entry is the parity of the number of common marks of the two components.
All row sums and column sums are zero modulo two.

Test `Y` and `X △ Y` independently.
If each matrix is square of order `p` and has rank `p − 1`, the [six labels are independent](RainbowLabels.lean).
The two orders can differ. A class can have many components.

This test compares labels only on the marks. The [test on the first row](#the-second-flow-from-marks) compares labels on all vertices.
For the two mixed rows, omit each component with no mark.

**Proof.** For two different rows, a color from each specifies one of the four bit pairs.
The marks are the vertices of odd degree in this pair.
The product of the two component labels is constant on these edges.
Its sum on the marks is zero. Thus labels from different rows are orthogonal on the marks.

Let the six labels have constant sum on the marks.
Multiply the sum by a label of one class and sum on the marks.
Each component has an even number of marks. The constant term and the term from the same class give zero.
Orthogonality removes the terms from the other two rows.

Only the opposite class remains. Its vector of label values belongs to the kernel of the matrix or its transpose.
This gives a necessary condition on **each label in a dependence**.
The two rank conditions then make each of the four mixed labels constant on `R`.
The first two labels have constant sum on `R`. Connectivity makes each first label constant.

**Three finite checks.** The [calculation](experiments/overlap_rank.py) uses the edge order above and decimal masks.
Each triple in the table gives the numbers of rows and columns and the binary rank.

| Graph6 | `X` | `Y` | `(s,t)` | `X` matrix | `Y` matrix | `X △ Y` matrix | Label nullity |
| --- | ---: | ---: | --- | --- | --- | --- | ---: |
| `K??FeZor@wF_` | 11101545 | 15974451 | (0,8) | (2,2,0) | (2,2,1) | (2,2,1) | 0 |
| `I?BvUqw]?` | 632169 | 651279 | (0,5) | (2,1,0) | (1,1,0) | (2,1,0) | 1 |

* On the first atom, all six classes have two components on the marks.
  The first matrix is zero. The two mixed matrices have all entries one.
  Thus the test proves independence even when each mixed class is disconnected.
* One mixed matrix alone can fail. On the second atom the marks are `{0,1,2,3}`.
  A class in `X` and a class in `X △ Y` each induce the partition `{0,3} | {1,2}`.
  Use the indicator of `{0,3}` in each class. Their sum vanishes on the marks.
* The two matrix tests are sufficient only. Use four matchings on two sets of six vertices.
  Match vertex `i` to `6 + p[i]` for each permutation `p` below.

```
0 1 2 3 4 5
1 5 4 2 3 0
2 4 0 1 5 3
4 3 1 5 0 2
```

Use the first two matchings for `X`. In row order, with the first edge at bit zero, use `Y = 0x76213b`.
The marks omit only 8 and 10. This graph is an atom.

The matrix for `Y` has order two and rank zero. The six labels are independent.
Also, no pair of vertices belongs to the same component in five of the six classes.
Thus a rule that identifies such pairs cannot start, even with full independence.

For each of the [24,889,248 tests](#minimum-size-and-minimality-by-inclusion), one choice satisfied the two matrix conditions.
Each test also had a choice with all four mixed classes connected on the marks.

These results concern existence on the input graphs. The table compares conditions on fixed choices.

### Paths through unmarked vertices

A mixed class can have degree four at an unmarked vertex. Its two first-color pairs can then connect to each other.
This finite example needs this freedom to connect all four mixed classes.

Use the three cycles on each line as the two first colors on sixteen vertices.

```
(4 14 5 15) (1 0 2 12 3 11 7 13) (8 6 9 10)
(1 14 2 15) (3 0 4 10 7 6 5 13) (8 11 9 12)
```

The graph is a bipartite atom. Include mark 13 and exclude 5.
Of the 512 even overlaps, 240 connect the incidence graph.
For each, use the 64 choices of initial bits on the cycles.
On 5,824 of these 15,360 choices, each mixed class connects all its vertices of positive degree.

Split each unmarked vertex into its two first-color pairs. Count only components with an edge.
For the four mixed classes together, the minimum total rises from four to five.
Use the marks `{0,1,4,6,7,8,9,10,13,14}`.
Set the incoming bits at the first listed vertices to `(0,1,0,0,0,0)`.
Only one mixed class splits into two components.

A test with only the separate arcs between marks can remove all solutions with four connected classes.

**A graph with a smaller cut.** Use these first cycles on twelve vertices.

```
(1 0 3 2) (7 11 10 8 6 4 9 5)
(7 6 5 4) (0 9 11 8 1 3 10 2)
```

This graph is nonbipartite and has a proper cut of size four.
Of the 8,192 even sets `Y`, 3,136 give a connected overlap with mark 8.
None connects the four mixed classes on the marks. None satisfies the two matrix tests.
There are 784 choices with independent labels.

These counts impose no excluded vertex. Existence on all atoms remains open.

### Two trails along the first cycles

**Result in Lean.** One trail of each second color suffices.
At a mark, the trail changes its first color.
At an unmarked vertex, it stays on the initial pair of edges.
The two trails imply [a connected overlap and independent labels](RainbowTrails.lean).
There is no requirement on the trails of the other mixed row.

For a bipartite atom, the sufficient condition concerns each first factor and each ordered adjacent pair `s,t`.
For each choice, find two such trails. Include `s` in the marks and omit `t`.
The [implication for the edge marks](SpanningMarks.lean) gives `IndependentMarks`.
This is one of the two alternatives in the [half-integral theorem](ChargePrices.lean).
Construction for all such atoms remains open. The half-integral theorem also needs a result on nonbipartite atoms.

**Test on one matrix.** At each unmarked vertex, split the two first-color pairs.
In this graph each vertex with edges of second color `b` has two such edges.
The edges of this color give closed trails in the initial graph.
Use the two trail partitions of `Y` to calculate the [parity matrix](#parity-matrices-for-the-two-mixed-rows) on the marks.
Omit trails that contain no marks.

If this matrix has order `p` and rank `p − 1`, the label test on the marks holds.
With a connected overlap this gives full independence.
For two trails in total, each contains the mark `s`. The matrix has order one and rank zero.
The two trails also imply connectivity of the overlap.

**Proof.** Write `X[a],Y[b],Z[c]` for the six labels, with `Z` the sum of the two bits.
Subtract each label's value at `s`. In a dependence the six labels then have sum zero on the marks.

A trail label of second color `b` is a pair of functions, one for each first color.
Each function is constant along the edges of its bit pair. The functions agree at the marks.

The product of a trail label with each `X[a]` sums to zero on the marks.
Use the bit pair `(a,b)`, which has odd degree at the marks only.
The same argument works for `Z[c]` with the pair `(c+b,b)` and for `Y[b]` with `(0,b)`.
Thus the opposite label `Y[1+b]` also has zero product sum by the dependence.
The two kernel conditions give `Y[0]=Y[1]=0` on the marks.

For each `b`, use the pair of functions `X[0] + Z[b]` and `X[1] + Z[1+b]`.
They agree at each mark by the reduced relation. They give a trail label of color `b`.
The product sum with each opposite trail label is zero by the same bit-pair argument.
Thus these functions vanish on the marks.

For the two values of `b`, this gives `X[0]=X[1]=Z[0]=Z[1]` on the marks.
Thus `X[0],X[1]` give a trail label too. The same test gives zero.

Let a bit on the nodes of `H` agree across each marked edge.
It gives a trail label of each color. If each color has one trail, all visited nodes have the same bit as at `s`.
The trails cover all edges. Thus the bit is constant on `H`.

**Checks.** On the [twelve-vertex example](#parity-matrices-for-the-two-mixed-rows), the split leaves two trails of each color in `Y`.
Its matrix has rank one. On the ten-vertex example, the split gives two trails of one color and one of the other.
Thus the ten-vertex example fails the square matrix condition after the split.

The [finite search](#minimum-size-and-minimality-by-inclusion) found two trails in each of the 24,889,248 tests.
For each connected overlap, join consecutive marks of each first cycle by arcs of alternating colors.
Check that the arcs of each color connect the marks.
A flip of all second bits or of the bits on one first factor permutes the candidate mixed rows and their colors.
Thus the search can set one initial bit in each first factor to zero and test the two mixed rows.

The [30-vertex calculation](experiments/overlap_rank.py) checks the two trails directly after the split, with ten marks for all 120 ordered pairs.

For the family with `10m` vertices, use the [construction with the sharp number of marks](#three-boundary-paths).
Take `X △ Y` as the new second row.
Its two walks along the long marks change first color only at marks and stay on one pair at all other vertices.
The two marks of each short cycle occur in each walk. Thus each walk contains all marks.

A trail without a mark would be an entire first cycle. Each first cycle has marks.
This argument for the family is a hand proof for the specified pair `s,t`.

**One color at an unmarked vertex.** The two visits at an unmarked vertex can have different second colors.
A stronger test requires all four edges there to have the same second color.
All 24,889,248 cases pass with this condition. The search covers the bipartite atoms through order sixteen.

The [two limits below](experiments/overlap_rank.py) use the twelve-vertex graph `K??FeZor@wF_` in graph6.
Order the edges by larger endpoint, then by smaller endpoint. Bit zero refers to the first edge.
Each limit uses a fixed first factor and the stronger condition at unmarked vertices.

**A simple cycle can fail.** Use first mask `11101545`. Include vertex 6 and omit vertex 0.
The first-factor edges go from left to right. The other edges go from right to left.

On a simple cycle of one second color, each vertex must be a mark.
Thus the first color changes at each vertex. One of the two orientations gives a directed cycle.

Ten directed cycles contain 6 and omit 0.
After the split, their complements have two trails in eight cases, three in one and four in one.
Thus no trail in a solution can be a simple cycle.
Mask `13289132` works. The first trail has two visits to vertex 0 and the second has two visits to vertex 5.

**Two omissions can fail.** Use first mask `11101785`. Include vertex 0 and omit vertex 7.
The two first cycles are Hamiltonian. Suppose only two vertices are unmarked.
There are ten choices for the second omission and four initial color choices for each pair.

Twenty choices give one second color at each omitted vertex. Ten give three trails and ten give four.
Mask `9815301` works with four omissions. Mask `12821850` works with two if the two visits can have different second colors.

### The rank loss on half the stars can grow with the graph

**Limit on the rank argument.** In a connected quartic graph on `n` vertices, consider even edge sets modulo complementation.
This binary space has dimension `2n − n + 1 − 1 = n`.
The signature at a vertex is the four incident bits modulo simultaneous reversal.
Parity gives two coordinates. The signatures together specify the class, since a constant bit on each star is constant across the graph.

In the [turn basis](EulerBasis.lean), use the turn and the marked difference as the two coordinates.
For stars in `S`, the turn coordinates give the entries indexed by `S` directly.
The remaining rank is the binary rank of the contact matrix between `S` and its complement.
Thus full rank across a balanced division would let `n/2` stars specify the class.

In the bipartite family below, the rank loss for each such selection is `n/14 − 1` or more.
This hand proof concerns full rank on a balanced set of stars. The existence of two trails or a law with connected colors is a separate question.

**Family.** Use a simple cubic graph on `b` vertices with minimum cut three.
Also divide the vertices into pairs. These pairs need not be edges.

For example, use an even cycle of length four or more. Connect opposite vertices in pairs.
A cut with only two cycle edges separates a proper interval from its complement. The shorter interval loses an opposite edge.

* Replace each vertex with a copy of the complete bipartite graph on two and three vertices.
  The side of size two contains the twins. The other side contains the ports.
* For each cubic edge, add one vertex adjacent to two ports in each of its two copies.
  At each copy omit a different port for each of its three incident edges.
* For each pair, add one vertex adjacent to all four twins of the two copies.

The graph is simple, bipartite and quartic. It has `5b + 2b = 7b` vertices.

**Cuts.** A cut that separates twins uses four edges at their common neighbors.
The graph stays connected after deletion of the twins.
Indeed, each component after deletion of a cubic vertex needs three edges to that vertex. Thus there is only one component.
Thus a cut of size at most four that separates twins has a singleton side.

Between the twin sets of adjacent copies there are two paths through the vertex for their cubic edge.
Use the two available ports at each end. Each port occurs on two paths. Use a different twin on each path.
All these paths are edge-disjoint. A separation of twin sets thus costs six or more edges.

With all twins on one side, a vertex for a pair on the other side costs four edges.
Each larger set on that side costs more.

Without a vertex for a pair on that side, each port on that side costs two edges. With at most four cut edges, there can be at most two such ports.
One or two ports alone cost four or eight. For `q` ports, each vertex for a cubic edge on that side costs `4 − q` or more.
With no ports, two such vertices cost eight.

For `q > 0` and one or more such vertices, the cut has `2q + (4 − q) = 4 + q` edges or more.
Since all cuts are even, this excludes each nonsingleton cut below six.

**Dimension loss.** Split each added vertex into two vertices of degree two, one for each copy.
The even edge sets of this graph give a subspace of the initial space.
Each component has nine vertices and fourteen edges, hence dimension six before the common complementation.
The subspace has dimension `6b − 1`.

An added vertex contributes at most one coordinate on this subspace.
In one copy the signatures ignore complementation of that full component. Thus `j` stars contribute rank at most `min(2j,5) ≤ j+2`.
Each selection of `7b/2` stars has rank at most `7b/2 + 2b` on the subspace. The loss is `b/2 − 1` or more.
The complete cubic graph on four vertices gives 28 vertices, with rank at most 22 on a space of dimension 23.

**A second graph with 40 vertices.** Use four copies indexed cyclically.
In each copy put edges from `Lᵢ` to `Rⱼ` when `0 ≤ i < 5`, `0 ≤ j < 4` and `i mod 4 ≠ j`.
Connect `L₄` of each copy to `R₀` of the opposite copy.
For each copy add a vertex adjacent to its `L₂,L₃` and to `L₀,L₁` of the next copy.

The graph is simple, bipartite and quartic. A split copy costs three or more internal edges.
Indeed, for a smaller side of size one to four, minimum internal degree three and bipartiteness give this bound.
Thus a cut of size at most four splits at most one copy.

Without a split, copies on different sides cost six or more by the two connections between each pair.
With all copies on one side, each added vertex on the other side costs four edges.
With one split, the three other copies must agree. Each added vertex must be on their side, since two more cut edges exceed four.

A subset of two to eight vertices in one copy costs six or more.
For sizes two through six use at most `⌊size²/4⌋` internal edges.
Seven vertices cannot induce a complete bipartite graph on three and four vertices. Eight induce at most twelve edges.

Split the four added vertices as before.
The new graph has 44 vertices, 80 edges and two components. This gives dimension 37 after complementation.
The two links between opposite copies have equal bits by parity.
Replace these links locally with one edge from `L₄` to `R₀` and suppress the two degree-two vertices in each copy.

Each local graph has nine vertices and eighteen edges. Its signatures have rank at most nine after complementation.
Thus `j` stars in a copy give rank at most `min(2j,9) ≤ j+4`.
Each set of twenty stars has rank at most `20 + 4·4 = 36` on the subspace.

### A binary system on one Euler circuit

[The construction](EulerSwitches.lean) applies to each quartic graph with the stated circuit and solution.
The graph need not be bipartite. The first bit need not give a two-factor.

Select an Euler circuit and a root `s`. The two visits to `s` divide the circuit into two closed trails.
Let `Y` distinguish the trails. A shared vertex other than `s` occurs one time on each trail.
Select an odd subset `D` of the shared vertices other than `s,t`.
Start with bit zero and change the first bit `X` only at the two visits to each vertex of `D`.

**Equations.** Use one variable in the field of two elements for each shared vertex other than `s,t`.
Their sum must be one.

For a specified pair of edges with equal second bits, impose one more equation.
The sum of the variables at the visits between those edges must be one. Count each visit.
Pairs with different second bits impose no equation.

Thus `X` is the sum of the [Euler columns](EulerColumns.lean) for the selected vertices.
The column at a vertex changes at its two visits. Its initial bit has no effect on a difference.
Each equation uses the difference of two row vectors.
In the interlacement matrix the root row has entry one at each variable. Its equation gives odd cardinality.

**Proof.** The two bits give even edge sets. At each selected vertex the first bit changes on each trail.
At the root it takes opposite values on the two visits because each trail contains an odd number of changes.
Thus the overlap `D ∪ {s}` omits `t`. The equations separate each specified pair.

A [trail label](RainbowTrails.lean) follows the Euler circuit on the part of its second color.
At each change of first bit the two label values agree. At the root they equal the reference value.
Thus each color has one label value on all its edges. The parity argument gives independence on the overlap.

For each of the six classes, subtract the label at the root. Set the result to zero on the other bit pairs.
This gives a trail label because the difference is zero on the overlap.
It is zero on each edge of the class. At a vertex at most one class is missing.
The constant total determines the last value.

**Two obstructions to four paths.** Use the [two labeled graphs](#why-four-simple-paths-can-fail) with root zero.
On each graph one solution covers all four choices of `t` adjacent to zero.

| Order | Euler circuit, with return to zero implicit | Selected vertices |
| --- | --- | --- |
| 9 | `0 1 7 2 8 3 5 0 4 8 1 4 7 3 6 5 2 6` | 2, 3, 8 |
| 16 | `0 10 2 14 7 10 8 9 5 1 2 15 4 12 3 15 6 12 0 11 8 14 5 11 7 9 6 13 4 1 3 13` | 4, 6, 14 |

On nine vertices the split into the specified pair and the remaining pair gives cycles of lengths 3, 3, 6 and 6.
A first factor that separates the specified pairs must change color at each vertex of each cycle. The odd cycles prevent that choice.
The [finite check](experiments/overlap_rank.py) verifies each circuit, all pairs, the two trails and the rank of all six classes.

These are examples for fixed pairs. Existence for all specified pairs on all bipartite atoms remains open.
The [Petersen line graph](#three-even-colorings-can-fail-on-a-simple-graph) prevents a general three-sample theorem on all atoms.

### Three common vertices and the obstruction to switches

**Two connected colors.** Let a loopless quartic graph have minimum cut four.
Mark two incident edges at each vertex. Select a root `s` and two other vertices `a,b`.
The [three_live theorem](TurnEscape.lean) gives a red and blue edge partition with three properties.

* Each color has even degree at each vertex and connects the vertices at which it occurs.
* The two colors occur at `s,a,b`. The marked edges at `a` and at `b` have different colors.
* At each nonroot vertex, the marked edges have different colors or all four edges have one color.

**Allowed turns.** Number the four incident edges at each vertex from 0 to 3, with the marked pair first.
Pair each marked edge with an unmarked edge. Select one of the two possible pairings by a bit `dᵥ`.
For an even edge set `F`, let `Fᵢ` be the bit at position `i` of this star.
Use arithmetic modulo two.

```
mᵥ(F) = F₀ + F₁
λᵥ(F) = F₀ + F₂ + dᵥ mᵥ(F)
```

The value `λᵥ(F)` is zero when the bits agree on each pair.
The other allowed turn gives `λᵥ(F) + mᵥ(F)`.
For even sets `F,H`, the local sum `λᵥ(F)mᵥ(H) + mᵥ(F)λᵥ(H)` counts their common edges at the star modulo two.
The sum on all vertices is zero.

The [basis construction](EulerBasis.lean) minimizes the number of even sets with all turn values zero.
If one such set has different bits at a star, change the turn there.
The common-edge identity prevents new sets in the kernel. The selected set leaves the kernel.

Thus the kernel contains only the empty and full edge sets. In circuit terms, the transitions give one circuit.
A count gives a flow `Uⱼ` for each vertex `j` with `λᵢ(Uⱼ) = [i=j]`.

**Two contacts.** The symmetric matrix `Mᵢⱼ = λᵢ(Uⱼ) + mᵢ(Uⱼ)` records the other turns.
An off-diagonal one is a contact. The contact graph is connected.

If a partition has no contacts across it, a flow splits across the two sides.
Each summand is constant at each star on the opposite side.

Select a [connected spanning flow](IncidenceFlow.lean) that omits one specified edge across the partition.
The star constants agree on each flow edge on one side. They differ across each flow edge between sides.
They agree across the omitted edge.
Connectivity makes this impossible.

For a contact `sr`, [change the turn](EulerReach.lean) at `r`. When `Mᵣᵣ = 0`, also change the turn at `s`.
The new basis keeps `sr`. The root gains each missing contact with a neighbor of `r` other than itself.
A vertex in neither closed neighborhood keeps all its contacts.
Thus a change at the root neighbor shortens a shortest path from a target to the root.

First make `a,b` neighbors of each other. Then approach them from `s`.
While `s` touches no target, a change that breaks their contact puts the two targets next to `s`.
When one target touches `s`, a change there gives the two contacts.
The root column `Uₛ` gives the colors. The [trail label proof](TurnAlternative.lean) gives their connectivity.

**A probability law at three specified vertices.** Select distinct vertices `s,a,t` and arbitrary marks.
The [three_samples theorem](TurnSamples.lean) gives three samples of equal mass.

* In each sample the two colors are even. Each color connects the vertices where it occurs.
* The two colors occur at `s,a` in each sample. At each other mixed star the marked edges have different colors.
* Each marked pair at `s,a,t` has separation probability `2/3`.
* Each pair of edges, even at different vertices, has separation probability at most `2/3`.
* At each other vertex the marked pair has separation probability `2/3` or the star has one color in each sample.

The last alternative is the gap to [the full law](TwoLive.lean).
No triple can give separation more than `2/3`.
Thus a mixture can attain `2/3` everywhere only if each triple of positive mass attains it everywhere.

**Proof.** Select the turns with contacts `sa` and `st`.
Use the two columns `Uₛ,Uₐ` and their sum. Each edge pair differs in zero or two samples.

At `s`, the first column has turn one. The second has turn zero and separates the marks.
These two local patterns are independent. The same argument applies at `a`.
The first column separates the marks at `t`.

At each vertex other than `s,a` the three turns are zero.
Agreement on the marks then implies agreement on the full star.

For connectivity, take one color component away from `s`. Its edge indicator `F` is even.
Its turn can be nonzero only at `a`. Reciprocity gives `0 = mₛ(F) = mₐ(Uₛ) λₐ(F) = λₐ(F)`.
With all turns zero the indicator is constant. Its value at `s` is zero. Thus the component is empty.

**The exception at a second vertex is necessary.** A hand argument excludes the stronger rule with only one exception at `s`.
In `K₄,₄`, take `s,t` on opposite sides. Orient their common edge and three internally disjoint paths of length three from `s` to `t`.
Orient the remaining six edges as a directed cycle.

At each vertex other than `s,t`, mark the two incoming edges.
If each mixed star there separates the marks, each color has equal indegree and outdegree there.
Thus two colors at `s` force two colors at `t`. The full law requires a single color at `t` with probability `1/3`.
The theorem permits a second exception at `a`.
[An atom of order 18](#two-exceptions-do-not-suffice-for-connected-colors) requires more exceptions in the full law.

**Exact obstruction for a fixed basis.** Select a vertex `t ≠ s`.
The usable contacts are the neighbors of `s` other than `t`.
The first flow can change only at usable contacts. It must separate the marked pair at each nonneighbor, including `s`.
The root equation gives an odd number of vertices with changes.

By [binary duality](TurnAlternative.lean), the equations fail if and only if an even edge set `F` satisfies all three conditions.

1. The sum of its turn values is odd.
2. All turn values at neighbors of `s` are zero.
3. The four edge bits agree at each usable contact.

A solution yields [independent labels](IndependentTriple.lean) for the three rows.
The equivalence concerns only the equations for that basis.

**A space of witnesses.** Let `s,t` have one common edge.
Each nonconstant even set must have different bits at some star away from `s,t`.
The cut of the pair has size six.
Two nonempty groups of constant stars with different bits each need four edges to the pair.
If the bits agree away from the pair, parity fixes the edge between them.

Fix two arbitrary edge sets `X,Y`.
The [escape_plane theorem](TurnEscape.lean) gives one basis with no obstruction of the form
`aX + bY + c`, where `a,b,c` are bits and `c` denotes a constant edge label.
At a star where `X` has different bits, agreement forces one relation on `a,b`.
A second star tests the remaining direction. The two-contact theorem makes the two tests available together.
A direction that is constant on each star away from `s,t` cannot give an obstruction.

Thus a failure of independent labels for fixed marks needs at least three independent obstructions modulo constant edge labels, across different bases.
The theorem permits a different obstruction at each basis.

The [eight-coordinate example](ProofAttempts.md#a-binary-matrix-that-does-not-come-from-a-chord-diagram) has no switch after a permitted diagonal change.
[The Lean proof](EulerCube.lean) checks the inverse columns and the obstruction for each permitted change.
The example satisfies the support and parity tests. Its cube graph has no representation by chords.
The question on atoms remains open.

**Classical context.** [Kotzig, Theorem 1](https://www.dml.cz/bitstream/handle/10338.dmlcz/136066/MathSlov_18-1968-1_8.pdf) gives an admissible Euler circuit for these local classes.
[Traldi, Theorem 4](https://arxiv.org/pdf/0903.4405) relates circuit counts to binary nullity for a given transition choice.
The proofs here use the common-edge identity and explicit changes of basis.

### Three samples from two even sets

Select two even edge sets `X,Y`. Use `X`, `Y` and their symmetric difference with equal weights.
Give each edge the two bits of its membership in `X,Y`.
The [pair calculation](ThreeMarks.lean) gives two facts.

* A pair of edges with equal bits always has the same color.
* A pair of edges with different bits has different colors in two of the three samples.

Thus it suffices to give different bit pairs to the two edges of each mark.
The two bounds on local pairs then hold for each choice of the third edge.
Use new sets for each choice of marks and each root test.

**Split sum.** Use root splits one and two for `X,Y`. The third sample uses split three.
Before root deletion, each color in each sample must have one component with edges.

There is [a second vertex](SplitAnchor.lean) with the two colors in all three samples.
At the root, the intersection of `X` and `Y` has degree one.
The number of vertices of odd degree in the intersection is even. Select a second such vertex.
If a sample has only one color there, the intersection degree is even. This gives a contradiction.

Each color has degree two at the root. [Root deletion](PartRoot.lean) preserves the paths between the remaining vertices of that color.
Thus [one vertex suffices](SplitPaths.lean) for the split sum.

**Median.** Omit each of the three splits in turn.
Give all four root edges the same color in `X`. Use a permitted split in `Y`.
The third sample uses the same split as `Y`.

Use the [paths to two vertices](#paths-to-two-vertices) after root deletion.
One color in the first sample can have no path between the selected vertices.
This costs at most one third in the mean.

These conditions imply [the two price inequalities](ThreePrices.lean).
This is a sufficient test. The [Petersen line graph](#three-even-colorings-can-fail-on-a-simple-graph) has a lower bound of six samples for its triangle marks.

**Finite check.** The [integer search](experiments/three_laws.py) found these sets on all 11,375 atoms through order thirteen.
After symmetry reduction, the search included all marks in 505,528 root tests.
Of these tests, 447,153 used the 9,722 graphs of order thirteen.

A second check used graph searches on the selected samples and bit sets for all assignments of marks.
The two checks gave the same test counts for each graph. These calculations are external to Lean.

The search uses the first neighbor of the root for the split sum.
For the median, add its partner in the omitted split.
Each selected vertex must see the two colors in all three samples.
The program checks the components after root deletion for each sample.
The only permitted missing path has the color of the four root edges in the first sample.

Each candidate gives a list of marks where the two edges have equal bit pairs.
Fix marks on a subset of vertices. Select a candidate that passes for these marks.
Each extension where this candidate fails must use a mark from its list at a free vertex.
Apply the procedure to each of these marks. If the list has no such mark, the candidate covers all extensions.

```sh
for n in 5 6 7 8 9 10 11 12 13
do
  geng -cq -d4 -D4 "$n"
done | uv run --no-project --with networkx --with scipy python experiments/three_laws.py
```

### Where three local samples suffice

Let the graph be a triangle-free quartic atom with vertex connectivity four.
Specify one pair of edges at each vertex other than the root.
[Three samples with equal weights](MixedLocal.lean) satisfy all the local tests for these marks.

* Each color has even degree. The third red set is the symmetric difference of the first two.
* Each marked pair has different colors in two samples. No pair differs in more than two samples.
* Select the root state of each of the first two samples independently.

For the split sum, use splits one and two. The last row then has split three.
For the median, use the monochromatic state and one permitted split.
The last row then has the same split.

**Proof.** Start with two even colorings that have the specified root states.
Each state occurs with positive probability in one of the [local laws](MarkedIsolation.lean).
The rest of the proof preserves the colors of all root edges.

Make an [auxiliary graph](PairChanges.lean) with one vertex for each edge of the initial graph.
At each nonroot vertex, connect the two edges of the mark with a free link.
Connect the other two edges with a second free link. Add one more link between the pairs.
This last link controls the change of parity on the two pairs.

Take a nonconstant binary label that agrees along each free link.
This edge coloring has even degree at each nonroot vertex.
Thus it also has even degree at the root.

There are [four or more vertices with two colors](FourMixed.lean).
If each color has a monochrome vertex, deletion of the vertices with two colors disconnects the two monochrome sets.
If one color has no monochrome vertex, its edges use only vertices with two colors.
This nonempty even graph needs four or more vertices because the graph is simple and has no triangle.

Each nonroot vertex with two colors contributes one link to the cut.
Give each of the four root edges one unit of vertex charge in the auxiliary graph.
If the root has two colors, each side of the cut gets a charge.
Thus the cut size plus the charge on its selected side is four or more.

**Two corrections.** For a partition into `m ≥ 2` parts that respects all free links, add the inequalities for all parts.
The sum counts each link between parts two times. The total charge is four.
Thus there are `2m − 2` or more links between parts.

The [integral repair theorem](RepairLaw.lean) gives two disjoint sets of links.
Each connects the auxiliary graph with the free links.
In each row, specify a change of parity if the initial mark has equal colors.
[Correct the parity](TwoFreeCovers.lean) with the free links and the set for that row.
Each link between pairs keeps its specified bit in one or two rows.

The even correction gives a [switch](MarkedSwitches.lean) with zero change at the root.
Thus each mark differs in one or two rows. The symmetric difference gives two differences in the three rows.

If the local three-sample test fails on an atom, it has a triangle or a separator of size at most three.
The [95-vertex graph](#six-samples-without-triangles) has such separators.
The auxiliary connections permit parity corrections. The rank bound after root deletion remains open.

### Why one vertex can fail

On the complete graph with vertices `0,1,2,3,4`, take root zero.
Omit split `12 | 34`.

Mark the edge to zero and the incident edge of `12,34` at each other vertex.

The marks at vertices 1 and 2 have edge 12 in common.
In a split sample the two root edges have different colors.
Thus edge 12 agrees with one root edge and differs from the other.
These samples have total mass `2/3`.
The sum of the two separation probabilities must be `4/3` or more.

Thus in each sample of positive mass with a monochrome root, edge 12 must have the opposite color.
The same argument applies to edge 34.

In such a sample, each vertex has odd internal degree in the root color.
Only the four edges between the pairs can have that color. Thus its internal edges give a perfect matching.
All four vertices must have a path in this color.

The two selected vertices must be on different edges of the matching.
Hence one vertex cannot suffice. The mean cost of the first pair is `1/3` or more.
The three samples below attain equality.

### Why four simple paths can fail

One possible construction selects four simple paths with common ends `s,t`.
Each edge must occur on one path only.
At each other vertex, the two path visits must give a pairing different from the marked pairing.
Divide the four paths into two pairs in each of the three ways. Give the two pairs different colors.

The three samples have equal weights. Each marked pair has different colors in two samples.

If `s` is the root, each root split has mass `1/3`. Use `a = b = t`.
If the root is internal, exclude the omitted pairing there. Use `a = s`, `b = t`.

Only the pair of paths through the root can fail to connect the two ends.
These are sufficient constructions for the two tests.

Here are two failures with the root as a required endpoint.
Use graph6, root zero and the order of increasing neighbor labels at each vertex.
Each digit marks the pair of port zero and the indicated port. Ports start at zero.
Ignore the root digit for the endpoint test.

```text
Graph                    Marks             Choices
H_qtjpw                  113213321           1,024
OIP????@|BOke_e_Ck@s?    1213333321311211  245,760
```

Each graph is simple and quartic. Each cut with two or more vertices on each side has six or more edges.
The second graph is bipartite.

For each of the `n−1` other endpoints, try the two permitted pairings at each of the `n−2` internal vertices.
Follow each edge from the root through the assigned pairs.
Reject a second visit to a vertex or an incorrect endpoint. Check that the paths cover all edges.
This finite check rejects all `(n−1) 2^(n−2)` choices on each graph.

The more general test with two selected vertices passes on these same marks.
The table also gives six samples on the [Petersen line graph](#three-even-colorings-can-fail-on-a-simple-graph) with triangle marks.
Its graph6 code is `N{cOiGDOPCCDAHAC_RG`. Its marks are `111111131122322`.

The hexadecimal masks give samples of equal weight.
Order edges by the smaller endpoint and then the larger endpoint. Bit zero gives the color of the first edge.
The split test uses vertex 1.

The median test omits the split given by the root digit and uses vertices 1 and 2.
The row for order five gives the median test on the complete graph above.

```text
Order  Test     Masks
 5     median   cf 166 1a9
 9     split    4e25 107bc 14999
 9     median   e519 134af 1d1b6
16     split    366b8f33 5a35aa99 6c5e25aa
16     median   35ff8295 5a5d8c35 6fa20ea0
15     split    16d1d6a 4d5f699 7f97a49 10aa9fc5 1347695c 19d5995c
15     median   bae1a9 5a3e730 aaa7566 f28d94f 1572af15 15e905a5
```

The sample checks and the finite path searches have no Lean proof here.

## Line graphs and root prices

### Prices on cubic line graphs

Let `G` be a simple cubic graph with edge connectivity three. Its line graph is an [atom](MarkedMatchings.lean).
Select an edge of `G` as the root of the line graph.
The [two price inequalities](#the-two-price-inequalities) concern repairs **after** root deletion.
All nonroot vertices can have arbitrary admissible prices.

* The [split sum](LinePrices.lean) `D₁ + D₂ + D₃ ≤ 0` holds without a condition on short cycles.
* If the matching cover satisfies the [separation condition](DegreeCuts.md#how-to-prescribe-the-parent-law), the two inequalities hold.
  It suffices that the root edge lies on no triangle or square of `G`.

The Lean statements use the rotation on the two ends of each edge.
Use `none` for the root label. Each rotation cycle gives a triangle of the line graph.
The [cubic graph construction](CubicConnector.lean) gives a cover if the root satisfies this condition.

Each law gives uniform splits at each nonroot vertex. Thus each pair of distinct incident edges has different colors with probability `2/3`.
The [one-color estimate](RootRank.lean) bounds the mean rank loss by `|P|/12` for each set `P` of internal edges.
Exchange the colors of all edges in the sample. This operation preserves its probability.
[Add the two estimates](CornerRank.lean) to get `|P|/6`.

The [price test](LineEdgeRank.lean) replaces deleted root edges with loops. They cannot change the rank.

The [first root law](CornerPrices.lean) gives one third to each split.
The [minimum for each state](EdgePrices.lean) then gives the split sum.
For each of two different splits, a law gives mass `2/3` to that split and `1/3` to the monochromatic state.
Thus two splits satisfy `D₀ + 2Dᵢ ≤ 0`. This gives the median inequality.

The proof applies to arbitrary admissible prices from other shores in the cut induction.
At roots without a separated cover, the median inequality remains open in general.

### Composition across a cut

On a four-edge cut, [contract each shore](PriceSplice.lean) to get two graphs.
The first graph has the cut as its root star.
Put the internal edge prices on this graph and the other edge prices on the second graph.
Use the four output prices of the first graph at the contracted vertex of the second.

A color reversal on the first graph gives exact agreement on all four cut edges.
Each color connects the first shore after repair even without the root.
Thus each connection through the contracted vertex lifts to a connection on the initial graph.
The two repair sets cost at most the sum of their prices.

**Parallel edges.** Select a smallest shore with two or more vertices on a cut of size four.
If the shore has three or more vertices, its graph is simple after loop removal.

In a [shore with two vertices](PairPriceLaw.lean), each vertex has two ports and the vertices share two parallel edges.
Number the two ports first at each vertex. Group the root ports by vertex.
For input prices `a,b` and total internal edge price `W`, these upper bounds suffice.

```text
D₀ ≤ a₁ + b₁ + 2W
D₁ ≤ a₀ + b₁ + 2W
D₂ ≤ min(a₂+b₂, a₃+b₃) − W
D₃ ≤ min(a₂+b₃, a₃+b₂) − W
```

The first two rows use the cheaper parallel edge for repair.
The last two rows use one edge of each color.
The bounds satisfy the two inequalities.
For zero vertex prices and two edge prices of one, the exact vector is `(4,4,−2,−2)`.
Thus a uniform weight on states zero, one and two has positive mean cost.
The uniform law fails for this parallel pair. The question for simple graphs stays open.

### Reserve the edges at a specified vertex

The [induction](PriceAtoms.lean) keeps a specified vertex as the exterior root.
Select a [smallest shore](MarkedAtoms.lean) that excludes this vertex and contains two or more vertices.
The complement can contain only the root.
After contraction, the same root receives a new output price.
The base graph has two vertices. Its single nonroot vertex gives the output price directly.

For closure, set all edge prices at the root to zero.
Add the initial state prices at the root to the output prices.
The nonpositive sum of the three split entries gives a split with nonpositive total price.
That split supplies two edges of each color at the root.
The remaining graph is connected in each color after repair.
Thus the repair can omit all root edges.

Let `w(u)` be the sum of the initial edge prices at the specified vertex `u`.
With zero initial vertex prices, the [reserve inequality](PriceAtoms.lean) gives

```text
6 w(H) ≤ W − w(u).
```

In the loopless graph for a half-integral point on `n` cities, the mean star price is `2W/n`.
Select a maximum star for each price vector.
The uniform repair allowance is then `(n−2)/(6n)` on each edge.
The [tour theorem](PriceAtoms.lean) gives one distribution for all symmetric metrics, with factor

```text
4/3 − 2/(3n).
```

This conclusion assumes the two price inequalities on simple graphs.
The proof also gives all four responses at a specified root on smaller multigraphs.
Thus the induction also applies if vertex removal gives parallel edges or new tight cuts.

### Remove a neighbor of the root

Use a simple quartic graph. Each cut with two or more vertices on each side must have six or more edges.

Let `wᵢ` be the edge prices and `zᵢ` the four state prices.
At a neighbor `v` of the root, give the root edge index zero.
Select one other edge as edge one. Use indices two and three for the last pair.
State one puts edges zero and one in one pair.

```text
μ = min(w₁,w₂,w₃),   m = min(w₂,w₃),   M = max(z₁,z₀+6μ).
```

If `M ≤ w₁+m`, [remove the vertex](ForkGraph.lean).
Connect the other ends of zero and one. Connect the other ends of two and three.
The degree stays four.

For each cut, put `v` on the side that minimizes the initial cut.
A decrease is possible only if the two pairs lie on opposite sides.
The initial cut then has six or more edges and the decrease is two.

Give the new root edge price zero. Give the other new edge price `max(w₂,w₃)`.

The [repair rule](ForkRepair.lean) bounds the change in six times repair cost plus the state charges minus total edge price.
The table omits the decrease of `w₀`.

| New interior edge in H | State at v | Repair at v | Bound on the change |
| --- | --- | --- | --- |
| No | Split | None | `z₁−w₁−m` |
| No | One color | One edge of price `μ` | `z₀+6μ−w₁−m` |
| Yes | Split | Edge two or edge three | `z₁−w₁−m` |
| Yes | One color | Two edges | `z₀+6μ−w₁−m` |

All four bounds are nonpositive. The same output price works for each root input.

For a paid split, one arm is sufficient.
The color of the new interior edge uses arms two and three.
For the other color, removal of the repair edge gives at most two components.
Arm one connects `v` to one component. An arm to the other component suffices.

For one color and a paid edge, use edges two and three if one of them has price `μ`.
If not, use edge one and one of the other two.
The repair price is at most `max(w₂,w₃)+μ`.

The test with two arms was `5M+N ≤ 6w₁` with `N = max(z₁,z₀)`.
Since `M−N ≤ 6μ`, it gives `M ≤ w₁+μ` and `μ ≤ m`. Thus the test with two arms implies the new test.

For `t ≥ 5`, use weights `(0,t,1,1)` and prices `(0,t+1,−(t+1),0)`.
The new test accepts edge one. The test with two arms rejects all three choices.

For zero state prices at `v`, the test is `6μ ≤ w₁+m`.
Equal prices `c > 0` fail, since `6c > 2c`.

The [induction](ForkPrices.lean) uses the cut theorem on the smaller graph.
A first failure must have `M > w₁+m` for each split at each root neighbor.

**A bound on the mean.** Use a distribution of rows with parity and connectivity on the smaller graph.
The two new edges must have different colors with probability `2/3`.
If `z₀+2z₁ ≤ 0`, [`Arms.mean_gain`](ForkPrices.lean) gives a mean decrease of `w₀+w₁+m−2μ` or more.
This also works at equal prices.

The two new edges have four distinct endpoints.
[Two such requirements can conflict](ProofAttempts.md#two-distant-comparisons-can-conflict).

### Different pairings in different rows

A removal can use a different pair of paths in each row.
Keep the labels of the four arms at the removed vertex. Arm zero goes to the root.
The graph away from the vertex can also change from row to row.
This permits successive lifts when a second vertex has a different pairing in each row.

Use one list of rows. Let `P` contain the rows with a repair on the new interior edge.
Let `M` contain the rows where the two new edges have the same color.
Each edge that stays in the smaller graph can have at most `q` repairs in the list.

The [integer repair theorem](ForkMixture.lean) `Arms.repair_pool` uses two more bounds.

```text
|P| ≤ q,       |P| + |M| ≤ 3q.
```

It gives a repair set for each row of the initial graph.
After root deletion, each color with that set connects all remaining vertices.
No edge has more than `q` repairs. Arm zero has none.
Each edge that stays in the smaller graph keeps its repair status in each row.
The number of rows stays the same.

**Proof.** First use the [one-arm rule](ForkRepair.lean) on `P ∖ M`.
Use two arms on `P ∩ M`. Each arm then has at most `|P|` repairs.
These choices use at most `|P| + |P ∩ M|` of the `3q` available repairs on the three arms.

For a row of `M ∖ P`, each of the three arms suffices alone.
The remaining capacity is `|M ∖ P|` or more. The proof assigns one arm to each such row.
All other rows use no repair on the arms.
The two bounds apply to the full list. No group with a fixed pairing needs its own allowance.

**Application to the root prices.** Use `6q` rows with `q > 0` and `|M| = 2q`.
Mark arm zero and one other arm. In each row, pair zero with an unmarked arm.
The two marked colors differ in all `4q` rows of the complement of `M`.
Each other pair has different colors in at most `4q` rows.

Each row must have even colors on the smaller graph. Its repairs must connect each color after root deletion.
Use the full list for the other comparison rates and the frequencies at the root.
The [price theorem](ForkMixture.lean) `Arms.paid_response` gives `PaidLaw` for each nonnegative edge price vector.
This is one input to the [root price test](EdgePrices.lean).

The [seven-vertex example](ProofAttempts.md#different-pairings-for-the-same-two-vertices) uses two choices for the same two removed vertices.
Let `D` mean that the two root paths have different colors.
Let `B` mean that they have the same endpoint after removal.
In this example, [the minimum probability](ProofAttempts.md#how-much-the-pairing-must-depend-on-the-root) of `B` is `Pr(D)/2` for each root distribution with state masses at most one third.
For `Pr(D) = 1/3`, this minimum is `1/6`. The same six comparison rates in each group force `1/2`.

The difference comes from a correlation.
The [inequality](ForkMixture.lean) `fork_share_le` gives `Pr(D) ≤ 2 Pr(B ∩ D)`.
Thus a minimum solution uses equal endpoints only where the two colors differ.
The [cut bound](ForkMixture.lean) `two_root_edges` explains the repair cost when the colors agree.
It applies to each cut with two interior edges and the stated parity.

The existence of these smaller rows on arbitrary atoms remains open.
A price test on a smaller graph need not give a specified root distribution for one group.

### One root test for all vertices

Use an atom of minimum size with a failure of the rooted price criterion.
The criterion holds on all smaller atoms.
Keep the prices fixed. Number the four edges at the root.
[The theorem](ForkAgreement.lean) `simultaneous_failure` gives **one test for all other vertices**.

A row has even degrees in each color.
After deletion of the root, each color and the same repair set must connect the remaining vertices.
Use `excess = 6 × repair price + sum of state prices − sum of edge prices` for each row.
The state price at the root is zero.

Use state zero for a single color. States one, two and three are the three splits.
[The four tests](ForkTests.lean) `test_of_reply` and `test_of_failure` characterize a reply at fixed prices.
Each test must give three rows with `total excess ≤ 0`.

* Test zero uses one row in each split state at the root.
* Test `s ≠ 0` uses one row in state zero and two rows in **one** split state other than `s`.

The rows can change with the prices and the test. The two rows in the same state can coincide.
This test does not specify three fixed tours for all metrics.

**Removal.** At each other vertex `v`, use arm zero for the edge to the root if that edge exists.
A split `j` pairs arm zero with arm `j`. Replace each pair with one edge.

The smaller graph can have parallel edges. [The cut theorem](ForkGraph.lean) preserves four-edge connectivity.
The smaller graph keeps the root labels and the prices at all other vertices.

Give each new edge the maximum price of its two arms. Give a new edge at the root price zero.
Write `μ` for the minimum price of an arm that does not go to the root.
Let `L` be the sum of the four arm prices less the two new prices. Then `L ≥ 2μ`.

[The repair theorem](ForkInterior.lean) `Arms.jointRow` restores the vertex.
If the new edges agree in color, attach the vertex to the other color at price `μ`.
If the colors differ, each color has two arms.
For each new edge in the repair, one more arm suffices.

Its own color has the path through the vertex.
In the other color, deletion of the edge can give two components.
One contains the vertex. Use the arm to the other component.

**What must fail.** Let `z` be the four state prices at `v`.
For equal colors, `Δexcess ≤ z₀ + 6μ − L`. For different colors, `Δexcess ≤ zⱼ − L`.

A split of nonpositive price exists. Apply its test on the smaller graph.
The initial failure forces `z₀ + 6μ > 2μ`.

Two or more splits have `z₀ + 2zⱼ ≤ 0`.
For each such split, `zⱼ < 2μ ≤ L`.
Three differences thus give a decrease.
One agreement and two differences give an increase of at most `z₀ + 2zⱼ + 6μ − 3L ≤ 0`.

This gives two properties of each such split at **each nonroot vertex**.

* The smaller graph has a triple that passes the selected root test.
* In **each** triple that passes, the two new edges have equal colors in two or three rows.

**Removal of a repair edge.** Equal colors alone do not give the full charge.
For the chosen split, let `A = z₀ + 6μ − L`. A failure gives `A > 0`.
Set the threshold to `A/4`.

For a row with equal colors, delete the root in the smaller graph.
Use all edges of that color and all edges of price `w < A/4`.
Examine the connection between the two new edges. For an edge at the root, use its other end.

If the connection fails, [the repair theorem](ForkInterior.lean) `Arms.refund` removes one repair edge of price `A/4` or more.
This also applies when the removed vertex was a neighbor of the root.

**Proof.** Use a cut with the two ends on opposite sides.
Keep each edge of the specified color and each cheap repair on one side.
Minimize the number of repairs across this cut.
One repair crosses it because the color with the repair set connects the ends.
The crossing edge has the other color and costs `A/4` or more.

Restoration connects the two ends through the vertex.
If the crossing repair were necessary, its removal would give a second cut.
This cut keeps the two ends together. Only that repair crosses the second cut.

Add the cuts modulo two. The ends stay on opposite sides. The number of repairs across the cut decreases by one.

This contradicts minimality. The other color keeps the removed edge as its own.

[The row estimate](ForkTests.lean) `Arms.charge_row` gives `Δexcess ≤ A − 6(A/4) = −A/2` if the connection fails.
Different colors give `Δexcess ≤ zⱼ − L ≤ −A/2`, since `z₀ + 2zⱼ ≤ 0` and `L ≥ 2μ`.
The third row costs at most `A` more. Thus two rows with different colors or without a connection suffice. One row of each type also suffices.

Consequently, two or more rows in each passing triple must have **equal colors and a connection**.
At unit interior prices and zero vertex and root edge prices, `μ = 1`, `L = 2` and `A/4 = 1`.
Only the color itself can supply this connection.

[The induction](ForkAgreement.lean) `atomic_prices_of_residual` includes this condition on the smaller graphs.
All other price conditions stay in force.
One eligible split with two rows that lack this property would suffice for that test.
Existence of such a triple in general remains open.
[A fixed root distribution can fail](ProofAttempts.md#a-fixed-root-distribution-can-prevent-a-removal) even for a removal from the complete graph on five vertices.
The price criterion is sufficient for [the half-integral bound](PriceAtoms.lean).
Failure of the price test alone would give no counterexample to that bound.

### One comparison after removal

Let `e,f` be the two new edges. Use `d = 1` for different colors and `d = 0` for equal colors.
In a smallest failure use the test above. Put

```text
A = z₀ + 6μ − L,     B = L − zⱼ,     m = min(2λ − A, B − λ).
```

For **each** `λ ≥ 0`, [each triple](ForkTests.lean) for that test on the smaller graph satisfies

```text
Σ (excess + λ(2 − 3d)) > 3m.
```

In fact, restoration increases the excess by at most `A ≤ 2λ − m` or `−B ≤ −λ − m`.
The same strict bound holds if an agreement also needs a connection at threshold `(A + m + λ)/6`.
Without that connection the removal of a repair edge saves `A + m + λ` or more.

For an eligible split, `0 < A ≤ 2B`. Each `λ` in `[A/2, B]` gives `m ≥ 0`.
The choice `λ = (A+B)/3 = (z₀ + 6μ − zⱼ)/3` gives `3m = 2B − A`.
Thus a single triple with total charged excess at most zero contradicts the failure.
All tests without the charge hold on the smaller graph.

**A count of differences.** For fixed prices, test and comparison, these [conditions are equivalent](ForkQuota.lean).

* For each nonnegative coefficient, some triple has nonpositive charged excess.
* Some triple has total excess at most zero and two or more differences.
  For this count only, the two split rows of a nonzero test can use different permitted splits.

For coefficients in `ℝ`, change “two or more” to “two”.
At a fixed coefficient use two copies of the cheaper split row. This gives the same split in the two positions.

For the reverse direction, select the cheapest row of each type in each position.
A change from agreement to difference has a fixed price in that position.
Use forced choices first. Sort the optional changes by price.

The minimum total price is convex in the number of differences. A supporting line at the specified count gives the coefficient.
The proof uses single row replacements and includes positions with only one type of row.

**Four-edge cuts.** Consider cuts with two or more vertices on each side.
[Each four-edge cut](ForkGraph.lean) after removal has the ends of `e` on one side and the ends of `f` on the other.
If this fails, one side can include the removed vertex without a larger cut.
This restriction and four-edge connectivity also imply the six-edge bound after restoration to four different neighbors.

[At most one pairing](ForkCuts.lean) gives a four-edge cut with three or more vertices on each side.
For two such pairings the cuts cross. Each of the four regions contains one neighbor of the removed vertex.
In the graph without that vertex the two cuts have size four.

Opposite regions have total boundary at most eight. Each region with two or more vertices needs five or more.
Thus each opposite pair has a singleton. The two adjacent singletons give a side of size two.
The same cut argument occurs in the proof of [Lemma 3.2 by Fleischner, Genest and Jackson](https://citeseerx.ist.psu.edu/document?doi=ca338089b5786af0958b1f7c1469e52a5fe1b9d5&repid=rep1&type=pdf#page=9).

**Reduction to a smaller simple atom.** Remove a neighbor of the root. Select an eligible pairing with only the two-vertex exceptions above.
Normalize the coefficient to one by division. Each two-vertex exception gives a pair of parallel edges.

[Contract a pair at the root](ForkRootPair.lean) with test zero at the merged vertex.
For an interior pair, [move the comparison](ForkPair.lean) to an exterior edge at the merged vertex.
If the reference edge meets the pair, the ordinary tests on the contraction give the result.

The [result](ForkSimple.lean) needs only one comparison on a smaller simple atom.
Fixed frequencies can exceed the repair budget [before contraction](ProofAttempts.md#fixed-edge-frequencies-can-exceed-the-repair-budget) and [on a simple atom](ProofAttempts.md#fixed-frequencies-on-a-simple-atom).
The reference edge `e` meets the root. Root edges have price zero.
All ordinary tests hold at each root.

* With no interior contraction, `f` is interior and the coefficient is one.
  For a nonzero test the edges are disjoint.
* After an interior contraction, `f` meets the merged vertex `t`, and `e` does not.
  The coefficient `γ` lies in `[0,1]`. Number the edges at `t` with `f` second.
  The [price calculation](ForkPairPrices.lean) keeps the split sum bound and gives
  `z₀ + 2z₃ ≤ 0` and `z₀ + 2z₂ ≤ 3(1−γ)`.
  All other vertices keep the ordinary price bounds.

In each situation, the [circuit bound](#a-repair-bound-from-circuits) and the [boundary condition](#the-boundaries-of-the-color-components) must fail.
The reduction uses no second comparison.

### A single optimum for the repair costs

The [joint optimization](RepairBalance.md) uses all test triples. One distribution can use different matchings and omissions.
Normalize the sum of edge prices to one. This changes the scale of the comparison coefficient above.

A failure gives a repair rate `ρ > 1/6`. Each edge of positive price has this rate.
Each star has mean charge zero. Each row of positive probability minimizes the total cost in its root position.
Each alternative triple has total charged excess `3(6ρ−1)` or more at these same prices.

With ordinary prices the comparison has positive price and separation probability `2/3`.
At a contracted vertex the pairs of ports `0,1` and `0,2` each have separation probability `2/3`.
If the comparison price vanishes, `z₀ + 2z₁ ≥ 3(6ρ−1)` and `z₀ + 2z₂ ≥ 3(6ρ−1)`.

The ordinary tests on the smaller atom give [one distribution for each test and choice of marks](OrdinaryLaw.lean).
Each edge has repair probability at most one sixth.

At the contracted vertex select one of the first two pairs as the mark. Write `j` for the other one.
Let `Q` be the probability of state zero there and `S` the probability of a difference on the comparison.
For [each distribution](RepairBalance.md#the-loss-for-each-choice-of-mark) with these ordinary marks from the prices,
`6ρ−1 ≤ γ(2−3S) + max(0,z₀+2zⱼ) Q`. The two marks can use different distributions.

At each threshold the mean deficit of the two colors is `ρ` times the number of paid edges.
The [same distribution](LevelBalance.lean) gives these equalities at all levels.
[Component counts alone](ProofAttempts.md#fixed-frequencies-on-a-simple-atom) do not test all choices of omissions.

For each [alternative distribution](LevelTrade.lean), subtract one sixth of its mean charge from `ρ` to obtain `β`.
Keep only parity and the specified root masses. If the mean deficit is at most `β |P|` at each level, equality holds throughout.

The [chain test](RepairBalance.md#a-test-on-nested-sets-without-prices) uses these equalities without a price assumption on the sets.
For a smallest chain that fails, each proper subchain admits a distribution with mean deficit at most `|P|/6` on each member.
At each retained level an [order bound](LevelOrder.lean) counts pairs that become parallel after contraction of the previous edges.

The [mixture bound](RepairBalance.md#a-common-level-for-a-mixture-of-omissions) combines the costs of different omissions at one level.
For each group it counts the edges in excess of a forest in one color and the increase in components in the other color.

In the omission law each even row that meets all cuts of size three can have [mass one sixth or more](RepairBalance.md#how-much-probability-can-one-row-have).
Use the split graph after deletion of the omissions.
The [decrease](RepairBalance.md#the-decrease-from-a-specified-row) depends on the deficits for the two assignments of the live colors.

To [specify a family of rows](RepairBalance.md#which-rows-can-have-mass-together), count their total uses on each odd cut.
Two rows of mass one sixth each need four uses together on each such cut. That condition also suffices.
If one row has no edges on an odd cut, the other must use four or more.
Use [one order of the edges](RepairBalance.md#the-decrease-for-a-family-of-rows) for the cost decrease.

The [margin](RepairBalance.md#a-common-set-of-costly-colorings) subtracts each row's excess above the minimum for its root state.
For ordinary prices, the same set of colorings has more than one third of the mass in each affordable distribution with nonpositive mean star charge.
For two of these colorings, give the comparison different colors in each replacement. Keep the root state of each row.
If the sum of star charges does not increase, [some nonempty level](ComparisonMargin.lean) has a deficit increase above `(6ρ−1)|P|/3`.

For one replacement, let `T` be the vertices where some incident edges change color and some keep their color.
Use [common boundaries](RepairBalance.md#common-boundaries-at-the-turns) in `T`. Each color must connect the vertices of a boundary in pairs.
Order `T`. At each vertex after the first, calculate the lowest level where it can be last in the boundary.
The [change in total price](RepairBalance.md#the-price-at-the-last-vertex) for these vertices is the change in the minimum repair price.

Keep the root state and give the comparison different colors. Let the total star charge stay the same or decrease.
For a replacement of a costly coloring with `k ≥ 2` turns, [one threshold](RepairBalance.md#a-necessary-loss-at-one-turn) must increase by more than `(6ρ−1)/(6(k−1))`.

The [sum of path prices](RepairBalance.md#paths-to-previous-turns) can use a different order for each color.
At one nonempty level, select components of each new color. For one color at a time, put all other components into one part.
Each initial color gives a [tree on these parts](RepairBalance.md#two-trees-on-the-same-parts).
For each initial color, the two trees together have [more than `(6ρ−1)|P|/6` edges](RepairBalance.md#what-the-margin-requires-of-the-cuts).

For a [joint choice of changes and repairs](RepairBalance.md#one-cut-test-for-an-even-change), give each vertex a price and an even edge set.
The sum of the prices must fit the budget. A system of binary equations tests the colors.
A single cut and one label at each vertex suffice to show inconsistency for a fixed choice.
With [signed vertex charges](RepairBalance.md#the-signed-cost-of-the-split), the costly rows give a cut for each permitted choice.
This holds even if a row can use the other permitted root split.

One can also keep the actual repair and all four root colors.
For a repair of rank `k`, offer two pairs at each nonroot vertex.
A [parity count](RepairBalance.md#independent-comparisons-with-the-same-repair) gives a selection of one pair at each of `k` different vertices.
Each binary assignment on the selection is possible.
Each row can have a different selection. The selection can omit the specified pair.

At a joint optimum, consider only changes that keep the cheaper values of the satisfied pairs.
The [remaining rank of the charged pairs](RepairBalance.md#the-rank-of-the-signed-comparisons) is at most the component count after contraction of the repair and free edges, less one.
This bound uses the freedom to change the other edge frequencies.

A [parity test for the specified comparison](RepairBalance.md#a-parity-test-for-a-specified-comparison) uses a space of even changes with zero root bits.
Its dimension must be the number of repair components less one.
Count the changes that give a difference on the pair and all boundaries after contraction of the repair.
Odd parity gives a separation. The parity of the count is linear in the initial colors.
A failure requires [zero parity on the span](RepairBalance.md#a-common-test-on-the-span-of-the-costly-rows) of the candidates from all costly rows.

With a disconnected repair, the changes that keep it [span more dimensions](RepairBalance.md#a-change-beyond-a-specified-subspace) than its graphic rank.
At the [rank limit](RepairBalance.md#a-cut-equation-at-the-rank-limit), a combination of the satisfied comparisons must give the intersection of a cut with one color.
The equality holds on all root-free changes. The cut has no edge of the repair or the other purchased edges.

For an [exchange](RepairBalance.md#what-a-single-exchange-must-cost), write `2τ` for the change in the sum of the state charges.
Only vertices with four differences contribute to `τ`.
At some level, the sum of the two [connectivity functions](ExchangeRank.lean) exceeds `(6ρ−1−τ)|P|/3`.
At this level a [forest](ExchangeForest.lean) in one direction of transfer has more than `(6ρ−1−τ)|P|/12` paid edges.
Each of its edges needs a path through a difference in the other direction outside the exchange.

At a nonempty level `P`, count edges in monochrome cuts contained in `P` after root deletion.
The [cut bounds](RepairBalance.md#monochrome-cuts-at-the-same-prices) give a mean above `(3ρ − 1/6)|P|` at each nonempty level of the optimum.
The [local construction](CriticalComparison.lean) gives a second distribution at the same prices.
Write `β = ρ − E[c]/6` for that distribution, where `c` includes the state charges and the comparison.
Its mean count must be above `(3β − 1/12)|P| + 1/12` at some level.

### One budget for changes of color

Use a [forest of each color](RepairBalance.md#how-many-edges-can-change-together) after contraction of a cheapest repair and all zero price edges.
Remove the two forests from the paid edges to get `U`. The repair suffices after each change on `U`.
The mean size of `U` is above a third of the paid edge count. With repair edges excluded, it is above one sixth.
These results apply before removal and to the comparison.

For a change on `Y`, [make Y free](RepairBalance.md#costs-and-credits-in-each-row) in the initial row.
The credit is the cost of the initial repair without `Y` less the new minimum.
The credit is above `t` if the change meets a monochrome cut above price `t` and changes no repair on the cut.
For a legal change with paid edges in `U`, the state charges must increase by six times this credit or more.

An [individual credit](RepairBalance.md#how-many-edges-can-replace-a-repair) above level `t` permits replacement of a repair edge above `t`.
At each nonempty level, the mean number of alternatives is above the mean number of repairs.
The sum of the individual credits has mean above `2ρ − 1/6 > ρ`.

A [minimum spanning tree](RepairBalance.md#joint-credit-for-even-changes) contains a cheapest repair for each row.
One distribution of even changes uses each tree edge with probability two thirds and each other interior edge with probability one third.
It gives a mean joint credit of `ρ/6` or more.
At each threshold the mean decrease in repair count is `ρ/6` times the paid edge count or more.
The two estimates exclude the cost to restore connections.

For a comparison with an interior edge, [select the distribution by the initial colors](RepairBalance.md#joint-credit-with-an-exact-comparison).
Each other edge has the same probability of a change in the two distributions.
In each initial row of positive mass, the new colors differ on the comparison with probability two thirds.
The mean joint credit is `ρ/9` or more.

For [ordinary prices at all vertices](RepairBalance.md#joint-credit-with-all-ordinary-charges), the two rows can have different root states.
One distribution gives the root masses, exact comparison probability and nonpositive mean charge at each vertex.
A [mixture of matchings](FlexibleRates.lean) decreases the frequency on an arbitrary set of eligible edges to `7/12`.
Use all interior edges apart from a minimum tree and one or two specified edges.
The mean total credit for the two orientations is `ρ/72` or more. The same fraction holds for repair counts at each price level.

A [different distribution](RepairBalance.md#a-direct-bound-on-the-repair-cost) bounds the full repair price with the same hypotheses.
After root deletion, [one tree](PinnedTrees.lean) can omit two specified edges. Its complement stays connected.
The [two groups of forest edges](ForestRates.lean) have odd degree at each vertex they meet.
The mean repair cost is at most `5M/6 − w(d)/2`, where `M` is the minimum tree price and `d` is the omission.
The same bound holds at each price level in units of edges.

The [cut test for arbitrary omissions](RepairBalance.md#a-choice-of-omissions-at-the-same-prices) gives a choice at the same prices.
Split each vertex at its mark. Keep the link between the two halves.
After deletion of the omissions, no cut can have size one.
The [mean cost bound](OmissionBill.lean) includes the signed charges of omitted pairs and the prices to connect the two complementary sets.
A cut of size three permits at most one physical edge of color zero.
The [two orders](RepairBalance.md#the-discount-from-cuts-of-size-three) use all these restrictions, also when the cuts overlap.
In a failure, a single nonempty price level must meet the lower bound for all choices of the orders.

For [two marks at a contracted vertex](RepairBalance.md#the-repair-cost-after-a-contraction), always omit port one.
The color at port three then gives the difference between ports zero and two.
Keep the two highest prices in the protected set out of the first tree.
The [bound](WeakTrees.lean) adds one sixth of the price to connect the forest.

At each level with `j` protected edges above the threshold, at most `max(0,j − 2)` paid edges suffice.

For [all even changes with no root edge](RepairBalance.md#a-fractional-packing-of-changes), the mean prices of the two forests give a single bound.
Their total is `2(M − ρ) < 2/3`, where `M` is the minimum tree cost.

### Prices on paths after the split of a vertex

The [path bounds](PathBound.lean) use the same prices and optimal rate as the cut bounds.
Write `δ = 6ρ − 1`. At each ordinary nonroot vertex, select the positive pair as the mark if one exists.
Split the vertex into the two pairs. A set `B` of vertices can stay unsplit.
Its price `p(B)` is the sum of the positive coefficients at these vertices.

Delete the root. Remove the compared edge `f` and let `T` contain a path between its ends.
With ordinary prices [one even change](PaidPath.lean) gives `δ + 2w(f)/3 ≤ 10w(T)/3 + p(B)`.
If all positive pairs stay split, there is no path of price zero.

The [cost of a reversal](RepairBalance.md#the-price-to-reconnect-the-two-colors) is at most the minimum tree price less the minimum repair price of its indicator.
[Two discounts](RepairBalance.md#half-the-joint-credit-reduces-the-repair-bound) decrease this bound.
They include half the total credit for the two orientations.
The [comparison test](SwitchExchange.lean) can select a different reversal in each row and use the smaller price bound in the two directions.
Use a reversal on the four root edges and a set of interior edges without `f`. Change all bits to keep the root colors.
The [odd cut test](RepairBalance.md#an-odd-cut-at-the-root) applies if `4w(T) + p(B) < δ` and `T ∩ (δ(u) ∪ {f}) = ∅`.
Some cut in the split graph has one or three root edges and no edge of `T`. This holds for all prices of `f`.

At a contracted vertex `t`, use the specified order with `q₁ = f`. Keep `t` split.
For split `01,23`, remove `D = {f,q₂}`. For split `02,13`, remove `D = {f,q₀}`.
Each test applies to interior edges.

Let `T` contain paths between the ends of each removed edge, with no edge of `D`.
The [two changes](PairPaths.lean) give `δ + w(D) ≤ 5w(T) + p(B)`. Count each common edge one time.

The [proof](RepairBalance.md#paths-and-the-signs-of-the-state-prices) selects three combinations of the changes.
It gives separation probability two thirds on the two targets. It can select new repairs on the region of the changes.

### Prices before removal

The [ordinary induction](ForkAgreement.lean) gives restrictions that hold together on the atom before removal.
Use the same edge and state prices for each vertex and each pairing.
The [lower bound after removal](RepairBalance.md#one-price-vector-before-each-removal) permits a different refund in each row.

A [lower bound on the monochrome price](RepairBalance.md#the-monochrome-price-at-each-vertex) uses the two lowest interior arm prices.
Let `δ = 6ρ − 1`. An interior edge of price below `δ/5` with no triangle requires [two tight pairs](RepairBalance.md#a-second-tight-pair-at-a-cheap-edge) at one end.
One coefficient is positive and one is negative. Each pair has separation probability two thirds.

An even set that avoids the root gives [two inequalities at each turn](RepairBalance.md#two-bounds-at-each-turn).
One uses only the positive coefficients away from the turn. The other keeps the signs of all changed coefficients.
If the other edges are free and the other positive marks stay fixed, [the two arms are free](TurnSupport.lean).
At [two successive turns](RepairBalance.md#two-successive-turns) the repair can omit one edge of each color.
If the other prices have small sum and the other positive marks stay fixed, each turn has a positive coefficient.
When only these three edges can have a price above a threshold, one such price puts each outer edge above that threshold.

Split each vertex at its positive mark. Put a link between its two halves.
An [agreement link](RepairBalance.md#a-forest-of-agreement-links) means a link with equal colors on its marked pair.
Contract a set of interior edges of total price below `2δ/7`, where `δ = 6ρ − 1`.
In each optimal row of positive mass, the agreement links give a forest.
A stronger bound gives credit for omitted edges and repairs.
Each set of positive links has size at most three times its rank after contraction.

Select a path on four vertices. Each middle vertex must be different from the root.
Identify the middle vertices. Replace the three edges by one edge between the outer ends.
The [repair bound](BypassPrice.lean) gives an inequality at the same optimum as the turn bounds.

Add the inequalities along an interior circuit that preserves all positive marks.
For a circuit of four or more edges, the [mean edge price](RepairBalance.md#the-price-of-a-circuit) is above `δ/15`.

Omit the links in the split graph. Each interior circuit of total price below `3δ/10` is a triangle.
[Each interior triangle](RepairBalance.md#isolated-triangles-in-the-split-graph) is isolated, without a price limit. The three edges have the same price. Each pair has separation probability two thirds.

### Exchange on a circuit

Assume that all ordinary price tests hold at the root and a charged test fails.
Select a circuit `K` through `f` that avoids the root and `e`.
At each vertex of `K` put the circuit edges first. Write

```text
M(v) = (max(z₀,z₁) + 2 max(z₂,z₃))/3,
N(v) = (z₀ + z₁ + 2(z₂ + z₃))/3.
```

Select the two circuit edges `p,q` at one vertex.
For `T = 5 w(K ∖ {p,q}) − |w(p) − w(q)|`, [the coefficient must satisfy](ForkWindow.lean)

```text
−Σ_{v on K} N(v) − T < λ < Σ_{v on K} M(v) + T.
```

Reversal on the circuit keeps parity, the root state and agreement between the two circuit edges at each vertex.
It changes `d` to `1−d`.
The right inequality uses the version with a difference. The left inequality counts the initial and reversed versions.

Only the changed version needs new repairs. Use the edges of `K ∖ {p,q}` and, on agreement, the cheaper of `p,q`.
The [agreement price](ForkSwitch.lean) charges one third of the latter cost in the ordinary test.

There is also a restriction on each triangle `vbc` away from the root in a smallest failure.
Write `d = vb`, `e = vc` and `f = bc`.
Let `l` bound the other interior arm prices at `v` from below.
For each `a ∈ ℝ`, [some even coloring](ForkTriangle.lean) has equal colors on `d,e` and the opposite color on the other two arms.
For that coloring,

```text
C(v) + C(b) + C(c) > l + min(w(d),w(e)) + |max(w(d),w(e)) − w(f)| + a(2 − 3 diff(d,f)).
```

Thus no such triangle has zero state prices at all three vertices.

### Sparse price levels

The [induction](ForkAgreement.lean) restricts the edge prices and the splits.
The [optimal repair distribution](LevelSupport.lean) gives the same sparsity as the argument below with fixed state prices.
Suppose that some edge prices prevent a reply at the root.
Keep the state prices fixed.
Use only the initial edge prices and zero. Select an obstruction of minimum total edge price.

Delete the root. For a threshold `t` equal to zero or an edge price, contract all edges of price at most `t`.
Let `K` be a nonempty set of edges of price above `t`.
Let `F ⊆ K` connect the ends of each edge of `K` after contraction.
Then the [strict inequality](LevelPrices.lean) is

```text
Σ_{e ∈ K} (w(e) − t) < 6 Σ_{e ∈ F} (w(e) − t).
```

**Proof.** Decrease the prices on `K` to `t`. The new prices have a reply by minimality.
For each root input, [exchange](LevelRepair.lean) all repair edges of `K ∖ F`.

Each such edge has a color. Its removal can disconnect only the other color.
If this occurs, a path through `F` and edges of price at most `t` crosses the new cut.
One edge of the path connects the parts with no increase in the new price.

At the initial prices, the increase in the repair term is at most six times the price decrease on `F`.
Without the strict inequality, the total price decrease covers this increase for each root input.
The same reply then works at the initial prices, a contradiction.

**Consequences.** At one positive price, contract all cheaper edges.
The [density bound](LevelRepair.lean) gives `|K| < 6|F|` for each nonempty set at this price.
Thus at most five parallel edges can occur at that level.

With a single edge for `K`, its ends must differ after contraction.
Each positive edge has a cut on which it has minimum price.
Thus no cycle has a unique positive maximum and all root edges have price zero.

At each positive level, two or more components become one.
The [count](LevelRepair.lean) gives at most `n−2` distinct positive prices for an initial graph of order `n`.
The price inequalities are open for equal positive prices on all interior edges.

### A weaker partition test

[Two pair constraints](PriceRays.lean) suffice at each nonroot vertex.
To see why, order the three split prices as `zᵢ ≥ zⱼ ≥ zₖ`.
Write `δᵢ` for the indicator that edge zero and edge `i` differ in color.
The price in each state is at most

```text
a (2 − 3δᵢ) + b (3δₖ − 2),
a = (−2zⱼ − zₖ)/3 ≥ 0,    b = (zⱼ − zₖ)/3 ≥ 0.
```

Thus one specified pair needs separation probability `≥ 2/3`.
A second pair with one common edge needs separation probability at most `2/3`.
The pairs can change with the vertex.

For each choice of pairs, test these root distributions.

- Give each split state one third.
- For each two distinct split states, give state zero one third.
  Give the two selected states a total of two thirds. The two weights can be unequal.

Each distribution needs a law of even colorings with the pair bounds above.
After root deletion, test each partition of the remaining vertices.
Contract each part. Let `e` count the edges between parts with multiplicity.
The [rank test](InteriorEdgeRank.lean) requires

```text
mean(number of red components + number of blue components − 2) ≤ e/6.
```

The formal test sets a subset of the edges to zero cost.
Only the other edges count for the budget.
The components of the free edges give the partition.
For a given partition, make all edges inside parts free.
Contraction within parts cannot increase the component count.

The [joint repair theorem](JointFee.lean) bounds the mean cost of repair by `W/6`.
The [state averages](EdgePrices.lean) give the two price inequalities.
For the second inequality, each pair has a split with `D₀ + 2Dᵢ ≤ 0`.

The [marked test](MarkedSplice.lean) implies this test.
For `m` parts, the sum of the part cut sizes before root deletion is `2e + 4`.
Consequently,

```text
e/6 = (m − 1)/3 + sum over parts X of (|δ(X)| − 4)/12.
```

At a proper partition of an atom, each nonsingleton part adds one sixth or more.
Singletons give no additional budget. The [local theorem](MarkedIsolation.lean) supplies all the probability conditions.
It remains to construct laws that also satisfy the rank test on each partition.

### Two parts after root deletion

On **each atom**, the [same law](TwoShoreRank.lean) passes the weaker test for **all partitions into two parts**.
First select the marks and the omitted root state.
For two parts, the total component count minus two is the indicator of a monochrome cut.
For a cut of `d` edges, the probability of this event is at most `min(1, d/6)`.

The proof compares an interior edge with a root edge, even if the edges have no common vertex.
The probability of different colors is `1/6` or more for each such pair.
In the [initial law](MarkedInitial.lean), each of the four root edges has probability `1/4` to be the reference edge.
A swap of two disjoint pairs of root positions preserves each split.
For the reference edge, the probability of a difference is `2/3`. That choice alone gives `1/6`.

The [single changes](MarkedChanges.lean), [exchanges](MarkedExchange.lean) and [triple changes](MarkedTriples.lean) preserve the lower bound.
Select the side with at most two contacts with the root.
A singleton has at most one contact.
By parity a monochrome cut then forces a monochrome star. Its probability is at most `1/3`, and `d ≥ 3`.
For a larger side, the cut before root deletion has six edges or more.

| Contacts | What a monochrome cut forces by parity | Probability bound |
| --- | --- | --- |
| Two | The contacts agree. This needs state zero or one specified split. | `2/3 ≤ d/6` |
| One | Each edge of the cut agrees with the contact. | `5/6 ≤ d/6` |
| None | The size of the cut suffices. | `1 ≤ d/6` |

This proves the two-part bound with the edge budget.
The stronger marked bound needs `1/3` even for a large cut.

### Repairs on minimal cuts

In the graph without the root, a **bond** is an inclusion-minimal nonempty cut.
Use one term per distinct edge set. For each monochrome bond, select one cheapest edge.
Use the union of the selected edges as the common repair.
Each cut that lacks one color contains a bond that lacks that color.
Thus each color connects after the repair.

Let `B` be the sum below for all bonds `Q`. The [repair bound](BondPrices.lean) is

```
6 E[w(H)] ≤ B = Σ_Q min(|Q|, 6) min_{e ∈ Q} w(e).
```

The coloring law is independent of the edge prices. The cheapest edges can change with the prices.
If `B ≤ W`, `bond_reply` gives the [two root price inequalities](#the-two-price-inequalities) for all admissible vertex prices.

A bond with a free edge contributes zero. Each other bond contributes at most the sum of its edge prices.
Thus `bondCost_le` applies if distinct bonds with only positive prices have no common edge.
For example, contract the free edges, discard loops and merge parallel edges.
If the result is a tree, each bond of positive price is one bundle. There is no limit on the size of the tree.

The [induction](ForkPrices.lean) now needs a proof only for residual prices with `B > W`.
Two distinct bonds of positive price must then share an edge.
The sum can count the same edge more than one time. The actual repair uses it only one time.

### One sixth at each nonroot vertex

Specify one pair of incident edges at each nonroot vertex of an atom.
There is a [distribution of even colorings](OddLaw.lean) with these properties.

* Each specified pair differs with probability `2/3`. Each other pair at the same vertex differs with probability at most `2/3`.
* Each nonroot vertex has all four edges of one color with probability at most `1/6`.
* The root can use all three splits equally. It can also use one specified split with probability `2/3` and state zero with probability `1/3`.
* Each interior edge differs from root edge zero with probability between `1/3` and `2/3`.

**Construction.** Use units of one third. Split each vertex into two halves. Put the specified pair on one half.
Give the edge between halves rate two. Use rates zero, one or two on the graph edges.

[Two omissions](OddRates.lean) of rate zero are possible if each half has total rate two or more before addition of the new edge.
The inequalities on each half then hold. The other cuts of the split graph have weight six or more.
Use weight one for graph edges and two for the new edges.
Two omissions decrease this minimum to four.

For an odd pattern on such a cut the distance from the rates is three or more.
Indeed, a pattern with three ones or more has distance one or more per one.
For a single one the change from the zero pattern costs `3−2p` at rate `p`.
An edge between halves can cost one less than its weight. Each such loss needs a one in the pattern.

Omit root edge zero. For a specified split with probability `2/3`, also omit its partner.
Keep the other root rates at two. Use rate one on an [odd degree subgraph](OddJoin.lean) and two on all remaining edges.
Do not use the root in the subgraph.
If necessary, also omit one neighbor on an omitted edge to get an even number of vertices.

At each remaining endpoint of an omitted edge, keep its partner in the same half at rate two.
The cut bounds give connectivity after these exclusions. Thus the odd degree subgraph exists.

At each nonroot vertex the two halves have different rate sums.
For an odd total this follows from parity. At an excluded neighbor the sums are two and four.
When the marked colors differ, both halves use one edge of each color.
Only a split with agreement contributes to the difference of the sums. Its contribution has absolute value two.

Thus split agreements have probability `1/6` or more. All agreements have probability `1/3`.
For each local pair, it or the complementary pair has rate sum different from three.
This gives the bound on separation.

**One specified comparison.** Let `e` be a root edge and `f` an interior edge.
[Other choices of the omissions](OddInterior.lean) make their difference probability `2/3`.
For test zero omit `e`. For each other test omit `f` and keep all four root rates at two.

The latter choice uses state zero one third of the time and omits the specified split.
In each permitted split the conditional probability of a difference is `1/2` or more.

A [second specified vertex](LowRates.lean) can use all three splits equally, with no monochrome state.
Select a nonroot endpoint of `f` for this vertex. The edge `f` can also meet the root.
The [comparison and the local pair bounds](OddComparison.lean) hold.

**Matching construction.** Select a [matching](LowMatching.lean) that contains `f` and excludes `e`.
For an even number of vertices, each edge has frequency one quarter in a distribution of perfect matchings.
Select a matching that contains the necessary edge. Delete a conflicting edge if necessary.

For an odd number of vertices, remove a vertex and pair its arms.
The resulting quartic graph has an even number of vertices.
Use the quarter frequencies to exclude the two new edges and one other edge.
Add the necessary edge and delete the edges that conflict with it.

Use a set `D` of omitted edges. Include `f`. Add a root edge different from `e` in these two cases.

* For test zero with `f` interior, first apply the construction at an endpoint of `f`.
  Use the matching edge at the root if there is one. If there is none, select a root edge disjoint from `f`.
* For a nonzero test with `f` at the root, select a root edge in the other marked half.

Include the added edge in the matching. Delete each conflict at a nonroot vertex.
The resulting set `N` has degree at most one at each nonroot vertex. At most two nonroot vertices have no edge of `N`.
At the root, `N` and `D` have the same incident edges.

Use units of `1/(3r)` and set `r = 4 − |D|`.
Give edges in `D` rate zero. Give the rest of `N` rate two.
Give all other edges and each edge between halves rate `2r`.

On a cut of weight `W ≥ 6`, an odd pattern with three ones or more costs `3r` or more.
For one selected edge, a different edge of rate `2r` also gives the bound.
Without such an edge the minimum cost is `r + 2(W − 2 − |D|) ≥ 3r`.
This proves the [odd cut inequalities](OddRates.lean).

At each covered nonroot vertex the minimum difference between the half sums is `2r − 2`.
Thus the monochrome probability is at most `1/(3r)`. At an endpoint of an omission it is zero.
At each vertex without an edge of `N` it is at most `1/3`.
At the specified vertex the three split probabilities are all `1/3`.

For each row cost, [three rows](ForkTriples.lean) have total cost at most three times the mean.
They use the specified root states and have two differences.
For a nonzero test the two split rows use the same split.
The remaining question concerns the cost of repairs.

### A repair bound from circuits

At each price threshold let `P` be the edges above the threshold.
Delete the root. Let `Q` be the components of the other edges.
For each part `B` select a representative. Let `m(B)` bound its probability of a monochrome star.

Give part `B` a weight `z(B)` in `[0,1]`.
For a circuit before root deletion, add the weights of the parts it visits. Count each part only one time.
The deficit is the positive part of one minus this sum.
Bound the total deficit by `s` for each pair of circuit families with these properties.

* In each family, different circuits visit disjoint sets of parts.
* Between families, circuits have no common edge.

The [expected sum of component counts](CycleRank.lean) for both colors after contraction, less two, is at most

```text
Σ_{B ∈ Q} (2z(B) + (1 − z(B))m(B)) + s − 2.
```

In fact, charge each part its weight in each color at its representative.
Charge one for a color that does not occur there. A component that receives less than one contains a representative with the specified color.
An even color has a circuit through an edge of that color at the representative.
The circuit can visit the root. All its other vertices lie in the same component after contraction.

Its deficit equals or exceeds the shortfall. The circuits from different components satisfy the two restrictions above.

If this expression is at most `|P|/6` at each threshold, [the mean repair cost](CyclePrices.lean) is at most one sixth of the total edge price.
The weights can change with the threshold. The coloring distribution stays the same.
Use `m = 1/6` for ordinary prices and for one comparison with an interior edge.
For a second specified vertex increase `m` to `1/3` only when necessary.
If possible, select a representative with the smaller bound.

**A condition on the graph alone.** Let `L` be a family of disjoint vertex sets away from the root.
Each set has boundary size below 24 and a circuit on each side of its boundary.
Let `K` be a family of edge-disjoint circuits of length below 11.
The two families can overlap.
Write `δ(A)` for the boundary size and use the positive part in the first sum.

```text
11 Σ_{A ∈ L} max(0, 2 min(11,|A|) + 2 − δ(A)) + 12 Σ_{X ∈ K} (11 − |X|) ≤ 196.
```

If the inequality holds for all such families, [the two ordinary price inequalities](LiveRoot.lean) hold at this root.
[One comparison](OddComparison.lean) with an interior edge also has a triple with two differences and nonpositive excess.
For the second specified vertex, replace 196 by 156. Only the split sum bound is necessary there.
If the ordinary inequality holds for each root, [one law of tours](LiveRoot.lean) gives `4/3 − 2/(3n)` for all symmetric metrics.

**Proof.** Assume the weights fail at some level.
For each part some circuit avoids that part. If this fails, give that part weight one and the other parts weight zero.

For each positive integer `k`, try `z(B) = min(k,|B|)/k`.
At most two edge-disjoint circuits can visit the root.
For `d` representatives with the larger bound, [failure gives](CycleDeficit.lean) a family of edge-disjoint circuits of length below `k` with

```text
(12 + |P|)k < 12 + 11 Σ_{B ∈ Q} min(k,|B|) + k|Q| + (k−1)d + 6 Σ_{X ∈ K} (k − |X|).
```

The boundary sizes of the parts sum to at most `2|P| + 4`.
Set `k = 11`. A part with boundary below `2 min(11,|B|) + 2` contains a circuit by the forest edge bound.
Its complement also has a circuit. These parts give [a violation](CycleGirth.lean) of the inequality with right side `196 − 20d`.

For girth 11 or more the second sum vanishes.
Then a sum of `24 − δ(A)` at most 17 for each such family of disjoint shores gives the result.

### The boundaries of the color components

Select a root `u` and two disjoint connected sets `A,B` of nonroot vertices.
Each must contain a circuit after addition of the root. The circuit can also be in the set alone.
Write `δ(A)` for the number of cut edges in the initial graph.

The [two-set condition](MatchingCuts.lean) is

```text
δ(A) + δ(B) ≥ 26.
```

If this holds for each such pair, the ordinary root tests and the comparison hold for all admissible prices.
At a specified nonroot end of the second edge, only the split sum bound is necessary.
The difference count is two. The split rows use the same split for each nonzero test.

**Larger cuts and lower rates.** First, each cut with a circuit on each side has size twelve or more.
On each side, select the component that contains the nonroot part of the circuit after root deletion.
For a cut of size `d`, these two components have boundary sum at most `2d + 4`.
The cut size is even, which gives the result.

Let a cut of size `d ≥ 6` have at most two edges that are absent from `N` in the matching construction.
Each shore has `d − 3` vertices or more. Only the root can have degree two in `N`.
Thus each shore `S` has `2|S| + 2 > d` and contains a circuit. This gives `d ≥ 12`.

Let a split cut of weight six or more have at most one edge of rate `2r`.
Its weight must be twelve or more.
With no edge between halves in the cut, the last argument applies directly.
If the cut separates two halves, put them on the same side. This changes membership of two edges in the cut.

The new cut has at most two edges absent from `N`. Its size is at most the initial weight.
It cannot be empty because the split cut had four graph edges or more.
A cut of size four would be a star. At the separated vertex this would give only two graph edges in the split cut.
At a different vertex, simplicity would give three or more star edges in `N`, a contradiction.

Thus the construction works with `r = 10 − |D| ≥ 8`.
At each covered nonroot vertex the monochrome probability is at most `1/24`.

**Repair cost.** Let `L` contain two or more disjoint sets as above. The two-set condition gives the [signed sum](ColorBoundaries.lean)

```text
Σ_{A ∈ L} (14 − δ(A)) ≤ 2.
```

The two smallest boundaries suffice. Each other boundary has size fourteen or more.
The signed sum for a pair gives the two-set condition.

At a price threshold let `p` count the paid edges.
After root deletion the free edges give `q` parts. Their boundaries sum to at most `2p + 4`.
Thus `2(q − 1) ≤ p`.
Select a representative for each part. Give priority to the specified endpoint, which has monochrome probability zero.

For a row let `M` count representatives with a monochrome star.
In this argument `D` is the sum of the two component counts after addition of all free edges, less two.
For color `b`, let `Dᵦ` be its component count less one. Let `pᵦ` count paid edges of the opposite color.

Only these paid edges can connect different components of color `b` after root deletion.
Thus their boundary sizes sum to at most `2pᵦ + 4`, with the root edges included.
Each boundary has size four or more. Thus `2Dᵦ ≤ pᵦ` and `2D ≤ p`.

A component is active if a vertex meets an edge of color `b`, possibly a root edge.
Each active component has a circuit after addition of the root, by parity.
Each inactive component contains a representative that lacks color `b`.
Let `Mᵦ` count representatives that lack color `b`. Then `M₀ + M₁ = M`.

With two or more active components, apply the signed sum to them.
Each inactive component contributes at most ten to that sum.
Thus `14Dᵦ + 8 ≤ 10Mᵦ + 2pᵦ`.
With at most one active component, `Dᵦ ≤ Mᵦ` gives the same bound without the eight.
The sum for the two colors gives

```text
D ≤ M    or    14D + 8 ≤ 10M + 2p.
```

Set `h = min(p,4)`. Each alternative gives

```text
14pD + 2ph ≤ (10p + 4h)M + 2p².
```

At most two representatives have the larger bound of one third.
Thus `30 E[M] ≤ 2(q − 1) + 16` and `3 E[M] ≤ q − 1`.
Together these give `60 E[M] ≤ 2p + 8h`.
Substitution gives `E[D] ≤ p/6` for positive `p` because `h² ≤ ph`. For zero `p`, use `2D ≤ p`.

The same distribution applies at each threshold. This gives the [repair budget](CyclePrices.lean).
A [smallest failure](ForkSimple.lean) needs a pair with boundary sum at most 24 in the original atom and in the smaller comparison.
The preceding circuit condition must also fail.

### Scope of the two circuit conditions

**Written proof.** Each root can use the circuit deficit bound of 196 or the boundary sum bound of 26.
Together these conditions give the ratio `4/3 − 2/(3n)` on a strict subclass of the [twelve-tour class](#fixed-tours-with-a-repair-allowance).
This comparison uses only the sufficient conditions. The [general induction](#one-comparison-after-removal) has no such restriction.

Suppose three disjoint connected shores `A,B,C` each contain a circuit and have boundary size below twelve.
Let `|A| ≥ |B| ≥ |C|`. Select a root in `C`.
The boundaries are even. The sum for `A,B` is at most twenty. This violates the two-set condition.

Use `A,B` for the shore family in the circuit deficit test.
Each complement contains a circuit. Select a simple cycle from each of the three shores.
Keep those of length below eleven. They are edge-disjoint.
A connected cyclic shore of size `t` has `t` or more interior edges. Thus its boundary has size at most `2t`.

For each of `A,B`, the shore and its cycle contribute a minimum of

```text
11(2 min(11,t) + 2 − min(10,2t)) + 12 max(0,11−t).
```

For `t ≤ 5` this equals `154 − 12t`. From five to eleven it equals `10t + 44`.
For `t ≥ 11` it equals 154. The minimum is 94.

If `A` has eleven or more vertices, the sum for `A,B` is 248 or more.
If `|A| ≤ 10`, the cycle in `C` contributes twelve or more. The total is then 200 or more.
Each total is larger than 196. Thus the two conditions fail at the same root.

For strict inclusion, the complete graph on five vertices has no three disjoint cyclic shores.
At each root, divide the other four vertices into two disjoint pairs. Each pair gives a triangle with the root.
Their boundary sum is twelve. The two triangles and the remaining four-cycle contribute `12(8 + 8 + 7) = 276` to the circuit sum alone.

### Three spanning trees after contraction

The sum for minimal cuts can charge the same edges many times.
A [second estimate](UniformPrices.lean) has no restriction on the intersections of cuts.
It works with **each even choice of the four root colors**. The root can have only one color.

Let `H` be the graph after root deletion. Give the free edges price zero. Contract these edges.
Let `τ` be the minimum cost of a spanning tree in the result.
Give all [even extensions](RootColorings.lean) of the specified root colors equal probability.
For one color, let `F` be the cost of a minimum repair for that color alone.

If the result has three edge-disjoint spanning trees, then

```
E[F] ≤ τ/4 for each color,
6 E[cost of the common repair] ≤ 3τ ≤ W.
```

Use the union of the two repairs. The three disjoint trees give the last inequality.

For each nonroot vertex calculate the mean of its four state prices. Write `μ` for the sum of these means.
If `3τ + μ ≤ W`, then `common_fee_reply` gives a root price of zero in all four states.
Thus the two price inequalities hold for all edge prices as above if `μ ≤ 0`.

**Proof of the factor one quarter.** Use the [three connections](ThreeConnections.lean) `A`, `B` and `T`.
Add a subset of `T` and free edges to `A` to give even degree at each vertex.
Do the same for `B`. Each correction exists because `T` connects all parts.

The two changes keep the root edges fixed. A change exchanges the two colors on its even set.
This permutes the extensions of the given root colors.

For an edge set `X`, let `f(X)` be the minimum cost to connect `X`.
The [exchange inequality](BridgeExchange.lean) gives

```
f(X) + f(Y) ≤ f(X ∩ Y) + f(X ∪ Y).
```

1. Use only the edges of the specified color in `A`. Pair each sample with its change on `A`.
   The union contains `A` and the intersection is empty. The two costs sum to at most `τ`.
2. Use the full color. Pair each sample with its change on `B`.
   The union contains `B`. The intersection contains the initial set of that color in `A`.
   The two costs sum to at most the cost from the first calculation.

These two estimates divide the mean by two and then by two again.

For the vertex price term, deletion of the root and a second vertex leaves a connected graph.
If deletion disconnects the graph, two components have at most eight cut edges in total.
A singleton would have only two possible neighbors. Two larger components need twelve edges or more.
Thus a change can give each of the four states at the second vertex with no change at the root.
The four permutations give the [uniform mean](RootColorings.lean) at that vertex.

**When the trees exist.** The partition condition is `e ≥ 3(m−1)` for each partition into `m` parts that has no free edge between parts.
The [integral repair theorem](RepairLaw.lean) supplies the trees.
On an atom it suffices that a free edge joins each vertex of `H` to a neighbor, with one possible exception.
Include the root as a separate part before deletion.

The root and at most one other singleton each contribute four edges.
All larger parts have six or more edges in their cuts. Thus `2e + 8 ≥ 6(m + 1) − 4`.

**Paid contractions.** A set `S` can include edges of positive price.
Include all root edges in `S`. Give `S` price zero for the calculation and use `τ` for the minimum tree cost after contraction.
Add the price of `S` in full. Each edge can occur only one time in the common repair.

This gives a bound of `6 w(S) + 3τ + μ` for each such `S` with three disjoint trees after contraction.
With three trees the [trace estimate](#a-trace-bound-with-two-spanning-trees) decreases the coefficient of `τ` to two.

**Example with overlapping cuts.** Use residues modulo twelve. Join each vertex to the vertices at steps `±1, ±3`. Select root zero.
This is a bipartite quartic atom. On a side of size `s=2,…,6`, the cut has size `4s−2|E(S)| ≥ 4s−2⌊s²/4⌋ ≥ 6`.

Give the root edges and these five edges price zero.

```
2–5   4–5   5–6   7–8   7–10
```

Give each other edge price one and use zero vertex prices.
The two larger free components are `A = {2,4,5,6}` and `B = {7,8,10}`.
The table gives the edge multiplicities of the quotient.

| Edge | AB | 1A | 1B | 3A | 9A | 9B | 11A | 11B |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Copies | 3 | 2 | 1 | 3 | 1 | 2 | 1 | 2 |

Each tree can use one copy of `AB` and one edge at each singleton.
Thus `3τ = W = 15`.

Each singleton has three edges. Its cut contributes three to the sum for bonds.
A bond that separates `A` and `B` must put vertex three with `A`.
Each of the other three singletons has two choices of side. The eight cut sizes are `6,7,7,7,8,8,8,9`.
Thus the sum for bonds is `12 + 8·6 = 60`.

The [local test](#remove-a-neighbor-of-the-root) also fails. Each root neighbor has three interior prices of one.

### A trace bound with two spanning trees

The [rank estimate](GraphTrace.lean) uses the correlation between each pair of edge colors.
It removes the third tree from the test `3τ + μ ≤ W`.
The proof applies to each atom with **each root bit fixed**.

Let `H` be the graph after root deletion. Write `τ` for its minimum spanning tree price.
A [cut count](InteriorEdgeRank.lean) gives `2(m−1)` or more edges across each partition of `H` into `m` parts.
Thus [two disjoint spanning trees](TraceFee.lean) always exist.

Contract a set of edges of price zero. Let the quotient have `k` connections, each of which spans all parts.
Each edge can occur in at most `b` connections, where `0 < b < k`. Set `ρ = k/b`.
The [partition test](ThreeConnections.lean) for this condition is `e ≥ ρ(m−1)` for each partition, with `e` edges between parts.

For uniform even extensions of the root bits, [the mean repair price](RootTrace.lean) satisfies

```
E[F(red) + F(blue)] ≤ τ/ρ ≤ W/ρ².
```

The second inequality follows by addition of the prices of the `k` connections.
Thus [the two root inequalities](UniformPrices.lean) hold if `6τ/ρ + μ ≤ W`.
Thus `ρ ≥ √6` suffices when `μ ≤ 0`. The bound `3τ + μ ≤ W` uses only `ρ = 2`.

**Proof of the rank estimate.** Above each price level, contract all edges at or below that level.
Let the quotient have `m` vertices and put `h = m−1`. The `k` connections span this graph.
Write `d` for the sum of the two component counts minus two. Count isolated vertices in each color.

Use the oriented incidence matrix `A` with edges as rows. Remove one vertex column.
Multiply the rows by positive factors. Let `L` be the orthogonal projection onto the column space.
For each `t > 1/ρ`, [a choice of factors](BalanceRows.lean) gives `Lᵢᵢ ≤ t` for each row.

Let `V` be the Gram determinant and `Vⱼ` the Gram determinant on connection `j`.
The ratio `∏ Vⱼ / Vᵏ` is positive and at most one.
A [change of scale](CutProjector.lean) by a factor `s` on row `i` multiplies `V` by `1 + (s²−1)Lᵢᵢ`.
For `0 < s < 1`, the new numerator is no less than `s^(2b)` times the initial value.

Use `s` near one with `(1 + (s²−1)t)ᵏ < s^(2b)`. This is possible because `kt > b`.
Let `α > 1` be the ratio of the right side to the left side of this inequality.
If a diagonal is above `t`, the ratio of determinants increases by a factor of `α` or more.

Select the initial ratio above its supremum divided by `α`. No diagonal can then be above `t`.

Give red edges sign +1 and blue edges sign −1. Let `D` be the diagonal matrix of these signs.
A potential constant on each blue component gives a scaled gradient on red edges alone.
The matrix `LDL` fixes each such gradient.

Their space has dimension `c(blue)−1`.
Exchange colors for the other sign. The two subspaces are orthogonal.
The [sum of squares](ColorTrace.lean) gives

```
d ≤ tr((LDL)²) = Σᵢⱼ Dᵢᵢ Dⱼⱼ Lᵢⱼ².
```

If the mean product of two distinct signs is at most `c ≤ 1`, then

```
E[d] ≤ c h + (1−c) Σᵢ Lᵢᵢ² ≤ (c + (1−c)t) h.
```

Here `Σᵢⱼ Lᵢⱼ² = Σᵢ Lᵢᵢ = h` because `L² = L`. Use the limit as `t` decreases to `1/ρ`.

**Zero correlation.** Each cut of `H` between two nonempty sides has [three or more edges](TwoShoreRank.lean).
For two distinct edges, change the first sign. Use the connected remainder to correct parity without the second edge.
This gives a permutation of the even extensions that reverses the sign product. Thus `c = 0`.

The [joint price bound](JointFee.lean) sums the rank estimates for all price levels.
A minimum tree needs `h` edges or more above each such level.

**Example where two trees fit and three do not.** Use vertices `r,a,b,c,d,u,v,w`.
Join `r` to `a,b,c,d`. Add `ab, cd, uv, vw`. Join `u` to `a,b,c`, `v` to `c,d` and `w` to `a,b,d`.

This graph is simple and quartic. It has no four-clique.
For a smaller side of size two, three or four, the internal edge count is at most one, three or five.
Thus each such cut has six or more edges.

Use zero state prices. Give the root edges and `uv,vw` price zero. Each other edge costs one.
The quotient has a center and four other vertices. Each has two edges to the center. The edges `ab,cd` remain.

For `m = 2,3,4,5` the minimum numbers of edges between parts are `3,5,8,10`.
For three parts the degree bound gives five or more. For four parts one merge removes at most two edges.
Consequently `ρ = 5/2`, `τ = 4`, and `W = 10`.

The four singleton bonds alone charge twelve. Each root neighbor has three interior edges of price one.
The local split test fails, and `3τ = 12` also exceeds ten.
The trace bound gives `6τ/ρ = 48/5 < 10`.

**Remaining prices.** For a paid contraction `S`, write `τ(S)` for the minimum tree price after contraction.
The [residual test](ForkPrices.lean) requires

```
W < (3 − 1/131,072) τ + μ,
W < 6 w(S) + 6τ(S)/ρ + μ   for every S and every available ρ > 1.
```

For uniform positive interior prices and zero vertex prices, `W = 2τ`.
The [strict tree bound](Complementary.md#a-strict-tree-bound-after-root-deletion) gives `1/2 − 1/786,432` for each unit of rank. The target is one third.

### A repair allowance below one quarter on each atom

Give each even edge set of the atom equal probability. Color that set red and its complement blue.
For a set `P` of paid edges, all other edges are free for the two colors.
Let `d` be the sum of the two component counts after addition of the free edges, minus two.

The [same law](UniformRank/Tours.lean) gives this bound for all `P`.

```
E[d] ≤ (1/4 − 1/524,288) |P|.
```

One tour mixture has mean cost at most `(3/2 − 1/262,144) c·x` for each symmetric metric.
Here `x` gives each edge weight one half. The bound applies to the full graph.
The [root test](Complementary.md#the-two-price-inequalities) requires an allowance of `1/6` after root deletion, with vertex prices.
Even on the full graph, the [square of a cycle](Complementary.md#the-square-of-a-cycle) prevents this law from reaching `1/6`.

**Proof.** Use the [joint refinement](UniformRank/Quotient.lean) of all the component partitions. Contract each class and remove loops.
Write `n` for the number of classes and `m ≤ |P|` for the number of surviving edges.
Each cut between two nonempty sets has four or more edges.

For three or more classes, two vertices of degree four share at most one edge.
With one or two classes the [second moment](UniformRank/Reflection.lean) suffices.

Use the [scaled projection](GraphTrace.lean) `L` from the two disjoint trees, with `Lᵢᵢ ≤ 1/2 + s` and `s = 10⁻¹¹`.
Let `R = 2L − I`. For the diagonal matrix `D` of color signs, put `C = E ‖RDRD − DRDR‖²_F`.
The [fourth power of the compressed sign matrix](ColorTrace.lean) gives

```
E[d] + C/32 ≤ (1/2 + s)(n − 1).
```

Write `B = Σᵢ |Rᵢᵢ|` and `T = Σᵢ≠ⱼ Rᵢⱼ² (1 − Rᵢⱼ²)`.
The [mean product](UniformRank/Moments.lean) of the signs on two distinct edges is zero.
For four distinct edges the mean product is one on a star of the initial graph and zero elsewhere.
The [expansion of the square](UniformRank/Fourth.lean) and the [bound on each star](UniformRank/Stars.lean) give

```
T ≤ 3C/4 + 75B/2,     B ≤ (1 + 4s)m − 2(n − 1).
```

Small values of `C` and `B` force many rows to have an entry off the diagonal with square above `15/16`.
Give each vertex the maximum row scale of its incident edges.
Use these values to sort the vertices from low to high. Break ties arbitrarily.

The scaled gradient of each vertex indicator is a [fixed vector](UniformRank/Reflection.lean) of the reflection.
Suppose a vertex and all its neighbors have degree four.
Suppose the row of maximum scale at that vertex has an entry off the diagonal with square above `15/16`.
Then two distinct neighbors have higher maximum scales.

Count the last vertex of each component. Let `v,a,b` be in sequence, with edges from `v` to `a` and `b`.
If the two edges are red, the path `a,v,b` excludes `a` as the last vertex of a red component.
The [path estimate](UniformRank/Order.lean) counts this decrease even when the two selected edges from `a` are blue.
Each excluded vertex has at most four such witnesses in the count.
Let `a` count exceptions to the degree or entry test. The [combined estimate](UniformRank/Reflection.lean) uses

```
a ≤ 32T + 2B + 20(m − 2n),
E[d] + 2 ≤ 15n/32 + 53a/32 + (m − 2n)/16.
```

These inequalities and `C ≥ 0` give the stated bound by linear arithmetic.

### A strict tree bound after root deletion

Let `τ` be the minimum price of a tree on the interior. Let `μ` be the sum of the four-state means of the prices at the nonroot vertices.
The [root price theorem](UniformRank/Root.lean) gives the two price inequalities if

```
(3 − 1/131,072) τ + μ ≤ W.
```

The root price can have either sign. The bound `3τ + μ ≤ W` gives zero there.

**Change of law.** Let `u` give each even coloring the same probability.
For each root state `s`, let `q` be the law conditional on that state.
The law `p = (4u − q)/3` omits state `s`. It gives each other state mass one third.

At [each nonroot star](UniformRank/Slice.lean), the four states have equal probability.
The signs of each pair of distinct interior edges have mean product zero.

**Cost of the change.** The fourth moments for `p` can be negative. Their lower bound is `−1/3`.
Let `σ` be the sign vector on the interior edges.
Fix two of these edges `i,j` and a linear form `L`.
The [square estimate](UniformRank/Fourth.lean) gives

```
F = (σⱼ − σᵢ)² L(σ)²,
E_q F ≤ 2 E_u F,     E_p F ≥ (2/3) E_u F.
```

Thus the mean square norm of the commutator keeps two thirds or more of its value.
For each interior class, add the number of contacts with the root to its degree. There are four contacts in total.
The [two disjoint trees](UniformRank/Quotient.lean) survive contraction of the classes after root deletion.
The same estimates give `E_p[d] ≤ (1/4 − 1/786,432) |P|` for all paid sets `P`.

**From edges to partitions.** The [density argument](UniformRank/Density.lean) works on each finite graph with zero mean sign products on distinct nonloop edges.
An edge allowance of at most `(b/k)²` gives a rank allowance of `b/k` for positive integers `b < k`.
In a partition into `m` parts, first count the edges between parts.
If the count is at most `k(m−1)/b`, use these edges as the paid set.

Otherwise, select a smallest group of `r ≥ 2` parts with `k(r−1)/b` or more edges between them.
Minimality gives `k` connections of the group, each edge in at most `b` connections.
The trace estimate gives the rank bound on that group. Contract the group and add the two rank bounds.

Take `b/k = 1/2 − 1/786,432`. The same law bounds the mean price of the two repairs by `(b/k)τ`.
For each omitted state, the sum of the other three minimum excesses is then nonpositive.
These four inequalities imply the two inequalities on the root prices.

At equal positive interior prices and zero vertex prices, `W = 2τ`.
The tree estimate would need a coefficient of two.

### Two prescribed pairs and the trace bound

Select two distinct nonroot vertices. Mark two incident edges at each. The choices are arbitrary.
The [law for two marks](UniformRank/TwoMarkPrice.lean) gives these results for each choice of the omitted root state.

- The other three root states have mass `1/3` each.
- Each marked pair has different colors with probability `2/3`.
- No other incident pair exceeds this probability. At each unmarked nonroot vertex, the four states have equal mass.
- For each pair of distinct interior edges, the mean product of the signs is nonpositive.

Thus one law bounds the mean sum of the two component counts by `2 + (m−1)/2` for each partition into `m` parts after root deletion.
The [trace estimate](GraphTrace.lean) uses the two disjoint trees.
The target for all marks is `2 + (m−1)/3`.

**Proof.** Use signs `σ` with values `±1`. The law `u` gives equal mass to all even colorings.
At each selected vertex `v`, let `Lᵥ` be the product of the signs on its marked pair.
Parity gives the same product on the complementary pair. Thus two interior edges suffice for `Lᵥ`.

At the root, use the three products of the sign on edge zero with the signs on the other edges.
For each `v`, select a product `Rᵥ` such that

```
Eᵤ[Lᵥ Rᵥ σ_e σ_f] = 0
```

for all interior edges `e,f`. A [nonzero mean](UniformRank/SixSigns.lean) implies a cut.
The cut has two edges at the root. Thus it has six or more edges.
All six factors must then come from distinct edges.

Two such cuts must give the [same split at the root](UniformRank/RootSplit.lean). Thus at most one root product fails.

Let `s` be the omitted state. The [density](UniformRank/TwoMarks.lean) relative to `u` is

```
(4 [root state ≠ s] − Σᵥ Lᵥ (1 − Rᵥ(s) Rᵥ)) / 3.
```

Each correction in the numerator vanishes on state `s` and is at most two elsewhere.
The two corrections keep the density nonnegative. Each has zero mean on each root state.
For distinct interior edges the new law gives mean product

```
−(1/3) Σᵥ Eᵤ[Lᵥ σ_e σ_f].
```

Each term in the sum is zero or one. For two edges at one vertex, only a mark at that vertex can contribute.
The marked pair has mean sign product `−1/3`.
[Three marks](ProofAttempts.md#why-three-marks-can-require-positive-correlation) can force a positive mean product on some pair of interior edges.

**Price consequence.** Let `μᵥ` be the mean of the four prices at vertex `v`.
Select a set `D` of at most two nonroot vertices. At each selected vertex the [price inequality](PriceRays.lean) specifies which pair to mark.
Each selected vertex then has nonpositive mean price.
With contraction set `S` and density `ρ = k/b`, the [price test](ForkPrices.lean) succeeds if

```
6 w(S) + (6/ρ) τ(S) + Σᵥ∉D μᵥ ≤ W.
```

Here `τ(S)` is the minimum tree price after contraction. The sum omits the root.
At `ρ = 2` the tree coefficient is three. In a counterexample the strict reverse inequality holds for each choice of `D` and `S`.

### Signed vertex prices on each atom

For each nonroot vertex `v`, let `Mᵥ` be a nonnegative cap on its four prices.
Write `M = Σᵥ Mᵥ`. The [bound with signed prices](LinkFee.lean) gives a reply if

```
W ≥ 6 w(S) + 6(1/9 + 8/(9ρ)) τ(S) + 2M/9.
```

The edge set `S` can be empty. The [partition test](ThreeConnections.lean) for `ρ = k/b > 1` uses the graph after contraction of `S`.
Without contraction, `ρ = 2` gives `10τ/3 + 2M/9`.
If each nonconstant even coloring has four or more vertices with the two colors, the last term decreases to `M/6`.
The [four-vertex bound](FourMixed.lean) applies to triangle-free graphs with vertex connectivity four.

**Individual prices.** The prices specify one incident pair at each vertex.
A set `D` of these comparisons is independent if each comparison can change alone in `D` by an even change.
The change must keep all root colors.
The [individual estimate](SignedCharges.lean) replaces `2M/9` by `Σᵥ∉D Mᵥ/3`.

The [single-vertex change](LinkFee.lean) lets the estimate omit one vertex of arbitrary price.
Thus a [counterexample](ForkPrices.lean) must violate the individual estimate for each independent selection and each contraction.

**Local cost.** Write `l ≤ m ≤ u` for the three split prices.
The [two comparison terms](PriceRays.lean) give this bound for the mean price

```
α (2 − 3p) + β (3q − 2),     α,β ≥ 0,     2α ≤ Mᵥ.
```

Here `p` and `q` are the separation probabilities for the pairs of port zero with the partners of `u` and `l`.
If `u + 2m ≥ 0`, take `α = (u−m)/3` and `β = (u+2m)/3`.
For `u + 2m < 0`, use `α = max(0,z₀,u)/2` and `β = 0`.
The sum and median inequalities give the bound in all four states.

**Distribution.** Fix `D` and the root state to omit.
For two distinct split states, select even extensions with equal colors on each pair in `D`.
The independent changes give these extensions. The zero vector and the sum modulo two supply the other two states.

Use each permitted state with probability one third.
Select one change for each comparison in `D`. Include all even changes that keep the root colors and each comparison in `D`.
Apply each change independently with probability two thirds.

Select two distinct edges. One or more must be interior edges.
An even change that keeps the root colors can change the product of their signs.
Clear its comparisons in `D` by addition of the selected changes.
Thus one or more changes in the list change this product.

If `a ≥ 1` changes switch this product, the [mean sign product](BiasedColors.lean) equals the initial mean times `(−1/3)ᵃ`.
The four initial products are `1,u,v,uv`.
Omission of one state leaves a mean in `[−1/3,1]`.
The new mean lies in `[−1/3,1/9]`. The probability of different colors lies in `[4/9,2/3]`.

Each selected pair starts with equal colors. Only one change affects its comparison. Thus its probability of different colors is `2/3`.

Thus the mean price is nonpositive on `D` and at most `Mᵥ/3` elsewhere.
The [trace estimate](TraceFee.lean) at correlation `1/9` pays for the two repairs. See the [limit of the quadratic estimate](ProofAttempts.md#the-quadratic-trace-can-cost-too-much-for-each-color-law).
The [minimum in each state](EdgePrices.lean) gives one reply for all four omissions.

**Weight of the selection.** Use the [graph of pairs](PairChanges.lean) on the edges of the initial graph.
At each nonroot vertex, connect the two specified edges with a free link. Connect the other two edges with a free link.
A third link between these pairs has price `Mᵥ`.

Each nonconstant binary label that respects the free links gives an even coloring.
Three or more vertices have the two colors. In fact, a color without a monochrome vertex needs a cycle with three or more vertices.
If each color has monochrome vertices, the mixed vertices give a separator.
The [six-edge condition](LinkFee.lean) excludes a separator of size two or less.

Give unit charge to three root edges. A mixed root has two edges of each color. Each side then gets one charge or more.
For each partition into `m ≥ 2` parts that respects the free links, sum the cut bounds for its parts.
If `j` mixed vertices are necessary, the number `b` of links between parts satisfies `2b + 3 ≥ jm`.
Thus `2b ≥ j(m−1)`.

The [connection theorem](ThreeConnections.lean) gives `j` connections with at most two uses of each link.
A cheapest connection costs at most `2M/j`. The comparisons off that connection are independent.
To change one, select its link and correct parity on the connection.
This gives the vertex term `2M/(3j)` for `j = 3` or `4`.

**Example with one large vertex price.** Use a root adjacent to `a,b,c,d`.
Add the edge `ae` and the path `0,1,2,3,4,5`.
Give the five letters these neighbors on the path.

| Vertex | Neighbors on the path |
| --- | --- |
| a | 0, 5 |
| b | 0, 1, 3 |
| c | 1, 2, 5 |
| d | 0, 2, 4 |
| e | 3, 4, 5 |

This is a simple quartic graph. Direct enumeration of the subsets of sizes two through six gives maximum internal edge counts `1,3,5,7,8`.
The minimum cuts for these sizes have sizes `6,6,6,6,8`.

Give the root edges and path edges price zero. All other edges cost one.
At vertex 2 use `(80,80,−40,−40)` for each numbering of the ports. All other vertex prices are zero.

After contraction of the path, three disjoint trees connect the letters to the center.
Use `ae` in the third tree and direct links to the center elsewhere.
Here `W = 15`, `τ = 5`, and `ρ = 3`. The positive bonds isolate each letter or the pair `ae`. Thus `B = 21`.

The uniform distribution on extensions has vertex term `20`, which alone exceeds `W`. At each root neighbor the split test requires `6 ≤ 2`.

Select the comparison at vertex 2. The estimate omits its price.
The new bound is `110/9 < 15`. This example uses a direct calculation.
For unit interior prices with zero vertex prices, the target on general atoms remains open.

### One repair from a count of cycle pairs

Let `G` be a loopless quartic multigraph on `n ≥ 5` vertices. Each cut between nonempty sets must have four or more edges.
Delete the root to get `H`. Let `N` be the number of ordered pairs `(X,Y)` of even edge sets of `H` for which `X ∩ Y` is even.
For example, deletion of one vertex of `K₅` gives `N = 22`.

**If `N ≡ 2 (mod 4)`, one prescribed interior edge suffices.**
Specify an even pattern of colors on the four root edges.
Select an edge `e` of `H` and one endpoint `v`.
Select two distinct edges at `v` in `G`. Specify equal or different colors for them.

All choices are permitted.
[The extension theorem](RootIntersection.lean) gives an even coloring with all these properties.
After root deletion, each color together with `e` connects all vertices of `H`.

**Tour bound.** Use two edges of each color at the root.
The root then attaches to each color.
For arbitrary nonnegative edge prices, the cheapest interior edge costs at most `W/(2n−4)`, where `W` is the total edge price.
The [price theorem for complementary colors](ColorTour.lean) gives [one distribution of tours](IntersectionPrices.lean) for all symmetric metrics.
Its mean cost is at most

```
(1 + 1/(n−2)) c·x,    x = 1/2 per edge copy.
```

The factor is at most four thirds. The comparison uses the specified point, which need not minimize the subtour cost.

**Prices for the join.** The [reply](IntersectionPrices.lean) also permits a monochrome root.
It works for arbitrary edge prices if all vertex prices are zero.

At one endpoint of `e`, the two terms of the vertex price have coefficients `α,β` as above.
If `α ≥ β`, give the first pair different colors. If `α < β`, give the second pair equal colors.
Each choice makes the price at that endpoint nonpositive.
Thus a [remaining failure](ForkPrices.lean) requires, for each interior edge and each endpoint `v`, an even coloring `x` with

```
6 w(e) + Σᵢ≠ᵥ Cᵢ(x) > W.
```

**Proof.** In the binary field, let `B(X,Y)` give the degree parities of `X ∩ Y`.
Drop one redundant coordinate away from `v`.
The cycle space and the target each have dimension `n−2`.
Two local comparisons `a,b` give the coordinate at `v` as
`a(X)b(Y) + a(Y)b(X)`.

For background, [Lemma 3 on deleted vertices and tree partitions](https://rainwangphy.github.io/aftd-platform/blog/2026-12-17-op-3798/) relates `N` modulo four to an unordered tree count for simple graphs.
The [binary proof](CycleResidue.lean) uses the cycle pairs directly.

Put `u = ∂e`. The counts at `B = 0` and `B = u` agree modulo four.
Sum `a(X)b(Y)` for the pairs at those two values, modulo two.
The first sum vanishes. Exchange of `X` and `Y` makes the second sum half the count at `u`, hence odd.

For fixed `Y`, the map `(X,t) ↦ (B(X,Y) + t u, a(X))` has equal source and target dimensions.
The parity of its number of preimages is independent of the target.
This permits a prescribed bit and a shift by `∂(T ∩ Y)`, where `T` extends the root colors.

Exchange the order of the sums.
For some `X` with the prescribed bit, `(Y,t) ↦ (∂((T + X) ∩ Y) + t u, b(Y))` is onto.
The boundary in the first coordinate is the same for the other color because `Y` is even.
Thus each color with `e` can produce each two-vertex boundary. This gives connectivity.

The [seven-vertex example](ProofAttempts.md#one-repair-and-one-prescribed-comparison) excludes the comparison in general.
The price test on all atoms remains open.

### A connected join for each exterior walk

**A smallest half-integral counterexample cannot have a tight shore of residue two with four or more cities.**
Use two copies of a unit edge and one copy of a half edge in the [quartic graph](PairBase.lean).
Let the shore `S` have four or more cities and four edges to the exterior.
In the induced multigraph `H` on `S`, count ordered pairs of even edge sets whose intersection has even degree at each vertex.
If this count `N` is two modulo four, a [violation of four thirds](ShoreInsert.lean) gives a violation on a smaller graph.

**What changes at the cut.** Contract the shore to one vertex.
Use a connected even spanning walk on the contraction.
For each edge of the walk, use its initial endpoints. Let `P` be the set of vertices of `S` with odd exterior degree.

The size of `P` is even. The number and sequence of visits to the contracted vertex are arbitrary.

For **each** even set `P` in `S`, the [interior law](ShoreJoins.lean) gives connected spanning multigraphs with odd set `P`.
They use only edges of `H`. Repetitions are permitted.
For each unordered vertex pair, the mean multiplicity equals two thirds of its multiplicity in `H`.

**Construction.** Contract the exterior to a root. Remove loops.
The [comparison theorem](RootIntersection.lean) forces the four edges at the root to have distinct other ends.
If two edges had the same interior endpoint, the theorem would let their colors differ with all root edges blue.

1. Let `D` be the odd vertices of `H`. These are the four contacts.
   Split `H` into two nonempty sides with `m` edges between them.
   Put the root on each side in turn. This gives two cuts in the quartic graph.
   Their sizes sum to `2m + 4 ≥ 8`. Thus each odd cut has three or more edges.
   The [join theorem](TerminalJoin.lean) gives a [random correction](ShoreCorrection.lean) `J` with odd set `D`.
   For each vertex pair, its mean multiplicity in `J` is one third of its multiplicity in `H`.
2. Select a contact and an incident edge `e` of `J`.
   Start with edges of `H` that have odd set `P`. Add an even edge set modulo two. Color all root edges blue.
   At that contact, prescribe a different color for `e`.
   The [comparison on the translated space](RootIntersection.lean) gives red edges `A` with odd set `P`.
   Red contains `e` and connects all vertices of `H`. Blue connects all vertices of `H` after the addition of `e`.
3. Select with equal probabilities between `A` and `(H − A) + J`.
   The second choice has odd set `D △ P △ D = P`. It contains the repair edge.
   The mean multiplicity factor is `(1 + 1/3)/2 = 2/3`.

The [tour construction](ShoreInsert.lean) joins each choice to the exterior walk and shortcuts the result.
For a fixed exterior walk, one distribution works for all symmetric metrics.
For an arbitrary metric on the initial cities, the [edge price theorem](ParityCharacter.lean) supplies an exterior walk from the tour bound on the contraction.
The metric on the contraction can change.

The contraction needs only the tour bound. The proof on the shore uses the residue condition.
A [Petersen example](ProofAttempts.md#why-an-arbitrary-correction-can-fail) rules out a split that works for all corrections on all atoms.

### Edge frequencies and one pair at each vertex

Let `G` be a simple quartic atom. Each cut with two or more vertices on each side has six or more edges.
At each vertex select two of its four incident edges.
Select an even set `S` of vertices. The empty set is permitted.

Give **each edge** a frequency of `1/3` or `2/3`.
For **each selected pair**, independently select one of the same two frequencies.
A pair counts when the edge set contains one of its two edges and omits the other.

The [theorem `pair_counts`](PairFrequencies.lean) gives a list of `3q` edge sets for some positive integer `q`.
Each edge set has odd vertex set `S`. Each edge and each selected pair has its prescribed frequency in the list.
The proof does not bound `q`. The choice of targets is free. The events in a row can have correlations.

**Proof.** Split each vertex into two halves. The second half gets the selected pair. The first half gets the two other edges.
Add a connector between the two halves. Put the terminals on the first halves.

The parity equation at the second half makes the connector bit the sum modulo two of the selected bits.

[Each nonconstant cut of the new graph has three or more edges](PairSeparation.lean).
For a cut of size at most two, let `s` count its connectors.
For each split vertex put the two halves on the same side of the cut.
The cut on `G` then has at most `2 − s + 2s` edges.

- With zero or one connector, some choice gives a nonconstant cut of size at most three.
- With two connectors, select two other vertices.
  Put the first split vertex opposite the first of these and the second opposite the second.
  Each side then has two or more vertices. The cut has size at most four.

These cases contradict the cut bounds in the atom.

[Signed prices](JoinBits.lean) give the frequencies.
Start with all edges of negative price. Correct the parity difference with [a join](ShoreCorrection.lean) at a cost of at most one third of the total absolute price.
Change the bit on each edge of the correction. For all prices `w`, some set `X` with the required parity satisfies

```text
3 w(X) ≤ Σₑ min(wₑ, 2wₑ).
```

For each target vector `b`, the right side is at most `3 w·b`.
The [signed load theorem](SignedLoads.lean) gives one list with all the prescribed counts.

**All targets at two thirds.** Each selected pair meets [each row](PairFrequencies.lean).
For one pair let `k` be its count in a row. The mean and the maximum of `k + (k mod 2)` are two.
Each edge has probability one third of omission. The sum of two omission probabilities bounds the separation probability of the two edges.

For empty `S`, this gives even spanning subgraphs of mean load two thirds on the full atom.
A row can have more than one component.
[The fixed frequencies limit a complementary construction](ProofAttempts.md#why-exact-edge-counts-can-prevent-a-rank-bound).
The conclusion does not include a root law or connectivity.

### Tours from one search on each atom

Let `G` be a quartic atom on `n` vertices. Select a first vertex `r`.
Write `W` for the sum of the edge costs and `w(A)` for the cost of an edge set.
The point with weight one half on each edge has cost `W/2`.

[One list of tours](SearchLaw/Tours.lean) works for all symmetric metrics.
Two disjoint edge sets `S,D` depend on the search. The mean tour cost `C` satisfies

```text
3 C ≤ 2 W + 2 w(S) − w(D)
|D| = 2 |S| + 2 ≤ n.
```

No edge of `S` meets `r`. The set `D` has two edges at `r`.

**A range of costs.** Let `b` be a lower bound for the costs at `r`.
Let all other graph edges cost between `a` and `a+d`, with `d ≥ 0`.
Then [`atom_price_range`](SearchLaw/Tours.lean) gives a tour with

```text
3 cost ≤ 2 W + (n−2)d − 2b.
```

Thus `(n−2)d ≤ 2b` gives four thirds against the half point.
If the other graph edges have the same cost, the costs at one vertex can have arbitrary nonnegative values.
Unit graph edges give `3 cost ≤ 4n−2`. The cost of a nonedge needs only the metric conditions.

**Construction.** The groups use the depth-first search stars of Gupta, Sohrabi and Tunçel,
[Approximating graphic TSP by b-matchings](https://arxiv.org/pdf/2611.13585#page=37).
Include the remaining tree edges as groups of size one.
The proof here uses the pair frequencies to obtain one list and a bound for each edge.

- [Group the edges](SearchLaw/Groups.lean) at each vertex by the child subtree that contains their other end.
  Use only edges to descendants. Each group has one tree edge.
  A choice of one edge from each group spans and connects the vertices.
- Put all edges from groups of size one in `S`.
  In each group of size three or four, [select two back edges](SearchLaw/Pairs.lean) for `D`.
  The [count](SearchLaw/Count.lean) uses `n−1` groups and `2n` edges. Only the first group has size four.
- Apply [`pair_counts`](PairFrequencies.lean) with no odd vertices.
  Give each edge of `D` frequency `1/3`. Give all other edges and all selected pairs frequency `2/3`.
  A group of size two is its own pair.
  For larger groups, two edges at the center have frequency `2/3`. The parent edge can supply one.
- The selected pair meets each row at these centers.
  At a center of a larger group, the row has positive even degree.
  The group omits at most one incident edge. Thus the row [meets the group](SearchLaw/Rows.lean).
- Add two copies of each missing edge of `S`.
  Each row then gives a connected even multigraph. Its mean loads on `S`, `D` and the other edges are `4/3`, `1/3` and `2/3`.
  Use shortcuts to get a tour from each walk.

This proves connectivity on the full atom.
[An example with ten blocks](ProofAttempts.md#when-no-search-balances-the-edge-prices) shows a limit of these frequencies for arbitrary graph edge costs.
For a prescribed cut, the next construction changes the frequencies at the first vertex.

### Two atoms with the same cut contacts

Let a quartic graph without loops have a cut of four edges.
Each side has three or more vertices. Contract each side in turn to one vertex and discard loops.
Each contraction must give an atom.

Let `A,B` be the two sides and `K` the four cut edges.
Let `d` bound the price range on the internal edges of `A`. Use `f` for the same bound on `B`.
The two minimum prices can differ. Write `W` for the sum of all graph edge prices.

**Three walks.** Select an edge `t` of `K` without restriction.
For each other edge `j` of `K`, [one connected even walk](SearchLaw/Join.lean) spans the graph and uses only `t,j` across the cut.
It uses one copy of each. The sum of the three walk costs is at most

```text
2 W + (|A|−1)d + (|B|−1)f − w(K) + 2 w(t).
```

**One tour.** Select a cheapest cut edge for `t`.
Then `4 w(t) ≤ w(K)`. For a symmetric metric, [`paired_cut_tour`](SearchLaw/Join.lean) gives

```text
3 cost ≤ 2 W + (|A|−1)d + (|B|−1)f − w(K)/2.
```

Thus the tour meets the four-thirds bound against the half point if `(|A|−1)d + (|B|−1)f ≤ w(K)/2`.
This includes a different constant internal price on each side. The four cut prices need only satisfy the metric conditions.

**How the choices agree.** In each atom, start the search at the contracted vertex with edge `t`.

- [Delete the first edge](SearchLaw/Deletion.lean) from the split graph and duplicate the connector at each end.
  Each nontrivial cut retains three or more edges. Each three-edge cut through the deleted edge includes a connector at one end.
- Prescribe odd parity at the two ends of the deleted edge.
  [Insert that edge](SearchLaw/Fixed.lean) in all rows. Each row has even degrees.
  The pair counts remain available away from its ends.
- Give the three other contacts frequency one third each.
  The first child has a group of size three. Parity and the fixed edge force a hit there.
  The [interior counts](SearchLaw/Rows.lean) give the same cost estimate as in the full atom with zero prices at the root.
- Parity requires one or more other contacts in each row. Their mean count is one.
  Thus each row has one other contact. [Keep a cheapest row](SearchLaw/Choice.lean) for each choice.
  The mean cost cannot increase because the three counts are equal.
- [Remove the contracted vertex](SearchLaw/Shore.lean). Its degree was two. Thus the interior stays connected.
  Connect the interiors with one copy of each selected contact. Their endpoint parities cancel.

The contact counts apply before shortcuts. The bound controls the sum for three choices.
A prescribed pair need not attain that mean. The proof treats one cut.

### Two prescribed ends in an atom

Let `G` be a loopless quartic atom on `n ≥ 4` vertices. Delete the root `r`.
Let `I` be the set of remaining edges. Let `x, y` be two different neighbors of `r`.

[Each member of a finite list](Prescribed/Law.lean) connects all remaining vertices.
Only `x` and `y` have odd degree. The exterior can select the pair first.
For that pair, the same list works for all edge prices.

Write `w(A)` for the price sum of a set of edges.
If `a ≤ w(e) ≤ a + d` on `I`, [one walk](Prescribed/Law.lean) satisfies

```text
3 cost ≤ 2 w(I) + (n−2)d − a.
```

For unit prices, `|I| = 2n−4`. Thus `prescribed_length` gives at most `⌊(4n−9)/3⌋` edges before shortcuts.

**Edge counts.** [Search](Prescribed/Prefix.lean) from `y` without `r` or `x`.
Let `S` consist of all edges in groups of size one.
Put the three internal edges at `x` into `D`. From each group of size three, add its two edges that are not in the search tree.
Then [`S` and `D` are disjoint](Prescribed/Rows.lean) and `|D| = 2|S| + 1 < n`.

Each row uses one copy of each edge in its parity set `X` and two copies of each edge in `S ∖ X`.
An edge occurs in `X` with frequency one third on `D` and two thirds elsewhere in `I`.
Thus three times the mean cost is `2 w(I) + 2 w(S) − w(D)`.

**The parity condition.**

- [Split each vertex that has no edge to the root](Prescribed/Cut.lean) into two pairs with a connector.
  An odd terminal count across two connectors would prevent the prescribed frequencies.
  Such a cut requires two separator vertices between `x` and `y`. Each split must put the two sides on different halves.
- [The separators lie on a chain](Prescribed/Separators.lean). The pairs are disjoint.
  Each member of the pair has two neighbors on each side.
- Enter the chain from `y`. At each pair `{v,w}`, [select a path](Prescribed/Chain.lean) that visits a near neighbor of `w`.
  The path then passes through `v` to the far side. This segment omits `w` and `x`.
  The [path alternative](Prescribed/Fan.lean) and the [six-edge cut argument](Prescribed/Corridor.lean)
  give [a choice at each pair](Prescribed/Interval.lean).
- Start the search along that path. At `w`, at most one active edge leads to the near side.
  The search must also reach `w` from the far side before it uses a group there.
  Thus [each group at `w` has size one](Prescribed/Free.lean).
  Its mark can [pair edges from opposite sides](Prescribed/Marks.lean). This prevents the parity conflict.
- The [parity counts](Prescribed/Frequencies.lean) apply.
  [Each group of size two or more meets each row](Prescribed/Rows.lean).
  The two copies supply the missing edges in groups of size one.

**At the next cut.** Restore `rx` and `ry`. Let `pⱼ` be the fraction of rows with `j` odd incident edge counts at a vertex.
At each vertex other than `r`, the [same list](Prescribed/Rates.lean) satisfies `2p₀ + p₄ ≤ p₂`.
The inequality counts parities. It does not bound the mean load on each edge.

### All eight even patterns at a root

In the same atom, select an even subset `P` of the four root edges.
[Each row](Prescribed/Patterns.lean) uses one copy of each edge in `P` and no other root edge.
Each vertex has even degree. After root deletion the row connects the other vertices.
For `P = ∅`, the root is isolated. The exterior must supply the connection for a tour.

The [charge](Prescribed/Charge.lean) depends only on the number of odd incident edge counts.
Let `L` count interior edge copies, with two copies for each repair.
Let `m` be the number of interior edges.

| Root pattern | Charge | Upper bound on three times the mean of `L` |
| --- | ---: | ---: |
| [No edge](Prescribed/Empty.lean) | 3 | `2m + 2` |
| [Each pair](Prescribed/Law.lean) | 0 | `2m − 1` |
| [All four](Prescribed/Four.lean) | 2 | `2m + 1` |

For the empty pattern, all three interior edges at the first neighbor have frequency two thirds.
Thus the degree at this neighbor is two in each row.
For the full pattern, the two other odd contacts can each miss a group of two edges.
Each such group needs [one repair in one sixth of the rows](Prescribed/Extra.lean).
The increase in the bound on mean length is at most two thirds.

At each other vertex, the **same list** has mean charge at most one.
Set one price `b ≥ 0` on all interior edges.
Give each other vertex a price `p(v) ≥ 0`.
Let `k(v)` count its incident edges of odd multiplicity.
[One row](Prescribed/Atom.lean) gives the bound

```text
3 b L + b + Σᵥ p(v) charge(k(v)) ≤ 2 b m + b charge(|P|) + Σᵥ p(v).
```

The two sums omit the root. Each vertex can have a different price.
The proof also permits zero-cost loops from contraction. Exclude loops from `m`.

### One price for each atom in a tree

Let `G` be a loopless quartic graph with four or more edges across each cut.
Set a root `r`. Give each edge the price of its endpoints in a symmetric metric.
The [tree condition](Prescribed/Tree.lean) ignores the prices of the four edges at `r`.

- **One atom.** The graph has `n ≥ 4` vertices. Each cut with two or more vertices on each side has size six or more.
  All internal edges have one price `b ≥ 0`. Exclude loops and edges at the root.
- **A cut.** Contract a shore away from the root to a vertex in the exterior.
  Contract the exterior to the root of the interior.
  Apply the condition on each side. Each side can have its own price.
  Give the cut edges to the exterior. Keep the exterior price `b` at the root of the tree.

The new vertex has degree four. Thus the cut has four edges.
The tree can have arbitrary depth. The price can increase or decrease from parent to child.
The definition does not include a triangle with two parallel edges on each side.

Let `W` be the sum of all edge prices. Let `R` be the sum at the root.
[One tour](Prescribed/Tree.lean) has cost `C` with

```text
6 C + 2 b + R ≤ 4 W.
```

The half point has objective `W/2`. Thus `C ≤ (4/3)(W/2) − (2b + R)/6`.
For unit prices this gives `C ≤ 4n/3 − 1` on `n` vertices.

**Proof.** Use the [charge inequality](Prescribed/Atom.lean) at each atom.
Give the vertex for the interior its price `d` in the exterior.
The exterior selects a walk first. Its odd edges on the cut give the pattern `P` for the interior.

[Use only the exterior copies of the cut edges](Prescribed/Splice.lean).
The interior connects its vertices without its root. This also works for an empty pattern.
Each initial vertex keeps the pattern from its side.

Add the two inequalities.
The exterior has cost `d charge(|P|)` and allowance `d`.
The interior has cost `d` and allowance `d charge(|P|)`.
[These terms cancel](Prescribed/Compose.lean). The result has the same form at the exterior root.

At the root of the tree, select a pair of edges of price sum at most `R/2`.
The interior costs at most `(2(W−R)−b)/3`.
Add the pair and use metric shortcuts.

**Scope.** The theorem bounds the total cost for the specified prices.
The four-thirds bound for arbitrary prices on individual edges remains open.
[Two long doubled paths](ProofAttempts.md#a-limit-on-fixed-patterns-for-two-long-paths) show why some children need a joint choice of the cut pattern.

### Prices for all half-integral points

Let `x` be a half-integral subtour point on two or more cities. Let `c` be a symmetric metric, with zero distances permitted.
Select `b ≥ 0`. All tight cuts and all fractional cycles are permitted.

| Entry of `x` | Permitted price |
| --- | --- |
| Zero | All metric prices |
| One half | Zero or `b` |
| One | Zero or a price `w ≥ b` |

[`half_parallel_tour`](ManyPairs/Tours.lean) gives a Hamiltonian tour of cost at most `(4/3)c·x`.
If one edge of positive weight has positive price, the bound improves to `(4/3)c·x − 2b/3`.
The point need not minimize the subtour objective.

**Variation in prices.** [The quantitative bound](ManyPairs/Tours.lean) uses a symmetric nonnegative error table `z`.
Let one edge of positive weight have price `b` or more. For each edge of positive weight and price `w`, select one rule.

- Set `z ≥ 4w` to allow contraction.
- Set `z ≥ max(0,b−w)`. If the edge has weight one half, also require `z ≥ 2(w−b)`.

One tour has cost `C` with

```text
3C + 2b ≤ 4 c·x + 2 z·x.
```

Thus `z·x ≤ b` suffices. If all the prices on positive entries are below `b`, omit the term `2b`.

**One set at a time.** Let each nonconstant cut of a multigraph have four or more edges.
Select a subset `P` of its edge copies. [A connected even spanning walk](ManyPairs/Contraction.lean) uses `L` copies from `P`, with repetitions, where

```text
3L + 2 ≤ 2 |P|    if P is nonempty.
```

The walk can change with `P`. A general bound requires control of the sum over all price thresholds on a common walk.
This is the missing step for arbitrary prices.

**Proof.** Contract the components of `E ∖ P` and omit loops.
Cuts of the quotient keep their sizes. Degrees can increase above four.
For a loopless graph with `m` edges and two or more vertices, [the length bound](ManyPairs/Length.lean) is `(2m−2)/3`.

1. Use the [search groups](SearchLaw/Groups.lean). In each group keep the search link at frequency `2/3`.
   Each group of size two or more has a second such edge unless the parent rule below applies. The remaining edges have frequency `1/3`.
2. [Mark one pair](ManyPairs/Marks.lean) for each group of size two or more.
   If a nonroot group omits only its parent edge at its center, use the parent and the link.
   In that group, only the link has the high frequency.
3. [Split the marked pairs](ManyPairs/Split.lean) at each center. They are disjoint there.
   Give each detached pair a connector of frequency `2/3`.
   A cut with one crossing connector has two or more other edges.
   No cut has size one. A cut of size two consists of two connectors with equal frequencies.
   The [parity construction](ManyPairs/Frequencies.lean) gives all the edge and pair counts together.
4. Each pair meets each row. Its two edge indicators and their parity sum to at most two, with mean two. A row that uses the parent must have even degree at the center.
   Thus each group of size two or more meets the row.
   Add two copies of each missing singleton edge. The search gives connectivity.

Let `S` contain the singleton edges. Let `D` contain the low-frequency edges.
The mean multiplicity is `4/3` on `S`, `1/3` on `D` and `2/3` on all other edges.

**Count.** Three times the mean length is `2m + 2|S| − |D|`. Each of the `n−1` groups contributes four plus a nonnegative charge.
A group of size `s ≥ 3` has charge `s−2`, or `s−3` if the pair uses the parent. Smaller groups have zero charge.

At a nonroot vertex of degree `d`, the charges total at most `d−4`.
Two large groups save four or more. A single large group uses at most `d−1` edges. At equality the parent rule saves one more.
At the root the bound is `d−2`. [Summation](ManyPairs/Count.lean) gives `|D| ≥ 2|S| + 2`.

**Higher prices.** [No singleton edge has a parallel copy](ManyPairs/Length.lean).
If it had one, a selection of one edge in each group could contain the two copies.
Deletion of one copy would give a connected graph with at most `n−2` edges.
Thus a price increase on parallel edges cannot increase the deficit.
In the [graph of `2x`](PairBase.lean), a unit edge gives two parallel copies.

[Lift the walk](ManyPairs/Contraction.lean) and correct its parity in the contracted components.
Each contracted edge needs [at most two copies](ManyPairs/Weights.lean). In three times the cost, this requires at most `6w−2w = 4w` above its allowance.
Metric shortcuts give the tour.

**Related results.** [Mömke and Svensson](https://doi.org/10.1145/2739008) proved four thirds for graph TSP with a half-integral relaxation solution.
The search uses the star construction of [Gupta, Sohrabi and Tunçel](https://arxiv.org/pdf/2611.13585#page=37).
[Lu](https://hub.valency.io/works/W_89evwbgh) also uses a search and a matching construction for graph TSP on simple four-regular graphs.

The estimates above compare with the supplied point. The proof gives no runtime bound. The comparison makes no claim of priority.

### A search on a connected subset of edges

**Tour bound.** Let `x` be a half-integral subtour point. Let `c` be a symmetric metric.
Select `b ≥ 0`. For each support price `w`, require `w = 0` or `w ≥ b`. One support price must be `b` or more.

Keep the unit edges of `x` and the support edges of price zero or `b`.
These edges must connect the cities. Let `B` contain the other undirected support edges. Each has weight one half.

[One tour](ManyPairs/Tours.lean) has cost `C` with

```
3C + 2b + Σ(e in B) (c(e) − 2b) ≤ 4 c·x.
```

Thus four thirds holds if the sum of the prices in `B` is `2b(|B|−1)` or more.
Prices between `b` and `2b` can occur. Prices above `2b` pay for deficits on other edges.
The result holds for all half-integral subtour points with these prices.

**Proof.** First consider a loopless multigraph on two or more vertices with four or more edges across each nonconstant cut.
Select a connected spanning edge set `A`.
Make the [search groups](ManyPairs/Spanning.lean) on `A` alone. Keep the full graph for the parity calculation.
Put each edge of `E ∖ A` in the set `D` of edges with frequency one third.

Let `S` be the set of singleton edges. The [count](ManyPairs/Count.lean) gives

```
2|S| + 2 ≤ |D| + |E ∖ A|.
```

Each omitted edge has two effects. It is in `D`, and the sum of the group sizes decreases by one.
The mean cost of the [even walks](ManyPairs/Spanning.lean), multiplied by three, is `2w(E) + 2w(S) − w(D)`.

**General prices.** Select a symmetric relation that connects the cities on the support.
Use these edges for the search. Give each support edge of price `w` a symmetric charge `z`.

- On a search edge, use one of the two nonnegative charges in the previous section.
- On each other edge, use `z = 2b − w`. This charge can be negative.

[Contract the edges of the first rule](ManyPairs/Contraction.lean) before the search.
The search set connects all classes.
Each edge has `2w + z ≥ 0`. Thus the contraction can omit loops.

[Add the contracted edges](ManyPairs/Weights.lean) and apply the [metric bound](ManyPairs/Tours.lean).
This gives `3C + 2b ≤ 4 c·x + 2 z·x` if one or more support prices reach `b`.
The first bound uses zero charges on the search set. For a quotient of one vertex, use only doubled edges of the contracted set.

**Limit.** A half edge of price `2b` has zero charge if the search omits it.
If the search must use that edge to connect two components, its charge can be `2b`.
The reserve pays for one such edge. This estimate alone gives no allowance for a second such edge.

### Lower prices on a matching

Use a loopless quartic graph with minimum cut size four. Select a connected spanning set `A` and a base price `b ≥ 0`.
The edges of `A` with price below `b` must be a matching.
Each edge of `A` with price above `b` must have a parallel copy in `A`.

For a symmetric metric, [a tour](ManyPairs/RateTours.lean) has cost `C` with

```
3C + 2b + Σ(e in E ∖ A) (w(e) − 2b) ≤ 2w(E).
```

Apply this with `A = E` if all prices are `b` or less.
The matching need not be perfect. Its prices can differ.

**Proof.** Select an edge of minimum price for the link in each search group.
All edges of the group meet at its center. Thus, only its link can have price below `b`.
No link is in `D`.

A lower price can decrease the repair cost. The credit from `D` stays the same.
The same argument applies to the next result.

### Disconnected sets of cheapest edges on an atom

Use a loopless 4-regular graph with four or more vertices and minimum cut size four.
Each cut with two or more vertices on each side must have six or more edges.
Select `b ≥ 0` and a set `P` of edges of price at most `b`.
The edges of price below `b` must be a matching. One of the two rows suffices.

| Edges of `P` at the vertices | Minimum price on `E ∖ P` |
| --- | --- |
| Two or more at each vertex | `2b` |
| At most three vertices with no such edge | `3b` |

The number of components of `P` has no limit. The other prices can differ.
A [connected even spanning walk](ManyPairs/RateTours.lean) costs at most two thirds of the total edge price.
For a symmetric metric, [a tour](ManyPairs/RateTours.lean) costs at most four thirds of the objective with weight one half on each edge.
The half-edge point need not minimize the subtour objective.

**Connect the cheap components.** Use a partition that keeps the ends of each edge of `P` in the same part.
For `j ≥ 3` parts, each nonsingleton part has six or more cut edges. Each singleton has four and no edge of `P`.
With at most three singletons, `3(j−1)` or more edges join distinct parts.
For two parts, the minimum cut gives four edges.
Use the prices `w(e) − b` on `E ∖ P` to [connect the components](ManyPairs/SearchJoin.lean).
The connected set `A` contains `P`. For `B = E ∖ A`,

```
2 Σ(e in A ∖ P) (w(e) − b) ≤ Σ(e in B) (w(e) − b).
```

**Lower frequencies on omitted edges.** Use the preceding search on `A`.
Keep the frequencies on `A` and on the connectors of the split graph.

- If each vertex has two or more edges of `A`, select a root.
  Give the edges of `B` at the root frequency `1/3`. Give the other edges of `B` frequency `1/6`.
- If a vertex has only one edge of `A`, select it as root.
  Use frequency `2/9` on all of `B`. Only the second row can give this condition.

Each nonconstant cut in the initial graph contains a search link of frequency `2/3`.
At a vertex, a second edge has frequency `1/3` or more, or all three other frequencies are `2/9` or more.
Thus the total is `4/3` or more. Each larger cut has five or more other edges of frequency `1/6` or more.

The [cut proof](ManyPairs/RateCuts.lean) also checks each split cut with one connector.
If the initial cut contains the two marked edges, the remaining edges supply `2/3` or more.
If it does not, the split cut contains a marked edge.
Two connectors supply `4/3` by themselves.

The [parity law](ManyPairs/ParityRates.lean) gives these rational frequencies.
Each frequency must be at most `2/3` and at most half the total on each cut that contains the edge.
Each [marked pair](ManyPairs/RateMarks.lean) has an edge in each sample.

**Pay for the new connections.**

In the [price bound](ManyPairs/RateSearch.lean), charge zero on `P`, `2(w(e) − b)` on `A ∖ P` and `b − w(e)` on `B`.
Add `b` for each edge of `B` with frequency `1/3`.
The [price calculation](ManyPairs/RatePrice.lean) uses the thresholds in the table.
The first two sums cancel or give a saving. At most two root edges get this increase.
The reserve of `2b` pays for them.

Different prices can give different walks. The result for arbitrary prices on an atom is open.

### One bound from the total price of an edge cover

Use a loopless quartic graph with minimum cut size four. Each cut with two or more vertices on each side must have six or more edges.
Give the edges nonnegative prices. Let `W` be their sum. Select an edge cover `P` of price `C`.
Each vertex must touch an edge of `P`.

A [connected even spanning walk](ManyPairs/CoverJoin.lean) costs at most `W/2 + C`.
If `6C ≤ W`, the walk costs at most `2W/3`.
For a symmetric metric this gives [four thirds](ManyPairs/CoverJoin.lean) of the half-edge objective.
There is no condition on individual prices.

1. Use the [component bound](ManyPairs/SearchJoin.lean) to connect `P` at total price at most `C + (W−C)/3`.
2. Give each edge weight `1/6`. Add `1/3` on each edge of `P`.
   Each vertex cut has weight one or more. The size of each other nonconstant cut gives the same bound.
3. The [parity correction](ManyPairs/ParityRates.lean) costs at most `W/6 + C/3`.
   Add the correction to the connected set. The two bounds sum to `W/2 + C`.

The [five-city example](ProofAttempts.md#the-price-of-an-edge-cover-can-be-too-high) shows why this test cannot give the full bound.

### Different outer prices at a tight cut

In a quartic graph, contract a set of cities to a vertex. Keep the four cut edges at their initial prices.
Use the [local price conditions](Complementary.md#disconnected-sets-of-cheapest-edges-on-an-atom) on the exterior.
Ignore loops from the contraction.
In the interior, use [one price for each atom](Complementary.md#one-price-for-each-atom-in-a-tree).
The two sets of prices are independent.

For a symmetric metric, the [tour bound](ManyPairs/RateTours.lean) is four thirds of the initial half-edge objective.
The number of exterior components of cheap edges has no limit. The interior tree can have arbitrary depth.

**One list for all vertices.** Let `k` count incident edges of odd multiplicity in a walk.
The charges for `k = 0, 2, 4` are `3, 0, 2`.
The [same list](ManyPairs/RateMarks.lean) that gives the exterior cost bound has mean charge at most one at each vertex.

- An edge is high if its frequency is `2/3`. All other edges have frequency at most `1/3`.
  Each vertex has a high edge.
- At a vertex with three or more high edges, keep an existing marked pair or mark two high edges.
  The third high edge suffices for the remaining vertex cut.
  Each row meets the pair. Thus `k ≥ 2`.
  The mean of `k` is at most `8/3`. Thus at most one third of the rows have `k = 4`.
- At each other vertex, select two low edges. [Split these pairs](ManyPairs/LowSplit.lean) after the high pairs.
  Give each new connector the sum of the two frequencies.
  By parity, the connector occurs when the row uses one of the two edges. No row uses the two together, which gives `k ≤ 2`. At most one third of the rows omit the high edge. Thus at most one third have `k = 0`.

The [charge calculation](ManyPairs/PortMean.lean) works for all vertices in the same list.
Double copies of a repair edge do not change `k`.

**Substitution.** Give a nonnegative price `p(v)` to each vertex.
One walk of cost `C` satisfies

```
3C + t + Σᵥ p(v) charge(k(v)) ≤ 2w(E) + Σᵥ p(v).
```

The [local price bound](ManyPairs/RateTours.lean) gives `t = 0`.
The [matching bound](ManyPairs/RateTours.lean) gives `t = 2b + Σ(e in E ∖ A) (w(e) − 2b)`.
A negative value of `t` alone gives no four-thirds guarantee.

At the contracted vertex, set the price to the interior price.
The interior accepts the actual set of odd edges on the cut. Its charge cancels the exterior charge at this vertex.
The [splice](Prescribed/PaidWalks.lean) gives the same inequality, with the same `t`, for all prices on the new vertices.
The bound applies again after each substitution.
Set all remaining vertex prices to zero and take metric shortcuts.

The exterior need not accept a prescribed pattern at a root. The proof does not give the same price freedom to an interior.

### Arbitrary prices on a perfect matching

In a loopless quartic atom, give the edges of a perfect matching arbitrary prices.
Give the remaining edges `C` one price `b ≥ 0`.
Each cubic component of `C` must have edge connectivity three.
The components can have different sizes. There is no limit on their number.

For a symmetric metric, [`cubic_link_tour`](ManyPairs/MatchingPrices.lean) gives

```
3 × tour cost + 2b ≤ 4 × half-edge objective.
```

The same matching can include prices above and below `b`.
The [ring of ten blocks](ProofAttempts.md#when-no-search-balances-the-edge-prices) meets these conditions.
A search on the full graph fails the price test there.

**Split the links first.** The links are the matching edges.
For a link of price `w`, use the increase `max(w − b, 0)`.
Split the links into two parts.
In each nontrivial cut disjoint from `C`, each part must have two or more links.

For the [split](ManyPairs/MatchingSplit.lean), add two copies of each edge in `C`.
Each nontrivial cut has six or more edges. All degrees are even.
[Three disjoint connected spanning sets](SpareCover.lean) give two complementary connected even subgraphs.
The third set supplies the parity correction for the first set. The second set stays in the complement.

In a cut disjoint from `C`, only links can occur. Thus the two parts have the necessary counts.
Keep the part with smaller total increase. Add all omitted links of price at most `b`.
Let `A` contain these links and all of `C`. The set `D` contains the omitted links.

**Cut test.** A [two-edge cut](ManyPairs/MatchingCuts.lean) of the retained graph has only links.
Let a three-edge cut have two edges at a vertex `v`.
Let each shore contain a vertex other than `v`.
If all three edges touch `v`, a change of side at `v` leaves at most one cut edge. This contradicts the minimum cut bound.

Thus the third edge does not touch `v`. Assume it is in `C`.
The cubic cuts before and after a change of side at `v` then have total size five.
Each has size three or more, a contradiction. Thus the third edge is a link.

**Cost.** Give links priority in the [search](ManyPairs/Length.lean).
Each group has at most one link. Thus the lower price bound for a low-frequency edge applies only to cubic edges.
Write `d(A)` for the total increase and `W(A)` for the total price on `A`.
The total degree deficit from four is `2|D|`. The [walk bound](ManyPairs/MatchingPrices.lean) gives

```
3 × walk cost + 2b ≤ 2W(A) + 2d(A) + 2b|D|
                   ≤ 2W(A) + 2W(D).
```

Indeed, `d(A) ≤ d(D) = W(D) − b|D|`. Metric shortcuts give the tour.
The walk proof needs six edges only on cuts disjoint from `C`.
A bridge or a two-edge cut in a cubic component remains an open case for this method.

**Substitution at a tight cut.** Replace one vertex with an [interior tree of atoms](ManyPairs/MatchingPrices.lean).
The same bound holds.
Each link can have a different price. Each inner atom has one internal price.

The four cut edges keep their prices in the exterior.
The [charge at the join](Complementary.md#different-outer-prices-at-a-tight-cut) cancels.
Thus the saving `2b/3` remains at arbitrary depth.

Give each omitted edge rate zero. The rates on retained edges are one and two, in units of one third.
Use a root of maximum retained degree.
If this degree is three, only the root can supply a retained edge of rate one.
[The count](ManyPairs/Count.lean) then permits rate two on all retained edges.

Each cut has a tree edge of rate two. In a retained two-edge cut, the two links each have rate two.
Thus each nontrivial cut has total rate four or more.

If a cut contains a marked pair, the other edges must supply two rate units.
On a star the parent edge, a third high edge or two other retained edges supply this rate.
Let each side have two or more vertices. The two edges of a retained two-edge cut cannot meet.
If a retained three-edge cut contains the pair, the third edge must be a link.
Thus the [pair test](ManyPairs/MatchingRates.lean) holds.

This gives the mean charge bound at each vertex in one list. No row contains an omitted edge.
The [six diamonds](ProofAttempts.md#two-links-can-cost-too-much-on-a-two-edge-cut) show why a stronger rule on cuts of the cubic graph can fail.
A [second example](ProofAttempts.md#the-retained-graph-test-can-also-fail) violates the retained graph test itself.
Thus these cut conditions and the price allowance cannot hold together for all cubic components.

### Real points with at most four neighbors at each city

Let `x` be a real subtour point on `n ≥ 3` cities. Each row has at most four positive entries.
There is no denominator condition. Let `c` be a symmetric metric. Select a base price `b ≥ 0`.

| Entry of `x` | Price on that edge |
| --- | --- |
| Zero | All metric prices |
| Positive and at most `1/4` | At most `b` |
| Above `1/4` and below one | `b` |
| One | `b` or more |

[The tour theorem](ManyPairs/RealTours.lean) gives a Hamiltonian tour of cost `C` with `3C + 2b ≤ 4 c·x`.
It includes unit edges at vertices of degree four. The point need not minimize the objective.

**Unequal prices.** The [general estimate](ManyPairs/Support.lean) uses one term for each undirected support edge.
Write `wₑ` for its price, `xₑ` for its weight and `tₑ = wₑ − b`. Then

```text
3C + 2b ≤ 4 c·x + Σₑ [max(tₑ, 4tₑ) − 4xₑ tₑ].
```

Each term is nonpositive for the prices in the table.
A sum of at most `2b` suffices in the general estimate.
Arbitrary prices remain open. Two stronger rules fail.
One makes [arbitrary merges](ProofAttempts.md#why-a-fixed-sequence-of-merges-can-prevent-the-pair-law).
The other [keeps cheaper components connected internally](ProofAttempts.md#why-a-cheap-component-cannot-always-stay-connected-internally).

**Why unit edges suffice for the cut conditions.** Remove all zero entries.
Each edge in a two-edge cut has weight one.

Let a three-edge cut have two edges at a vertex `v`.
Let each side contain a vertex other than `v`.
Change the side of `v` and add the two cut inequalities. The two cuts have total weight of four or more.
The edges at `v` contribute two. The sum counts the third edge two times.

Thus the third edge has weight one. [These statements](ManyPairs/Support.lean) include all positions of the cut in the search.

**Parity and priority.** [The joint parity theorem](ManyPairs/Frequencies.lean) includes cuts of size two.
Set the frequency of each edge on such a cut to `2/3`. Do not mark that pair.
If a three-edge cut contains a marked pair, give the third edge frequency `2/3`.

The last condition is necessary. In each even edge set, the third bit equals the parity of the pair.

Start the [search](SearchLaw/Groups.lean) at a vertex of maximum degree. If that degree is two, the graph is a cycle.

For larger degrees, each group of two or more edges has a center of degree three or more.
At each such center, at most one incident edge has weight one. Give it priority as the link.
Thus it has high frequency.

No marked pair can be a two-edge cut.
If a three-edge cut isolates the center, the third edge also has high frequency.
At a nonroot center the parent link and the two edges of the group have high frequency.
For a root of degree three, give all edges high frequency.

**Count.** At degree `d`, the [count](ManyPairs/Count.lean) allows `max(0,4−d)` additional copies in three rows on average.
For maximum degree four, `2|E| + Σᵥ(4−dᵥ) = 4n`.
The [price theorem](ManyPairs/Length.lean) gives a connected even spanning walk.
Three times its cost at constant price `b` is at most `(4n−2)b`.

The mean multiplicity on each edge is between `1/3` and `4/3`.
This gives the two slopes in the estimate. Metric shortcuts give the tour.

**Graph version.** There is a separate result for graphs with minimum cut three or more.
For each three-edge cut, delete one vertex. If each side stays nonempty, two or more cut edges must remain.
On simple graphs, this condition permits a star or a matching for each three-edge cut.

[The graph bound](ManyPairs/Subquartic.lean) gives length at most `(4n−2)/3` at maximum degree four.
It also compares a cheap graph with an independent real subtour point.

[Newman’s Theorem 1](https://arxiv.org/pdf/1407.2524#page=11) gives length at most `4n/3` in subquartic graph TSP when the subtour LP value is `n`.
The result here gives the additive saving and the displayed price estimate.
The argument assumes vertex sums of two. The general graph LP can have larger sums.

### Graph cuts with vertex sums above two

Let `G` be a loopless multigraph on two or more vertices with maximum degree four.
Give each edge a real weight `0 < yₑ ≤ 1`.
The minimum cut weight is two or more.
Write `m(v)` for the sum at a vertex and `Y = Σₑ yₑ`.

**Result.** At each vertex of degree four, let `s` be the second largest incident weight, with ties counted.
Assume `4s + 1 ≤ 2m(v)`. There is no such condition at degree two or three.
Then [a connected even spanning walk](ManyPairs/Surplus.lean) has length at most `4Y/3`.
This statement permits cut vertices and vertex sums above two.

The condition holds if the two smallest weights sum to one half or more.
Thus [`quarter_walk`](ManyPairs/Surplus.lean) needs only a lower bound of one quarter on edges at vertices of degree four.
For example, weights `1, 1, 1/4, 1/4` give equality in the local condition.
The condition does not hold at `1, 1, 1/8, 1/8`.

For symmetric metric prices at most one on the edges, `graph_cut_tour` gives a tour of cost at most `4Y/3`.
For arbitrary edge prices `w` and a base price `b ≥ 0`, `surplus_cost` gives a walk with

```text
3 cost ≤ 4bY + Σₑ max(wₑ − b, 4(wₑ − b)).
```

For the graph LP, the ratio follows if an optimal solution satisfies the hypotheses on its positive support.
The maximum weight of one excludes bridges. The cut of a bridge has only one edge.
The bound above for vertex sums equal to two needs no condition on the second largest weight.

**Proof.** Start a search at a vertex of maximum degree. In each group, select an edge of maximum weight as its link.
Use the [group counts](ManyPairs/Count.lean).
A pair in a cut of size two or three can prevent the required frequencies.
Two changes suffice.

* For a group of size two or more at a center of mass four, omit its mark.
  In that group, use two copies of the link when the group has no selected edge.
  This adds two units to the bound on three times the mean cost.
* Increase the frequency of each low edge of weight one from one third to two thirds.
  Do the same for a low third edge in a cut with an active pair. Each increase adds one unit.

[A flip at the center](ManyPairs/CutWeight.lean) gives two estimates.
Each mark has a center of degree three or four. If the mark is a cut, the center has mass four.

Next, let the cut consist of the pair and a third edge `e`.
Let each side contain a vertex other than the center.
Add the two cut inequalities before and after the flip to get `2(1−yₑ) ≤ m(v)−2`.

Two different third edges for the same pair give a two-edge cut by symmetric difference.
Thus [each pair](ManyPairs/Requests.lean) needs at most one increase for a third edge of weight below one.

For each increase, charge `pₑ = max(0, 4yₑ−3)` to the group that contains the edge.
Charge the rest to the pair that requires the increase.
The remainder is at most `4(1−yₑ) ≤ 2(m(v)−2)`.

A group of two has no low edges.
Away from the root, [a larger group](ManyPairs/CutLinks.lean) has no third-edge charge.
For two positive charges from edges of weights `x` and `y`, the link weight is `z ≥ max(x,y)`.
[The sum](ManyPairs/LocalCost.lean) is `4(x+y)−6 ≤ 2(x+y+z−2) ≤ 2(m(v)−2)`.
With one positive charge, the condition on `s` gives the same bound.

[The total](ManyPairs/ChargeSum.lean) is at most `2Σᵥ(m(v)−2) + 2 = 4Y − 4n + 2`.
A nonroot vertex has at most one group of size two or more.
The root can have two such groups. Its charge uses the two units from the group count.
The [frequency law and repairs](ManyPairs/Length.lean) thus give the stated bound.

**Comparison.** [Lu, Sections 3–5](https://hexagonmath.org/pdf/2612.03865v1#page=5) also uses search groups, an even edge set and doubled links.
That argument treats blocks with degrees two and four in connected simple four-regular graphs.
The estimate here includes degree three and uses the fractional weights to pay for changes to the frequencies.
It does not give an algorithmic time bound.

### Vertex prices and zero-cost classes

**Degree bound.** Let `G` be a loopless, 4-regular, 4-edge-connected multigraph.
Select a vertex set `S`. Let the subgraph on the other vertices have at most two connected components.
Then a [connected even spanning walk](ManyPairs/VertexWalk.lean) satisfies

```
3 Σ(v in S) deg_walk(v) ≤ 8 |S|.
```

The sum counts edge copies at their endpoints. A walk edge with two endpoints in `S` contributes two. An edge with only one endpoint in `S` contributes one.

The walk can change with `S`. This gives a degree bound on one set at a time.
The result permits parallel edges and nontrivial four-edge cuts.

**Half-integral points.** Select a half-integral subtour point `x` and a partition into `k ≥ 2` classes.
[One tour](ManyPairs/VertexTours.lean) works for all symmetric metrics and prices that satisfy these conditions.

- Distances in a class are zero.
- Each class has a price `pᵢ` in `[0,b]`. Only singleton classes can have a positive price.
- Each support edge costs at most the sum of its endpoint prices.

Let `P = Σᵢ pᵢ` be the sum of the class prices. The cost `C` of the tour satisfies

```
3 C + 4b ≤ 6P + 2kb.
```

If each support cost equals its price sum, the fractional cost is `2P`.
The bound gives `3 C ≤ 8P` if `Σᵢ (b − pᵢ) ≤ 2b`.
No assumption of LP optimality is necessary.

**Contraction.** The [fixed-denominator theorem](FixedLift/Contract.lean) gives one quotient point for all metrics.
The [support price bound](ManyPairs/Quotient.lean) survives this contraction.
Use the maximum of the quotient metric and the price sum on distinct classes.
At `x` the cost is at most `2P`.
The quotient degree equations give a lower bound of `2P`.

Thus each edge of positive quotient weight has a cost equal to its price sum in the new metric.
This argument works for all denominators.

**Tour and walk.** The half-integral quotient has a [walk of length at most `(4k−2)/3`](ManyPairs/Length.lean).
[Use the same shortcuts](ManyPairs/Tours.lean) for all prices. Apply the cost bound to the given metric and to the sum of endpoint deficits.
The second tour cost equals `2(kb−P)`. Each walk edge costs at most `2b` for the two metrics together.

Put the other cities in their classes at zero cost.

**Application.** For the degree bound, set the price to one on `S` and zero elsewhere.
Use the shortest-path metric for the sums of endpoint prices.
Contract each component of the complement of `S` to one class. Then `k ≤ |S| + 2`.

If there is only one class, all distances are zero.
[Expand the tour along paths](WalkLowerMetric.lean) and [count the visits](QuarticWalkCost.lean).

This does not give one walk distribution with a degree bound for all sets.

**A second degree bound.** A different hypothesis removes the limit on the number of components.
Keep all edges that touch the complement of `S`. Keep all parallel pairs. Add at most one more edge in `S`.
If these edges connect the graph, [the same degree bound](ManyPairs/VertexWalk.lean) holds.

Give each edge a price equal to the number of its endpoints in `S`. Use the retained edges for the search with `b = 1`.
Each omitted edge has price two. Give charge two to the new edge if necessary and zero to all other edges.
The reserve pays for the charge. [Count the visits](QuarticWalkCost.lean) to get the degree sum.

For example, select one side of a bipartite graph. Each vertex of the other side is isolated in the complement.
All edges remain in the search.

**Related result.** [Haddadan, Newman and Ravi, Theorem 3](https://arxiv.org/pdf/1707.05387#page=16) give a `7/5` approximation for node-weighted, 3-edge-connected cubic graphs.
They permit arbitrary nonnegative vertex prices. The bound here uses specified price conditions on half-integral supports.

### An independent set of free vertices

Use a quartic atom. Let `S` be the set of paid vertices. Its complement `F` is independent.
Let `P` be the set of edges incident to `F`. At most three paid vertices have no neighbor in `F`.

* A [connected even spanning walk](ManyPairs/Domination.lean) has total degree **less than** `8|S|/3` on `S`.
  The walk can change with `S`.
* For a symmetric metric, give the edges in `P` prices at most `b ≥ 0`. Only edges in a matching can have lower prices.
  Give the other edges prices of `2b` or more. The [tour bound](ManyPairs/Domination.lean) is
  `3 C + 2b/3 ≤ 4 c·x`, where `x` has weight one half on each edge.

The counts of free vertices and components of `P` have no fixed limit.
An independent dominating set always gives the neighbor condition.

**Count the ends of the other edges.** Put `m = |E ∖ P|`. Use `k ≥ 3` parts. Keep the ends of each edge of `P` in one part.
In a part `Q`, the edges in `E ∖ P` have

```
4 |Q| − 8 |Q ∩ F|
```

ends. The four edges at each free vertex of `Q` have their two ends in `Q`.
A nonsingleton part has six or more cut edges. The count of ends is a multiple of four. Thus it is eight or more.
Each singleton has four ends and no neighbor in `F`.

Let `i` count the paid vertices without a free neighbor. [The sum for all parts](ManyPairs/Domination.lean) gives `4k ≤ m + 2i`.
Thus `4(k−1) + 1 ≤ m + 3` for `i ≤ 3`. For two parts, the minimum cut gives `m ≥ 4`.
The inequality also holds for one part.

**Pay for the connections.** For a more general bound, use the inequality below on all such partitions, also for one or two parts.

```
4(k−1) + d ≤ m + 3
```

Use a fixed integer `d ≥ 0`. Start the search at a free vertex.
On each edge in `E ∖ P` use the price difference `W(e) = w(e) − 2b`.
[Connect](ManyPairs/SearchJoin.lean) the components of `P` with a set `R` of at most `k−1` edges, where `k` counts these components.
For the omitted edges `B`, this gives `2 W(R) ≤ W(B)`.

Use frequency `2/9` on `B`. The [charge](ManyPairs/RateSearch.lean) for the new edges and omissions satisfies

```
3 Σ z = 6b |R| − 2b |B| + 6 W(R) − 4 W(B) ≤ (6 − 2d)b.
```

The reserve of `2b` leaves a saving of `2db/3` in the bound for three times the cost.
For vertex prices zero and one, take `b = 1`. Then `W` is zero. The number of vertices without a free neighbor can be arbitrary.
The [degree bound](ManyPairs/VertexWalk.lean) then needs only the partition inequality and a nonempty free set.

**Example.** Use the square of a cycle of length `5k` with `k ≥ 3`. The free vertices are five steps apart.
The components of `P` are `k` disjoint stars. One new edge cannot connect them.

For each cut, mark the cycle edges across the cut. The number of marks is even.
The number of other cut edges equals the number of changes between marked and unmarked edges.

Let each side have two or more vertices.
If there are two marks, they cannot be adjacent. Thus they give four changes.
Four marks give two or more changes. Six or more marks suffice.

Thus the graph is an atom. The cycle itself spans the graph. The example shows the scope of the price conditions.

### A search with groups of terminals

Use a loopless, 4-regular, 4-edge-connected multigraph `G`.
Select `s` paid vertices, with `1 ≤ s < |V(G)|`. Let `S` be this set. The others are free.
The graph `H = G[S]` can have bridges and more than one component.

**Bound.** Calculate the integer `A` below from `G` and `S`.
One [connected even spanning walk](TerminalSearch/Prices.lean) has degree sum `D` on the paid vertices with

```
3 D + 8 ≤ 4s + 2A.
```

Thus **`A ≤ 2s + 4` gives four thirds** for prices one on `S` and zero elsewhere.
The walk can change with `S`.

**How to calculate the [charge](TerminalSearch/Groups.lean).**
A terminal is a paid vertex with an exit to a free vertex.
Each other paid vertex is an interior vertex. Let `I` be the set of interior vertices and `i = |I|`.

Keep all edges with a free endpoint. Put terminals in the same group if these edges connect them.
Let `h` count the groups and `d` the edges from paid to free vertices.

Use only cuts of `H` to calculate [the loss](TerminalSearch/CutCost.lean) `K`.
Add one charge for each edge and each interior vertex. Use the first applicable row for each item.

| Item | Test | Charge |
| --- | --- | --- |
| Edge | The edge is a bridge. | 2 |
| Edge | The edge belongs to a two-edge cut. | 1 |
| Interior vertex | A cut consists of two incident edges. | 2 |
| Interior vertex | Some pair of incident edges and some cut have a symmetric difference of size one. | 1 |
| Either | No test applies. | 0 |

```
A = d + 4h + 2i + K
```

In each group, the set of free vertices has four or more exits. These cuts are disjoint. Thus `4h ≤ d`.

**When the loss is zero.** Suppose `s ≥ 2`. Let each cut between nonempty parts of `H` have three or more edges.
On a cut of size three, suppose no vertex touches two cut edges unless it is alone on its side.
Then [`K = 0`](TerminalSearch/CutCost.lean). Each terminal has one exit. Thus `d + i = s`, `A ≤ 2s` and `3D ≤ 8(s−1)`.

Suppose only that the minimum cut size is three or more. Each interior vertex has charge zero or one.
Thus `i + 4h ≤ d + 4` suffices even with many such three-edge cuts.

**Metric version.** Write `W` for the sum of the edge prices on `G`, with multiplicities.
The half-edge point has objective `W/2`.
[One tour](TerminalSearch/Prices.lean) works for all symmetric metrics that satisfy

```
W + 3 Σ_{e in H} |c(e) − b| + t ≤ (4s + 4 − A) b,     b ≥ 0.
```

Its cost `C` satisfies `3 C + t ≤ 2 W`. Take `t ≥ 0` for four thirds.
For example, let each edge of `H` cost two and each exit cost one.
Give the edges between free vertices price zero. Then `W = 4s`. The test permits `t = 4s + 8 − 2A`.

**Proof.** Put `m = |E(H)|`. Thus `2m + d = 4s`.
After identification of the terminals in each group, each nonconstant cut has four or more edges.
The same edges give a cut of `G`.

Select an even set `Z` of edges in `H` and repair edges `R ⊆ Z`.
Retain `X = E(H) ∖ Z` and two copies of each edge of `R`.
The [terminal theorem](TerminalSearch/Walk.lean) gives connectivity after identification and the bound

```
3 (m − |Z| + 2 |R|) + 4 ≤ m + 2i + 4h + K.
```

Thus `3 |Z| + A ≥ 4s + 4 + 6 |R|`.
[Expand the groups](TerminalSearch/Expansion.lean) with one copy of each edge with a free endpoint.
The walk has even degrees because `G` and `Z` do.
Now `D = 4s − 2 |Z| + 4 |R|`. Each edge in `H` changes multiplicity by at most one.
This gives the absolute error term in the metric bound.

**How the search pays for repairs.** In the quotient, [select](TerminalSearch/Recursion.lean) high frequency edges `P` and possible repairs `B ⊆ P`.
Mark at most one pair of high frequency edges at each interior vertex.
The bound is `|P| + 2 |B| + 4 ≤ 2i + 4h`.

Let `X` have even degree at each interior vertex.
If `X` meets each mark, `X ∪ B` connects the quotient.
If `X` misses a mark, [one more edge for each miss](TerminalSearch/Links.lean) suffices.
At the removal of the vertex, select a link to the same component.

* [Remove one interior vertex](TerminalSearch/Links.lean) with `s` remaining links.
  If the component count increases by `j`, the local allowance is `4j − s`, plus at most two units.
  The search can prescribe the high frequency for one link.
  With three links, the search spends at most one more unit.
  If a previous high frequency link enters that vertex, the search needs no more units.
* A remaining component with `e` terminal links has `⌊e/2⌋` units for these costs.
  Deduct one unit, down to zero, if a previous high frequency link enters it.
  Direct one high frequency link to a child with two or more terminal links, if such a child exists.
  If no such child exists, each child has zero allowance. A single terminal link is a bridge and pays for its own repair.
* [Add the allowances](TerminalSearch/Contacts.lean) for disjoint components.
  If `a` links connect interior vertices to terminals, the allowances sum to at most `a/2`.
  The search removes `2i + a/2` edges at the interior vertices.
  The [last forest](TerminalSearch/Budget.lean) completes the search on the terminal groups.
  The component count increases from one to `i+h`. Each new component pays four units.

  This gives `2i + a/2 + |P| + 2 |B| ≤ 4(i+h−1) + a/2`.

**How to pay for missed pairs.** [Split](ManyPairs/Split.lean) each mark from its vertex and put a connector between the two halves.
Use rates in units of one third. For `Z`, set the initial rate to one on `P` and two elsewhere. Each connector starts at two.

* [Set each bridge rate to zero](TerminalSearch/CutRates.lean).
  On each two-edge cut with an initial rate of one, limit the two rates to one.
  These rates meet the [parity inequalities](ManyPairs/ParityRates.lean).
  For a given cut, remove its bridges by symmetric difference.
  If three or more edges remain, each has rate one or two.
  Two remaining edges have equal rates because the symmetric difference of two cuts is a cut.
* A physical rate decreases only at a bridge or at a two-edge cut with a physical edge of rate one.
  A connector has zero rate only if the marked pair is a cut of `H`.
  A loss of one unit requires a cut that differs from the mark by one physical edge.
  These are [the cut identities](TerminalSearch/Transport.lean) after the halves join again.
* [Sample](TerminalSearch/Sample.lean) with the reduced rates. Use two copies of each edge in `B ∩ Z`.
  Each marked edge has rate zero or one. Let `p` and `q` be their probabilities in `Z`.
  The connector appears if and only if the mark has odd intersection with `Z`.
  Thus `2 Pr(the two edges belong to Z) = p + q − Pr(connector)`.
  Thus [three times the mean cost](TerminalSearch/Charges.lean) of this repair is at most the connector loss.
  Each vertex has at most one mark.

Three times the mean length in `H` is at most `m + |P| + 2 |B| + K`.
One outcome attains this bound or costs less.
The [two examples](ProofAttempts.md#small-cuts-in-the-paid-subgraph) show why the loss can be positive.
The charge can be more than `2s + 4`. The proof treats one paid set at a time.

### A search that delays entry to selected cities

Let `x` be a half-integral subtour point on two or more cities.
Select a set `F` with

```
Σ(j in F) x(i,j) ≤ 1/2    for every i.
```

The number of selected cities has no fixed bound.
In the multigraph of `2x`, each city has at most one edge to a selected city.
Two selected cities can be adjacent. They cannot have the same neighbor.

**One list for all prices.** [The theorem](ManyPairs/StarTours.lean) gives a list of `3q` tours, with `q > 0`.
Select `b ≥ 0`. Set `p(i) = b` at each unselected city.
Each city in `F` can have its own price `p(i) ≤ b`.
Use a symmetric metric with these costs on the support.

| Entry | Cost |
| --- | --- |
| `x(i,j) = 1/2` | `p(i) + p(j)` |
| `x(i,j) = 1` | `p(i) + p(j)` or more |

The mean tour cost `C` satisfies **`3 C + 4b ≤ 4 c·x`**.
The construction uses only the point and the set. The cheapest tour can change with the prices.

**Degree bound.** For a loopless quartic multigraph with minimum cut four, use the same condition on `F`.
Select a paid set `S` with `Fᶜ ⊆ S`.
[One list of closed spanning walks](ManyPairs/StarWalks.lean) gives this bound for each such set.
Let `D(S)` be the mean degree sum on `S`.

```
3 D(S) + 4 ≤ 8 |S|.
```

For example, let the free vertices be independent and have disjoint neighborhoods in a simple graph.
There is no condition on the cuts or components of the graph on the paid vertices.
The minimum cut there can be three. Many three-edge cuts can have two edges at one vertex.

**Search rule.** Start at an unselected vertex. Use the components on the unvisited vertices. Put the edges from the current vertex into the same group if they enter the same component.
Select one link to enter each component. Apply these [rules](ManyPairs/ThirdContact.lean) in order.

* If a selected neighbor has one edge in that component, use the link to this neighbor.
* If the first rule does not apply, use a link to an unselected vertex if possible.

Count a contact when the search visits a neighbor. For a vertex of degree four, the first rule applies at the third contact.
Until entry, each selected vertex other than the current vertex has two or more incident edges in the current graph.
Each vertex removal can decrease the degree of at most one unvisited selected vertex.
If its degree falls to one, the first rule makes it the next vertex.
Removal of the other components cannot change that degree.

Thus each selected vertex has an entry link and an exit link.
At the third contact the exit link has a group of size one.
At entry before the third contact, the second rule implies that the entry link has a group of size one.
[The search proof](ManyPairs/StarGroups.lean) gives the two links and the group of size one.

**Price calculation.** The [list of walks](ManyPairs/StarLaw.lean) has three possible mean edge loads.
Give an edge score two on a group of size one, minus one on a low-frequency edge and zero elsewhere.
The mean load equals two thirds plus one third of the score.
A link cannot have low frequency. The [group count](ManyPairs/Count.lean) leaves two or more units of reserve.

* The sum of all edge scores is at most `−2`.
* At each selected vertex the two links leave room for at most two low-frequency edges.
  One link has score two. Thus the sum of incident scores is nonnegative.
* At constant vertex price `b`, the cost of an edge is `2b`.
  The total score times cost is at most `−4b`.
  [A decrease in a selected price](ManyPairs/StarPrices.lean) cannot increase this sum.
  A unit edge of `x` has a parallel copy in the multigraph. Each copy belongs to a group of size two or more.
  An increase in this edge cost is also safe.

These scores give the bound before metric shortcuts.
The proof uses the same set of low-frequency edges for all prices.

**Comparison with the cut charge.** Use a ring of `k ≥ 5` copies of `K₃,₃`, with left and right sides.
At each interface connect one right vertex to a left vertex of the next block.
Add one free vertex at the interface. Connect it to the other two vertices on each of these sides.
Pay for all six vertices in each block.

Each vertex has degree four. Each paid vertex has at most one free neighbor.
There are `k` groups, `4k` exits and `2k` interior vertices.
Each direct link belongs to a two-edge cut of the paid graph.
Thus `A ≥ 13k > 12k + 4`. The cut charge exceeds its limit.

Each nontrivial cut of the full graph has six or more edges.

* Each split block contributes three or more internal edges.
  Each interface between full blocks on opposite sides contributes three or more edges.
* Suppose the cut splits one block and all other blocks lie on one side. Each free vertex on the other side contributes two or more cut edges.
  Five edges suffice for this count because a quartic cut has even size.
* If the smaller shore lies in one block with `a` left and `b` right vertices, its cut has size `4(a+b)−2ab`.
  This is six or more for `2 ≤ a+b ≤ 6`.
  A shore of free vertices has four cut edges for each vertex.

The example compares the tests. It has a Hamiltonian cycle through the free vertices and a path in each block.

Two neighbors in `F` can require entry at the same time. The proof does not cover that conflict.

### Shared neighbors of classes with zero distances

Let `x` be half-integral and subtour-feasible. Use a partition into two or more nonempty classes.
Write `w(U,V)` for the total weight between distinct classes and set `w(U,U) = 0`.
Write `d(U)` for the weight of the cut of `U`.
Select a set `A` of classes.

* Each class with `d(U) > 2` has no positive edge to a class in `A`.
* For `B ⊆ A`, let `N(B)` contain all classes with a positive edge to a member of `B`.
  Use the set of distinct neighbors. Require

```
|N(B)| ≥ Σ(U in B) (d(U) + 2)     for each B ⊆ A.
```

**Conclusion.** [One list of tours](ManyPairs/ClassHall.lean) works for all the prices below.
Select `b ≥ 0`. Each class outside `A` has price `b`. Each selected class has a price in `[0,b]`.
A class with more than one city must have price zero.

Use a symmetric metric with zero distances in each class.
On the support of `x`, the cost must equal the sum of the two class prices.
Then the mean tour cost `C` satisfies

```
3 C + 4b ≤ 4 c·x.
```

A class with four edges in `2x` needs four different neighbors.
A class with six edges needs five. Two such classes can have the same neighbor.
There is no limit on the number of shared neighbors in the full graph.
The [initial search](Complementary.md#a-search-that-delays-entry-to-selected-cities) requires at most one selected neighbor per city.

**How to remove the conflicts.** The degree `d(U)` is an integer because the cut in `2x` is even.
Apply Hall's theorem to `d(U)+2` copies of each selected class.
Give these copies distinct neighbors across all selected classes.

At `U`, allow one half-edge to each of these neighbors and none to the other classes.
Here a half-edge means one edge copy in `2x`.
The number of copies above these limits is

```
2 d(U) − (d(U)+2) = d(U)−2.
```

If an edge is above its limit, select it as the first arm of a split.
The [second neighbor](MetricSplit.lean) can lie outside all tight shores that contain the first neighbor and omit the center.
Select a largest such shore if one exists.
The union with each other such shore is tight by submodularity.
If all neighbors were in this shore, its cut weight would be above two.
If there is no such shore, select a second copy from the incident edges.

[One split](FixedLift/Contract.lean) removes one copy of both arms and adds an edge between their other ends if these ends differ.
Each cut that decreases loses two copies. By parity it had two or more spare copies.
The triangle inequality protects all metric objectives.

Each split at a selected class with a limit violation removes one or more copies above the limits.
Its degree drops by one in the units of `x`.
The other selected rows do not change because the center has no edge to them.

The procedure stops with degree two at each class and all limits satisfied.
Each class has at most one edge copy to a selected class.
Apply the [search at the third contact](ManyPairs/ClassTours.lean).
The [quotient metric](ManyPairs/Quotient.lean) preserves the sum of prices and bounds the initial distances from above.
Expansion in each class costs zero.

**Other denominators.** The [split theorem](FixedLift/Contract.lean) also applies to a nonnegative symmetric table with zero diagonal and cut weights of two or more.
Use a denominator `k > 0` with even integer cut sizes after multiplication by `k`.
Keep the same separation condition at vertices of degree above two.
For integer limits `m(U,V) ≥ 0` on the selected rows, require

```
2 Σ_V max(0, k w(U,V) − m(U,V)) ≤ k (d(U) − 2).
```

One subtour point on the same grid meets all the limits. No symmetric metric cost increases.
The tour conclusion uses denominator two.

#### An infinite family with shared neighbors and a strict tour gap

This is a written example. Give the specified pairs price zero. Give all other cities price one.
Use shortest paths for the sums of endpoint prices.
Each support edge has its specified cost because the prices on the path are nonnegative.
The half point is optimal by the degree equations.

**Graph.** Start with the Petersen graph and double its five spokes.
This quartic multigraph has minimum cut four. A split of each of the two cycles contributes four edges or more.
A split of only one cycle also cuts a double spoke. The cut between the cycles has ten edges.

Replace each vertex by `K₃,₄` with one external edge at each vertex on the larger side.
This gives the [Meredith graph](Complementary.md#two-small-cores).
In one block replace one vertex on the smaller side by the graph below.

For each replacement delete one vertex from each of two quartic graphs.
Connect the four ends of one graph to the four ends of the other by a bijection.
Minimum cut four persists. A cut that splits only one part is a cut of that initial graph.

If the cut splits each part, each part contributes two or more internal edges.
To see this, put the deleted vertex on each side in turn.
The two cut sizes total eight or more. Only four terms touch the deleted vertex.

**New part.** Fix `k ≥ 1` and `n = 10k+4`.
Use vertices `Lⱼ,Rⱼ` with indices modulo `n`. Connect `Lⱼ` to `Rⱼ,Rⱼ₊₁,Rⱼ₊₂,Rⱼ₊₃`.

The shifts zero and one give a Hamiltonian cycle. The shifts two and three give a second Hamiltonian cycle with no edges of the first cycle.
Thus the minimum cut is four. Delete `R₀` for the replacement.

For each `i = 4+10j` with `0 ≤ j < k`, select two classes

```
{Lᵢ, Rᵢ}      {Lᵢ₊₃, Rᵢ₊₄}.
```

All other classes are singletons. Each selected class has six distinct neighbors and degree three in `w`.
No edge joins selected classes.

For the two classes at one index, the neighbor sets intersect only at `Rᵢ₊₃`.
The neighbor sets for different indices are disjoint.
Thus each class can have five distinct neighbors in the assignment.
The Hall theorem above applies even with arbitrarily many conflicts in the initial search.

**Strict gap.** Write `s` for the number of paid vertices.
The subtour optimum is `2s`.
A tour of this cost would expand along shortest paths to a closed spanning walk with degree two at each paid vertex.

In each unchanged block the four vertices of the larger side have degree sum eight.
The three other vertices use six incidences. Thus two external traversals remain.

In the changed block the two remaining vertices on the smaller side use four incidences.
The cut of the new part needs two or more traversals. The exterior cut also needs two or more.
Thus each cut has two.

Contraction of the ten blocks gives a connected spanning multigraph of degree two on the Petersen graph.
Parallel copies cannot occur in such a cycle on ten vertices.
This contradicts the [Petersen obstruction](PetersenObstruction.lean).
The degree sum on the paid vertices is even. Thus each tour costs `2s+2` or more.

### Connected price levels

**Theorem.** Let `x` be a half-integral subtour point on two or more cities.
Give each city a level. Select some undirected edges of the support as active edges.
At each level, the active edges must connect all cities at or below that level.
Use only those cities for this test.

[One list of tours](TerminalSearch/TierTours.lean) works for all the choices below.
Assign one nonnegative price `p` to each level. For adjacent levels require `p(next) ≥ 2 p(previous)`.
Use a symmetric metric. For each support edge `uv`, require

| Edge | Cost |
| --- | --- |
| Active | `max(p(u),p(v))` |
| Other | `p(u)+p(v)` or more |

Write `b` for the lowest price and `C` for the mean tour cost. Then

```
3 C + 2b ≤ 4 c·x.
```

There is no bound on the number of levels. The graph of `2x` can have parallel edges and proper minimum cuts.
Use fixed levels and a fixed set of active edges for each list.

**Two prices.** [The lowest level](TerminalSearch/TwoPrices.lean) can contain a nonempty set of any size.
The edges of price `b` must connect this set. Other edges in this set can have cost `2b` or more.
Each edge that touches the exterior has the same price `B ≥ 2b`.
Arbitrarily many cities can have no edge of price `b`.

For example, give the vertices of an independent set price zero and all others price one.
Use the sums of these endpoint prices as edge costs.
If the edges at the independent set connect all their endpoints, give those endpoints level price one.
Give all other cities level price two. The edges of cost one and all edges at the higher level are active.

The independent set can have arbitrarily many shared neighbors.
The graph on the paid vertices can have many components or small cuts.

**A stronger total price test.** Require `p(u) ≤ p(v)` when the level of `u` is at or below that of `v`.
On active edges require `c(uv) ≤ max(p(u),p(v))`.
Use a symmetric table `D` on the support.

| Edge | `D(uv)` |
| --- | --- |
| Active at one level | Price of this level |
| Active between different levels | Lower price plus half the higher price |
| Other | Sum of the two prices |

Then [the same search](TerminalSearch/TierTours.lean) gives

```
3 C + 2b ≤ 2 c·x + 2 D·x.
```

Thus `D·x ≤ c·x + b` suffices for four thirds. This permits prices less than a factor of two apart.
The first statement uses `D ≤ c` on the support.

**Proof.** Use the multigraph of `2x`. Select a root at the lowest level.
Delete the other vertices one level at a time. Start with the highest level.
At the last level keep only the root.

* Let `Q` be the current active edges and `T` the edges left after removal of the level `W`.
  Each component in `W` has a link to a lower level or the root.
  Use the [terminal search](TerminalSearch/Tier.lean) on these components.
  The [search invariant](TerminalSearch/Budget.lean) puts each high-frequency edge in `Q ∖ T`.
  This prevents a second charge at a different level.
* Write `A` for the high-frequency edges at this step and `R ⊆ A` for the mandatory links.
  Let `d(v)` count the active edges from `v` to vertices at or below its level.
  Let `j` count the new components and `e` the edges of `Q` that leave `W`.
  The terminal allowance is at most `e/2`.
  The remaining vertices stay connected. Thus `j ≤ |W|`.
  The [two counts](TerminalSearch/TierStep.lean) give

```
|A| + 2|R| + |Q ∖ T| ≤ 4j + e/2
2 |Q ∖ T| = e + Σ(v in W) d(v)
2 (|A| + 2|R|) ≤ Σ(v in W) (8 − d(v)).
```

* [Join the steps](TerminalSearch/Tiers.lean). Their edge sets are disjoint, and no vertex receives two marks.
  Use the [pair law](TerminalSearch/RowLaw.lean) on the full graph.
  An edge has frequency two thirds in the union of the high-frequency sets and one third elsewhere.
  Each row hits every marked pair. Add two copies of each missing mandatory link.
  Each level connects to the previous levels. All degrees are even.
* Put `M = 2 c·x`, the sum of the costs of all edge copies.
  Use `w(A)` and `w(R)` for the total costs of the two edge sets for all levels.
  The [frequency identity](TerminalSearch/RowPrice.lean) gives `3 × mean walk cost = M + w(A) + 2 w(R)`.
  Each edge charged at a level costs at most that level's price.
  Thus `w(A) + 2 w(R) ≤ Σ(v ≠ root) (8−d(v))p(v)/2`.
* [Count the two ends of each edge](TerminalSearch/TierPrices.lean).
  For an active edge, use half the price at each end of maximum level.
  Use the full price at all other ends.
  This gives the table `D`. The term for the root is `2b` or more.
  Metric shortcuts give the stated tour bound.

**Substitution.** The [same walks](TerminalSearch/TierRows.lean) also pay the mean vertex charges for the boundary patterns.
A vertex with no high-frequency edge would have mean degree `4/3` and no mandatory link.
Connectivity and parity require degree two or more in each row.
Thus each vertex has a high-frequency edge, as required by the [port bound](ManyPairs/RateMarks.lean).
The exterior can accept a [tree of priced atoms](Prescribed/Tree.lean) with no loss of reserve.

**Limit.** If the cheaper vertices have two or more components, their count can increase the cost of a step.
Arbitrary support costs and arbitrary independent sets remain open.

#### A connected cheap component and a strict gap

This example is a written application of the two-price theorem.
It has arbitrarily many cities with shared free neighbors and arbitrarily many cities without a free neighbor.

Use the Petersen graph with its five spokes doubled.
Replace each vertex with a copy of the shift graph from the [class example](Complementary.md#an-infinite-family-with-shared-neighbors-and-a-strict-tour-gap).
Use the same order `n ≥ 4` for each side. Delete `R₀` from each copy.
Attach the four exterior edges to the four neighbors of the deleted vertex.
The two Hamiltonian cycles and the cut argument in that example give minimum cut four.

Make the `n−1` right vertices of one block free. All other vertices have price one.
Use shortest paths for the sums of endpoint prices.
The edges at the free vertices connect the block because removal of one vertex from a Hamiltonian cycle leaves a path.
Each left vertex there has three or four free neighbors.
No free vertex touches the other blocks.

Write `s` for the number of paid vertices. The half point is optimal with cost `2s` by the degree equations.

A tour at this cost would give a closed spanning walk with degree two at each paid vertex.
In each block the left vertices supply `2n` incidences. The right vertices need `2n−2` or more.
Thus each block has two exterior traversals, because the cut is nonempty and even.

Contraction would give a Hamiltonian cycle on the [Petersen graph](PetersenObstruction.lean).
The degree sum on paid vertices is even. Thus the minimum tour cost is `2s+2` or more.

### Local parity tests on atoms

Let `G` be a loopless quartic graph with four or more vertices.
Each cut with two or more vertices on each side must have six or more edges.
Prescribe rational frequencies `p(e)` for all edges.
Select a subset of the vertices. At each selected vertex, put a mark on one pair of incident edges.
Prescribe the frequency `z(v)` of rows that use **one of the two edges and omit the other**.

An even edge set has even degree at each vertex. It can omit vertices.

**[Local criterion](ManyPairs/SixRates.lean).** Assume

```
1/6 ≤ p(e) ≤ 5/6,      1/3 ≤ z(v) ≤ 2/3.
```

One finite list of even edge sets realizes all frequencies if and only if all tests below hold.

* At each unmarked vertex, test each odd subset `F` of its four edges.
  Sum `1 − p(e)` on `F` and `p(e)` on the other incident edges. The total must be one or more.
* At each marked vertex, test the marked pair and the other pair.
  For each pair `e,f`, apply the triangle inequalities to `p(e), p(f), z(v)`. Their sum must be at most two.

There are eight inequalities for each vertex. No other cut tests are necessary.
All vertices can have marks.

**Proof.** [Necessity](ManyPairs/LocalBounds.lean) follows by a count in each row.
The symmetric difference of an even set and an odd set is nonempty.
At a marked vertex the two pairs have the same parity.
[Split](ManyPairs/LocalLaw.lean) the vertex into two halves and put a new edge of frequency `z(v)` between them.
Even degree on a half gives the triangle test.

The two tests at a split vertex imply the star inequalities.
For an odd subset of the star, one pair has odd intersection and one has even intersection.
The two tests give contributions of `1 − z(v)` and `z(v)` or more.

For sufficiency, give each initial edge weight one and each new edge weight two.
[Each nonempty cut](ManyPairs/LocalCuts.lean) of weight below six is a vertex star or the edges at one half.
For larger cuts use the frequency or its complement on each edge.
The minimum contribution is one sixth for an initial edge and one third for a new edge.
Thus each remaining odd subset inequality holds.
The [cut theorem](ManyPairs/ParityRates.lean) gives a finite list.
Remove the new edges and identify the halves.

**The two symmetric intervals are sharp.** Each example changes only one interval.

* [Edge frequencies](ManyPairs/EdgeSharp.lean). In an octahedron take two disjoint triangles and give their edges frequency one half.
  Give one edge between the triangles frequency `1 − a` and the other five frequency `a`, for rational `0 ≤ a < 1/6`.
  No vertex has a mark. All stars pass. Each use of the first edge requires one more cut edge. This would give `1 − a ≤ 5a`.
* [Pair frequencies](ManyPairs/SeparationSharp.lean). Add three independent vertices to two disjoint triangles.
  In each triangle, vertex `i` of the independent set has edges to the two vertices with different indices.
  Give each edge frequency one half. At each new vertex mark the two edges to the first triangle.
  Use frequencies `1 − a, a, a` for separation, with rational `0 ≤ a < 1/3`.
  All stars pass. The three separation bits have even sum on each row. This would give `1 − a ≤ 2a`.

**[Five choices per edge](ManyPairs/SixPrice.lean).** Put a mark on one pair at each vertex. Set all separation frequencies to two thirds.
The two pair totals at each vertex must each lie between `2/3` and `4/3`.
These bounds suffice because the difference of the two edge frequencies is at most `2/3`.
A pair with total `4/3` supplies an edge in each row.
Its mean count plus the separation frequency is twice its probability of a hit.

[Each vertex](ManyPairs/SixRows.lean) has mean port charge at most one.
Separation gives degree two and zero charge. The other third of the rows has charge at most three.

Select a set `R` of mandatory links. Add two copies of each missing link.
Select pairs that must supply an edge. Set each of their totals to `4/3`.
Each such even set must connect all vertices after the addition of `R`.
The [mean walk cost](TerminalSearch/RowPrice.lean) is then

```
Σ(e outside R) p(e) w(e) + Σ(e in R) (2 − p(e)) w(e).
```

If the mean cost is at most two thirds of the total edge price, the walks meet the four-thirds budget.
The [price theorem](ManyPairs/SixPrice.lean) also includes the vertex charges for substitution.

For these fixed choices, five values `1,2,3,4,5` in sixths suffice for the minimum cost with rational rates.
[One threshold](ManyPairs/SixRound.lean) gives a list of such assignments with the initial edge means.
Each assignment keeps the pair bounds and the two endpoint equalities.
One assignment costs no more than the initial one, even with signed prices.
The denominator six applies to the edge frequencies. The list can have more than six rows.

For a direct calculation, use one node for each edge. Join nodes for each pair.
All nodes have degree two. Thus the components are cycles.

Select the first value on each cycle. At each subsequent node, keep the minimum cost for each value. Use only compatible transitions from the previous node.
Test the last pair with the first value. Use the minimum of the five results.
This takes linearly many arithmetic operations for fixed pairs, required hits and mandatory links.

**Limit.** The vertex tests settle parity. They do not select the pairs and links that guarantee connectivity at the four-thirds cost bound.

### Balance degrees by cycle exchanges

**[Fixed edge counts](ManyPairs/ExchangeRows.lean).** Start with a finite list of even edge sets in a loopless graph.
Parallel edges and arbitrary degrees are permitted. Each row is one edge set.
A list of the same length with the same count for each edge has this property.

> If a vertex has degree zero in one row, each row has degree at most two there.

Thus each vertex of mean degree two or more occurs in all rows.
A vertex of mean degree two has degree two in each row.
There is no cut condition.

**Relation to a theorem of 2015.** The conclusion for even rows also follows from [Erzurumluoğlu and Rodger, Theorem 1](https://doi.org/10.1155/2015/201427).
For a list of length `k > 0`, use a color for each row.
For each edge with `m` uses, add a different vertex. Put `m` copies on each half of the edge.
On each half, use the `m` different colors of the rows that contain the edge.

The initial coloring is even and balanced on each bundle of parallel edges.
The theorem gives an even, balanced coloring with color degrees at each vertex that differ by at most two.
As `m ≤ k`, each bundle contains at most one edge of each color.
Parity at the new vertex gives the same colors on the two halves.
Remove the new vertex to get the prescribed use count on each initial edge.

**Proof.** [Minimize](ManyPairs/RowMinimum.lean) the sum of the counts of vertices of degree zero in the rows.
Keep all edge counts fixed.
Let `t` have degree zero in row `X` and degree above two in row `Y`.
The symmetric difference `D` of these rows is even. Exchange the colors on an even subset of `D`.

At a different vertex the count can increase only if both rows use edges there and their local edge sets are disjoint.
At each such vertex [select two edges](ManyPairs/ExchangeStar.lean), one from each row.
The exchange must use zero or two of the selected edges.
Thus each row keeps one selected edge at this vertex.

[Split](ManyPairs/LiftEven.lean) each selected pair at a new vertex.
All degrees in `D` remain even. Select a [circuit](ManyPairs/ExchangeCycle.lean) through an edge at `t`.
It uses two edges at `t` and respects all selected pairs.
After the exchange rows `X` and `Y` contain `t`. The sum decreases, a contradiction.

**[Minimum charge](ManyPairs/PortMinimum.lean).** Assume maximum degree four.
Let `d` be the mean degree at one vertex.
The charges at degrees zero, two and four are three, zero and two.
The larger of the two linear bounds gives the minimum mean charge.

```
max(3 − 3d/2, d − 2).
```

One list gives the minimum at all vertices. The mean charge is at most one if and only if `4/3 ≤ d ≤ 3`.

**[Prescribed pairs](ManyPairs/CoverMarks.lean).** At each selected vertex, mark one pair.
Split each such vertex and add a link between the two halves.
Include the link if and only if the row uses one edge of the pair.
Balance the list on this graph and project back.

The separation count of each marked pair stays fixed. The degrees at unmarked vertices differ by at most two.

**[Coverage on an atom](ManyPairs/LocalCover.lean).** Use the frequency intervals and local parity tests of the preceding section.
Each row must hit each marked pair `{e,f}`. Set `z = 2 − p(e) − p(f)`.
Let `d(v)` be the sum of the incident edge frequencies.

Set a maximum mean charge of one at each vertex. Select a set of vertices for coverage in all rows.

Two more tests are necessary and sufficient.

* `4/3 ≤ d(v) ≤ 3` at each vertex.
* `d(v) ≥ 2` at each vertex selected for coverage.

At a marked vertex the pair supplies a hit in each row. Thus the degrees there are two or four.
A multiplier can be necessary for the initial list of rational frequencies. The exchanges keep its length.

On a quartic graph a triple has a hit if the row includes one or more of its three edges.
For even rows this is equivalent to coverage of the vertex.
Thus the same test permits a choice of a pair, a triple or the full star at each vertex.

**Relation to matching theory.** Without a fixed list length, the [capacitated b-matching inequalities](https://arxiv.org/pdf/math/0607088#page=1) give a second explanation.
For a vertex of mean degree `d`, use degree target `b = 2` for `d ≤ 2` and `b = 4` for `d > 2`.

Add a triangle with the vertex and two private vertices of degree target one.
The two incident triangle edges have value `a = (b − d)/2`. The third has value `1 − a`.
Give each edge unit capacity.

With equality at all degree constraints, the blossom test sums edge values on a cut.
Use the complements of the selected terms.
The sum must be one or more when the selected count plus the degree target on the side is odd.

If a triangle contributes less than one, its selected count has the parity of the number of private vertices on that side.
Equal values on the cut give an even count. Complementary values give an odd count.
Thus a violation would give an odd subset violation on the initial graph.
A decomposition into integer solutions gives the two adjacent even degrees. This argument gives no guarantee of the same list length.

**Limit.** Coverage permits disconnected rows. The exchanges can change the components of a row.

### One tree law for all cuts

Let `x` be a half-integral subtour point on `n ≥ 2` cities.
For a spanning tree `T`, let `b(T,S)` count its edges across the cut of `S`.
Set `R(k) = k + (k mod 2)`. This is the smallest even integer `≥ k`.

[The theorem `half_rounded`](TreeParity.lean) gives a distribution on spanning trees of the support of `x`.
For each set `S` the distribution satisfies

```
E[R(b(T,S))] ≤ (4/3 − 2/(3n)) x(δ(S)).
```

This bounds the minimum count that parity requires on each cut.
One correction must give even degrees at all vertices.
The [five-vertex wheel](ProofAttempts.md#why-cut-bounds-can-fail-to-pay-for-a-join) shows the difference on an interior graph.

**Count on four edges.** Let the edges of a graph split into two spanning trees.
Give each ordered partition `(T,U)` equal mass. On each cut `C` of size four,
[`four_split`](CutExchange.lean) gives a probability `≥ 1/3` that each tree has two edges of the cut.
The complement of each tree in the distribution must also be a tree.

The proof uses [signed exchanges](TreeSigns.lean). Give all cut edges the same direction across the cut.
For `i ∈ T` and `j ∈ U`, follow the path in `T` between the ends of `j` in its direction.
Record `+1` or `−1` for a traversal of `i` with or against its orientation. Use zero if the path does not include `i`.
Multiply this sign by the sign with the trees and edges interchanged.

Each row and each column has sum one by expansion of the tree cuts.
A nonzero product permits the exchange of `i,j`. Its sign stays the same on reversal.

* If `T` takes one edge of `C`, the products with the two indices in `C` sum to one.
  The signed sum of exchanges to the two-edge class is `3 − 1 = 2`.
* If each tree takes two cut edges, each path across the cut uses one of them.
  The products on the cut are nonnegative. The signed sum back to the one-edge class is at most two.

Thus the size of the two-edge class is no less than the size of the one-edge class.
The three-edge class has the size of the one-edge class by symmetry.
On a cut between two pairs in `K₄`, each class has four partitions.

**Application to the subtour point.** Split the `2n` edge copies of `2x` into `n` pairs.
Reserve one pair with probability `1/n` per pair. [The other edges split into two trees](TreeParity.lean).
Give each ordered partition equal mass. Use the first tree.

If the initial cut has size `d ≥ 4` and loses `h` edges to the reserve, then

```
3 E[R(b(T,S)) | reserved pair] ≤ 2 max(3,d−h) ≤ 2d−h.
```

If four cut edges remain, use the count above.
For other sizes, add the two rounded counts and use symmetry, as in [`rounded_mean`](CutExchange.lean).
Then `E[h] = d/n` and `x(δ(S)) = d/2`. This gives the stated factor.

The [tree distribution with two reserved edges](ProofAttempts.md#why-equal-mass-on-tree-partitions-can-cost-too-much) can fail on a full quartic graph before shortcuts.
The problem is the correlation of the corrections across nested cuts.

For a [different law](AdaptivePrices.md), select a tree off a fixed root and add two root edges.
The [fixed price theorem](AdaptivePrices.lean) permits arbitrary subtour marginals.
At half marginals the [affine price theorem](CutReflection.lean) permits each tight cut to use all edge indicators.
The [quadratic obstruction](QuadraticCut.lean) separates this result from the full cost of parity correction.
A [written joint packing](AdaptivePrices.md#shared-capacities-on-a-chain) exceeds the full budget for this law.
On the same class of cycle-cut points, a [different law](SixTreeLaw.lean) has uniform root pairs and pays for the six joins exactly.

### Each sign of the pair price is necessary

Write `Bᵢ = 2 − 3δᵢ`. A [price vector](PriceEnvelope.lean) passes the two tests if and only if it has this upper bound.

```text
z ≤ a Bᵢ − b Bₖ,    a,b ≥ 0,    i,k distinct in {1,2,3}.
```

The local operation on two parallel edges gives the exact expression on the right.
Put exterior ports zero and `i` at one vertex. Put port `k` and the remaining port at the other vertex.
Give each internal edge price `a/2`. The net repair price is `a Bᵢ`.

Use the first internal edge at the two vertices. Compare its color with port zero at one end and port `k` at the other.
The price is `2b` for equal colors and `−b` for different colors.

If the exterior colors agree, the minimum sum is `−2b`. For different colors it is `b`.
Thus the minimum gives the term `−b Bₖ`.
This calculation uses internal connectivity on the shore.

**A single positive term fails on a simple graph.** Use the complete graph with five vertices and zero edge prices.
Pair the neighbors of the root in the order `01 | 23`.
At each neighbor, compare the edge to the root with the edge to its partner.
Use the comparison price above with `b = 1`.

In root states two and three, each pair has different root colors.
One endpoint costs two and the other costs minus one.
Thus the total cost is two in each of these states.
A nonnegative multiple of one `Bᵢ` can be positive in only one split state.

### A pair bound that needs degree zero or four

Use the square of a cycle of order seven.
This simple four-regular graph has six or more edges on each proper cut.
In fact the smaller side has two or three vertices, with at most one or three internal edges.
The edges of step one give a Hamiltonian cycle.

At vertex `i`, compare the edge one step back with the edge two steps forward.
Let `L` count the unequal pairs. Let `M` count vertices with four equal colors.
For each even coloring, the [seven-vertex inequality](SevenPair.lean) gives

```text
L + 3M ≥ 5.
```

The proof writes the colors on edges of step two as seven bits.
Parity leaves one common bit for the other colors.
A simultaneous color reversal absorbs this bit. Lean checks the inequality for all 128 words.

If each separation probability is at most `2/3`, the mean of `L` is at most `14/3`.
Thus the mean of `M` is `1/9` or more. Two complementary 2-factors always have `M = 0`.

The same example applies directly to the price test.
Use zero edge prices and give each nonroot vertex the price `3δ − 2` for its selected pair.
Without monochrome stars the total price on all vertices, with the root included, is `3L − 14 ≥ 1`.
Select one response for each split at the root. The three root prices sum to zero.
The sum of the nonroot prices is three or more.

Thus the first test fails for 2-factors even without repair costs.

## A cut with four edges

A port is the end of a cut edge on one shore. Different ports can have the same endpoint.
Label the four edges in the same order on the two shores. Keep the first edge red.
Choose one of the other three edges as its red partner. The two remaining edges are blue.

For choice `i`, the internal red degree is odd at the two red ports, counted with multiplicity.
The same condition holds for blue at the two blue ports.
After repair, each color must connect all vertices of the shore.

Let `B` be the internal edges that can pay for repairs.
For nonnegative internal prices `w`, let `fᵢ(w)` be the minimum repair price for choice `i`.
The [shore condition](FourPort.lean) requires the correct parity on all edges together and

```
2(f₁(w) + f₂(w) + f₃(w)) ≤ w(B)    for every w ≥ 0.
```

The [distribution theorem](FourDistribution.lean) gives a single mixture of response triples.
Select a triple and then select one of its three entries uniformly.
Each edge in `B` has repair probability at most one sixth. All other edges have zero repair probability.

### Join the shores

Suppose that the two shores satisfy this condition. Use the same partner on both sides.
The [four-edge construction](PortJunction.lean) gives even degrees and connects each color.
All four cut edges keep their full repair allowance.
The proof permits internal vertices of red degree zero or four.

Let `U` contain the four cut edges and all internal edges outside the two sets of allowed repairs.
One [distribution of tours](JunctionTour.lean) satisfies

```
mean tour cost + c(U)/6 ≤ (4/3) c·x,    x(e) = 1/2 per edge copy.
```

The bound holds for all symmetric metrics on the same graph.
On a loopless 4-regular graph with minimum cut four, the point `x` is subtour feasible.

The [reserve bound](RootBudget.lean) also applies to arbitrary distributions of complementary colors.
The probability that a cut has just one color is at most the sum of its repair probabilities.
For a root of degree four, these are the cases of red degree zero and four.
If all incident edges have zero repair probability, every row of positive mass has red degree two there.

### Two parallel pairs

Suppose the ports on one shore occur in two pairs at terminals `a` and `b`.
In one assignment both red ports are at `a`. In the other two, each terminal has one red port.
The [equivalent test](PortPair.lean) for a [piece with two terminals](TwoPort.lean) is

```
2(f_even(w) + 2 f_odd(w)) ≤ w(B).
```

Only one parity bit must agree for two such shores.
An [extension](PortExtend.lean) can attach a piece to two ports of a general shore.
The two new edges have different colors in the two odd assignments. In the even assignment one repair uses the cheaper edge.
This pays at most one sixth of their total price on average.
A [series of pieces](PortSeries.lean) starts with one vertex and can have any finite length.

### The repair allowance for red degree zero or four

A fourth mode gives all four cut edges to one color. Call that color red.
An exchange of colors gives red degree zero at the contracted root.
Let `t` be the probability of this mode.
Let `x₁,x₂,x₃` be the probabilities of the three assignments with red degree two.
The two shores must agree on these four probabilities. Their sum is one.

The [price condition](PortTrace.lean) permits the following states in the fourth mode.

- Blue connects each shore internally after repairs.
- Red can connect a shore internally. It can also have two components with two ports each.
  In the second case the components specify a partition of the four ports.

Use the conditional probabilities of the three red partitions in this mode.
For each partition, the sum of its two probabilities must be at most one.
The [mass test](PortSplitMass.lean) then supplies pairs with no common partition.
All four red edges [connect the two shores](TraceConnect.lean).
One cut edge suffices for the blue repair.

For each vector of nonnegative prices, each shore must meet its internal budget.
The mean price uses the probabilities of the modes and conditional probabilities of the partitions.
States of zero probability require no witness.
The [selection proof](TraceChoice.lean) and the [joint price bound](TracePrice.lean) use the cheapest cut edge for the blue repair.

Select four nonnegative allowances `κᵢ` with sum `t`.
A [signed fee](MarkedColor.lean) fixes the probability of the fourth mode in a [single distribution](TraceTour.lean).
The [reserve inequality](RootBudget.lean) gives [equality on each cut edge](TraceExact.lean).
Its repair probability is exactly `κᵢ`.
The tour bound above has the additional term `Σᵢ κᵢ c(eᵢ)` on the right.

With equal allowances each cut edge uses `t/4`. Thus `t ≤ 2/3` suffices for the cut budget.
This condition alone does not supply the internal price bounds.

For two parallel pairs, [each piece](TracePair.lean) can give part or all of its even probability to the fourth mode.
Thus [each value](PairedReserve.lean) from zero through one third is possible.
For example, at one third each cut edge can use one twelfth. Its remaining allowance is one twelfth.
The bound is sharp for the total repair use at a prescribed probability.
No maximum over all possible distributions is asserted.

### Induction on two-edge cuts

A [regular shore](ShoreCuts.lean) has four ports and no loops.
Count the ports in the degrees and in cuts to the exterior.
Each vertex has degree four. Each nonempty vertex set has a cut of size four or more.

All internal edges can supply repairs. Their total price is `W`.
Let `N` be the minimum repair price when all ports are blue.
Each color must connect the shore internally after repairs.
The minimum prices with two ports of each color are `f₁,f₂,f₃`.

The [induction](LinkInduction.lean) uses two inequalities for each nonnegative price function.

```
2(f₁ + f₂ + f₃)                  ≤ W
2(N + 2 median(f₁,f₂,f₃))       ≤ W
```

The [second condition](LinkCore.lean) uses a choice of modes.
For each choice of two modes, one of them must satisfy `2(N + 2 fᵢ) ≤ W`.
The maximum of the three pair minima is the median.
The conditions include the degree parity of the full edge set.

A [cut with two internal edges](LinkCut.lean) separates the four ports into two pairs.
The two new ends of the cut on each side supply the other two ports of a [smaller regular shore](LinkChildren.lean).
The [same price conditions](LinkCarries.lean) hold for each [port order](LinkRelabel.lean) and [edge order](SideEdges.lean).

The [composition proof](LinkPrice.lean) has two parts.

- For the first inequality, use the second condition on the left and the first on the right.
  A transverse mode gives the two new ports different colors.
  Select one transverse mode on the left. Use it with each transverse mode on the right.
  The two combinations give the transverse modes of the full shore.
  In the third response, use the one-color case on the left.
- For the second inequality, use the first condition on each side.
  Select a transverse output from the allowed pair of modes.
  Two pairs of transverse modes give this output. Together they use each transverse mode of each side.
  The minimum price of these two pairs is at most half their total.

A [transverse response](LinkColors.lean) uses no repair on the cut.
Each sum contains one response with a single color on the cut.
Its repair costs at most half the sum of the two edge prices.

The induction applies to all internal cuts of size two, with or without parallel edges.
A shore with one vertex satisfies the two conditions.
In each larger shore with no such cut the four port endpoints are distinct.

### Conditional bound for half-integral points

Let `n ≥ 2`. Suppose the two conditions hold on each regular shore with these properties.

- The number of vertices is less than `n`.
- The four port endpoints are distinct.
- Each nonconstant internal cut has three or more edges.

For each half-integral subtour point `x` on `n` vertices, [one distribution of tours](StarHalf.lean) then satisfies

```
mean tour cost ≤ (4/3 − 2/(3n)) c·x
```

for all symmetric metrics `c`. The point `x` can determine the distribution.

Represent `2x` by a loopless four-regular multigraph of minimum cut four.
Select a minimum cut. The [repair price](JoinPrice.lean) is at most one sixth of the total price of the other edges.
Each edge has two endpoints. Thus the mean incident price at a vertex is `2/n` of the total.
For each price function, select a vertex of maximum incident price and use its cut.
The price theorem gives a common repair budget of `(n−2)/(6n)` for each edge.
The tour bound follows from the two complementary colors.

The two inequalities remain open for general shores with minimum internal cut three.
The theorem does not establish four thirds for all half-integral points.

### One inequality on a larger shore

The [second reduction](CapHalf.lean) uses only the first price inequality.
It suffices to prove this inequality on regular shores with these properties.

- The shore has at most `n + 2` vertices.
- All four port endpoints are distinct.
- Each nonconstant internal cut has three or more edges.

In fact, only [shores with a specified triangle](CapTest.lean) are necessary.
Start with the multigraph for `2x`. Select an edge `e` and remove one endpoint.
Keep `e` as the first port of the remaining shore.
Add a triangle. Join each of the three other ports to a different triangle vertex.
Give each triangle vertex one new port.
The [cut proof](CapGraph.lean) gives the three properties above.
For example, a cut that keeps the triangle together can lose only the first port from its initial outlet.

Set the three triangle prices to zero. Each new spoke has the price of the edge that it replaces.
Of the three assignments with two ports of each color, select one of minimum repair price.
[Contract the triangle](CapProject.lean) to the removed vertex and put `e` in the red set.
The two odd red endpoints cancel. Each color stays connected after repairs.

For each nonnegative edge price function `w`, let `W` be its total.
The [price bound](CapMarked.lean) for the repair set `H` is

```
6 w(H) + w(e) ≤ W.
```

The graph has `2n` edges. An edge of maximum price saves a fraction `1/(2n)` or more of the repair allowance.
One tour distribution then satisfies

```
mean tour cost ≤ (4/3 − 1/(6n)) c·x
```

for all symmetric metrics `c`.
The saving is smaller than in the two-inequality theorem.
The first inequality remains open even with the specified triangle.

### Recursive substitution

Use a connected bridgeless cubic multigraph without loops. Replace each vertex by a triangle.
Select one core edge and leave its two ports open.
Each other core edge can carry a different piece with two terminals.
Connect its terminals to the two corresponding triangle ports.

The [result is another piece](TrianglePorts.lean). The construction permits arbitrary finite depth.
It preserves the unused repair edges of each child.
On each triangle at the selected edge, the side opposite its port also needs no repair.

The proof uses the difference between the two response prices as a [signed fee](PortSigned.lean).
The fee can be negative. The [core bound](OpenPairPrice.lean) charges the root for separate access to its ports only in the even mode.
The [substitution proof](AssemblyPiece.lean) adds each child's odd price and pays the difference only in its even mode.
The [parity proof](AssemblyParity.lean) cancels the internal ports.
The [connection proof](AssemblyJoin.lean) uses the internal paths of each color.

The construction of such responses on an arbitrary shore remains open.
The cut theorem assumes the price bounds on each side. It does not derive them from edge connectivity alone.

## A fixed pair and twelve tours

Use a red and a blue 2-factor that partition the edges.
Let `r` count the components of `S ∪ (E ∖ P)`.
For `r ≥ 2`, each component cut uses only blue edges in `P`.
For a minimum cut size of twelve on these components,

```
12r ≤ 2 |P ∖ S|,     6(r − 1) ≤ |P ∖ S|.
```

The second inequality also holds for one component.
Exchange the colors and add to obtain `6 f(S,P) ≤ |P|`.
The [connector theorem](AvoidedConnectors.lean) has no degree condition for this count.

The [partition proof](AvoidedRank.lean) permits a vertex charge for each color.
For a color, assign nonnegative integer charges with sum at most twelve.
Each shore with no cut edge of this color must have cut size plus shore charge of twelve or more.
Only nonempty proper shores enter the test.

The total charge is at most twelve. This permits the subtraction of one component.
For example, a maximum of six components and minimum cut size ten suffice for that color.
Assign two units to one vertex of each component of that color.

Use [integral repairs](RepairTours.lean) on six copies of each color.
The inequality for each `P` permits one repair on each edge across the twelve states.
Each edge has six initial uses and at most two more uses.
Thus the [twelve tours](QuarticWide.lean) have mean cost at most four thirds of the subtour value for all metrics.
Repetitions are permitted.

The [factor construction](QuarticFactors.lean) supplies the pair in a 4-regular, 4-edge-connected graph.
Each shore of a cut that misses a factor contains a cycle.
Thus a minimum width of twelve between shores that contain cycles suffices.
The [unequal square theorem](MatchingInterval.lean) has a different cost for turns in each circle.

**Limit for a fixed pair.** Use the Cartesian product of cycles of lengths seven and five.
Use the seven rows of length five as red cycles and the five columns of length seven as blue cycles.
Each nontrivial cut that misses a color has size ten or more.

Set `P` to be the 35 column edges. The red graph has seven components and the blue graph becomes connected with the free row edges.
Thus `6 f(S,P) = 36 > 35`.
This count applies only to the specified pair. Even cut sizes make twelve the next possible width.

## Fixed tours with a repair allowance

Let `G` be a loopless quartic multigraph with minimum cut size four.
Its subtour point assigns one half to each edge copy.
Write `H` for the cost of this point for a symmetric metric.
The comparison applies even if the point is suboptimal.

**All prices on a class of atoms.**
Consider cuts with two or more vertices on each side. Each such cut must have six or more edges.
Count each connected shore that contains a cycle and has a cut of size below twelve.
If no three such shores are mutually disjoint, [twelve fixed tours](GirthPrice/Packing.lean) have mean cost at most `4H/3` for all metrics.
Only disjoint shores count toward this limit.

**Short cycles and arbitrary four-edge cuts.**
Select a connected spanning edge set `S`.
Let `B` meet each cycle of length less than `k`. Two parallel edges constitute a cycle of length two.
Take integers `q ≥ 6` and `r ≥ 0` with `q + 1 + 2r ≤ k`.
For `n` vertices, set

```text
M = q − 1 + 3^r
L = |B| + floor((n − |B|) / M)
d = max(0, (2q − 4)L − 2q).
```

The [same list of 2q tours](GirthPrice/Packing.lean) works for all metrics.
If the edges of `S` cost at most `t`, its mean cost is at most

```text
(1 + 2/q) H + d t/q.
```

Thus `3dt ≤ (q − 6)H` gives four thirds.
Prices can be zero. The price limit applies only to edges of `S`.

For example, for girth sixteen or more, use `B = ∅`, `q = 7` and `r = 4`.
Then `M = 87` and `d ≤ 10n/87`.
Fourteen tours suffice if each edge of `S` costs at most `2.9` times the mean edge cost `H/n`.

### How the cut deficits pay for the tours

**Repair counts.** Use a list of edge sets and an integer repair capacity `b(e) ≥ 0` on each edge.
For an edge set `P`, add `E ∖ P` to each row at zero cost.

A row with `a` components then needs `a − 1` repairs.
Let `R(P)` be the sum of these counts.
Permit repairs above capacity only on `S`.

The [minimum number of repairs above capacity](GirthPrice/Capacity.lean) is `max_P (R(P) − b(P))` if `R(P) ≤ b(P)` for each `P` disjoint from `S`.
If this test fails, no such repair exists.
A connected spanning `S` satisfies that condition automatically.

For sufficiency, add the maximum deficit to the total capacity.
Increase the demand on the full edge set to this total.
This preserves supermodularity. The [capacity interval theorem](CapacityInterval.lean) assigns the extra capacity to `S`.
The [integer repair theorem](RepairPack.lean) then assigns the repairs to rows.
A count of repairs on `P` proves necessity.

**Cut deficits.** [Balance the empty and full rows](GirthPrice/Factors.lean) to obtain complementary even covers.
Each cover has degree two at each vertex.
Use `q` copies of each cover and allow one repair for each edge.
For each cover, each component after the free edges enter is connected and contains a cycle.
Its boundary lies in `P` and uses only edges of the other cover.

Give a part `A` a deficit of `max(0, 2q − |δ(A)|)`.
The [hypothesis](GirthPrice/Bound.lean) limits the sum to `2q + d` for each partition into connected parts with cycles.

For one color, sum the cut sizes and the deficits.
The first `2q` units pay for one component. Each edge enters at most two cuts.
The other color uses a disjoint set of boundary edges.

Together these counts give `R(P) ≤ |P| + d`.
Each repair costs two edge copies.
This gives the stated mean cost.

On the stated atoms, set `q = 6`.
In a partition with two or more parts, at most two deficits are positive.
Each is at most six. Thus `d = 0` suffices.

For one fixed pair of complementary factors, contract the cycles of one color.
The condition of `6(r−1)` edges between `r` parts is the [Tutte–Nash-Williams tree packing theorem](https://arxiv.org/pdf/0911.2809#page=1) for six trees.
Use it for each color. The two sets of available edges are disjoint.
The proof must also select a pair that meets the two conditions.

**Size of a shore.** In the second result, at most `|B|` parts meet `B`.
Each other part with positive deficit has [a minimum of M vertices](GirthPrice/Growth.lean).

The part contains a cycle of length `k` or more. Start with a tree on `q` vertices in it.
At each step include all its neighbors in the part.
The diameter increases by at most two at each step.
An extra internal edge or two edges to the same new vertex would give a cycle shorter than `k`.

An induced tree on `a` vertices has `2a + 2` boundary edges in this graph.
At most `2q − 1` of these edges cross the cut of the part.
Thus the new size is `3a − 2(q − 1)` or more.
After `r` steps this gives `M`.
Disjointness limits the number of positive deficits to `L`.
In a partition with more than one part, each deficit is at most `2q − 4`.

**Limit.** For many disjoint narrow shores, the repair charge can be more than the price allowance.
The argument then gives no guarantee of four thirds. The [bipartite ring](Complementary.md#a-bipartite-ring-with-48-cities) also limits a proof with two factors.

## Split selected cycles before the repairs

Let `G` be a quartic atom. It has no loops and has four or more vertices.
Each cut with two or more vertices on each side has six or more edges.

**Factor selection.** Select a family `P` of edge-disjoint simple cycles. Two cycles can use the same vertex.
A [single red and blue pair of 2-factors](CircuitFactors/Tours.lean) splits each cycle in `P`.
Each cycle contains an edge of each color.

There is also [one list of pairs](CircuitFactors/Switches.lean) with two properties.

* Each pair splits each selected cycle.
* At each visit to a vertex on a selected cycle, the two edges differ in color in `2/3` or more of the rows.

For example, select all cycles of the two factors from a pair with a repair deficit.
Each new factor omits one or more edges of each cycle on this list.
Other cycles can cause a new deficit.

**Four thirds.** Partition the vertices into `r` connected parts.
A part qualifies if its induced graph admits a spanning 2-factor that contains no full cycle of `P`.
Apply the test only if all parts qualify.

If each tested partition has `6(r−1)` or more edges between parts, [twelve fixed tours](CircuitFactors/Tours.lean) suffice.
Their mean cost is at most four thirds of the cost of the half-edge point for each symmetric metric.

For a proof, select the two factors above. If no edge of one color crosses a part, that color gives a 2-factor on the part.
This factor contains no cycle of `P`. Sum the cut sizes, with two counts for each edge between parts.
The [repair bound](GirthPrice/Bound.lean) applies to the two colors.

Write `nⱼ` for the number of parts with cut size `j`. For `r ≥ 2` the test is

```text
3n₆ + 2n₈ + n₁₀ ≤ 6 + Σ(j ≥ 14) (j/2 − 6)nⱼ.
```

Each part has two or more vertices. Each cut size is even.
The right side includes all credit from the larger cuts.
Omission of the sum gives a stronger sufficient condition.

In a counterexample on an atom, there must be a deficient partition **for each choice** of edge-disjoint cycles.
Different choices can give different partitions. The theorem gives no prescribed state at a root.

### How to split the cycles

1. [Complete the family](CircuitFactors/Contacts.lean) to a partition of all edges into circuits.
   Two circuits meet at each vertex.
   Make these circuits the vertices of a contact graph. Each initial vertex becomes an edge between its two circuits.
2. Each cut of the contact graph has three or more edges.
   Split each initial vertex into its two circuit visits and add a connector.
   The [split graph](PairSeparation.lean) has three or more edges in each cut.
   Contraction of the circuits gives the contact graph.
3. Choose [spanning even rows](ManyPairs/ExchangeRows.lean) on the contact graph.
   The frequency of each contact is `2/3`.
   The row balance proof permits all degrees and arbitrary circuit lengths.
4. In each row, change color at the selected contacts along each circuit.
   The number of changes on each circuit is positive and even.
   The [result](CircuitFactors/Lift.lean) has even red degree at each initial vertex.
5. At each selected contact the red degree is two. The other vertices can have red degree zero, two or four.
   [Balance](ManyPairs/CoverMarks.lean) the red set and its complement with a prescribed pair at each selected contact.
   The two rows keep one use of each edge. They keep the two separations at each selected pair.
   The new factors can have more changes.

**Related results.** [Kouider and Sabidussi](https://doi.org/10.1006/jctb.1995.1014) give a sufficient condition for two triangle-free factors.
[Bertram and Horák](https://doi.org/10.1137/S089548019427144X) give an algorithm for this decision.
Their results permit triangles with the same edge.

The selection theorem here permits arbitrary lengths and requires edge-disjoint cycles.
[Jackson and Yoshimoto](https://doi.org/10.1002/jgt.20386) study spanning even subgraphs with restrictions on component sizes.
The contact argument uses one list with specified edge counts.

### The rook graph on nine vertices

**Written example.** Use a three by three board. Two distinct squares are adjacent if they have the same row or column.
The graph is quartic. Its six lines are triangles and contain all edges, once each.
A triangle must lie in a line, since a neighbor of two squares on the same line must be on it.

The graph has no clique of size four. Sets of two, three and four vertices contain at most one, three and five edges, respectively.
The degree sum thus gives six or more edges on each cut with two or more vertices on each side.

The row and column factors have three cycles each. The partition into rows has nine edges between parts.
Six repairs for each of the two necessary connections would use twelve edges. The columns give the same deficit.

Select the six line triangles for `P`. Each part of a tested partition has four or more vertices.
A smaller part has no 2-factor or has a selected triangle.
Thus `r ≤ 2`. The six-edge cut bound suffices for these partitions.
This verifies the cut test after a change of factors.

## Two colors on prescribed cuts

**Selection theorem.** Let `G` be a bipartite quartic multigraph with minimum cut size four.
Select disjoint connected vertex sets. In each set, specify three or more edges of its cut.
One [pair of complementary 2-factors](CircuitFactors/Regions.lean) puts **each color on each specified list**.
An edge can occur on two lists. There is no limit on the number or size of the sets.

At each remaining vertex, one prescribed pair of incident edges can also receive different colors.
This gives one separation if the root is such a vertex. A 2-factor always has degree two there.
The [general splice](MarkedSplice.lean) uses other states and a bound on repairs after deletion of the root.

**Use on a deficient partition.** Start with a partition into two or more connected parts. The partition can come from a repair deficit.
For each part, select three edges of its cut.

Select the pair above. By parity, the cut of each part has two or more edges from each factor.
Each other cut that contains a selected triple also has edges of each color.

A part can have many different internal cycle covers.
For example, use the [three blocks on eighteen vertices](ProofAttempts.md#local-split-frequencies-can-miss-a-partition).
Use the three outgoing links of each block as its triple.
For each color, the rank on the nine links is then zero.
This follows because the internal edges are free and each pair of blocks has a link of that color.

**Twelve tours.** For the same sets and lists, test the partitions into connected parts with these two properties.

* The induced graph on each part has a spanning 2-factor.
* No cut of a part contains a full specified list.

If each such partition into `r` parts has `6(r−1)` or more edges between parts, [twelve fixed tours](CircuitFactors/Regions.lean) suffice.
Their mean cost is at most four thirds of the half-edge value for all symmetric metrics.
The [repair proof](CircuitFactors/Tours.lean) tests parts that have no edge of one color across the cut.
These parts have the two properties above.
A different partition can have a deficit, even after a merge of parts.

**Proof of selection.** In a selected region, two of the three specified edges have interior ends in the same bipartition class.
Connect these ends in the region. The path has even length and can have length zero.
Add the two specified edges to the path. The [parity proof](CircuitFactors/TwoPorts.lean) uses an edge set with the same odd vertices as the path.

At each vertex in the region, mark the incident edges of this set with the two additions.
The number of marks is even. Each vertex occurs in at most one selected region.
[Split a marked pair](BipartiteMarks.lean) at each vertex. Zero or four marks give equal numbers of each color.

Sum the red marks in the region. Their number is one plus the number of path edges, hence odd.
Each red interior edge contributes two. Thus one specified edge is red and the other is blue.

## Ten-edge cuts in bipartite graphs

At width ten, the [pair lemma](TenCutPairs.lean) handles all cuts with eight or more vertices on each side.
Use the [size bounds](TenCutTours.md#which-cuts-count) on smaller cuts.
A [single pair of factors](TenCutColors.lean) puts each color on each such cut with two edges at one vertex.
The [small shore count](TenCutSizes.lean) excludes smaller sides on a missed cut below twelve.

The remaining cuts of size ten have twenty distinct ends and balanced sides.
[Six marks per color](TenCutMarks.lean) suffice if no seven of these shores are pairwise disjoint.
The [twelve tours](TenCutTours.lean) use the same weights for all metrics.
The [two rings](TenCutTours.md#arbitrarily-many-disjoint-cyclic-shores) separate this result from the cyclic shore count and from arbitrary factor selection.

For [laminar large cuts](NestedCutTours.md), the count of six disappears.
The [Hall inequality](TenCutHall.lean) permits a simultaneous choice on all children of a shore.
[Recursion](TenCutTree.lean) gives one pair that meets each large ten-edge cut.
Thus [twelve tours](NestedCutTours.lean) suffice at arbitrary depth.
A [crossing example](NestedCutTours.md#a-legal-choice-that-cannot-extend) forces a bad inner choice from legal outer data.

The [boundary theorem](TenCutBoundaries.md) permits arbitrary crossings when all major cuts have distinct endpoints.
A major cut has size ten and five or more vertices on each side.
Protect the incoming set from the two class choices and from a split into halves on each side.
[The common choice](MatchingCuts/Tours.lean) has 246 or more possibilities.
[Four reserved slots](MatchingCuts/Reservations.lean) at a child suffice for a [simultaneous assignment](MatchingCuts/Slack.lean).
The case with repeated endpoints and arbitrary crossings remains open.

## Six-edge cuts with a common endpoint

Let `G` be an atom. In this section, a six-edge cut is large if each side has four or more vertices.
At a vertex incident to two and only two cut edges, ask for different colors on those edges.

* On a bipartite atom, [one complementary factor pair](CircuitFactors/Six.lean) gives all these splits, even for cuts that cross.
  If three or more cut edges meet, degree two forces each color on the cut.
* On each atom, [one list](CircuitFactors/Six.lean) of `3q` pairs gives all splits at each vertex in `2q` or more rows.
  For each vertex, designate these rows as its good set.
  Different vertices can use different rows. The [eight-vertex example](ProofAttempts.md#three-pair-conditions-on-a-triangle) shows that the fraction `2/3` is sharp.

**Agreement at one vertex.** The [cut lemma](CircuitFactors/Unique.lean) shows that two pairs at a vertex are equal or disjoint.
If their intersection has size one, delete the vertex. Each of the four intersections of sides then has one edge to the deleted vertex.
In the remaining graph, each intersection has a cut of size three or more.
A nonsingleton intersection has a cut of size five or more.

After deletion, the two cuts have four edges each.
By submodularity, opposite intersections have total cut size at most eight.
Thus each opposite pair includes a singleton. Two adjacent singletons give a side before deletion with at most three vertices, a contradiction.

**Twelve tours on bipartite atoms.** Check partitions into `r` connected parts, each with an internal spanning 2-factor.
Keep only partitions where each large six-edge cut between parts is a matching.
The test includes cuts of unions of parts.
If each remaining partition has `6(r−1)` or more edges between parts, [twelve fixed tours](CircuitFactors/Weights.lean) suffice.

To see this, take a partition closed for one color. All edges between parts have the other color.
Thus no large six-edge cut between parts can have two edges at one vertex.
The cut can be a matching. Cuts of size eight or ten can also contribute a deficit.

**A shared allowance on general atoms.** Give each edge `e` a base value `d(e)` and a share `w(e,v)` for each vertex `v`.
Use nonnegative rationals with `d(e) + Σᵥ w(e,v) ≤ 1`. The vertex can be far from the edge.
Use all partitions into connected parts with internal spanning 2-factors.

For a partition, mark each vertex that has two and only two edges in a large six-edge cut between parts.
Let `W` be the set of these vertices. The sufficient test is

```text
Σ over edges e between parts of (d(e) + 3 Σ over v in W of w(e,v)) ≥ 6(r−1).
```

**The factor of three.** In each row, give the edge its base value.
Add three times the share at `v` only in rows missing from the good set for `v`.
These are at most a third of all rows. The average allowance at each edge is at most one.

If the partition is closed for one color in a row, no vertex in `W` can have that row in its good set.
Thus all the shares in the test apply at the same time.
The [weighted rank bound](GirthPrice/Factors.lean) charges the two colors to disjoint edge sets in each row.
The [pooled repair bound](CircuitFactors/Weights.lean) sums the charges before the [integral repair step](CircuitFactors/Average.lean).
Lean uses one positive denominator for the shares.

The result gives `36q` fixed tours with mean cost at most four thirds of the half-edge value for all symmetric metrics.
The result depends on the partition inequalities. A factor pair also has degree two in each color at the root.
This leaves the [other root states](MarkedProfiles.lean) open.

## Disjoint six-edge shores on all atoms

**Selection theorem.** Select disjoint vertex sets in an atom. Each set has six edges to the rest of the graph.
[One pair of complementary 2-factors](CircuitFactors/DisjointSix.lean) puts each color on each of these cuts.

The graph can have odd cycles. The six edges can have twelve distinct endpoints.
There is no limit on the number of sets.

**Tour theorem.** Use partitions into `r` connected parts with an internal spanning 2-factor on each part.
Discard a partition if all six edges of one selected cut run between parts.
This also removes partitions where a union of parts is a selected shore.

If each remaining partition has `6(r−1)` or more edges between parts, [twelve fixed tours](CircuitFactors/DisjointSix.lean) suffice.
Their mean cost is at most four thirds of the half-edge value for all symmetric metrics.
For a closed partition of one color, the other color contains all edges between parts. Thus no discarded partition enters the repair test.

**Interior paths.** Let `A` be a selected shore with four or more vertices.
It has `2|A|−3` internal edges. Each subset `U` of `A` with two or more vertices has at most `2|U|−3` internal edges.
For each vertex `v` of `A`, [two disjoint trees](CircuitFactors/Forests.lean) exist.
One spans `A`. The other spans `A−v`.

Here is the rank count for the trees. Let `R` be the set of free internal edges.
In `A−v`, let these edges give `p` components. Let `j` components have a free edge to `v`.

On a component `C` without such an edge, at most `2|C|−2` edges are free.
With such an edge, apply the internal bound to `C∪{v}`. This gives at most `2|C|−1` free edges, inclusive of edges to `v`.

Thus `|R| ≤ 2(|A|−1)−2p+j`. The two repair ranks are `p−1` and `p−j`.
Their sum is at most `2|A|−3−|R|`. The [repair theorem](RepairPack.lean) allocates the other edges with capacity one.

Select three cut edges. Their interior ends omit a vertex `v`.
In the second tree, two of these ends have the same color in a bipartition.
The [even path](CircuitFactors/Paths.lean) between them can have length zero.
The first tree preserves connectivity after removal of the path.

**Choice before the exterior colors.** A pair is available if such an even path exists.
Each triple contains an available pair.
If each mixed even coloring of the six edges splits an available pair, use the group of all six.

Consider a mixed even coloring that splits none. Its larger color class has size four.
Each pair in this class is available. Add an edge of the other color to see this.
The available pair in that triple must be the specified pair.

Thus [one group of four or six edges](CircuitFactors/Pairs.lean) suffices. Each mixed even coloring on the boundary that splits the group splits an available pair.

**One coloring for all selected regions.** In the exterior graph, divide the boundary of each large region into its group and the rest.
Keep individual vertices elsewhere. Each resulting vertex has even degree.
The [exchange theorem](ManyPairs/ExchangeRows.lean) puts each color at each group of size four or six.
At each group it keeps the parity of the initial coloring.
This permits a [specified split](CircuitFactors/PartitionColors.lean) at a remaining vertex if the prior coloring has that split.

On each large shore, use an available pair with different colors.
Switch colors at each visit along the path between the two cut edges.
The [parity correction](CircuitFactors/Fill.lean) in the connected remainder makes all degrees even in each color.
The total number of red cut edges is even. Thus the correction exists.

The [degree exchange](CircuitFactors/Interiors.lean) keeps the two edges at each path visit in different colors.
Thus the cut pair stays split. Lean uses [parity edge sets](CircuitFactors/HalfPort.lean) for this part of the proof.
A count of the red incidences gives the same conclusion for these sets.

A three-vertex shore has an [internal triangle](CircuitFactors/TriangleShore.lean).
Use the [circuit theorem](CircuitFactors/Switches.lean) for the prior coloring.
[Keep a split visit](CircuitFactors/Preserve.lean) on each triangle. Each factor then has an edge on the cut of the triangle.
On a two-vertex shore, each factor has a cut edge by degree two.

**Limit.** The theorem gives no guarantee on a union of selected regions.
The tour bound uses the remaining partition inequalities. The induction also needs a law at the root.
[Examples at eight and ten edges](ProofAttempts.md#the-even-path-can-disconnect-a-shore) show the limit of the path argument.

### A partition that the cycle test cannot remove

**Written example.** Use three copies `A,B,C` of the complete bipartite graph on two classes of size three.
The two classes in each block are `u₀,u₁,u₂` and `v₀,v₁,v₂`.
Add these nine links. Pair the vertices of the two lists in each row in sequence.

| First list | Second list |
| --- | --- |
| `A.u₀ A.u₁ A.u₂` | `B.u₀ B.u₁ B.u₂` |
| `B.v₀ B.v₁ B.v₂` | `C.u₀ C.u₁ C.v₀` |
| `A.v₀ A.v₁ A.v₂` | `C.u₂ C.v₁ C.v₂` |

Each vertex has one link. No bipartition exists. The links from `B.v` would put vertices of different classes of `C` in the same class.

Each split of a block cuts three or more internal edges.
The count is `3a+3b−2ab` for `a,b` vertices in the two classes. Equality at three isolates one vertex on one side.
For a cut of size six or less, at most two blocks split.

* If two blocks split, each split isolates a vertex and no link crosses.
  The other five vertices of each split block must be on the same side as the full block because of its three links.
  This leaves only two vertices on the other side.
* If one block splits and the other two lie on different sides, their three links cross.
  A split with only three internal cut edges would also put a link to a split block across the cut.
* If the other two lie together, one side is a subset of one block.
  Its cut size is `4(a+b)−2ab`. For three to five vertices this is eight or more.

Thus the graph is an atom. The only six-edge cuts with three or more vertices on each side are the block cuts.
These cuts are matchings.

The partition into three blocks has nine edges between parts. The test needs twelve.

Each block has six Hamiltonian cycles. No two are edge-disjoint.
A spanning 2-factor of a block is a single cycle.
Thus even a prescribed list of edge-disjoint circuits cannot remove all such factors on one block.
The [cycle test](Complementary.md#split-selected-cycles-before-the-repairs) retains this deficient partition for each list.

Select the three block cuts for the new test.

The graph has no triangles. Each part has four or more vertices.
One or two parts always meet the bound. Three parts have total boundary size `3·8 = 24` or more.
Only four parts remain possible.

* Sizes `4,4,5,5` give a total of `8+8+10+10 = 36` or more.
  A five-vertex part with a 2-factor has a five-cycle. A chord would give a triangle.
* For sizes `4,4,4,6`, each four-cycle lies in one block.
  A four-cycle with links needs two links between the same two blocks.
  At one end of each list of links all the vertices are in one class. No internal edge joins two of them.
  Thus each block contains one of the three four-cycles.

With three four-cycles, the six remaining vertices have at most three internal block edges and three links.
Their boundary has size twelve or more. The total is `8+8+8+12 = 36` or more.
Thus the new test gives the twelve tours.
This separates the two partition tests. It gives no positive lower bound on the metric gap.

## Cubic graphs with doubled paths

Replace each vertex of a connected, bridgeless, loopless cubic multigraph by a triangle.
Use a different triangle vertex for each incidence.
Replace each core edge by a path with two copies of each segment.
Use disjoint path interiors. These graphs can have many cuts of size four.

The [Lean representation](InflatedEdges.lean) uses a permutation of the two ends of each edge.
Its orbits are the triangles. A cut constant on each orbit gives a cut of the cubic graph.
[Incidences](CubicDarts.lean) and the [cut count](CubicBlockCuts.lean) give this representation for simple cubic graphs.

A [perfect matching cover](RationalSplitCover.lean) marks each edge with probability one third.
The marked paths are inactive. For each active path put one copy of each segment in each color.
For each inactive path put the two copies in blue. Include a cheaper copy of each segment in the connector set.

At a triangle, there is one inactive port.
One color connects the two active ports directly. The other color connects them through the inactive port.

### Two-edge cuts and a specified core edge

Select one core edge `i` as the root. For each symmetric metric, let `Cᵢ` be the sum of six costs.
These are the three edge costs on each triangle at the ends of `i`.
There is one distribution of tours for this choice of `i`. The bound for each such metric is

```
mean tour cost + Cᵢ / 6 ≤ (4/3) · subtour cost.
```

Thus even the [zero budget](TriangleReserve.lean) on these six edges is possible.
The other edges keep their budgets of one sixth.
The choice of root can change the distribution.

**Charges at the ports.** A port is one end of a core edge.
Use a [matching cover](TriangleFrame.lean).
The [induction](PortInduction.lean) assigns one integer `a(p)` to each port, before the choice of a matching.

- Each charge is zero, one or two. The sum at each core vertex is at most three.
- The two vertices of the root edge have charge zero.
- Select a matching in the cover. Keep the ends of each unmarked edge in one class of a partition.
  For `c` nonempty classes, `4(c − 1)` is a lower bound on the total charge between classes.

If the minimum cut is three, give one unit to each port away from the two root vertices.
Each cut between classes uses only marked edges.
Each matching meets a [three-edge cut](TriangleThreeCut.lean) in an odd number of edges.
The mean is one. Thus each matching has only one edge in the cut.

Each class of a nontrivial partition has four or more outgoing ports.
The [two root vertices](PortWide.lean) remove at most two units in total.

At a two-edge cut, [splice](PortSplice.lean) the two ports on each shore to give an edge of that shore.
The two cut edges have the same status in each matching.
The cut conditions and the constraints on the partition persist on the two shores.

- If the root stays on one shore, use the splice as the root on the other shore.
  Give two units to each of its boundary ports there.
- If the root crosses the cut, use the splice as the root on each shore.
  Give two units to each end of the other cut edge.

The [cost comparison](PortCost.lean) counts the classes that meet the two shores.
If the two links cross between classes, the new charges pay four units.
If a link stays in one class, the two shores share that class.
If no link crosses, a loss on a splice requires two or more shared classes.
Thus the [combined charges](PortPaste.lean) satisfy the partition bound.

**Two connections.** Contract the unmarked edges.
Use the two ports of each marked edge as different copies of that edge.
With capacities `a(p)/2`, each partition has `2(c − 1)` or more units between classes.

The [rank inequality](PortCharges.lean), [rounding](HalfCharges.lean) and [packing](PortTrees.lean) give two disjoint sets of ports.
Each set connects the classes. Each selected port costs the smaller of its two incident triangle prices.
The total cost is at most the sum of these prices times the capacities on marked ports.

[Select](TriangleEnds.lean) which color goes through each inactive port.
At the two ends of each marked edge, opposite colors go through.
For each selected port, add the cheaper triangle edge to its color.
At the opposite end, that color goes through the port or has a selected port there.
Thus the [same repair set](TriangleTreePrice.lean) connects the two colors.

For triangle prices `x ≤ y ≤ z`, the three port prices are `x, x, y`.
The sum of charges times port prices is at most `3x + 2(y − x) ≤ x + y + z`.
Each port is marked in one third of the cover.
The factor one half in the capacities gives [one sixth](TrianglePriceSum.lean) for the mean cost.
The two triangles at the root have zero charge.

For arbitrary fees `u(i)` on inactive paths, the mean fee is `Σ_i u(i)/3`.
[Some pair](TriangleColorPrice.lean) meets the sum of the two bounds.

Set `u(i)` equal to the sum of the cheaper copies on path `i`.
This is at most half the price of all copies on that path.
The [price bound](InflatedPrice.lean) keeps zero budget on the two triangles at the root.
[Parity](InflatedParity.lean) and [connectivity](InflatedConnected.lean) give the [tour result](CubicInflation.lean).
The price and tour bounds also apply if a vertex occurs more than one time.
The quartic interpretation uses disjoint simple paths.

**Sharpness.** Use a core of two vertices with three parallel edges.
For three paths of equal length `L`, the [sharp rail metric](RailSharp.lean) has subtour value `B = 3 + 6/L` and tour minimum `B + 1`.

A connector budget `b` gives a tour of cost at most `(1 + 2b) B`.
Thus `b ≥ L/(6L + 12)`. The [Lean lower bound](InflationSharp.lean) gives `b ≥ 1/6` for a constant valid at all lengths.

The bound is a supremum. Equality at a finite length is unnecessary.

## Exact checks

The objective is the smallest possible maximum mean connector use across edges.
Thus a value `b` gives a mean edge load bound of `1/2 + b` and a cost factor of `1 + 2b` or less.
These are bounds before shortcuts. They need not equal the metric integrality gap.

| Graph | Vertices | Equal-weight pairs | Optimum |
| --- | ---: | ---: | ---: |
| Line graph of Petersen | 15 | 30 | 1/30 |
| Meredith | 70 | 20 | 1/20 |
| Two regions | 50 | 139 | 21/139 |
| Bipartite ring, 2-factors | 48 | 264 | 2/11 |
| Bipartite ring, even subgraphs | 48 | 29,280 | 35/244 |
| Petersen, length 7 | 120 | 480 | 37/240 |
| Petersen, length 13 | 210 | 840 | 67/420 |
| Cube with four Petersen blocks, length 7 | 480 | 480 | 37/240 |
| Cube with four Petersen blocks, length 13 | 840 | 840 | 67/420 |

The scripts check the degrees, minimum cuts, parity, connectivity and exact connector counts of the displayed distributions.
They also compute the LP optimum on those columns. The lower bounds below apply to **all** columns.

### Two small cores

The [first script](experiments/complementary.py) enumerates one even mask from each complementary pair on the Petersen line graph.
No pair is connected in the two colors without a repair. For each of the thirty edges, a pair needs only that edge.

For the [Meredith graph](https://home.zcu.cz/~ryjacek/publications/files/060.pdf#page=18), double the five spokes of Petersen.
Replace each vertex with a copy of `K₃,₄`. Each of the four vertices on the larger side gets one external edge.
Contract these ten blocks. The external edges of each color have even degrees after contraction.

Enumeration on the contracted graph excludes a pair without an external connector.
There are twenty external edges. Each one occurs in exactly one of the twenty repairs.
No internal connector occurs more than one time.

### Two nested price levels on the 50-city graph

Use the [two regions](CrossJunction.lean) of the [matching obstruction](SquarePoints.md#a-limit-of-the-two-matching-construction).
In each region one pair of triangles has two long paths between them.
The other pair has two short paths. A gate port on each triangle connects to the rest of the graph.
The six double gate links include the two links in the regions and the four links to the new vertices.

- Let `K` contain the twelve gate edges and the two triangle edges at each gate port. Thus `|K| = 28`.
- Add the 56 long path edges and the four remaining sides of the triangles at long paths. Let `Q` be the resulting set. Thus `|Q| = 88`.

At a degree-four vertex on a doubled path, the two segments have the same red parity.
At each triangle the sum of the three incident path parities is even.
The two triangles of each pair have the same two path parities.
Thus all six gate links have the same parity.

**Even gates.** Contract the edges in `E ∖ K`.
The quotient is a cycle of fourteen double links. At each gate port, the two edges to its triangle have the same color.
Thus each link has only one color. The two colors together have rank at most fourteen.

The target rank is 26. Thus `f(S,K) ≥ 12`. Also `f(S,Q) ≥ f(S,K)`.

**Odd gates.** In each region one long path has even parity and the other has odd parity.
Keep these two paths and the two triangle edges at each of their four endpoints.
Contract all other vertices to a common vertex for a lower bound.

The result has two cycles of nine double links and seventeen vertices in total.
Each link has only one color. All these links belong to `Q`.

The target rank is 32. The two colors have rank at most 18. Thus `f(S,Q) ≥ 14`.

This gives

```
f(S,K) + 6 f(S,Q) ≥ 84,       b ≥ 84 / (28 + 6 · 88) = 21/139.
```

The 139 pairs use each edge in `Q` for 21 repairs and each other edge for 15 repairs.
A single nonempty price set gives a lower bound with reduced denominator at most 100.
It cannot give the optimum. The two levels are necessary and sufficient here.

The edge load bound is `181/278`, with cost factor `181/139`.
On the positive metric of the obstruction, one pair has charge 20,466 in each color.
Each walk uses 66 edges with total edge price 102.
The two short repairs have zero edge price but add one unit for each copy in the metric.

### A bipartite ring with 48 cities

The [48-city graph](GateRing.lean) separates complementary 2-factors from complementary even subgraphs.
Its [positive metric](GateCharge.lean) also separates the former from the four-thirds budget before shortcuts.
The [subtour optimum and the tour optimum](GateObstruction.lean) are each 1,290.

| Allowed red degrees | Minimum joint repair price at total 276 | Minimum at metric total 2,580 | Best maximum mean repair use |
| --- | ---: | ---: | ---: |
| 2 | 48 | 439 | 2/11 |
| 0, 2, 4 | 15 | 151 | 35/244 |

The first budget is 46. The metric budget for repairs is 430.
The mean walk cost is half the total metric price plus the joint repair price.
For 2-factors the minimum is 1,729, above 1,720. For even subgraphs the minimum is 1,441.
These are means of two walks with equal weights. One pair costs 1,512 and 1,946. Its cheaper walk costs less than the budget.

**Graph.** The ring has three cells. Each cell has two squares.
In each square, call one side the center, its opposite side the rung, and the other two sides the arms.
Use two copies of each rung.

Connect the two centers by two paths of length five, one at each end.
Use two copies of each path segment. Two single gate edges connect the second rung to the first rung of the next cell.

The graph is [bipartite and 4-regular](GateFacts.lean) with [minimum cut four](GateWidth.lean).
It has 36 pairs of parallel edges. The two ends of one such pair give a nontrivial cut of size four.
The numbers of nontrivial cuts of sizes 4, 6, 8 and 10 are 126, 1,359, 21,279 and 153,402.
The count identifies a shore with its complement.
The 2-factor test remains open when each nontrivial cut has six or more edges.

**Edge prices.** Number the path segments one to five from the first square.
Only the price for the 2-factor lower bound distinguishes even and odd positions.

| Vector | Centers | Arms | Rungs | Gates | Odd segments | Even segments | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Base | 12 | 12 | 0 | 0 | 1 | 1 | 276 |
| 2-factor lower bound | 6 | 6 | 0 | 0 | 0 | 1 | 132 |
| Even lower bound | 7 | 15 | 0 | 15 | 7 | 7 | 732 |

**Lower bounds.** The [parity proof](GateParity.lean) uses the cuts of the cells, rungs and path vertices.
Each pair of gate edges has the same red parity as each arm pair.
After contraction, two edges with the same ends make one link.

- For even parity, keep the arms and contract all other edges. The result is a ring of six single-color links.
  Each connected color needs five links. Thus four or more links need repairs.
  With the gates, the minimum is seven repairs on nine links.
  These [two counts](GateMono.lean) give the three lower bounds 48, 24 and 105.
- For odd parity, one and only one arm at each square has the color of its center.
  In each cell the path at that arm has two edges of one color on each segment.
  Keep the six vertices of this path. Contract all other vertices to one vertex.
  Each end link has a center and an arm.
  The [seven links](GateRank.lean) need five or more repairs.

  The three paths together need repairs of price 15 or more at base prices and 105 or more at even prices.

**Extra cost for 2-factors.** In the odd case, consecutive links have different colors. The two end links and segments two and four have the same color.
  The other color must repair three or more of these four links.
  Thus [each cell](GateOdd.lean) needs one or two end repairs.
  The minimum at base prices is 12 plus four.
  The minimum at 2-factor prices is eight. A single end repair requires the two even segments.

The [price bounds](GatePrice.lean) apply to each pair and each joint repair.
The two price ratios are `24/132 = 2/11` and `105/732 = 35/244`.
They bound the maximum mean repair use from below for all distributions.

**Metric.** The base prices include zeros. For a positive metric, use six paths with their ends and three blocks of four gate vertices.
Each gate block contains the two rungs that the gate edges connect.
Use path distance for `d` on each path. Use zero in each gate block and 12 between different blocks.

For distinct cities set `c = 1 + 9d`. Set `c = 0` on the diagonal.
On each graph edge this gives one plus nine times the base price.

The [sum of 117 cut prices](GateMetric.lean) gives two times this metric.
The coefficients are one on singletons, 108 on gate blocks, 63 on full paths and nine on each proper nonempty path prefix and suffix.
Each cut has four edge copies. The [tour](GateRoute.lean) visits each block in one interval and each path in order.

**Exact external checks.** The [script](experiments/bipartite_ring.py) checks the upper bounds with integer weights.
It checks the two colors and connectivity for each outcome. For 2-factors it checks 72 outcomes with total weight 264.
The maximum repair count is 48. For general even subgraphs it checks 480 outcomes with total weight 29,280.
The maximum is 4,200.

These ratios equal the two price bounds on the full LP.
The general law gives a mean edge load of `157/244` or less before shortcuts.

The script also computes minimum prices for 872 factor patterns and 46,656 reduced even patterns.
It sets the first gate color and orders the parallel copies.
A split path has one edge of each color on each segment. The two centers have independent choices subject to the degree constraints.
For 2-factors the colors on consecutive segments of an unsplit path must differ.

For general even subgraphs the three tested price vectors have constant prices along each path.
After repairs, each color must cover four or five segments. Two missing segments isolate the vertices between them.
Each segment has a color.
On an unsplit path, put the segment without red first, if it exists. Use a different position for a segment without blue.

Use two blue edges on the first segment and two red edges on all others.
Repair each segment that needs two colors. This preserves parity, connectivity and the minimum price.
The reduction applies only to the price checks. The upper bounds use each edge copy independently.

To count cuts, the script lists all subsets of a cell for each pair of gate bits in the next cell.
The trace of the cube of this four-state matrix counts the subsets of the full ring by boundary size.
The calculations of the two distributions, the counts and the minimum metric price of 151 for even pairs are external to Lean.

### Lower bounds for the four cubic tests

Let `n` be the order of the cubic core, `m = 3n/2`, and `L` the common path length.
The expanded graph has `m(L+1)` vertices and `2m(L+1)` edges.
A path is active if the red count on each segment is odd.
The active core edges give `c` disjoint cycles. Let `u` be the number of core vertices on no active cycle.

An active segment contributes at most two to the sum of the two graphic ranks.
An inactive segment contributes at most one. A triangle contributes at most three.
At each of the `u` vertices, its triangle has only one color and contributes at most two.

For each active core cycle, each color has a cycle through the paths and triangles.
These cycles give a minimum of `2c` more rank losses.
Subtract the rank upper bound from two times the rank of a connected spanning graph to obtain

```
f(S,E) ≥ nL/2 + (L+1)u + 2(c−1).
```

For Petersen, `u = 0` implies `c ≥ 2`. Enumeration of its perfect matchings confirms this.
For the larger core, replace each black vertex of the cube by Petersen with one vertex removed.
Connect its three neighbors to the three former neighbors of that black vertex.
A Hamiltonian cycle would use two edges of each three-edge cut.
The path in the block would give a Hamiltonian cycle of Petersen after restoration of the missing vertex.

Each fully covered block contains a cycle internal to that block.
Without that cycle one path through the block would cover it. Thus `c ≥ 4 − u`.
For `u = 0` one more cycle covers a white vertex. Thus `c ≥ 5`.
For the two test lengths, each core gives `f(S,E) ≥ nL/2 + n/5`.

The [construction](experiments/cubic_pairs.py) uses six matchings.
In the larger core, start with the six cube matchings with Hamiltonian complements.
For each port, assign the two compatible Petersen matchings to the two cube matchings that select that port.
Each edge belongs to two matchings.
The complementary cycles consist of one large cycle and four pentagons. For Petersen there are two pentagons.

For each small cycle there are five matching edges to the remaining cycle.
Use each as a tree edge in one fifth of the rows.
A matching path has `L+2` possible repairs, one at each endpoint and one on each segment.

A tree edge uses all these repairs. Each other path omits one position for each color at distinct positions.
In `10(L+1)` rows for one matching, omit each segment six times and each endpoint `5(L+1)+3` times.
The script checks connectivity and counts `2(5L+2)` repairs on each edge across all six matchings.
This attains the lower bound `(5L+2)/(30(L+1))`.

### Random quartic graphs

The [price search](experiments/quartic_prices.py) uses ten samples of each type at each order in `8, 10, 12, 14, 16`.
Only loopless graphs with minimum cut four enter the sample. Parallel edges have different indices.
The samples can contain isomorphic graphs.

| Sample | Count | Zero optimum | Maximum |
| --- | ---: | ---: | ---: |
| Simple regular graph | 50 | 50 | 0 |
| Configuration model | 50 | 49 | 1/12 |
| Cubic graph with a matching doubled | 50 | 19 | 1/10 |
| Repeated vertex replacement with four external edges | 50 | 40 | 3/32 |

The last ten samples of order sixteen have 17 to 34 nontrivial cuts of size four.
They also have 77 to 113 cuts of size six, 476 to 775 of size eight and 1,314 to 1,644 of size ten.
Each cut counts one time, without its complement.

The price oracle tests one mask from each of the `2ⁿ` complementary pairs.
One chord of the cycle basis selects the side.
The solver gives a distribution and prices. Integer arithmetic checks the distribution, each positive column and the minimum price across all masks.
The two exact bounds must coincide. The results apply only to the samples.

### Reproduction

The runs used NetworkX 3.7, NumPy 2.5.5 and SciPy 1.18.1.
Use these commands at the repository root with assertions active.

```sh
uv run --no-project --python 3.12 --with networkx --with numpy --with scipy python experiments/complementary.py
uv run --no-project --python 3.12 --with networkx --with numpy --with scipy python experiments/cubic_pairs.py
uv run --no-project --python 3.12 --with networkx --with numpy --with scipy python experiments/quartic_prices.py
uv run --no-project --python 3.12 --with networkx --with numpy --with scipy python experiments/bipartite_ring.py
```
