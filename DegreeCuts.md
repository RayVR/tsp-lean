# Four thirds for half-integral points from a decomposition into blocks

[Proof guide](README.md) · [Results by question](Results.md) · [Quartic graphs](Complementary.md)

Compare the quotient assumptions with [Wu and Peng](research/Literature.md#peiwei-wu-and-qian-peng-on-mixed-hierarchies).
For cubic line graphs, compare the parent laws with [the rooted certificates of Kurz](research/Literature.md#james-kurz-on-substitution-at-four-edges).

| Input | Result |
| --- | --- |
| Up to four children per tight quotient | [Recursive construction and metric bound](#recursive-construction-and-metric-bound) |
| A cubic line graph | [All roots, written proof](CubicRoots.md) · [Lean conditions](#open-cubic-line-graphs) |
| A Hamiltonian decomposition | [One division at the top, two at arbitrary depth](RootDivisions.md) |
| A bipartite block with a condition on small cuts | [Top block](#bipartite-blocks-at-the-top) or [internal block](#bipartite-blocks-at-any-depth) |
| An arbitrary degree block | [Parity at the ports](#parity-on-arbitrary-degree-blocks) leaves the cost of connectivity open. |
| Real weights with additional cut conditions | [A test for the cost of a cycle repair](#a-cut-test-for-real-weights) |

Let `x` be a half-integral subtour point on `n` cities. A tight set has cut weight two.
Use a partition of a tight set into proper tight parts.
If no proper union of two or more parts is tight, the parts are the children of a tight quotient.

**Theorem.** If each tight quotient of `x` has at most four children, then for each symmetric metric `c`, [there is a tour](FourBlockRatio.lean) with

```text
cost(tour) ≤ (4/3 − 2/(3n)) c·x.
```

The number of cities has no upper limit.
The same instance can contain binary blocks and complete blocks.
The proof constructs the decomposition.
[Open cubic line graphs](#open-cubic-line-graphs) extend this result to blocks of unbounded size.

## The complete block

The full parent region of Jin, Klein and Williamson fails on the complete graph on five vertices.
This failure occurs before the connectivity and cost tests.
A triangle in that region is necessary and sufficient for all choices of the child splits.
Each point of the triangle has a connected construction with mean use at most `7/12` on each internal edge.

The graph has a root and four children. Each child has one edge to the root.
The root is the contracted exterior. Its four incident edges have their multiplicities from the exterior.
The six edges between the children are internal.

A proper cut has two or three vertices on one side and six edges.
Thus this graph has no proper minimum cut.

The theorem tests the boundary condition in the [open question on degree cuts](https://arxiv.org/pdf/2211.04639#page=20).
It does not contradict the cycle-cut theorem in that paper.
The half-integral conjecture remains open.

## Parity at a boundary

Number the ports from zero. In the order of [Figures 8–10](https://arxiv.org/pdf/2211.04639#page=11), use left top, left bottom, right top and right bottom.
A bit is one for an odd multiplicity. Zero and two copies give the same bit.

| State | Odd set or its complement | State mass |
|---|---|---|
| 1 | `{0,3}` | `p₁` |
| 2 | `{0,2}` | `p₂` |
| 3 | `{0,1}` | `p₃` |
| 4 | Empty set | `p₄` |

The two patterns of each state have equal probability.
Write `dᵢⱼ` for the probability that bits `i` and `j` differ.
A split has odd multiplicity on its first pair with this probability.

[Definition 10](https://arxiv.org/pdf/2211.04639#page=10) requires `p₁ + p₂ = 2/3` and `p₂ + p₄ ≥ 1/3`.
For a distribution on even patterns, [Lean proves](CutParityLaw.lean) that these conditions and the equal probabilities are equivalent to three requirements.

- Each bit is one with probability `1/2`.
- `d₀₁ = 2/3`.
- `d₀₂ ≤ 2/3`.

The limit of `2/3` on mean edge use permits a double edge with probability at most `1/12`.

## The obstruction

At children 0 and 3, pair the edge to the root with the common edge between the two children.
Let `x,y` be the two root bits and `z` the bit of the common edge.
At most two of the three pairs of bits can differ.
Thus

```text
d₀₃ + Pr(x ≠ z) + Pr(y ≠ z) ≤ 2.
```

Each child needs probability `2/3` or more in its selected split.
Hence `d₀₃ ≤ 2/3`.
The parent masses `(0, 2/3, 1/3, 0)` satisfy Definition 10 but give `d₀₃ = 1`.
The [inequality](CutParityObstruction.lean) also applies at two adjacent children in a larger graph.

## The construction

Add the inequality `d₀₃ ≤ 2/3`. With this inequality, the law stays in the region after interchange of states 1 and 2.
The [smaller region](CutParityTriangle.lean) is the convex hull of three laws.

| Law | State masses | Rule for the odd root edges |
|---|---|---|
| A | `(1/3, 1/3, 1/3, 0)` | Each of the six pairs has probability `1/6`. |
| B | `(0, 2/3, 0, 1/3)` | Each pair in the division `02 / 13` has probability `1/3`. The empty and full sets each have probability `1/6`. |
| C | `(2/3, 0, 0, 1/3)` | Use the rule for B with the division `03 / 12`. |

Use these [internal edges](KFivePatterns.lean).

1. For two odd root edges, connect the four children by a path between the two specified ends.
   Give each order of the other two children probability one half.
2. For the empty set, use the four-cycle between the two parts of the division.
3. For the full set, use the two edges in the parts.
   Give the four edges between the parts equal probabilities. Use two copies of the selected edge.

The internal graph is connected for each output.
The sum of the internal degree and the root multiplicity at each child is even.
The [24 samples for each law](KFiveCounts.lean) give each child each odd pair four times.
Each internal edge has at most 14 copies. Its mean use is at most `14/24 = 7/12`.
The child law is A in each order of its ports.

[Convex combinations](KFiveLift.lean) give the same conclusions on the full triangle.
[The exact test](KFiveBoundary.lean) uses different strengths in its two directions.
The weak condition can use a different distribution for each choice of splits.
One connected distribution meets all choices at the same time in the construction.

The [attachment theorem](KFiveGlue.lean) keeps the complete exterior distribution.
The [coupling](RootParityCoupling.lean) matches only the four parities.
Thus a double edge in the exterior keeps its two copies.
The interior stays connected for all choices of exterior copies.

## Relation to the cycle step

[Theorem 2 of Jin, Klein and Williamson](https://arxiv.org/pdf/2211.04639#page=18) gives transitions into a region symmetric in the first two states.
The [Lean calculation](CycleParityRegion.lean) checks the two matrices of Figure 11 on the smaller triangle.
For each input, the straight and twisted outputs stay in the triangle.
This calculation checks only the transition probabilities.

## Recursive construction and metric bound

A [shore](OpenShore.lean) has four ports. More than one port can have the same vertex.
A pattern gives one bit for each port and has even parity.
For each pattern, the response must connect the shore.
At each vertex, the internal degree plus the sum of the incident bits must be even.

Use arbitrary nonnegative edge costs. The shore must have one response for each pattern.
For each of A, B and C, the mean internal cost must be at most two thirds of the sum of the edge costs.
A [minimum cost choice](CornerAverages.lean) for each pattern works for the three laws together.

The [substitution theorem](ShoreSubstitution.lean) permits a different shore at each child.
The [local rule](OpenShore.lean) for a block must connect the children for each sample.
It must send each of the three input laws to a law in the triangle at each child.
It must also respect the parity at each port and the limit of two thirds on mean internal edge use.
The children can have dependent patterns.

The [parity equation](PinIncidence.lean) cancels the two ends of each internal edge.
The [result on connectivity](ShoreJoin.lean) then gives a connected response on the union.
The table of eight responses at a child suffices at all levels.
This existence theorem gives no time bound to find the local rules.

The [complete block](KFiveConnector.lean) satisfies this rule for all port orders.
Start with [single vertices](ShoreCuts.lean). Replace the four children of a complete block with [arbitrary certified shores](KFiveShore.lean).
There is no limit on the depth.

The [cut proof](ShoreReplacement.lean) also preserves degree four and minimum cut four.
For a nonempty set of vertices, mark each child that meets the set.
The internal cut size of a marked child bounds the number of unmarked ports in that child from above.
This follows from the child cut bound and the four ports.
Thus the [change at the ports](PinCuts.lean) cannot decrease the total below the cut bound on the marked children.

Add a root with an edge to each of the four ports.
The [closed graph](ShoreCuts.lean) gives a feasible subtour point `x` with weight one half for each edge copy.
Law A gives a [connected even walk](ShoreRoot.lean) with mean coefficient one half on the four root edges.
For a symmetric metric, the [tour theorem](ShoreTour.lean) gives

```text
cost(tour) ≤ (4/3) c·x − (1/6) Σ c(e),
```

where the sum uses the four root edges only.
In the cost bound, a surjection from vertices to cities is possible.
The feasibility statement applies before this map.

## Exact test for the cost of connectivity

Use a law on sets of odd internal edges. Each edge must be odd with probability one half.
The full internal graph must be connected.
For each set of edges `P`, keep the complement of `P` and all odd edges.
Let `N` be the number of components of this graph, with isolated vertices included.

The [repair theorem](ParityRepairs.lean) gives an equivalence.
A joint law can add double edges to connect each sample with mean edge use at most two thirds if and only if

```text
E[N − 1] ≤ |P| / 12    for each P.
```

In the Lean statement, each color is constant on a component.
Distinct colors on the components give the strongest inequality.
The budget follows from `1/2 + 2(1/12) = 2/3`.
The [result for blocks](ParityConnector.lean) gives a local rule from this test and the parity conditions.
The next construction supplies the odd edges. The cost of a connected repair remains open.

## Parity on arbitrary degree blocks

Use a loopless four-regular block with a root and four distinct neighbors of the root.
Each nonempty set of children has four or more edges in its cut.
Each proper set of two or more children has a cut of size greater than four.
The counts include the edges to the root.

For each order of the ports at the root and at each child, the [parity theorem](DegreeParity.lean) gives these results.

- The root has the specified law A, B or C.
- Each child has a law in the triangle. Different children can have different laws.
- Each internal edge has odd multiplicity with probability one half.
- The two ends of each edge agree. Each cut satisfies the parity equation.

The number of children has no upper limit.
The full graph on the children is connected. The theorem permits a disconnected set of odd edges in a sample.

### A graph with two vertices per child

[Split each child](SplitDegrees.lean) into the pairs of ports `01` and `23`.
Add an edge between the two new vertices. Keep each internal edge of the block.
At the root, keep ports `123` for A, `13` for B and `12` for C.
Each vertex now has degree two or three.

The [split graph has no bridge](SplitBridge.lean).
A cut of size one can split only one child or none.
If it splits no child, the cut bounds on the two sides require two or more internal edges between nonempty sides.
If all children are on one side, two or more edges meet the root.

Now let the cut split one child.
Each half has an edge to another child on the same side.
Delete the split child and the root. The two sets of other children are nonempty, with no edge between them.

One set has two or more children. Thus the sum of their initial cut sizes exceeds eight.
Only the root and the split child can supply these edges. Their total degree is eight.

### A distribution on even edge sets

Make one vertex for each end of each edge, also called a dart.
The [matching proof](DartMatching.lean) gives opposite darts of one edge a matching weight of `1/3`.
At a vertex of degree two, give its two darts a weight of `2/3` between them.
At a vertex of degree three, give each local pair a weight of `1/3`.
The Lean table uses twice these weights.

Each dart has total weight one.
Each odd set of darts separates an odd number of opposite pairs.
If the set splits a local group, the local weight in the cut is `2/3` or more.
If no group splits, the cut separates three or more opposite pairs because the graph has no bridge.
Thus each odd cut has weight one or more.

Use the [perfect matching decomposition](MatchingDecomposition.lean).
Select an edge if the matching pairs its two darts locally with other darts.
Each vertex has even selected degree. Each retained edge has probability `2/3` of selection.

### Return to four ports

[Read the selected edges](SplitReadout.lean) as bits. Give each absent root port bit zero.
At each child the two added vertices have even selected degree.
Thus the four port bits have even sum. Bits zero and one differ if and only if the sample contains the added edge.

Use [one fair coin](SplitPatterns.lean) to complement all four bits at each vertex.
The coin gives each bit mean one half and preserves all probabilities of unequal bits.
If two initial bits differ, one must be zero.
For two bits with mean `2/3`, the sum of the two zero probabilities is `2/3`.
Thus the probability of unequal bits is `2/3` or less.
The same bound holds if one bit always has value zero.

At the root, bit zero starts at zero. The other three means and even parity give the specified law after the coin toss.

The [isolation count](ProofAttempts.md#cost-of-isolated-children) uses the full mean repair budget under law A.
It leaves one sixth under B and C. Inactive root ports account for the difference.
The [partition test](#exact-test-for-the-cost-of-connectivity) still applies.
For each [obstruction](DegreeParity.lean), one root law fails that test for each such distribution on the split graph.
A failure for this construction alone does not exclude other distributions.

### Ordered tests in a degree block

The [rank bound](OrderedBlock.lean) suffices for a local rule.
They apply to arbitrary even color distributions with the port conditions below.
No initial probability is specified for an internal edge.

Start with a block with one root and a set of children. Give each edge one bit.
Each vertex has an even sum of its four bits. Number the ports from zero to three.
For each requested input, set the inactive bits to zero.
Each active bit must have mean `2/3`.

| Input | Active root ports |
|---|---|
| A | 1, 2, 3 |
| B | 1, 3 |
| C | 1, 2 |

At each child, ports 0 and 1 have different bits with probability `2/3`.
The pairs 0,2 and 0,3 each have different bits with probability at most `2/3`.
The [pattern proof](SplitPatterns.lean) uses only these three probabilities and parity at the child.
A [common fair coin](SplitReadout.lean) gives the specified root law and a valid law at each child.

Remove the root and its four edges. Use the two bit values as colors on the internal edges.
Contract any partition of the children into `m` parts.
For each color, count the components minus one. Include isolated parts.
The [rank bound](Complementary.md#a-rank-bound-without-an-order) requires a mean sum of at most `(m − 1)/3` for the two colors.

The [ordered tests](Complementary.md#ordered-tests-of-vertex-pairs) suffice if each pair has at most `1/3` of a miss on average.

**Repair bound.** A fair choice of one color divides the mean rank by two.
For a partition into `m` parts, the outlets have a sum of `4m` or more.
The root supplies four units. Each internal edge between parts supplies two units.
Thus there are `2(m − 1)` or more internal edges between parts.

The selected color has a mean rank of at most `(m − 1)/6`.
This fits the repair limit of `1/12` on each internal edge.

**Metric consequence.** The theorem `half_of_rank_blocks` uses the tests only on tight quotients with five or more children.
The root meets four different children. A proper set of two or more children has an outlet of six or more.
If each required block passes for each input, the tour cost is at most `(4/3 − 2/(3n)) c·x`.
Here `x` is a half-integral subtour point on `n ≥ 2` cities and `c` is a symmetric metric.

The general construction of the color distributions remains open.

## A graph of triangles with arbitrary four-port subgraphs

Start with a three-edge-connected cubic graph with more than three edges.
Use its line graph. Each edge of the cubic graph gives one vertex of the line graph.
Each vertex of the cubic graph gives a triangle on its three incident edges.
Replace each line graph vertex by a certified shore. Use any order of its four ports.

**Theorem.** For each symmetric metric `c`, the [substitution](TriangleSubstitution.lean) has a tour of cost at most `(4/3)c·x`.
Here `x` gives weight one half to each edge copy of the resulting graph.
The [cut theorem](ClosedRegular.lean) gives subtour feasibility if each shore has degree four and minimum cut four with its exterior.
The tour inequality also holds after a surjection from the vertices to the cities.

The Lean statements use the [rotation of incidences](CubicDarts.lean) around each triangle.
The labels are the cubic graph edges. Each label has two incidences, one per end.
A cut of the triangles must separate the two ends of three or more labels.
This is the three-edge condition on the cubic graph.
It implies the [four-edge condition](TriangleDistinct.lean) on cuts of the labels.

### How to select the odd edges

Use a [finite list of perfect matchings](RationalSplitCover.lean) with probability one third for each label.
Select a member uniformly. Each triangle then contains one label of the matching.
Call this label the mark. Each mark selects one of its two triangles by an independent fair bit.

- In a selected triangle, use the two edges incident to the mark.
- In the other triangle, use the edge opposite the mark. Its other two edges are available for a repair.

Each edge is [odd with probability one half and available with probability one third](TriangleMean.lean).
A mark has the pair of edges on the selected side.
For a label outside the matching, the two triangles have distinct marks.
Thus this label has one fair edge from each side, with independent choices.

The [six pairs have equal probabilities](TriangleUniformPorts.lean).
A pair on one side has probability `(1/3)(1/2)`.
A pair across the sides has probability `(2/3)(1/4)`.
Thus each child receives law A in [each port order](TriangleWiring.lean).

### Why the repairs fit the budget

Use a nonconstant cut with two colors on the labels. Assume no odd edge crosses it.
Give each triangle its majority color.
A label outside the matching has this color on each side.
A mark has this color on its selected side.
Thus the majority colors are nonconstant, and only marks can have different colors at their ends.

Three or more labels have different colors at their ends.
If the count is three, each perfect matching contains an odd number of these labels.
Their mean count is one. Thus no member can contain all three.
The selected member contains all of them. Thus [four or more labels](TriangleThreeCut.lean) have different colors at their ends.

Each such label supplies two available edges across the cut in its other triangle.
This gives [eight or more available edges](TriangleEightCut.lean).
Apply this inequality to each component after removal of the edges of `P` outside the odd set.
For `N ≥ 2` components, `4N` or more available edges of `P` cross between components.
Each such edge counts two times in the sum.

Thus the [partition bound](EightRank.lean) gives

```text
E[N − 1] ≤ E[number of available edges in P] / 4 = |P| / 12.
```

The [repair law](TriangleRepair.lean) preserves the odd pairs.
A [common choice](ClosedMean.lean) of the repairs and child responses gives a [connected even walk and a tour](ClosedWalk.lean).
This proof uses a closed graph. It does not prescribe a law at one exterior vertex.

### Two triangles free of doubles

For each matching in the list and each orientation, specify two triangles.
[Two disjoint connections](SpareMatchingEdges.lean) between the cycles omit the marks at those triangles.
Each connection gives two repairs. The [four repairs](FourTriangleRepairs.lean) are disjoint and omit the two triangles.
Each cap still has probability at most `1/12` of a double.

For paths as children, a [written proof](CubicLineGraphs.md) permits a cut of size two in the cubic graph.
The row law can protect one label at a time. It gives a strict metric bound for each choice of ports.
A [ring of parallel pairs](ParallelLineGraphs.md#why-the-order-can-matter) can preclude a single law for all orders.

## Open cubic line graphs

The [written extension](CubicRoots.md) permits any root of a connected bridgeless cubic multigraph without loops.
The next theorem gives the graph assumptions in the full Lean proof.

Let `G` be a finite simple three-edge-connected cubic graph.
Select a root edge `r` that lies in [no triangle or square](ClearRoot.lean).
Short cycles elsewhere in the graph are permitted.
Delete the vertex of the line graph that represents the root edge `r` of `G`.
The two endpoints of `r` give port pairs 0, 1 and 2, 3.

**Theorem.** The [open graph](CubicConnector.lean) accepts all three parent laws in this one port order.
Each child can select its own port order.
The [connector](RootConnector.lean) gives law A to each child and mean multiplicity at most `2/3` on each internal edge.
The result after substitution can serve as a child.
Block size and depth have no fixed upper bound.

### How to prescribe the parent law

Use the matching and the fair bits from the closed construction for law A.
For B and C, [change the choices at the root](RootLaw.lean).
If the matching contains `r`, complement the three bits of one root triangle.
This gives state 4 with total probability `1/3`.
If the matching omits `r`, one fair bit for the two root marks gives the required cross pair.
Complement symmetry keeps the probability of each odd edge at `1/2`.

For B and C the [earlier matching proof](CubicConnector.lean) uses a separation condition.
If `r` is unmarked, each unmarked child must have an end with a mark different from the two root marks.
The condition on short cycles at `r` suffices.
A [change of a free bit](RootChildLaw.lean) then gives law A at each child.
For input A alone, the proof permits short cycles at the root.

The [more general rule](RootConnector.lean) allows correlations that reverse under complementation.
The two cross divisions at each child need equal counts over the entire cover.
Their counts can differ in a single matching.
The [count identity](RootChildLaw.lean) permits cancellation along an arbitrarily long strip of squares.

### Which graph conditions suffice

The local condition `RootShortFree` implies [the condition on the root edge](ClearRoot.lean).
The converse fails.
The [truncated tetrahedron](TruncatedTetrahedron.lean) has edges between distinct triangles. Select one such edge.
Each endpoint lies in a triangle, but no triangle or square contains that edge.
The graph has a minimum cut of three, and the connector exists at this edge.

The [bound on the number of edges](RootSize.lean) follows from the cut bound at each endpoint of `r`.
Each endpoint has three or more incident edges. Only `r` occurs in both sets.
Thus the graph has five or more edges.

For a result at each root, exclude squares.
Require four or more edges across each cut with two or more vertices on each side.
These conditions [exclude triangles](TriangleCut.lean) in a simple cubic graph.
Each vertex of a triangle has one external neighbor.
A common external neighbor would give a square.
Thus the triangle would have a cut of size three with two or more vertices on each side.

### How to pay for connectivity

The [repair estimate](RootRank.lean) applies to all three laws without the separation condition.
Let `S` be the set of odd internal edges.
A triangle is remote if it does not contain `r`.
Use the available edges of the closed construction in remote triangles.
In each root triangle, make its one internal edge available if the matching contains `r`.
Let `A` be this set of available edges.

Use a nonconstant binary coloring `z` of the children that is constant along each edge of `S`.
Give each remote triangle its majority color and each root triangle color 0.
[One or more remote triangles](TriangleOutside.lean) have color 1.
Thus three or more labels cross the cut of triangles.
If none of these labels meets a root triangle, [four or more labels cross](ThreeRoot.lean).
The triangle colors here come from a child cut that respects `S`.

Let `a(i)` be two times the number of incidences of child `i` in root triangles.
The [remote edges and child charges](TriangleRemote.lean) give eight units unless three labels cross and all other labels agree with their triangles.
In this case they give six or more units.

The [three-edge cut proof](ThreeRoot.lean) supplies the two missing units.
The matching contains exactly one of the three crossing labels. Call it `m`.
The two other labels have color 1 and touch different root triangles.
If they touched the same root triangle, a change of its color would give a two-edge cut.

Each matching that contains `r` omits these two labels and must contain `m`.
The labels `r` and `m` occur equally often in the cover.
Thus the current matching contains `r`.
The other nonroot label in each root triangle has color 0.
The two internal edges of the root triangles are available and cross the child cut.

With `A_z` the available edges across this cut, the bound is

```text
|A_z| + ∑_{z(i)=1} a(i) ≥ 8,     ∑ᵢ a(i) ≤ 8.
```

For a fixed set `P` of internal edges, delete the edges in `P ∖ S`.
Let `N` be the number of components.
If `N ≥ 2`, add the cut estimates for the components.
Each available edge across components counts two times. Each child charge counts one time.

Thus `8N ≤ 2|A ∩ P| + 8`. This also holds for `N = 1`.

Each edge is available with probability at most `1/3`.
The [partition bound](RootRank.lean) gives `E[N − 1] ≤ |P|/12`.
The repair adds two copies of an edge with probability at most `1/12`.
This gives the mean bound `1/2 + 2(1/12) = 2/3`.

## Two edges in place of the root

A [shore with four ports](SmoothShore.lean) can also close without an extra vertex.
Join ports `0,2` and `1,3`, or join ports `0,3` and `1,2`.
Write `F` for the two new edges and `E` for the full edge set after this change.

For each choice of `F` and each nonnegative edge cost, a connected even walk has cost at most

```text
(2/3) ∑_{e ∈ E} c(e) − (1/6) ∑_{e ∈ F} c(e).
```

Use law B for the first choice and C for the second.
Each new pair has equal parity bits at its two ports.
Use the new edge once if the bits are odd. Omit it if the bits are even.
Each new edge has mean multiplicity `1/2`. The internal edges retain their bound of `2/3`.

The shore supplies connectivity.

For [metric costs](SmoothTour.lean) the same bound holds for a Hamiltonian tour.
It also holds after a map from the vertices onto two or more cities.
For an open cubic line graph, the two new edges complete a square at the top.
The result holds for arbitrary child shores and each of the two pairs of new edges.
If the children are regular shores, each choice gives a feasible subtour point `x` with weight `1/2` for each edge copy.
The tour then has cost at most `(4/3) c·x − c(F)/6`.

## Bipartite blocks at the top

The [test on a partition](BipartiteQuotient.lean) uses only cut weights of `x`.
Remove one city as the root. Partition its complement into `p` children with recursive certificates.
For a union `U` of `s` children, let `w(U)` be its cut weight, with the root on the other side.
Use the following two conditions.

- Some union has weight `p + 1`.
- For each `0 < s < p`, each such union satisfies `w(U) ≥ 6` or `w(U) > min(s, p + 1 − s)`.

Each edge copy has weight one half. The first cut uses all `2(p + 1)` edge copies, so the quotient is bipartite.
The second condition gives a bound on cuts in this graph.
For each cut of size below twelve, one side has more vertices than internal edges.

### The six choices

[Color the edges](RegularMatching.lean) with four colors by successive perfect matchings.
Use [the root ports](BipartitePins.lean) as the color names.
Select a [uniform pair of colors](ColorPairs.lean).
Each vertex sees law A, irrespective of its port order.
Each internal edge has probability `1/2` of selection.

Take a nonconstant cut of the children with no selected internal edge across it.
The two selected root ports must meet the same side by parity.
Count the selected edges on each side, with the root on the side of those two ports.
Each side has as many selected internal edges as vertices.
The cut therefore has twelve or more edges.
[The proof](LongCuts.lean) counts the root ports for each position of the root.

For a set `P` of internal edges, delete the unselected edges in `P`. Let `N` count the components.
If `N ≥ 2`, the sum over the components gives `12N ≤ 2|P ∖ S| + 4`, where `S` is the selected set.
The last term counts the four root ports.
The [mean bound](EightRank.lean) is `E[N − 1] ≤ |P|/12`.
The [rule](ColorRule.lean) connects the children with mean multiplicity at most `2/3` on each internal edge.

### The metric bound

The [metric theorem](BipartiteRatio.lean) gives four thirds for one such partition at one root.
For the factor `4/3 − 2/(3n)`, each root needs one certificate from this list.

- A recursive certificate for its complement.
- A partition into certified children with a cubic quotient as above.
- A partition into certified children with the two cut properties in this section.

Let `H` be a finite simple bipartite graph of degree four on `n` vertices.
For each cut with two or more vertices on each side, write `d` for its size and `s` for the smaller side size.
Require `d ≥ 12` or `d > 2s`.
The vector with weight one half on each edge of `H` is feasible.
The singleton partition at each root gives the smaller factor for this vector.
The argument uses law A at the root.

## Bipartite blocks at any depth

The [recursive theorem](BipartiteDepth.lean) uses the same two cut conditions at an internal block.
Count the part of the graph external to the block as one root.
If each tight quotient has one of these forms, the factor is `4/3 − 2/(3n)`.

- A block with at most four children.
- A cubic line graph block with a root edge in no triangle or square.
- A bipartite block with the two cut conditions.
- A block with the [path decompositions](#two-decompositions-into-paths) below.

The types can occur at different levels in one decomposition.
The proof selects a single order of the four root ports for laws A, B and C.
Each child can have its own port order.
The [size proof](PinsOrder.lean) gives a minimum of 25 children for a bipartite block with two or more children.
The [26-vertex graph](LongGraphTour.lean) attains this size after removal of one root.

### How the root and its neighbor share a choice

Use the previous construction for law A.
For B and C, select a neighbor `v` of the root `r` as a partner.
Write `e₀` for their common edge.
The [pin graph](BipartitePins.lean) is bipartite and has degree four.
Each nontrivial cut has size four or more.

First [remove the two endpoints](FactorTwo.lean) and find a two-factor on the other vertices.
For this purpose, assign each edge of the full graph to a slot at one of its endpoints.
Give one endpoint of `e₀` zero slots, the other four, and each ordinary vertex two.
For a proper nonempty vertex set `U`, the number of incident edges is `2|U| + |δ(U)|/2`.
This is the number of slots in `U` or more.
Hall's theorem gives the assignment.

Use the edges assigned on the side of the endpoint with zero slots.
They give the required two-factor.
[Split this factor](FactorSplit.lean) into matchings of colors 0 and 1.

The [remaining graph](PartnerPairs.lean) has degree four at `r` and `v`, and degree two elsewhere.
Use colors 2 and 3 in equal counts at each vertex.
Give `e₀` color 2.
One more edge at each endpoint must have color 2.
The child order at `v` excludes one of its three possible mates for `e₀`.

There are [two distinct choices at the root](PartnerLabels.lean) with permitted mates at `v`.
The mate at `v` can differ between the choices.
Select a [root order](PartnerMaps.lean) with pairs `02` and `03` for the two choices.
Thus one order works for the two laws.

### Six samples with one exceptional cut

Use the [six color pairs](PartnerPatterns.lean) with equal probability.
Each ordinary child receives law A.
At the root and partner, four samples select two ports each.
The pair `01` selects no port there. The pair `23` selects all four ports.
These probabilities give law B or C at each of the two vertices.

The [cut estimate](PartnerOutlet.lean) gives twelve or more outlet edges for each cut with no selected internal edge across it.
The only exception occurs in sample `01` when the cut isolates the partner.
This cut still has three or more internal edges.

For each sample, delete the unselected edges of a fixed set `P`.
Write `N` for the number of components and `m` for the number of deleted edges.
A usual sample with `N ≥ 2` gives `12(N − 1) ≤ 2m − 8`.
The exceptional sample gives `12(N − 1) ≤ 2m + 6`.

One usual sample with two or more components pays the full deficit.
If only the exceptional sample disconnects, then `|P| ≥ 3` and `2m + 6 ≤ 6|P|`.
The [sum across the samples](SixRank.lean) gives the same bound `E[N − 1] ≤ |P|/12` as for law A.
This proves the [two remaining rules](PartnerRule.lean).

## Two decompositions into paths

The [new criterion](RootDivisions.md) tests one realization of the quotient cuts.
At the top, one decomposition into two paths gives law A.
At arbitrary depth, two different divisions at the root suffice.
There are no restrictions on the path divisions at the children.

For a hierarchy of these splits, [six rooted trees and three fixed tours](SixTreeTours.md) give exact aggregate counts.
At a split with an odd number of children or a singleton child, [one decomposition](TripleQuotient.lean) can suffice for three tours.
Every child must accept the three pairs on any three of its pins.
The [turn equation](TripleJoin.lean) specifies which other child requests also suffice.

The [one-path construction](OnePath.md#use-in-a-block) permits common edges in the paths for different pin pairs.
Use both pairs of each of two divisions. The complement of each closed path must meet each four-edge cut.
This gives the [three boundary laws](TripleCorners.lean).
For a single pair the [substitution](ReserveJoin.lean) needs only the local pairs of one path at each split.

The [length test](OneRepeat.md) permits one repeated child on a simple block with no nontrivial four-edge cut.
If each child accepts all six pairs, it can [exchange rows](VisitChildren.lean) at a repeated visit.
One short trail for each pair then gives the parent the [same property](VisitBlocks.lean).

The [Lean rule](PathLaws.lean) gives two connected samples.
The four mixed samples use [one common rank bound](PathSampleRank.lean).
The [recursive theorem](PathQuotient.lean) uses one order of the root pins for all three laws.

### Two connected samples and their complements

The following earlier argument gives four connected samples under a stronger assumption.

Remove the root. Split the internal edges into two paths. Each path has one visit to each child.
The four root edges supply their ends.
Each split gives a pair of ports and its complement at the root and at each child.
Use states 1, 2 and 3 from the [boundary table](#parity-at-a-boundary).

Choose one root order.
For each row, choose two splits with the indicated root states.
At each child, permit state 3 in a maximum of one split.

| Root law | First split | Second split |
|---|---|---|
| A | 1 | 2 |
| B | 2 | 2 |
| C | 1 | 1 |

Each row can have different splits.
Two fixed splits suffice if they give states 1 and 2 at the root and avoid state 3 at each child.

Select one path from each split.
Use equal weights for [six samples](OpenPaths.lean).
These are the two selected paths, their symmetric difference and the complements of those three sets.
Each edge occurs in three samples.

[Different states](XorCorners.lean) give law A.
Two copies of state 2 give B, and two copies of state 1 give C.
Only a child with two equal states can have an empty pattern.

Four samples connect the children.
To bound repairs for the last two, select a set `P` of internal edges.
For a sample `Y`, use a partition into `p` parts.
Assume that each edge between parts belongs to `P ∖ Y`.
Each part has four or more incident cut edges. The root has four in total.

Thus `4p ≤ 4 + 2|P ∖ Y|`.
The [sum of the two ranks](TwoFreeRank.lean) for complementary samples is at most `|P|/2`.
After multiplication by `1/6`, this gives the repair budget `|P|/12`.
The mean edge load is at most `1/2 + 2/12 = 2/3`.

This [test on the child orders](OpenPaths.lean) permits short cycles and cuts of size four.
Each split needs two connected paths.
A Hamiltonian cycle alone does not supply this hypothesis.
The [forced child example](RootDivisions.md#different-tests-on-the-same-block) distinguishes the two tests.

## Five connections in six samples

Use a connected graph of pairs of children.
Give the edges of the shore and its four root ports four colors.
Each child and the root must have four different colors.
Give each of the six pairs of colors the same probability.

**Theorem.** In five or more samples, the internal edges of the selected colors must connect the ends of each chosen pair.
The five samples can differ from pair to pair.
The [result](PairShore.lean) gives the boundary law A at the root and at each child.
Each internal edge has mean multiplicity at most `2/3` after repair.
This result alone does not give the other two root laws.

**Proof.** Each internal edge occurs in three samples. For a test set of edges `P`, contract all edges not in `P`.
If there are `k` parts, select `k − 1` of the pairs to connect them.
Each pair fails in at most one sample.

The [mean rank](ReliableRank.lean) is at most `(k − 1)/6`.
Regularity gives `|P| ≥ 2(k − 1)`. Thus `|P|/12` suffices.

The [general theorem](PairShore.lean) also permits other laws on the samples.
Use one of the three boundary laws at each child and at the root.
The bits must agree at the ends of each edge. Each internal edge must have probability `1/2`.
For each chosen pair the probability of different components must be at most `1/6`.

## Reduction from a half-integral point

Let `x` be a feasible subtour point on `n ≥ 3` cities with each `2 xᵢⱼ` integral.
A tight set has cut weight two.
Replace each edge by [the number of copies](GraphRepresentation.lean) in `2x`.
The graph has degree four and minimum cut four.
The [four edges of a tight cut](TightEdges.lean) give the four ports.

Consider a partition of a tight set into proper tight parts.
Require that no proper union of two or more parts is tight.
The graph on these parts and the contracted exterior is a **tight quotient**.

A [local rule](OpenShore.lean) can select one order of the root edges after the children specify their own port orders.
The same root order must work for all three input laws.
This is a weaker request than extension for each specified order of the root edges.

**Conditional theorem.** The hypothesis is a rule for each degree block size that occurs in a tight quotient of `x`.
For each symmetric metric `c`, [Lean proves the bound](DegreeRatio.lean)

```text
cost(tour) ≤ (4/3 − 2/(3n)) c·x.
```

The proof gives a tour from an arbitrary start city.
It uses the [mean cost at the root](RootedMetric.lean).
The incident costs at all possible roots sum to `4 c·x`.
The saving of one sixth of the incident cost at a root of maximum incident cost gives the term `2/(3n)`.

### How to use the actual quotient graph

The [cut identity](QuotientRatio.lean) retains the cut size of each union of parts in `2x`.
In a loopless graph these sizes give the number of edges between each pair of parts.
They also give the number of edges from each part to the exterior.
The [transfer proof](CutTransport.lean) recovers the edge bijections and [port permutations](TransferPorts.lean).
The test requires no specified correspondence between parallel edges.

**Theorem.** The bound `4/3 − 2/(3n)` holds if each tight quotient passes one of two tests.
It must have at most four children or satisfy the [open line graph condition](LineBlockRatio.lean).
The line graph condition uses a triangle rotation with a separated matching cover.
A simple cubic graph `G` with minimum cut three has a direct [test](CubicRatio.lean).

For an internal block, select a root edge `r` in no triangle or square.

Use a bijection from the children to the nonroot edges of `G`.
For each subset of children, color the corresponding edges 1. Color all other edges 0, including `r`.
Count the vertices of `G` incident to edges of the two colors.
This count must equal the cut weight in `x` of the union of the selected children.

Each such vertex contributes [two edges to the line graph cut](CubicCutCount.lean).
The factor of two cancels the scale from `x` to `2x`.

For the factor `4/3`, it suffices to give [one recursive decomposition](ChosenQuotient.lean) of the complement of one city.
Choose one tight quotient at each nonsingleton in that decomposition.
Each chosen quotient must have a rule for all port assignments with its cut sizes.
The two block tests above supply such a rule. Other tight quotients can remain untested.
If each city permits such a decomposition, the smaller factor follows.

### A weaker requirement at the top

A block inside the tree must accept all three input laws.
At the top, only the [six pairs of law A](ShoreRoot.lean) have positive probability.
One [rule for these pairs](TerminalSubstitution.lean) gives a connected even walk with the root.
Each root edge then has mean multiplicity one half.

**Theorem.** Select a city. Partition its complement into children with valid recursive decompositions.
Use the cubic graph cut test above with no restriction on triangles or squares at the root edge.
The [top block](TerminalLine.lean) then gives a [tour of cost at most `(4/3)c·x`](TerminalRatio.lean).
This partition can contain proper unions of children that are tight.

Only the chosen children need full recursive certificates.

The bound decreases to `4/3 − 2/(3n)` if each city has a top block or a full recursive decomposition.
Different cities can use different decompositions.
The problem for arbitrary degree blocks remains open.

### Why only degree blocks remain

Delete one city. Its complement is tight.
If this shore has no certificate, select a [smallest tight subset without a certificate](FirstDegreeFailure.lean).
Each singleton has a certificate. Thus the subset has two or more cities.

Select a [partition with the fewest proper tight parts](TightPartition.lean).
The singletons give one candidate.
A proper union of two or more parts cannot be tight.
A merge of such a union would decrease the number of parts.
This choice works with tight sets that overlap.

Each part has a certificate by minimality.
The [cut identity](PartCutSize.lean) equates each quotient cut size to the cut size of the union.
Thus the quotient has [degree four and no proper minimum cut](PartDegree.lean).
The [incidences](PartPins.lean) use each child port one time.
The [assembly theorem](PartSubstitution.lean) sends a local rule back to the same vertices and edge copies.

For two children, the quotient is a doubled triangle.
Each child has two root edges and two edges to the other child.
The [24 samples](CyclePairSamples.lean) for each input use one or two copies in the internal column.

For input A the child law is `(A + C)/2`. For B and C the child law is A.
The probabilities of unequal bits are `2/3` on the first two splits and at most `2/3` on the third.
For each child, order its two root edges to keep the [exceptional diagonal](CyclePairOrder.lean) out of its specified pair.
The [choice of labels](CyclePairLabels.lean) and the [binary rule](TwoChildren.lean) work for arbitrary child orders.

Thus the [first obstruction](DegreeObstruction.lean) has three or more children.
Each order of its root edges fails.
The [reduction](HalfDegree.lean) uses no assumption that a decomposition is supplied with the point.
It does not prove that a rule exists at arbitrary degree blocks.
The metric conjecture can hold even if a block has no rule.

### Size and density of an obstruction

A quotient with `r` children has `2r − 2` internal edges.
For `r ≥ 3`, the strict cut bound on two children [prevents parallel edges](SmallDegreeConnector.lean).
Three children cannot supply four distinct edges.
Four children must supply all six pairs.
Each child then has one root edge. Thus the complete block rule applies.

Thus an [obstruction](FourBlockRatio.lean) needs five or more children.
The [density bounds](BlockDensity.lean) give four distinct neighbors at the root.
Each proper set of `s ≥ 2` children has a minimum of six edges to its complement.
It has at most `2s − 3` internal edges.

## A cut test for real weights

Let `x` be a feasible real subtour point on `n` cities with `x(i,j) ≤ 2/3`.
The support graph has an edge for each positive entry.
The test uses nontrivial cuts with two or more support neighbors on the same side as each city.
Set `p(i,j) = x(i,j)/(1 − x(i,j))`.

**Theorem.** Let `0 ≤ m ≤ n`. Each tested cut must have price twelve or more and `m` or more cities on each side.
For each symmetric metric `c`, a [tour](ResidualBound.lean) has cost at most

```text
(4/3 − m/(3n)) c·x.
```

The theorem does not require half-integral weights.
It gives a sufficient condition. The general four-thirds bound remains open.

### Selection and repair of a two-factor

The [blossom proof](LightFactors.lean) gives a convex decomposition of `x` into simple two-factors.
For three or more special edges, each term `1 − x(i,j)` contributes one third or more.
For one special edge, the subtour cut bound suffices.
The [support lemma](RealCheapFactor.lean) gives a two-factor in the support of `x` for each linear objective.
Each cut with no edge of this factor meets the test on neighbors.

The general argument starts with a point in the two-factor hull.
Use nonnegative prices `z`, a number `τ` and city charges `a` with

```text
z(i,j) (1 − x(i,j)) ≤ τ x(i,j),        ∑ᵢ a(i) ≤ 12.
z(δ(A)) + ∑_{i ∈ A} a(i) ≥ 12          for each tested side A.
```

Select a supported two-factor `y` with minimum cost for `d(i,j) = c(i,j)(1 − z(i,j)/3)`.
Then `d·y ≤ d·x`.
Set `w(i,j) = z(i,j)(1 − y(i,j))`.
On each cut that uses no edge of `y`, the prices `w` and `z` agree.

Partition the cycles of `y` into `k ≥ 2` nonempty classes.
Add the inequalities for all classes. The total charge is at most twelve.
The ordered pairs between classes have total price `12(k − 1)` or more.
Thus the [repair proof](PricedForest.lean) connects the classes at cost at most `c·w/6`.
Here the objective on a table is half of the sum on ordered pairs.

Use [two copies of each repair edge](RealRepairs.lean) and take a metric shortcut.
The cost bound is

```text
c·y + c·w/3 = d·y + c·z/3
            ≤ d·x + c·z/3
            ≤ (1 + τ/3) c·x.
```

The stated theorem uses `τ = 1 − m/n`, `z = τ p` and `a(i) = 12/n`.
The city charges on each tested side total `12m/n` or more.
The price adjustment in `d` connects the two cost estimates.
It pays for the repair on edges that the selected two-factor omits.

### Graphs of degree four

Let `G` be a finite simple graph of degree four.
Each cut of size `d < 12` must have a side of size below `d/2`.
Give each edge weight one half.
The [graph proof](GraphCharge.lean) gives feasibility and a price of one on each edge.

Each city of a tested cut has at most two edges across the cut.
Thus a tested cut has twelve or more edges and six or more cities on each side.
The [tour theorem](LongGraphTour.lean) gives the factor `4/3 − 2/n` for `n ≥ 6`.
For `n ≤ 11` it gives the factor one.
The graph can have odd cycles.

The [result for real weights](StableWeights.lean) also uses this graph condition, with `n ≥ 6`.
Let `x` be a feasible subtour point with zero entries off the graph.
Each edge has weight between `t > 0` and `2/3`.
The proof assigns price `1 − 6/n` to each edge and charge `12/n` to each city.
The factor is

```text
1 + (n − 6)(1 − t)/(3nt).
```

In particular, `t ≥ (n − 6)/(2n − 6)` gives four thirds.

The [26-vertex example](PlaneFour.lean) uses two sets of thirteen vertices.
A vertex in the first set has neighbors at offsets `0, 1, 3, 9` modulo thirteen in the second set.
The graph has no square.
A [count of common neighbors](SquareFreeCut.lean) proves the cut condition for this example.
The factor from the general theorem is `49/39`. The proof makes no claim of sharpness.

The [real-weight theorem](PlaneWeights.lean) gives four thirds for each symmetric table on this graph with these properties.

- The row sums are two.
- The weight of each edge is between `10/23` and `2/3`.
- All other entries are zero.

The graph cut bound and the row sums imply subtour feasibility.
Each cut with two or more vertices on each side has even size greater than four.
Thus six or more edges cross it. An edge minimum of `1/3` suffices for feasibility.

## Why the child laws need flexibility

The complete block gives law A at each child. Two examples show the limit of this rule.

**Octahedron.** Use opposite vertices as poles. Give one pole law B or C and the other pole law A.
The [sum of the state 4 probabilities](OctahedronTurns.lean) at the four equator vertices must be `1/3` or more.

Use signs `+, −, +, −` around the equator.
Each equator edge cancels in the signed sum of odd degrees.
The absolute imbalance at a pole is two for an opposite pair. It is zero in all other cases.
The two probabilities of an opposite pair differ by `1/3`.
The [balance inequality](PoleBalance.lean) charges the difference to state 4.

**Complement of a seven-cycle.** Use edges from `i` to `i + 2` and `i + 3` modulo seven.
In a spanning two-factor, at most two vertices use the outgoing pair or the incoming pair.
Law A at all seven vertices would give mean count `7/3`.
Thus [no such law exists](SevenTurnObstruction.lean), even without a connectivity requirement.

A local rule with other laws in the triangle remains possible.

## Finite checks through seven vertices

The [linear programs](experiments/degree_cuts.py) use the complete graph on five vertices and the octahedron on six.
On seven vertices the complement has degree two.
It is a seven-cycle or the disjoint union of a triangle and a square.
These are all the simple four-regular graphs of these orders.

The tests use one root and input law from each orbit of the graph automorphisms.
They include all choices of a split at each child.
Each column contains an even set of edges and a minimal set of internal double edges that connects the children.
Each child must satisfy the three parity conditions and the last inequality.
The program checks each witness after the numerical solve.

| Vertices | Cases | Largest probability of a double edge in the witnesses |
|---|---:|---:|
| 5 | 162 | `1/28` |
| 6 | 729 | `1/24` |
| 7 | 6,561 | `1/24` |

The program permits different laws for different children.
The five-vertex Lean construction uses the stronger uniform output law.
The test checks feasibility, without a claim that the reported probabilities are minimal.
These computations use integer arithmetic in Python.

Use this command in the project directory.

```sh
uv run --no-project --with networkx --with scipy python -B experiments/degree_cuts.py
```
