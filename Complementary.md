# Complementary even subgraphs

In a 4-regular, 4-edge-connected loopless multigraph, give each edge copy weight one half.
These weights give a [subtour point](RegularGraphPoint.lean).
The [uniform reduction](UniformLift.lean) relates this class to the half-integral four-thirds problem.

Two results use the same connector budget.

- [Twelve tours of equal weight](QuarticWide.lean) suffice if each cut between cycles has size twelve or more.
  For a specified pair of 2-factors, only the cuts that miss a factor matter.
- [One sixth is sharp](InflationSharp.lean) for [cubic graphs with triangles and doubled paths](CubicInflation.lean).
  The result holds for all connected, bridgeless, loopless cubic multigraphs. Each path can have a different positive length.
  Select a core edge. The two triangles at its ends need zero connector budget.

The general connector bound and the half-integral conjecture remain open.
The [finite calculations](#exact-checks) use integer checks and independent lower bounds. They are external to Lean.
The product of two cycles below is also a direct count.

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
```
