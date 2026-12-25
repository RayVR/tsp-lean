# Exact walk counts on simple bipartite graphs

There is a simple bipartite 4-regular, 4-edge-connected graph on 360 vertices with two properties.

- Two copies of each edge cannot give three connected spanning even multigraphs.
- Four copies of each edge have a partition into six such multigraphs.

There is no split condition at a vertex. There is no bound on the multiplicity of an edge in one member.

## The threshold

A walk here is a connected spanning multigraph with even degrees.
It can use zero or more copies of each graph edge.
The load of an edge is the sum of its multiplicities in the walks.

Choose integers `d ≥ 1` and `n ≥ 15(d + 1)`.
The [threshold theorem](BipartitePetersen.lean) gives one simple bipartite 4-regular, 4-edge-connected graph on `8n` vertices.
On this graph the next three conditions are equivalent for each positive integer `q`.

1. There are `3q` walks with load at most `2q` on each edge.
2. There is a partition of `2q` copies of each edge into `3q` walks.
3. The number `q` is even or `q ≥ d`.

For the [partition step](CoreExact.lean), subtract the walks from the multigraph in the second condition.
All residual degrees are even. Add the residual edges to the first walk.
Its support remains connected, and its degrees remain even.

For even `d` and `1 ≤ q < d`, the minimum possible maximum load equals `2q + (q mod 2)`.
For example, `d = 6` and `n = 105` give all five rows on one graph with 840 vertices.

| Walks | Load limit for four thirds | Minimum maximum load |
| ---: | ---: | ---: |
| 3 | 2 | 3 |
| 6 | 4 | 4 |
| 9 | 6 | 7 |
| 12 | 8 | 8 |
| 15 | 10 | 11 |

The [load proof](CoreCosts.lean) uses the full graph as a walk.
For odd `q`, append three full walks to a solution at `q − 1`.
The load is at most `2q + 1`. The threshold excludes load `2q`.

For even `q`, suppose that the load is below `2q`.
Add three full walks. This gives a load of at most `2(q + 1)`.
This contradicts the threshold at the odd integer `q + 1 < d`.

## Counts other than multiples of three

For even `d`, the [same graph](BipartitePetersen.lean) gives an exact answer for **each** count `1 ≤ m ≤ 3d − 2`.
Write `m = 6t + r`, with `0 ≤ r ≤ 5`.

| Remainder `r` | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Minimum maximum load minus `4t` | 0 | 1 | 2 | 3 | 3 | 4 |

Start with the ceiling of `2m/3`. Add one if and only if `m ≡ 3` modulo six.
For each finite interval of counts, one graph gives these values on the full interval.

For the upper bound, start with `t` groups of six walks with load four in each group.
Use full walks for remainders one to three.
For five, remove one walk from a group of six.

For four, use the [four port tables](PetersenFour.lean).
Each walk uses each path one or more times. Each path step has total multiplicity at most six.
Each triangle edge has total multiplicity at most three.

In each row, each port other than the root has a neighbor of lower rank on a used edge.
This certifies connectivity. The [step lemma](RailMultiplicity.lean) expands these counts along paths of all positive lengths.
The bipartite expansion keeps the load at most three on each edge.

For the [lower bound](CoreResidues.lean), suppose that a list saves one unit of load.

- For `r ≤ 3`, add `3 − r` full walks. This gives `6t + 3` walks at load at most `4t + 2`.
- For `r = 4`, remove one walk. This gives the same contradiction.
- For `r = 5`, add four walks at load three. This gives `6t + 9` walks at load at most `4t + 6`.

In all three cases the count is `3q` for odd `q < d`.
The threshold excludes load `2q`.

## Why the expansion preserves each count

Start with a half-integral subtour point `x` on three or more cities.
Use the 4-regular multigraph with `2x` copies of each edge.
An [Euler circuit](SingleRotation.lean) orients its edges with two incoming and two outgoing at each city.

Replace each city by [eight vertices](CompactUniformLift.lean).
Use the complete bipartite graph with four vertices in each class. Remove two disjoint edges.
The four vertices of degree three are the terminals.

Attach incoming edges to the two terminals in one class and outgoing edges to the two in the other.
Parallel edges have distinct terminals. Each edge has weight one half.

The [visit order](CompactCircuits.lean) gives a Hamiltonian cycle. Its complement consists of squares.
Thus even the example on 360 vertices has this property.
The [two-budget theorem](SquareComplement.md#prescribe-copies-of-the-hamiltonian-cycle) gives an exact test with prescribed copies of the cycle.

A nontrivial cut that splits no block has four or more edges by the subtour constraints.
A cut that splits a block crosses three or more internal edges.
All cuts have even size. Thus this cut has four or more edges.

Take `3q` walks on the base multigraph with load at most `2q` on each edge copy.
[Parallel edges](ParallelLoads.lean) give the equivalent budget `4q x` on city pairs.

At each block, mark each terminal if its external edge has odd multiplicity in a walk.
Each walk marks an even number of terminals.

The [local lemma](CompactThreeParities.lean) treats three walks at a time.
For each triple of even terminal sets there are three connected spanning subgraphs of the block.
Each subgraph has its specified set of odd vertices. No internal edge belongs to all three subgraphs.
The Lean kernel checks 32 candidate edge masks and all 512 ordered triples of terminal sets.

Group the walks in threes. At each block apply this lemma to each group.
The internal load is at most `2q`. External loads stay fixed.
The [parity and connectivity proof](RegionParity.lean) gives connected even walks after substitution.
To recover the base walks, contract each block and discard the internal edges.

For a list of `m` walks, use groups of three and process each remaining walk as a single walk.
Each [single walk](CompactThreeParities.lean) needs at most one copy of each internal edge.
Thus the [same expansion](CompactExact.lean) preserves feasibility at each integer load limit `B` with `2m ≤ 3B`.
The base budget on each city pair is `2B x`. The expanded budget on each graph edge is `B`.
It also preserves the objective for costs pulled back from the base cities.

Apply this to the [Petersen expansions](PetersenWalks.lean) with shortest path length `d` on `n` cities.
This gives the claimed threshold. The 360-vertex example has `d = 2` and `n = 45`.

## Scope

Consider the uniform half point on the 360-vertex graph.
For three equally weighted walks, the best factor on edge use is two.
Some edge has load three or more. Its average use is one or more, at minimum two times its weight.

Three copies of the full graph give this factor.
Six walks give four thirds.

This is a restriction on the number of walks and their edge loads before shortcuts.
It gives no lower bound of two on a metric TSP ratio.
The [split question on the 15-vertex line graph](PetersenSplit.md) requires a parity condition.
[Wang, Section 7.5](https://zenodo.org/records/24630526/files/Wang-Fixed-Terminal-Metric-TSP.pdf#page=21)
treats a Petersen expansion with unit and half edges.
The graph here has only half edges. The half-integral conjecture at `4/3` remains open.
