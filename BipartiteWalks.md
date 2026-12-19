# Exact walk counts on simple bipartite graphs

A simple bipartite 4-regular, 4-edge-connected graph on 360 vertices has the following properties.

- Two copies of every edge do not suffice for three connected spanning even multigraphs.
- Four copies of every edge admit a partition into six such multigraphs.

There is no prescribed split at a vertex. There is no bound on the multiplicity of an edge in one member.

## The threshold

A walk here means a connected spanning multigraph with even degrees.
It can use any number of copies of an edge of the graph.
The load of an edge is the sum of its multiplicities in the walks.

Choose integers `d ≥ 1` and `n ≥ 15(d + 1)`.
The [threshold theorem](BipartitePetersen.lean) gives one simple bipartite 4-regular, 4-edge-connected graph on `8n` vertices.
On this graph the next three conditions are equivalent for every positive integer `q`.

1. There are `3q` walks with load at most `2q` on each edge.
2. The multigraph with `2q` copies of each edge admits a partition into `3q` walks.
3. Either `q` is even or `q ≥ d`.

For the [partition step](CoreExact.lean), subtract the walks from the multigraph in the second condition.
All residual degrees are even. Add the residual edges to the first walk.
Its support remains connected, and its degrees remain even.

For even `d` and `1 ≤ q < d`, the minimum possible maximum load is exactly `2q + (q mod 2)`.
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
For even `q`, a load below `2q` would permit three more full walks at load at most `2(q + 1)`.
This contradicts the threshold at the odd integer `q + 1 < d`.

## Why the expansion preserves every count

Start with any half-integral subtour point `x` on at least three cities.
Use the 4-regular multigraph with `2x` copies of each edge.
An [Euler circuit](SingleRotation.lean) orients its edges with two incoming and two outgoing at each city.

Replace each city by [eight vertices](CompactUniformLift.lean).
Use the complete bipartite graph with four vertices per class. Remove two disjoint edges.
The four vertices of degree three are the terminals.
Attach incoming edges to the two terminals in one class and outgoing edges to the two in the other.
Distinct terminals separate parallel edges. Each edge now has weight one half.

A cut that separates whole blocks has at least four edges by the subtour constraints.
A cut that splits a block crosses at least three internal edges.
Every cut has even size, so this cut also has at least four edges.

Take `3q` walks on the original multigraph with load at most `2q` per edge copy.
[Parallel edges](ParallelLoads.lean) allow the equivalent budget `4q x` on city pairs.
At each block, mark the terminals whose external edges have odd multiplicity in a walk.
Each walk marks an even number of terminals.

The [local lemma](CompactThreeParities.lean) treats three walks at a time.
For any three even terminal sets there are three connected spanning subgraphs of the block.
Each subgraph has its prescribed set of odd vertices. No internal edge belongs to all three subgraphs.
The Lean kernel checks 32 candidate edge masks and all 512 ordered triples of terminal sets.

Group the walks in threes. At each block apply this lemma to each group.
The internal load is at most `2q`. External loads stay fixed.
The [parity and connectivity proof](RegionParity.lean) gives connected even walks after substitution.
Conversely, contract each block and discard the internal edges.

Thus the [same expansion](CompactExact.lean) preserves the feasibility of every count `3q` at its respective budget.
It also preserves the objective for costs pulled back from the original cities.
Apply this to the [Petersen expansions](PetersenWalks.lean) with shortest path length `d` on `n` cities.
This gives the claimed threshold. The 360-vertex example has `d = 2` and `n = 45`.

## Scope

For the uniform half point on this support, the best coordinatewise factor for three equally weighted walks is two.
Some edge has load at least three. Its average use is at least one, twice its weight.
Three copies of the full graph attain this factor.
Six walks already attain four thirds.

This is a restriction on the number of walks and their edge loads before shortcuts.
It gives no lower bound of two on a metric TSP ratio.
The [split question on the 15-vertex line graph](PetersenSplit.md) requires an additional parity condition.
[Wang, Section 7.5](https://zenodo.org/records/24630526/files/Wang-Fixed-Terminal-Metric-TSP.pdf#page=21)
treats a Petersen expansion with both unit and half edges.
The graph here has only half edges. The half-integral four-thirds conjecture remains open.
