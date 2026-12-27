# Find the blocks from individual edges

**[Tour theorem in Lean](Templates.lean).** Let `g` be a nonempty loopless quartic multigraph.
Each cut with two or more cities on each side must have six or more edges.
At each edge, find a copy of one graph in the table that contains one or more of its endpoints.
Use copies with at most half of all cities. At order eighteen or more this size test is automatic.

| Internal graph | Cities | Internal edges | Distinct repair choices |
| --- | ---: | ---: | ---: |
| Complete bipartite graph `K₃,₃` | 6 | 9 | [8](../SixBlocks/SixCities.lean) |
| `K₄,₄` without three disjoint edges | 8 | 13 | [12](../SixBlocks/EightCities.lean) |
| `K₅,₄` without the five edges below | 9 | 15 | [9](../OddRings/Nine.lean) |

For the last graph, label the two classes `0,…,4` and `5,…,8`.
Remove `06, 17, 28, 35, 45`.
Use [subgraphs](Copies.lean). The two ends of each edge can occur in either order.
Select the witnesses independently. There is no global bipartition or coloring hypothesis.

Give each edge copy a weight of one half. This gives a feasible subtour point `x`.
For each start, one [fixed list](Tours.lean) of tours satisfies

`mean cost ≤ (4/3)c·x − c(I)/96 − c(D)/12`

for each symmetric metric `c`.
Here `I` is the set of internal edges of the certified blocks.
The edges directly between distinct blocks form the set `D`.
The list has `48N` entries, where `N` counts the binary cycles of a quotient from the proof.
The two savings are functions of the costs on specified edges. They can be zero for a pseudometric.

## A test for larger blocks

The [general theorem](Local.lean) uses the same test at each edge.
Use a set `S` with these properties as a witness.

* The size of the set satisfies `5 ≤ |S| ≤ n/2`, where `n` is the order of the graph.
* The set `S` has six exits. No proper subset of three or more cities has six exits.
* Each [request](../SixBlocks/README.md#the-local-condition) at the exits has eight or more [distinct repair choices](Incidences.lean).

A request gives two exits one color and the other four the second color.
Color the internal edges. Each city must have even degree in each color, with exit ends included.
One selected internal edge must connect each color on `S` when added to it.
Different selections can use different internal colors.
Use all sets with these properties as the certified blocks.

**Proof.** Let `A,B` be two [minimal shores](Minimal.lean) with a common city.
If the intersection has at most two cities, each difference has three or more.
The sum of the widths of the differences is at most twelve by cut submodularity with one shore complemented.
The two widths must equal six. This contradicts minimality.

In the other case the intersection has three or more cities.
The order bounds give `n − |A ∪ B| ≥ |A ∩ B|`.
Thus the intersection and union each have width six or more.
Submodularity gives equality. Minimality gives `A = B`.

The complementary shore of each block has internal edges by the degree count.
A witness for such an edge gives a second block.

All external cities form an independent set because each edge touches a block.
The proof [identifies the cities and edges](Names.lean) and [matches each port](Ports.lean).
The two graphs [have equal cut widths and costs](Transport.lean).
The [theorem on independent external cities](../SixBlocks/README.md#independent-external-cities) gives the list and the two savings.

## The internal edge count

A set of `s` cities in the size range has at most `2s−3` internal edges by degree four and the cut bound.
Each graph in the table attains this maximum. Thus each copy is induced and has six exits.
On each proper subset of `r ≥ 3` cities, each template has at most `2r−4` edges.
The kernel [checks these counts](Small.lean).
By the [degree count](Sparse.lean), these subsets have width eight or more.

Degree four gives the number of exits at each city.
A [bijection at each city](Choices.lean) matches the template ports with the actual exits.
Thus the copy has all the repair choices of the template. The [copy theorem](Copies.lean) also applies to larger templates with these properties.

## Scope

The local test supplies the partition for the independent set theorem.
The class of graphs with a suitable partition stays the same.
If the graph has no six-edge shore in the size range, this test cannot apply.
The general case of bipartite expanders remains open.

The [path theorem](../LinkPaths/README.md) permits adjacent external cities when their two omitted classes differ.
With minimum cut six on the quotient, two disjoint triples of links can each give one such adjacent pair.
The general case of a matching of external edges still lacks a proof here.
