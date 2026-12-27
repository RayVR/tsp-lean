# Eighteen tours from three trees after contraction

[Price test](CheaperColor.md) · [Edge pairs](PairedPrices.md) · [Limit on three subsets](PricedMatchings.md)

**One set of eighteen tours works for all symmetric metrics.**
The cost of the contracted edges determines the bound.
The proof permits graphs without parallel edges.

## The bound

Use paths of zero or more steps. Each path has two ports, one at each end.
For a path with zero steps, the [tour proof](PortLoadTours.lean) uses the same city at the two ports.
Join the ports in one cycle of cap edges.
Contract each path to a label. The cap edges form a quartic graph with a specified Euler circuit.

Count each copy of an edge.

Select a set `K` of cap edges that leaves three disjoint spanning trees after contraction.
The equivalent partition condition is `m ≥ 3(b − 1)`.
Here `m` counts the edges between parts of a partition into `b` parts that respects `K`.
The [partition proof](ThreeConnections.lean) permits each tree to use `K`.
[Minimum cut six](ThreeTreeFlow.lean) after contraction suffices.

Let `R` be the sum of the path costs, `W` the sum of the cap costs and `L` the cost of `K`.
The [tour theorem](TreeCapTours.lean) gives

```text
sum of eighteen tour costs  ≤  24R + 11W + 16L
mean tour cost              ≤  (4/3)(R + W/2) − (W − 16L)/18.
```

Use the paths, the circuit and `K` to select the tours before the choice of metric.
The paths can have different lengths.
The value of a point with unit path weights and half cap weights is `R + W/2`.
Thus `16L ≤ W` gives the four-thirds bound for this point.
For free `K` the saving is `W/18`.

For example, suppose that each nontrivial cut of the quartic graph has size six or more.
Here a nontrivial cut has two or more vertices on each side.
If `K` meets each vertex, each side of a cut after contraction has two or more initial vertices.
The theorem then applies. Thus a perfect matching of cost at most `W/16` suffices.

## One flow and three changes

Use [three connections](ThreeTreeFlow.lean) that share only edges of `K`.
Give bit one to the edges of the first tree in `E ∖ K`.
Give bit zero to the edges of the second tree in `E ∖ K`.
Use the third tree and `K` to correct parity at all vertices.
The resulting set `X` has even degree at each vertex.
Each of `X` and its complement connects the graph with `K`.

Alternate the colors of the circuit to get a second even set `Y`. Put `Z = X △ Y`.
Let `D` contain the labels where `X` changes color.
The set `Y` changes at all labels. The set `Z` changes on `V ∖ D`.
Each label occurs in two of the three subsets.

Write `f(A)` for the minimum price of a connection of the components of `A`.
Include isolated vertices. Put `C = f(∅)` and `B(A) = f(A) + f(E ∖ A)`.
The [triangle inequality](RepairTriangle.lean) gives

```text
B(Y) + B(Z) ≤ C + B(X).
```

Use the cheaper color of each division after addition of two copies of a minimum connection.
Its cost is at most the mean of the two costs, which is `W/2 + B(A)` for division `A`.
The [sum for the three subsets](ChangeTriangle.lean) is at most `3W/2 + C + 2B(X)`.
Thus **`2C + 4B(X) ≤ W` suffices** even without the three trees.

Each color of `X` needs only the edges of `K` in the other color. Thus `B(X) ≤ L`.
The three trees give `3C ≤ W + 2L`.
The [mean cheaper cost](UnpairedPrices.lean) is at most `(11W + 16L)/18`.
One choice of `D` works for all price tables.

## From six colors to eighteen tours

Use the six sets `X,Y,Z` and their complements as rows.
Each edge occurs three times. Each port has odd incidence four times.
The argument below selects all connections before the choice of prices.

Select a spanning tree `T` and a set `P` of paid edges.
Give the edges in `P` unit cost. Give all other edges zero cost.

Contract the free edges. For each row, the deficit is the number of components minus one.
The triangle inequality gives this upper bound on the sum of the six deficits.

```text
|T ∩ P| + 2|K ∩ P|.
```

This holds for each `P` with the same six sets.
The [integral partition theorem](RepairPack.lean) selects all the connections at the same time.
[One copy of `T` and two of `K`](SixColorRepairs.lean) suffice for all six repairs.
Add two copies of each repair edge. The [port counts](SixPortRows.lean) stay unchanged.

Repeat with each of the three trees. Each edge in `E ∖ K` occurs nine times before repairs.
The repairs add at most two uses. On `K` the upper bound is `9 + 2 · 9 = 27`.
The [eighteen rows](TreeCapTours.lean) also work for several cap cycles of even length if the graph is connected.

Use one copy of each path at odd ports. Use two copies at even ports.
The total for each path is `12 + 2 · 6 = 24`.
All rows are connected and even. [Shortcut each row](PortLoadTours.lean) to get the fixed tours.

## Limits

Uniform positive cap prices illustrate the restriction. Let the graph have `n` labels and `2n` cap edges.
The number of vertices after contraction is `≥ n − |K|`.
The three trees give `3(n − |K| − 1) ≤ 2n − |K|`.

Thus `|K| ≥ (n − 3)/2`. For `n > 4` this exceeds the allowance `n/8` at uniform prices.
The same count applies to the mean of several choices of `K`.
This gives no lower bound on the best tour.

The simpler condition `2C + 4B(X) ≤ W` has a related limit.
At unit prices `C = n − 1` and `W = 2n`.
The condition forces the integer `B(X)` to be zero.
In a loopless quartic graph, two connected even colors must each be a Hamiltonian cycle.
Thus this estimate alone cannot handle all quartic graphs.

The [matching construction](PricedMatchings.md) rules out the choice `V,D,V ∖ D` for some nonuniform prices.
Even a mixture of these triples costs too much there.
The general test permits other lists with the same individual probabilities.
