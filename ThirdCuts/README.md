# Nine tours for weights in thirds on a tree of tight cuts

[Tour theorem](Tours.lean) · [Binary cuts](../BinaryCuts.md) · [Open statements](../FourThirds.md)

## The theorem

Let `x` be a subtour point with integral `3x`.
Use a tree with the cities as leaves and degree three at each other vertex.
Require cut weight two for each tree edge. The shape and depth are arbitrary.

A list of **nine fixed tours** has total cost at most `12 c·x` for each symmetric metric `c`.
The cheapest one for the given metric costs at most `(4/3)c·x`.
The [Lean theorem](Tours.lean) applies to each specified start city.
One such tree suffices. The strict cycle-cut condition also supplies a tree.

Before shortcuts there are nine connected even spanning subgraphs of the copies of `3x`.
Each copy occurs in **four** subgraphs. The total edge counts equal `12x`.
The number of rows must be a multiple of nine if an entry is `1/3` or `2/3`.
Indeed, the mean use of that edge is then `4/9` or `8/9`.
The divisibility assertion concerns the exact mean before shortcuts.

## The contact triples

Root the tree at a leaf `o`. The remaining branch has all the other cities as leaves.
At each node of this branch the boundary has six contacts. Each parallel copy counts as one contact.
At a split into children `A,B` use the following three sets.

| Set | Ends |
| --- | --- |
| X | From A to the exterior of the parent |
| Y | From B to the exterior of the parent |
| Z | Between A and B |

The boundaries are `X ∪ Y`, `X ∪ Z` and `Y ∪ Z`.
Each has size six. Thus each of the [three sets](Shore.lean) has size three.
The new triple `Z` must meet each row to connect the two children internally.

## Twelve patterns

Give each contact a subset of four of the nine rows.
Write that subset as a nine-bit integer. Bit zero denotes the first row.
Each line below lists a pair of triples on a boundary.

| First triple | Second triple |
| --- | --- |
| `15, 83, 99` | `141, 308, 390` |
| `15, 83, 99` | `197, 344, 418` |
| `15, 83, 99` | `204, 337, 418` |
| `15, 83, 99` | `209, 356, 394` |
| `15, 209, 225` | `86, 267, 354` |
| `15, 209, 225` | `210, 325, 424` |
| `71, 153, 225` | `78, 306, 323` |
| `71, 153, 225` | `90, 300, 329` |
| `71, 153, 225` | `195, 360, 404` |
| `71, 153, 225` | `225, 330, 404` |
| `71, 153, 225` | `226, 332, 401` |
| `195, 332, 432` | `195, 340, 424` |

The [pattern rule](Patterns.lean) uses one permutation of the rows for the two triples.
The triples can exchange positions. Each triple has an independent order.
Each row occurs an even number of times on the boundary.
The last pattern meets each row. Use it at the boundary of the external city.

## Why one new triple suffices

Each child has a prescribed division of its six contacts into two triples.
An internal child gets this division from its own children. At a leaf each division suffices.

Up to exchange of the two sides, the division at `A` keeps `X,Z` or exchanges one contact from each.
The division at `B` has the same property for `Y,Z`.
If the two children exchange contacts, they can mark the same contact of `Z` or two different contacts.
The [alignment lemma](Alignment.lean) proves that these choices exhaust the possibilities.

| Choice | Count |
| --- | ---: |
| No exchange | 1 |
| One child exchanges one of three initial contacts | 6 |
| Two exchanges, with the same new contact | 9 |
| Two exchanges, with different new contacts | 9 |

For each of the twelve patterns and 25 cases, the [table](Exchange.lean) supplies a single triple `Z`.
Lean checks that it meets each row and that the two divisions give permitted patterns.
Each table entry gives the three masks in its lowest nine hexadecimal digits.
The next two groups of 32 digits give the two changes of order.
Each change gives a pattern, a side, two slot permutations, a row permutation and the inverse permutations.

The kernel checks the equalities directly. The proof requires no search program.

The [joint assignment](Joint.lean) changes only the three contacts in `Z`.
[Induction](Tree.lean) gives even degree at each leaf.
In each row a new contact connects the two children. The external city also has a contact.
The [tour proof](Tours.lean) uses metric shortcuts for each row.

## Scope

The [eight-city point](../BinaryCuts.md#a-limit-of-convexity) has no convex decomposition into half-integral points.
The theorem covers that point and arbitrary additional binary splits of its leaves.
At each split give three of the six initial copies to each new city.
Join them by three new copies. The previous cuts and the new singleton cuts are tight.

To check feasibility, select a cut that separates the two new cities.
If it isolates one city, it has six copies.

In the other cuts let `b` count the cut copies between unchanged cities.
Before the split the two positions of the initial city give cuts of mean size `b+3`.
Each previous cut has size `≥ 6`. The new cut has size `≥ b+3`.

Contraction of a tight pair preserves feasibility and half-integrality.
Thus a half-integral decomposition of the larger point would give one on the eight cities.

The [auxiliary graph obstruction](../LadderPrices.md) concerns individual laws after a different assignment.
The proof here uses the given edge copies.
The local table gives no rule for arbitrary denominators or for nodes with more than two children.
