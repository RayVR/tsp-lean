# Six choices on a six-edge cut

[Port partition](BoundaryPrices/Internal.lean) · [The one-sixth bound](BoundaryPrices/SixRows.lean) · [Vertex prices](SixPorts/PairLaw.lean) · [First repair costs](#the-half-edge-shortfall)

**[A different theorem with twelve tours](ThreeLines.md#twelve-tours-across-a-six-edge-join).**
When the two closures meet the stated color and cut conditions, the [combined repair proof](TripleLines/Price.lean) pays for all components.
Cycles with no active pin can occur. All three selected pairs of paths can disagree.
This result uses a common budget on the whole graph.
The result below applies to one shore with a visibility hypothesis.

## What one sixth pays for

Use a shore `S` without the root in a quartic atom.
Six edges leave `S` at six distinct vertices. No edge of the cut touches the root.
A partial row gives colors and a set of repair edges. No repair edge crosses the cut.

Each color has even parity at each vertex of the shore.
After the initial repair, each component of each color must have a boundary end of that color.
This condition is **visibility**. A repair edge is available to each color.

**Theorem in Lean.** Partition the six ports into two triples as specified below.
Select a pair in a triple for the less frequent color. This gives six choices.
Use one visible row for each choice. Each row can have a different majority color.

* At most one new internal edge in each row suffices to connect the full shore in each color.
* The sets of new edges are pairwise disjoint.
* Each completed row works with [all local exterior actions](BoundaryPrices/Interior.lean) that agree on the cut.

The [six-row theorem](BoundaryPrices/SixRows.lean) also has a probability version.
Use arbitrary real probabilities on the visible rows with mass `1/6` for each choice.
A refinement keeps the full row law. Each internal edge has probability `≤ 1/6` in the new repair.
This gives one law for all edge costs. The bound excludes the initial repairs.

For a [total budget](BoundaryPrices/README.md#the-two-sums), the exterior can accept a split or pay for a connection.
The [two sums](BoundaryPrices/Pool.lean) use the remaining capacity after visibility.
The six minority pairs increase the coefficient for internal edges from three to four.

## The choice of triples

Use the graph internal to `S`. Its [minimum cut has size three or more](BoundaryPrices/Atom.lean).
A singleton has at most one port. For larger parts, add the two cut bounds of six and subtract the six external edges.
The result is two times the internal cut size.

If an internal cut of size three divides the ports into two triples, use those triples.
In the absence of such a cut, use an arbitrary partition into triples.
The choice depends only on the shore.

**Proof.** Two internal cuts of size three cannot cross.
A cut of size three leaves each side with internal cuts of size two or more.
Indeed, divide one side into two nonempty parts. The sum of their cut sizes is three plus two times the number of edges between them.

The sum is six or more. A cut that divides each side thus has size four or more.

An internal cut of size three has an odd number of ports on each side by parity.
To split four ends equally it needs three ports on each side.
All such cuts give the same partition of the ports by [the noncrossing result](BoundaryPrices/Internal.lean).
For the six choices, one full triple is in the majority color. No such cut can split it equally.

## Distinct repair edges

The two minority ends must be together by visibility and parity.
If the majority color is disconnected, the four majority ends split into two pairs.
The two components give an internal cut. [Each edge of this cut](BoundaryPrices/Interior.lean) connects the two components.
The choice of triples gives four or more edges in the cut.

Use [Hall's theorem](BoundaryPrices/Conflicts.lean) on the rows with a split.
A union of six or more candidate edges suffices for all six rows.
Next let the union have size five or less.

Two candidate cuts in this union each have size four or more.
Their symmetric difference has size at most two.
It is itself a cut. Thus it is empty and the cuts give the same partition of `S`.

A [fixed partition](BoundaryPrices/Triples.lean) splits the majority ends equally for at most four choices.
To see this, count the ports of each triple on one side.
If a triple lies on one side, its full inclusion cannot give a split.
If the partition divides each triple, each divides into one and two. For a given full triple at most two indices from the other triple can complete a split.
Thus the union has four or more edges for at most four rows.

For real laws, let `Z` be a set of paid edges.
Select the indices of rows with a split and all candidate edges in `Z`.
[The same argument](BoundaryPrices/Conflicts.lean) bounds the number of distinct indices by `|Z|`.
Their total mass is at most `|Z|/6`. The [capacity test](RepairRectangles.lean) gives a joint law.

## The same six choices for all marked comparisons

**Vertex theorem in Lean.** Use the [six-stub model](SixPorts/Linear.lean) with distinct stub vertices, no loops and internal cuts of size three or more.
At each vertex mark a pair of ends. For each partition into two triples the [pair law](SixPorts/PairLaw.lean) has these properties.

* Each minority pair in a triple has probability `1/6`.
* Each marked pair differs with probability `2/3`.
* Each pair of pins, even at different vertices, differs with probability `≤ 2/3`.

Select one triple with probability `1/2` for each.
Use [the split graph](SixPorts/Split.lean) with those three stubs at a new vertex.
The other three stubs have bit zero.
Each internal pin, each selected stub and each marked comparison has bit one with probability `2/3` by [the dart law](SixPorts/Law.lean).

Parity at the new vertex gives zero or two ones on the three stubs.
Their mean count is two. Thus the three possible pairs have equal probabilities.
For two pins with mean `2/3`, a disagreement requires a zero at one of them.
The two zero probabilities sum to `2/3`. A pin of constant value zero also gives the required bound.

## The half-edge shortfall

**Written obstruction for the specified internal frequencies.**
The pair law alone gives no visibility guarantee. Its bit one is the minority color.
On a shore of `n` vertices there are `m = 2n − 3` internal edges.
Each has bit one with probability `2/3`.

Thus the majority color has mean `m/3` internal edges.
Even with all the repair allowance, its mean edge count is at most

```text
m/3 + m/6 = m/2 = n − 3/2.
```

A connected shore needs `n − 1` edges. The shortfall is half an edge in expectation.
The obstruction holds with arbitrary correlations at these frequencies.
It applies to the requirement of full internal connectivity in each row.

The open problem allows different internal frequencies or a split that the exterior connects.
For the full price criterion the cost of visibility and the cost of all subsequent repairs must fit the same edge capacities.
The [test for joint compatibility](BoundaryFlags.md) allows the two sides to select the boundary law together.

For blocks with the [internal cut bounds](SixBlocks/README.md), three complementary pairs give frequency `1/2` before repair.
The [joint estimate](SixBlocks/InternalPrice.lean) includes cycles away from the links.
At minimum cut six on the quotient, [twelve tours](SixBlocks/Network.lean) save on every link.

The [local degree criterion](SixBlocks/README.md#exact-extension-criterion) needs only the full cut bound for subsets of the shore.
A [seven-city obstruction](SixBlocks/README.md#why-two-boundary-colors-do-not-suffice) rules out the internal rank estimate at arbitrary prescribed pairs of minority links.
