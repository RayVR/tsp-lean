# Four thirds for a sequence of tight chains

[Results by question](Results.md) · [The path change](UnitPaths.md) · [Limits of the construction](ProofAttempts.md#what-the-three-walks-must-share)

An edge can connect distant blocks.
The proof uses an increasing assignment and two parity corrections.
There is no bound on the number or size of the blocks, or on the denominator of the point.

## Statement

Let `x` be a symmetric subtour point on three or more cities.
Use an ordered partition `B₁,…,Bₘ` with `m ≥ 2` nonempty blocks. Order the cities in each block.
The cut of a tight set has weight two. Require two families of tight sets.

- Each nonempty suffix of each block is tight. This includes each complete block.
- Each union `B₁ ∪ … ∪ Bᵢ` for `i < m` is tight.

Write `δ` for the minimum distance between different cities in a symmetric metric `c`.

**Tour bound.** Some tour has cost at most

```
(4/3) c·x − (2/3) δ.
```

**Walk bound.** If `qx` has integer entries for a positive integer `q`, there are `3q` connected even spanning multigraphs.
Their total use of each edge `e` is at most `4q x(e)`.
The list is independent of the metric. The list can contain copies of the same walk.

For arbitrary real weights a single finite distribution gives the mean bound `(4/3)x`.
The total slack over the undirected edges is `2/3` or more.
Thus the mean number of edge uses before shortcuts is at most `(4n−2)/3` on `n` cities.

[Lean checks the three bounds](Spine/Theorem.lean) for a finite order of blocks of sizes `Lᵢ + 1`.
The theorems `walks`, `four_thirds` and `walk_law` use the same two families of tight sets.
A feasible point suffices.

## Replace each block by a path

[Apply](RailFold/Blocks.lean) the [unit path theorem](UnitPaths.md#all-tight-chains-on-the-same-cities) in each block of size two or more.
Apply the changes one after the other. Keep each singleton.

A change in one block keeps each edge with both ends outside that block.
It keeps the total from each other city to the block.
Thus all the required cuts in the other blocks and all cuts between groups of blocks keep their weights.

Let `y` denote the new table.
The changes preserve a common denominator.
A list with bound `K y` lifts to a list with bound `K x`.
For the metric proof they give a metric `d` with `d·y ≤ c·x`.
Each tour for `d` gives a tour for `c` of at most the same cost.

Each [price](UnitPaths.md#a-direct-metric-proof) on a path or contact between different cities is `δ` or more.
The same lower bound holds on a shortest path between different cities.

Give each block two ports. They are the two ends of the unit path, or two names for the city of a singleton.
Each port has one unit of external weight.
At a singleton, divide the incident mass equally between the names.
On a grid, give each name [`q` of its `2q` contacts](Spine/Contacts.lean). Do this independently at the two ends of each edge.

## The first assignment

Orient each external edge in increasing order of the block indices.
The first block sends two units and the last receives two.
Each interior block receives one and sends one.
Indeed, equality of the prefix cut weights before and after that block equates the two totals.
Their sum is two.

Use an assignment matrix with a source slot and a target slot for each interior block.
The first block has two source slots and the last has two target slots.
Give the last block a target slot for each port. Split the first source mass into two units.
Keep the edge labels in each cell.

All row and column sums are one.
By the Birkhoff theorem, sample a perfect assignment `Q` with these means.
In a cell select the edge in proportion to its weight.
For integer `qy`, use an integer split at the first block after multiplication by `q`.
A [regular bipartite edge coloring](RegularMatching.lean) gives `q` assignments with the exact counts.

The graph `Q` on the blocks is even and connected.
Each block other than the last has a forward edge. Each sequence of forward steps can continue to the last block.
At the last block `Q` uses one edge on each port.

## A second choice at each source

Select a second list `P` of edges. Pair its positions with those of `Q` by source slot.

- At the first block take one forward edge from each port.
- At an interior block take a forward edge from the port opposite the arrival port of `Q`.

The second rule gives the correct means. If the arrival mass at one port is `a`, its forward mass is `1−a`.
The probability of an arrival at the other port is also `1−a`.
When this port is required as a source, select an edge in proportion to its forward weight.

Thus each of `Q` and `P` has mean `y` on the external edges.
For the integer list, each port has as many requests as forward copies.
[Give one copy](Spine/Assignment.lean) to each request.

## Correct the parity

Work with one pair `Q,P` at a time. Keep the two lists distinct even if they select the same edge.

[Select a subset](Spine/Parity.lean) `F` of `P` in increasing block order. Initially it is empty.
If `Q` misses a port, make the number of contacts of `F` there odd.

At this step `P` has a forward edge at the missed port.
Add that edge if the current count there is even. If the count is odd, keep `F`.
Subsequent choices cannot change this count. The last block has no missed port.
At most one of the two `P` edges from the first block enters `F`.

Select `J ⊆ Q` such that `F+J` has even degree at each block.
For example, scan the blocks in the same order.
At a block with odd current degree, add one forward edge of `Q` to `J`.
The degree sum is even. Thus the last degree is even.

## Three walks

Start with these [rows of external edges](Spine/Rows.lean).

| Row | Edges |
| --- | --- |
| 1 | `Q` |
| 2 | `F + J` |
| 3 | `F + (Q ∖ J)` |

For each position in `P ∖ F`, find which of rows 2 and 3 has no corresponding `Q` edge.
Put two copies of its `P` edge in that row.
Omit this double at **one** such position of the first block.

Each row has even degrees on the blocks.
For rows 2 and 3 this follows from the choice of `J` and the parity of `Q`.
The doubles do not change parity.

Each row has a forward edge at each block before the last.
Each source position supplies an edge to each row, with one exception.
The first block has a second position that supplies all rows.
Thus each row connects the blocks.

In each row the two port counts of a block have the same parity.
Across the three rows each port count sums to an even number.
If `Q` uses the two ports, row 1 has odd counts there.
If `Q` misses one, row 2 has odd count there by the choice of `F`.
Thus **two of the three rows** have odd counts at that block.

Use one copy of each path step in those two rows and two copies in the other row.
This [connects all the cities with even degrees](Spine/Edges.lean). At a singleton the two ports coincide.

Each step has four uses. Each selected edge of each list has [two uses, with one double omitted](Spine/Totals.lean).
The expected total cost of the three rows is at most `4 d·y − 2δ`.
A row of at most one third of this cost exists.
Take metric shortcuts and lift the tour through the changes of blocks.

With `q` assignments the total use on each edge is at most `4q y(e)` before shortcuts.
Lift the resulting `3q` walks by the [integer repair](RailFold/Loads.lean).
The [same argument for means](UnitPaths.md#add-the-rows) lifts the real distribution.

## One distribution for all edge prices

A separate argument gives the total slack bound.
For an arbitrary real point and a fixed metric, [minimize on the same face](SupportExtreme.lean).
Keep all tight cuts. An extreme minimizer has a [common denominator](SubtourDenominator.lean).
The construction on this grid gives the tour bound with the same `δ`.
Different metrics can give different grids and tours.

To obtain a single [law of walks](Spine/Saving.lean), give each ordered pair its own nonnegative price.
Its budget is `(2/3)x(u,v)`. The two directions add to the undirected budget.
Use the shortest path distances on the undirected graph with these separate copies.
A route between distinct cities costs at least the minimum price of an edge between distinct cities.
Use that price as `δ`.

Expand the tour to a walk on the priced edges.
Remove loops and reduce counts above two by pairs as long as the edge stays present.
The walk costs at most the budget minus `(2/3)δ`.
Reserve two thirds of a cheapest edge between distinct cities.
Add that reserve to the load. Its cost fits the budget.

There are finitely many reduced walks and choices of the reserve edge.
For each nonnegative price vector some choice passes the cost test.

[Finite separation](JointRankLaw.lean) gives a common distribution with the same upper bounds on the mean loads.
Release the reserve and add the two directions.
The sum of the undirected mean loads falls by `2/3`.
The statement on `3q` walks uses the integer repair directly.

## Scope

On a ring of blocks the [ring bound](UnitPaths.md#sharp-bounds-for-chains-on-a-ring) also applies.
The prefix hypothesis here allows edges between blocks that are not neighbors.
The two families of tight sets give a binary tree of tight cuts.
Each branch joins two smaller tight sets.
Each tight cut missing from the tree crosses a tree cut.
Intersection and difference then give two smaller tight sets by uncrossing.

For half-integral points the [cycle cut theorem of Jin, Klein and Williamson](https://arxiv.org/abs/2211.04639) applies.
The construction here also uses real weights and gives a list size on each grid.

On a general [binary tree of tight cuts](BinaryCuts.md) the first assignment can fail.
The point can lie outside the tour hull on the contracted blocks.
The [prism example](ProofAttempts.md#what-the-three-walks-must-share) shows why this matters.

## Two orders across a tight cut

[An example without a common order](ProofAttempts.md#when-two-orders-are-necessary) · [A failed local rule](ProofAttempts.md#why-the-inherited-labels-can-block-the-next-split)

The four-thirds bound extends to **two** orders.
The two sides can select different contacts on their common cut.
On a [six-city prism](ProofAttempts.md#why-a-common-pair-can-be-impossible) the two choices **must** differ.
The new construction uses the full budget. The proof gives no separate credit for `2δ/3` here.

### Hypotheses and bounds

Use four nonempty ordered arms of blocks. Each side, red or blue, consists of two arms.
Order each arm from the cut to the tip.
Use these tight sets.

- Each nonempty suffix of cities in each block.
- Each nonempty suffix of complete blocks in each arm.
- The red side and its complement, the blue side.

Each side has a single order after contraction of the opposite side to one symbol.
Read the first arm in reverse order, then that symbol and then the second arm.
Each proper nonempty prefix is tight.

For `qx` integral with `q` a positive integer, **`3q` connected even spanning walks** have total counts at most `4qx`.
For arbitrary real weights a common finite law of walks has mean counts at most `(4/3)x`.
Thus for each symmetric metric there is a tour of cost at most `(4/3)c·x`.

[Lean checks these three statements](Graft/Theorem.lean).
The theorems `Graft.walks`, `Graft.four_thirds` and `Graft.walk_law` use the same tight sets.
The functions `side` and `arm` give each block two bits.
The restriction of a single total order to each arm gives the four orders from the cut to the tips.

### Separate choices

Replace the blocks by paths and use the ports as [above](#replace-each-block-by-a-path).
Use the resulting point `y`.
A contact is an edge between blocks. Keep the two port names even for contacts that cross the cut.

Each side selects its list `Q` by the [first assignment](Graft/Coloring.lean) in its order.
Give the first block a source slot for each port.
Give the last block a target slot for each port.
Each interior block has one slot in each direction.
The symbol for the opposite side has one slot for each arm.

The [tight cuts](Graft/Counts.lean) give mass one at each slot.
In particular each arm has weight one to the other arm of its side and one to the opposite side.
These weights follow from the two tight arm cuts and the tight side cut.

Each choice on a side contains two contacts across the cut.
It contains one internal contact in each of the following groups.

- At each block before the tip, group its edges to subsequent blocks on the same arm.
- The edges between the arms of a side form one more group.

The outward slots give one per group of the first type.
An arm of `b` blocks has `2b` incidences, of which `2(b−1)` stay in the arm.
One incidence goes to the opposite side. Thus one goes to the other arm of this side.

**Each** selection of one edge from each internal group [connects the blocks](Graft/Connected.lean) on that side.
The outward steps lead from each block to its tip. The edge between the arms connects the two components.

Each side selects an internal list `P`, with one entry for each group.
The means are the same as for the internal part of `Q`.
Keep the edge between the arms.
At a block before the tip, the `Q` contact in the inward slot is its arrival.
[Select the outward contact](Graft/Reserve.lean) of `P` at the port opposite that arrival.
The port weights give the required means by the [same count](#a-second-choice-at-each-source).

For integer `qy`, do this with `q` assignments on each side.
[All pairings](Graft/Distribution.lean) of the red and blue lists work.
For real weights use the finite distributions from the assignments, for example independently.

### Three rows with different contacts

Give each crossing contact chosen by the red side to rows red and green.
Give each crossing contact chosen by the blue side to rows blue and green.
If the two sides select the same contact, count it for each side.
The three crossing counts are `2,2,4`.

[Complete each side](Graft/Correction.lean) independently. Its row is the first row. The opposite side gives the second row.
Green is the third row on the two sides.

1. Give all internal `Q` contacts to the first row.
2. Start `F` empty. Process each arm in outward order.
   At a port missed by `Q`, make the count in `F` plus the second row's crossing contacts odd.
   If necessary, add the outward `P` contact at that port.
   No later change affects that port. Neither tip has a missed port.
3. Put `F` in both the second and third rows.
   Select `J` from the internal `Q` contacts to make the second row even on the blocks.
   This is possible because it has two crossing contacts and the internal `Q` contacts connect the side.
   Pair the odd blocks. Use the symmetric difference of paths between partners.
4. Put `J` in the second row and the remaining internal `Q` contacts in the third.
   For a group without a selection in `F`, put two `P` copies in the row without its `Q` contact.

Each row has a contact in each internal group and crosses the cut.
Thus it connects all blocks.
The first row has degree two on its own side. The second has even degrees by construction.
The [total count](Graft/Weights.lean) for each selection is two. Thus green also has even degrees.

If the first row has no contact at a port, `J` has none there.
The second row has odd count at that port by the choice of `F`.
If the first row uses the two ports, it has one contact at each.
At each block the two port counts have the same parity in each row.
Their totals in the three rows are even. Hence [exactly two rows](Graft/Assembly.lean) have odd counts there.

Use one copy of each path step in those two rows and two copies in the third.
This gives [even degrees and connectivity](Graft/Walk.lean) on the cities.
Across the three rows each path step has four uses.
Each internal contact has two uses for each selection in `Q` or `P`.
Each crossing contact has two uses for each selection in a side's `Q`.

Thus the exact total for `q` assignments is `4qy`. The expected total on the real table is `4y`.
[Lift the walks](UnitPaths.md#add-the-rows) to obtain the upper bounds for `x`.
Use metric shortcuts on a walk of at most the mean cost.

The Lean proof first constructs the full list on the integer grid.
For the real bound it uses an extreme minimizer and the [separation argument](#one-distribution-for-all-edge-prices) with reserve zero.
A separate test of 18,144 triples checked the counts and connectivity.
In 11,308 of them the two sets of selected crossing edges had no common edge.

### What remains open

The proof needs one degree-two assignment for each side, with the opposite side contracted.
An arbitrary binary tree can give a [prism on the contracted blocks](ProofAttempts.md#what-the-three-walks-must-share).
Such a prism has no tour law with the given means.
The ability to use different contacts at one cut does not supply these assignments deeper in a tree.
