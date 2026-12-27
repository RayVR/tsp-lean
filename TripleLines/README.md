# Repeated joins on six links

[One join](../ThreeLines.md#twelve-tours-across-a-six-edge-join) · [Conjectures](../FourThirds.md) · [Proof of the reserve](Repeated.lean) · [Proof of the ratio](FactorRank.lean)

## Eighteen tours at eleven ninths

The [one-join theorem](JoinedTours.lean) permits cycles away from the links on the two sides.
Its conclusion does not supply all the hypotheses for a second join.
A different estimate permits an arbitrary number of joins.

**Theorem in Lean.** Use six even rows in three complementary pairs on a loopless quartic graph.
For a set `P` of paid edges, add all free edges to each row.
Let `D(P)` be the sum of the six component counts minus six.
Use a host graph with the [reserve](Rows.lean). For each `P` it satisfies

```text
D(P) = 0    or    2D(P) + 4 ≤ |P|.
```

Use these conditions on the **new piece** before the join.

1. It is loopless and has a proper four-edge coloring.
2. Each pair of colors forms a connected factor. Thus each of the six factors is a Hamiltonian cycle.
3. Delete one color. In each of the four cubic graphs, each cut with two or more cities on each side has four or more edges.
4. Select three edges of distinct colors with six distinct ends.

Select three edges on the host. Match them to the three edges of the piece.
Each of the three row choices must agree on matched edges.
For two graphs with proper colorings, distinct colors on each triple suffice. Permute the four color names on the new piece.

Delete each matched pair of edges. Join the two ends on one side to the two ends on the other.
The two orders are possible for each pair. The links inherit the three row choices of the deleted edges.
On the host, the selected edges can have common ends. They can include links from previous joins.

| Condition on the initial host | What survives each join | Tour bound for all symmetric metrics |
| --- | --- | --- |
| Reserve | [Reserve](Repeated.lean) | [Twelve tours](Tours.lean) at `4/3` with a saving of one sixth of the cost of four specified edges |
| Reserve and `3D(P) ≤ card(P)` | [The two inequalities](FactorRank.lean) | [Eighteen tours](FactorRank.lean) at `11/9` |

Six connected even rows in complementary pairs satisfy the initial tests with `D(P) = 0`.
The [new test](FactorRank.lean) gives one list for all metrics at each requested start.
The [degree identity](JoinedTours.lean), [loop exclusion and cut bound](Passage.lean) give a feasible point of weight one half on the result.

The result can have many components in a single row.
Some results admit no coloring with the [two cubic cut properties](../ThreeLines.md#result).

## Why the repair costs do not accumulate

Use a label for each component in each of the six tests. Each free edge has equal tuples at its ends.
In its own row, an active edge always has equal labels at its ends.
Each binary choice separates the three selected edges into one and two.

Remove the selected edges of the new piece.
The row with one edge removed remains connected. The row with two edges removed has two paths.
If its label is nonconstant on the piece, the labels on the two paths are different.
This is a split. The number `m` of splits is at most three.

**[Cost of the splits](FactorPrice.lean).** If `m > 0`, then `2m+3` or more internal edges have different tuples.
This gives `3m` or more edges for `m ≤ 3`. The proof uses the [seven cuts](#the-seven-cuts) below.

**[Reduction to the host](Repeated.lean).** In each split, identify the labels on the two paths.
The sum of the six deficits decreases by at most `m`.
Each row has a constant label on the piece. An active link transmits it to the host.
Each row has an active link. Thus all labels occur on the host.

Include the three deleted edges on the host. Pay for the set `Q` of edges with different tuples. Each restored edge in `Q` has a link in `P`.
Indeed, two free links would give equal tuples through the new piece.
The [rank inequalities](FactorRank.lean) follow.

```text
D(P) ≤ D_host(Q) + m,           |Q| + 3m ≤ |P|.
```

Thus `3D_host(Q) ≤ |Q|` gives `3D(P) ≤ |P|`.
A positive host deficit also gives the reserve on the result by the same calculation.
If the host deficit is zero but `m > 0`, a split forces two different labels on the host before identification.

The host has minimum cut four by the [reserve](Rows.lean). Removal of three edges leaves it connected.
Thus one internal host edge has different tuples before identification.
With the `2m+3` edges on the new piece this gives the reserve.

**[Tour calculation](FactorRank.lean).** Use each of the six rows three times.
The inequality `3D(P) ≤ |P|` permits [disjoint connectors](../RepairLaw.lean) for the eighteen rows.
Each edge occurs nine times initially. A doubled connector adds at most two copies.

Thus the mean use is at most `11/18`, which is `11/9` times one half. Metric shortcuts keep this bound.

## The seven cuts

For each split give the two paths different bits. This gives a cut in the closed new piece.

* [Each cut has width eight or more](SplitCuts.lean). The two deleted edges of this row cross.
  They are disjoint. Thus two or more vertices lie on each side.
  Each of the two colors has one exit. All four counts have the same parity by the perfect matchings.
  Deletion of one of the other colors leaves four or more exits. Thus each of those other colors has three or more.
* [The sum of two different cuts](SplitCuts.lean) modulo two has width six or more.
  The two rows share a color. On that matching their cuts cross only the same selected edge.
  Thus the sum misses the matching. If nonconstant, each side has two or more cities.
  The sum cannot be constant. The same cut would then meet a union of three colors only on the three selected edges.
  This contradicts the cubic cut hypothesis. Add the four cubic inequalities and divide by three.

One cut uses eight or more edges. Two use `(8+8+6)/2 = 11` or more edges.
For three cuts, add the widths of their [seven nonempty binary sums](SevenCuts.lean).
Each edge of the union occurs four times.
If the sum of all three is nonconstant, its width is four or more. This gives the lower bound

```text
ceil((3·8 + 3·6 + 4)/4) = 12.
```

If that sum is constant, each edge in the union occurs two times in the three initial cuts.
They again use twelve or more edges.
Remove the three selected edges. The lower bounds for `m = 1,2,3` are `5,8,9` in that order.

## A family with three losses at each join

**Written construction.** The Lean theorems above apply for arbitrary input orders.
The example below gives inputs of unbounded order and explains why the repair step has a role.

Use two copies of the residues modulo a prime `p ≥ 5`.
Choose four distinct offsets. Color `s` joins each left `x` to right `x+s`.
Each pair of colors gives a Hamiltonian cycle. Two steps add a fixed nonzero residue.

Consider a nonconstant cut of size three or less in a cubic triple.
Each pair of the three colors crosses two or more times. Thus each color has one exit.
One side has `b` right cities and `b+1` left cities. Each of the three inverse offsets maps the right set into the left set.

Let `1 ≤ b ≤ p−2`. Translate and scale the sets to make the first two shifts zero and one.
Their union has size `b+1`. Thus the right set has only one run in the cyclic order.
Its two translates fill an interval of size `b+1 < p`.
Only two translates of an interval of size `b` fit there. This contradicts the three distinct shifts.

The other values of `b` give a singleton side. Thus the cubic condition holds.
For three chosen offsets `s` select the edges from `s` to `2s`. Their six ends are distinct.

Start with one such graph. Add a second by the three selected edges.
Match equal colors and join opposite classes. For the next join use the three links at the left ends of the last added piece.
Continue with new pieces.

In each double row the two selected edges have opposite directions along their common cycle relative to the bipartition.
Their removal gives a path between the left ends and a path between the right ends.
This occurs on each side. The links close two disjoint cycles.
The two links for the next join lie on one of these cycles. Thus the next join has the same effect.

After `t` joins each of the three double rows has `t+1` components.
Each single row stays connected.
The components here refer to the rows before repair, with all edges paid.

The pieces form a ring with three links across each gap.
From three pieces on, three nonempty consecutive groups give three even shores of width six.
The [coloring obstruction](../ThreeLines.md#why-a-choice-of-coloring-cannot-suffice-for-the-cut-test) applies.
The [eighteen-tour bound](FactorRank.lean) applies.

## What remains open

The proof uses the paths to cover all the new cities.
If a row also has cycles, those cycles and the paths can compete for the same repair edges.
A proof for general six-edge cuts must control their joint cost.

The [network theorem](../SixBlocks/README.md) allows cycles away from the six links under internal cut bounds on bipartite blocks.
It preserves the repair capacities of the quotient and leaves one spare internal edge per block.
It does not require the six factors of a proper coloring.
