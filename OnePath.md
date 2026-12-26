# One prescribed path and the cost of parity correction

[Exact test](PathFrequency.lean) · [Tree law](ReserveTrees.lean) · [Three tours](ReserveOmission.lean) · [Substitution](ReserveJoin.lean) · [Boundary laws](TripleCorners.lean)

## What one path gives

Let `G` be a loopless quartic multigraph of minimum cut four on `≥ 3` vertices.
Count each parallel edge. Delete a root and keep the four incident edges as pins.

Write `E` for the internal edges. Let `C` be a Hamiltonian cycle of `G`.
Write `P` for its two pins and `L` for the path on the other vertices.
No connectivity test applies to the complement of `C`.

An initial row has a tree off the root and a pair of root edges.
A join of its odd vertices makes the row even.
A marginal is the fraction of rows that use the edge copy in question.

**Exact test in Lean.** These conditions are equivalent.

1. Each cut of size four or six meets the complement of `C`.
2. There is a nonempty finite list of initial rows with half marginals.
   The frequency of `L` as the internal tree is `≥ 1/3`.
3. There is such a list with each root pair equally frequent and each repair marginal equal to `1/6`.
   A third of the rows use `L` with no internal repair.

The [necessity proof](PathFrequency.lean) uses only the internal half marginals.
The [sufficiency proof](ReserveTrees.lean) constructs `6k` rows for some positive integer `k`.
The law works for all costs. The root pair, the tree and the repair can be dependent.
The choice of `L` does not prescribe the initial root pair in those rows.
The list length can vary. The proof gives no guarantee that `k = 1`.

**Three tours in Lean.** Here the cut test applies only to cuts of size four.
Select one of the two root edges `d = uv` in the complement of `P`.
Three walks can omit `d` and have aggregate load two on each other copy.
Each has degree two at the root. Each remains connected after deletion of the root.

For `x = G/2`, the [same three shortcut tours](ReserveOmission.lean) satisfy

```text
c(T₁) + c(T₂) + c(T₃) + 2c(u,v) ≤ 4 c·x
```

for each symmetric metric `c`. The omission applies before shortcuts.
The construction can use the same internal sets for each choice of `d`.
Only the division of the repair edges and the root edges must be free to change.

## Why the two cut sizes occur

For a nonempty set `S` off the root, put `n = |δ_G(S)|` and `t = |δ_C(S)|`.
Include pins in the two counts. The two numbers are even.
The [degree counts](PathCounts.lean) give `2|S| − n/2` internal graph edges and `|S| − t/2` internal path edges in `S`.

Suppose that `L` occurs with frequency `α` in a list with half marginals.
Each other tree uses at most `|S| − 1` edges in `S`.
Hence

```text
|S| − n/4 ≤ α (|S| − t/2) + (1 − α)(|S| − 1).
2α(t − 2) ≤ n − 4.
```

At `α ≥ 1/3` this gives `3n − 2t ≥ 8`.
Thus `t < n` for `n = 4` or `6`.
The converse includes the repair budget.

### A six-edge cut that prevents the prescribed frequency

Take two disjoint triangles. Add a cycle of length six that alternates between the triangles.
The graph is simple and quartic. A singleton cut has size four. Each other cut has a shore with two or three vertices.
Each such shore has cut size `≥ 6`.

The cycle qualifies for the three tours. Its frequency as the prescribed internal tree is at most `1/4`.
Use the triangle off the root in the inequality above.
This example restricts one choice of path. It gives no obstruction to a different tree law.

## The reserve before the repair

One copy of `L` goes to the first row.
Split the remaining internal multiset `2E − L` into three connected sets `A,B,R`.
The first two are initial rows. Keep `R` as a reserve for parity.
For `m` vertices off the root, the multiset has `3(m − 1)` edges. Thus each set is a tree.

Use these fractional shares on the internal edges and on the pins.
Each column for a set gives the share of one edge.

| Requirement | Edge | `A` | `B` | `R` |
| --- | --- | ---: | ---: | ---: |
| Three walks | On `C` | 1/3 | 1/3 | 1/3 |
| Three walks | In the complement | 2/3 | 2/3 | 2/3 |
| Half marginals | On `C` | 1/4 | 1/4 | 1/2 |
| Half marginals | In the complement | 3/4 | 3/4 | 1/2 |

Each set receives total pin mass two. The pins only certify the internal rank inequalities.
For three walks the cut mass is `(2n − t)/3 ≥ 2`.
For half marginals the masses are `(3n − 2t)/4 ≥ 2` and `n/2 ≥ 2`.
These estimates give the two [packing tests](PathReserve.lean).

To see the rank bound, delete a set of internal edges.
Add the cut inequalities for all remaining components.
Subtract the two units on the pins. For `r` components the deleted edges have mass `≥ r − 1`.

The [rounding theorem](TreeMarginals.lean) preserves the edge totals and connectivity in each row.
For each signed linear price there is a choice with no increase in price.
Use disjoint edge sets for the rows. Add their rank functions and impose one equality for each original edge.

For a price `w` on `R` alone, the second table gives `2w(R) ≤ w(E)`.
Use the two signs of each coefficient to control inclusion and exclusion.
[Finite separation](ReserveList.lean) gives a common list of `2k` triples in which each edge occurs in `k` reserves.
Thus it occurs in `3k` of the `6k` initial rows. The first row is always `L`.

## The parity requests

Request an arbitrary even set `F` of pins for the second row.
The three odd sets on the boundary must be `P,F,P △ F`.
The reserve connects the vertices.

Select a subset of it that corrects the parity of `A` with boundary `F`.
Give the other reserve edges to `B`. Each edge has total multiplicity two. Thus the third parity follows.

This [division](ReserveParity.lean) works after the selection of the trees.
The first row needs no internal repair.

For three tours use the pin in the complement of `P` other than `d`. Add one pin of `P` to get `F`.
The three pairs form a triangle on the pins other than `d`.

For the tree law, group the triples in pairs.
Fix one pin of `P`. Pair it in turn with each pin in the complement of `P`. This gives two requests for the second row.
The last two rows of each triple start with `F` and `P △ F`.
These give all four pairs across the division.

Use `P` as the first initial pair in one triple and its complement in the other.
In the latter row add all four root edges to the join.
This restores the parity of `P` and gives each root edge one repair in six rows.

## Use in a block

Fix a pair `P`. For each even `F`, find connected rows with boundaries `P,F,P △ F`.
Their aggregate use must be two on each internal edge.
Different requests `F` can use different internal rows.
This is the [condition on a child](ReserveParity.lean) in the next construction.

Contract the children at a tight partition.
Find one path on the quotient that satisfies the four-edge test.
At each child check the condition for the pair used by that path.
The second row of the quotient [gives an even request](ReservePins.lean) at each child.
The third request follows from the first two.

[Substitution](ReserveJoin.lean) restores the same condition at the parent.
This argument has no depth restriction. A child need not supply a path.

For two complementary pairs of one division, use independent constructions.
The paths can use common internal edges.
A [permutation of the rows](TripleTurns.lean) gives all triangles and all aligned requests for this division.
A triangle consists of the three pairs on three pins.
An aligned request uses only the empty set, the full set and the two pairs of that division.

For the [three boundary laws](TripleCorners.lean) it suffices to have these choices on each of two divisions.

For each division, a flip replaces a pair by its complement.
Flip each of the first two pairs independently with probability `1/2`.
The flip of the third row is their sum modulo two.
Select each of the three rows with probability `1/3`.

* For different divisions this gives each of the six pairs with probability `1/6`.
* For the same division it gives each of its pairs with probability `1/3`.
  The empty and full sets each have probability `1/6`.

Each internal edge has mean use `2/3`.
The resulting shore can enter the [usual substitution theorem](ShoreSubstitution.lean).
These boundary laws apply to the corrected rows.
The proof does not transmit the initial half marginals through arbitrary children.

## Limit at an extreme point

Apply the four-edge test to the full graph.
It implies that `z = (2G − C)/3` has degree two and cut values `≥ 2`.
Then `x = C/4 + 3z/4`. Thus a fractional extreme `x` cannot have such a path.
With the six-edge test, the decomposition becomes `x = C/3 + 2z′/3` for `z′ = (3G − 2C)/4`.

The [first-tour argument](Complementary.md#three-tours-with-a-prescribed-first-tour) permits marked shores but does not give the prescribed omission.
The path test here is most useful **on a quotient**.
Substitution preserves the exact responses.

The [next theorem](OneRepeat.md) permits a repeated vertex.
On a simple quartic block with no nontrivial four-edge cut, the first trail can have as many edges as there are internal vertices.
The [exchange at a child](VisitChildren.lean) preserves the six-pair property through nested cuts.
The same choice of a reserve can [fail at two repeats](OneRepeat.md#two-repeated-vertices-can-disconnect-the-reserve).
The [obstruction to three walks](BipartiteWalks.md) concerns general graphs. The question for longer lists is open.
