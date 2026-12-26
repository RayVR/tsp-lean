# Six rooted trees and three fixed tours

[Tree law](SixTreeLaw.lean) · [Three tours](SixTreeCycles.lean) · [One decomposition at internal cuts](TripleQuotient.lean) · [Limits](BipartiteWalks.md)

## Two results for cycle cuts

Let `x` be a half-integral subtour point.
Use the graph `G` of edge copies of `2x`. Each vertex has degree four.
A tight set is a nonempty proper vertex set with four edges across its cut.
In a [cycle-cut point](CycleCuts.md), each tight set of size `≥ 2` is a union of two smaller tight sets.

**Tree law in Lean.** Select a root. All roots qualify.
There are [six equally likely rows](SixTreeLaw.lean) with these properties.

* Each initial row is a spanning tree off the root plus a pair of root edges.
  Each of the six pairs occurs in one row.
* Each edge copy belongs to three initial rows.
* Each row has a join of its odd vertices. The six joins partition the edge copies.
* After repair the rows form two triples. Each triple has load two on each edge copy.

Thus the initial marginals are `1/2`, the repair marginals are `1/6` and the mean loads after repair are `2/3`.
The same law works for all nonnegative costs.
The tree and the root pair can be dependent.

**Three tours in Lean.** Select an arbitrary edge copy `d = uv` before the metric.
There are [three connected even spanning walks](TripleTurns.lean) with aggregate multiplicity zero on `d` and two on each other copy.
Each walk has degree two at the root `u`. It stays connected after deletion of `u`.
For a unit edge, the omission applies to one of its two copies.

[Shortcut each walk](SixTreeTours.lean). For all symmetric metrics `c`, the same three tours satisfy

```text
c(T₁) + c(T₂) + c(T₃) + 2c(u,v) ≤ 4 c·x.
```

The [metric theorem](SixTreeCycles.lean) applies to each edge with `x(u,v) > 0`.
An edge between the same cities can occur after shortcuts.
The exact counts apply before shortcuts.

For a given metric select a most expensive copy.
The `2n` copies have total cost `2 c·x`. Thus the maximum is `≥ c·x/n`.
The cheapest tour then costs at most `(4/3 − 2/(3n)) c·x`.
The same factor holds for the uniform mixture of the three tours for each copy `d`.

[Jin, Klein and Williamson, Theorem 1](https://arxiv.org/pdf/2211.04639#page=4) give four thirds for half-integral cycle-cut instances.
The results above specify an omission, a list size and a joint law of trees and joins.

## The recursive hypotheses

Delete one root. The four incident edges leave four distinct pins.
Split the remaining tight set into tight children. Contract each child to one vertex.

A path decomposition splits the internal edges into two paths through all children.
Attach the four pins to their ends. Restoration of the exterior gives two Hamiltonian cycles.
The two pairs of pins form a division.

Use these rules for the six trees.

1. A singleton has no internal edges.
2. A [split into two tight children](SixTreeBinary.lean) always gives two different divisions.
3. At each other internal split, use two path decompositions with different divisions at the exterior.
   The divisions at all children can be arbitrary.
4. At the last split, [one decomposition](SixTreeRoots.lean) suffices.

The [transfer theorem](SixTreeQuotient.lean) uses one realization of the quotient cuts.
A [strict tight split can be made disjoint](TightMerges.lean).
Induction on the size of the shore thus [covers each cycle-cut point](SixTreeCycles.lean) at each root.
The rules also apply to larger quotients at arbitrary depth.

For the three tours alone, [one decomposition](#when-one-decomposition-suffices) suffices at many internal splits.
This weaker test gives no guarantee for the six trees.

## How the tree choices pay for repair

Let `L,R` be the two paths of one quotient. They partition the internal edges.
Let `F` be an even set when the pins are included. The child turns guide the selection of `F`.

Partition `L` as prescribed by membership in `F`.
[Complete the two pieces](SixTreeExchange.lean) with a partition of `R` to get two spanning trees `T,Tᶜ`.
Thus `T ∩ L = F ∩ L`. Interchange `L,R` to get `U,Uᶜ` with `U ∩ R = F ∩ R`.
This is [multiple symmetric exchange](https://doi.org/10.1016/0095-8956(74)90067-7) for two trees.
The Lean proof uses [disjoint completions](DisjointCompletions.lean) and also works for larger connected sets.

For each row let `H` be its initial set and `K` its required odd edges.
Use the join `J = H △ K`. The walk has multiplicities `1_H + 1_J`.
Use this table on the internal edges.

| Triple | Initial set `H` | Odd edges `K` |
| --- | --- | --- |
| First | `L` | `L` |
| First | `T` | `F` |
| First | `Tᶜ` | `F △ L` |
| Second | `R` | `R` |
| Second | `U` | `F` |
| Second | `Uᶜ` | `F △ R` |

In the first triple each edge of `L` has the correct parity in all rows.
For an edge of `R` the last two initial bits differ. Their required bits agree.
Correct one of the two bits. This gives two uses in all.
The other triple exchanges the roles of the paths.

At the exterior root write `P` for the two pins of `L`.
Select the pins `Q` of `F` with one in each of `P,Pᶜ`.
Use the same table on the pins, with `T = Q △ Pᶜ` and `U = Q`.
These six initial pairs are distinct.
The two agreement conditions hold. The [same counts](SixTreeRoots.lean) apply at the root.

## Why the lists do not grow

At each four-port boundary let `P` denote the local pair of `L` and `Q` the local even set of `F`.
The turn is `|P ∩ Q| mod 2`.
The [boundary equations](PathMix.lean) give a specified even set on the exterior and a turn at each child.
The only parity condition is that the child turns sum to the exterior turn modulo two.
Each incidence equation has a solution because its path spans.

At turn one, `Q` crosses `P`.
Each of the two other divisions can supply the first pair.
To change this pair, add `Q` modulo two or take the complement. The two operations can also occur together.
The [row permutation](SixTreePorts.lean) preserves the triples or exchanges the full triples.
It keeps the two occurrences of `Q` in the required positions.

At turn zero, keep the division of `P`.
The [path exchange](PathLaws.lean) gives turn one at all children with at most one exception.
If an exception is necessary, its path division must be available at that child.
If no child accepts its path division, use a [binary exchange](PathSwap.lean).
It changes one or more child divisions and keeps the exterior pair.

The [substitution](SixTreeBlocks.lean) joins connected initial sets in each row.
After correction, the odd incidences agree at the pins of each child.
An internal tree edge can change its role from row to row.
Each copy belongs to one level only.
Thus the counts remain exact at all depths.

Each initial set connects the vertices off the root.
There are `2m − 2` internal edges on `m` vertices.
Three uses of each edge give `6(m − 1)` initial uses.
Each row has `m − 1` or more edges by connectivity. Thus each row has a tree.

## When one decomposition suffices

For three walks, retain only one triple.
Write `P,Q,P △ Q` for its three odd sets on a boundary.
The connected rows have total load two on each internal edge.

* At turn one the three pairs on three pins form a triangle.
  A [permutation of the rows](TripleTurns.lean) can put each division first.
* At turn zero the only pairs belong to the division of `P`.
  The rows are a repeated pair and the empty set, or two complementary pairs and the full set.

At a split select a bit for each child.
For bit one the child must supply each triangle.
For bit zero it must supply all the turn-zero requests of the local path division.
[Add the bits modulo two](TripleJoin.lean) to get the parent bit.
The same argument gives three rows on the parent with the required boundary.

These are direct [rules on a tight partition](TripleQuotient.lean).

* If the number of children is odd, set each child bit to one.
* If one child is a singleton, select its bit to make the sum one.
* Each valid choice with sum one gives all triangles. A sum of zero gives the aligned requests for the parent division.

For the first two rules, all other children must have the triangle property.
One decomposition then suffices at each such split, with no limit on the depth.
A shore that satisfies the six-tree test also supplies each triangle.

At the top, prescribe the missing pin.
Use the triangle on the three other pins. Close each row with its two indicated root edges.
Each of the three pins has two uses. The [resulting walks](TripleTurns.lean) give the prescribed saving.

## Limits and the next question

The new rule can apply where [only one division is possible](RootDivisions.md#a-forced-division).
A forced division alone gives no counterexample to a second boundary law.
For an even number of children, triangle responses alone can be insufficient.

In a triangle each of three pins has two odd uses. The fourth has none.
If all vertices of a closed quotient use triangles, the fourth pins pair into a perfect matching.
Thus a quotient of odd order must have one or more other patterns.
This gives the parity condition for triangles. More general lists remain possible.

[Three walks do not suffice](BipartiteWalks.md) on all simple bipartite quartic graphs.
The example has a Hamiltonian cycle with a complement of squares.
The six-tree question without the two triples stays open in general.

[One path](OnePath.md) can suffice even if its complement is disconnected.
To use a given path in one third of the initial trees, test its complement on all cuts of size four or six.
This [test](PathFrequency.lean) is necessary before repair and sufficient with all repairs.
For three tours with a prescribed omission, only the four-edge test is necessary for the construction.
The [one-repeat theorem](OneRepeat.md) also permits a first walk with a repeated vertex on a simple block.
It gives three completed walks. Its proof does not enforce half marginals on the initial trees.

The general half-integral bound remains open.
Can a block without a spanning path supply a law with half marginals and a repair rate of at most one sixth?
The [joint price obstruction](AdaptivePrices.md#shared-capacities-on-a-chain) shows why a fixed law can be too expensive even on cycle cuts.
The construction above chooses the dependence and pays for actual joins.
