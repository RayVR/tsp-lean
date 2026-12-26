# Six walks on a chain with a Petersen fragment

[Three-walk obstruction](ThreeColorWords.md#four-squares-can-exclude-all-choices-of-flow) · [Perfect matchings](PetersenSplit.md) · [Cycle expansions](SquarePoints.md)

## The family

This is a written proof.
Use the [Petersen fragment](PetersenPole.lean) with eight vertices and two pairs of terminals.
Connect the pairs by a chain of `m ≥ 4` vertices.
Use `d₀ = dₘ = 2` links from the ends of the chain to the terminal pairs.
Use `dᵢ ≥ 2` links between vertices `i,i+1` for `1 ≤ i < m`.
These groups of parallel links are called bundles.

Replace each chain vertex by a cycle on the incident links.
Use consecutive intervals for the two bundles.
Their two common boundary sides form a passage.
Replace each fragment vertex by a triangle or by the pentagon described below.

Use the [path convention](KleinWalks.md#the-criterion).
A link gives one path. The path steps have weight one and the cycle sides have weight one half.

**Theorem.** With the orders below, six connected even spanning walks have total counts `8x`.
The same six shortcut tours give the four-thirds bound for all symmetric metrics.
The paths can have nonnegative lengths. Use a feasible point with three or more cities.

For paths of two or more steps, no three walks respect the budget, for **all** internal orders.
A two-bit flow exists. No mixture of rows from these flows suffices.
For squares and triangles, [Lean proves the negative result](KleinNecklace.lean) at `m = 4`.

The family includes these cases.

* Constant size two gives a chain of squares.
* For even `m`, use sizes `2,3,2,3,…,2` and eight pentagons on the fragment.
  There are `m + 8` pentagons and no other cycles.
* The internal bundle sizes have no upper bound.

## The passage restriction

At a fragment vertex with links `u,v,w`, the pentagon order is `u,L,v,L,w`.
A new loop `L` joins the two indicated ports.
Use a new loop at each such vertex.

For positive path lengths, [the cut test](PermutationPoint.lean) gives feasibility.
In fact, a cut with two sides could split only one cycle.
Delete its vertex from the graph of cycles. The other vertices stay connected.

All path labels other than a loop on the split cycle must then agree.
The two loop ports are nonadjacent. They would give four sides.

Use the same nonzero value to the two links of each terminal pair.
The [eight-cycle construction](KleinNecklace.lean) supplies these values and the internal ones.
Use a nonzero value on each loop.
Give each internal bundle nonzero values with sum zero in the binary plane.
Use equal pairs, with three distinct values for an odd size.

Each terminal pair has zero sum in **each** flow.
The loops cancel. The [fragment lemma](PetersenPole.lean) applies.
Conservation on consecutive cycles implies zero sum on each bundle.
Thus all flow rows have even passage totals.
The [passage obstruction](ThreeColorWords.md#why-a-mixture-of-flows-cannot-suffice) applies without change.

## The six rows

Use the six perfect matchings of the Petersen graph before deletion.
They cover each edge two times.
One matching uses all spokes. Each other matching uses one spoke and the forced matchings of the two remaining paths.
Rotation and the five choices of spoke give the counts.

Write `I(e)` for the pair of rows that contain edge `e`.
Use two copies of the path in those rows and one in each other row.
Use the same rule on each new link with its assigned pair.
The two sides at each port must have the same parity in `I(e)` and different parities elsewhere.

### The eight fragment vertices

On a triangle omit each side in the pair of its opposite link.
Use one copy in each other row.
At a vertex the three pairs `I(u),I(v),I(w)` partition the six rows.

For a pentagon `u,L,v,L,w`, take `I(L) = I(v)`.
For each successive side use the indicated pair of omissions.

`I(w), I(u), I(w), I(u), I(v)`.

The parity rule holds at each port.

For a row of `I(u)` the used sides join `u,L`, `v,L` and `w,u`.
For a row of `I(w)` they join `v,L`, `L,w` and `w,u`.
A row of `I(v)` uses all sides except `w,u`.
Thus each row connects the labels of the fragment and its four outgoing links.

### The two end pairs

Let `E` be the pair for the deleted edge. Let `A,B` be the pairs for the first two links.
Let `A′,B′` be the pairs at the other end.
The pairs `A,B` and the pairs `A′,B′` each partition `S`, the four rows outside `E`.

Order each interval from top to bottom.
The top passage side at each chain vertex joins the two top positions.
Use that side in `T = E ∪ A`. Use the bottom side in `U = E ∪ B`.
Use one copy of each indicated side.

The first two links have pairs `A,B` from top to bottom. Use their internal side in `S`.

At the last end the top and bottom links have pairs `A′,B′`.
On their internal side use one copy in each row of `S` with equal membership in `A,A′`.
Of the rows with different membership, select half and use two copies there.
Use zero elsewhere.

The symmetric difference has even size. The total is four.
At the top port the two incident sides agree in parity on `A′` only.
At the bottom port they agree on `B′` only.
The two links touch the connected fragment.

### Arbitrary internal sizes

For an internal bundle of size `d` let `h` be its largest odd integer at most `d`.
Use the order `1,…,h` from top to bottom at the first end.
At the second end rotate that order by one position.
For even `d` append the last link `d` at each end.

Write the sets of rows on successive sides from the top passage side to the bottom one.
Use each side one time in its set.

| Size | Row sets on the `d+1` sides at each end | Doubled path pairs |
| --- | --- | --- |
| Odd | Alternate `T,U` from `T` to `U` | `E` on each link |
| Even | Alternate `T,S` from `T` to `S`, then append `U` | `A` on the first `h` links, `B` on the last |

The union of the two sets at a port contains all rows.
Their intersection is its doubled pair. This proves parity at each end, also after rotation.

In each row the first `h` links connect.
For `h = 1` there is one label.
For larger `h` a row in the intersection of the two sets has a full path through the labels.

A row that uses only one set has two matchings of an odd cycle.
The second matching is the first with a shift by one.
Their union is the odd cycle without one edge. Thus it spans and connects.

For an even bundle, the last link attaches to those `h` labels in each row of `S`.
Each such row uses one passage side through the chain.
Each row of `E` uses two passage sides. The last link can form a second component within its bundle.

Each top and bottom route reaches the connected fragment. Thus all rows connect.

Each path step has total eight, and each side has total four.
The [lift from path labels](RailMatchingWalk.lean) gives the required walks.

This construction uses the cyclic shift at opposite ends of each internal bundle.
The [ordered bundle proof](PentagonRanks.md#ordered-bundles-of-paths) uses agreement up to reversal on a ring.
Neither order condition holds for arbitrary permutations.
