# Four thirds for two pentagons and triangles

[Short fractional cycles](SquarePoints.md#one-pentagon-with-triangles-and-squares) · [Rank test](JointRankLaw.lean) · [Results](Results.md)

**Theorem.** Let `x` be a feasible subtour point on three or more cities.
Its fractional edges form disjoint triangles and at most two pentagons. Each fractional edge has value one half.
Allow unit paths of arbitrary positive lengths.

The [circuit test](#two-visits-at-one-city) also permits two visits at the same city.
There is one finite list of tours with mean cost at most `(4/3)c·x` for each symmetric metric `c`.

The [two-bit flow test](KleinWalks.md) gives **three walks** with aggregate counts `4x`.
Two pentagons alone always pass. With triangles, the test is necessary if all paths have two or more steps.
The [flow criterion for three short cycles](ThreeColorWords.md) has a written proof with an exact check.
For four squares and triangles, [a flow can fail to give three walks](KleinNecklace.lean).

The [three-cap theorem](ThreeCaps.md) extends the general `12k` construction to three pentagons.
It uses a written proof with an exact finite check.
A block condition below permits an arbitrary number of pentagons.
The theorem with [one pentagon](PentFourThirds.lean) also permits arbitrary squares.
The proof here also permits one or two squares as replacements for pentagons.

The two pentagons can disconnect under the [fixed path rule](SquarePoints.md#the-walk-on-the-five-cities).
Reserve capacity on each side. Use this capacity to connect the selected components.

## The Lean proof

[Two pentagons](TwoPentagons.lean) uses the permutation of the path ends.
Each orbit has length three or five. Ten ends belong to the pentagons.
The input gives the disjoint paths and the point by its value on all symmetric costs.
Subtour feasibility [implies the cut bound](RailNecessaryCut.lean) and excludes a side between two ends of the same path.

For a fixed permutation, use a list of `3k` retained rows with `k > 0`.
In each row one or two sides meet each port. The port degrees agree at the two ends of each path.
Each side occurs in `2k` rows.

The [tour theorem](CapPairTours.lean) gives **`12k` walks** for all path lengths.
The connected even walks have total edge counts `16k x`.
The [last step](CycleExpansion.lean) assigns unused counts before shortcuts.
The same `12k` tours serve all symmetric metrics.

The [general statement](CapPairTours.lean) permits two specified cycles of length four or five.
For paths with one or more steps it also constructs the point from the paths and the cut bound.

The formal proof uses the [distribution of retained sides](CapWordMixture.lean).
It needs no auxiliary trees. Each port retains one or two sides and each side has mean use `2/3`.
Thus the probability of one side at a port is `2/3`.
After [contraction of the triangles](CapPairFold.lean), the two words have [equal binary boundaries](CapPairParity.lean).
The connector theorem also applies when the boundaries differ.

The [mean deficit bound](CapWordAverage.lean) is `t/6` for `t` labels.
It permits dependent change sets and even empty change sets.
Only the two final bits are independent and fair.

* Use [binary label functions](CapWordRanks.lean) that are constant on each selected component.
  If one word [visits all labels](CapWordSpanning.lean), a nonzero boundary decreases the sum of two dimensions.
* The [cut bound](CapWordCuts.lean) limits the [labels exclusive to each word](CapWordOverlap.lean).
  If the second word misses `a`, the first word has two exits from `a`.
  With at most five positions there is a [return](CapReturn.lean) `a x a`.
  Merge `a,x`. The mean cost is at most `1/6`. The second word then visits all labels.
  A second bound for equal boundaries uses [marks on shared labels](CapWordBoundary.lean).
  A mark records an odd number of changes at that label.
  See the [rank estimate](CapSharedRank.lean) and the [sum over four choices](CapExclusiveBudget.lean).
* The estimates hold after [each further contraction](CapWordQuotient.lean).
  The [integral partition test](RepairLaw.lean) assigns connectors to the four choices of each row.
  The [connector theorem](CapWordCompletion.lean) uses each side as a connector in at most `k` choices.
  A side thus has `6k` initial uses and at most `2k` additional uses.
  [Lift the connections](CapPairRows.lean) to the given paths for a [split cover](CapPairCover.lean).

The next sections give a second written argument. The extension to several blocks and the ring results are written proofs.

## Two visits at one city

A feasible half-integral point can have four half edges at a city.
The cycles can meet there.
At such a city the two visits can have different pairs of sides.

**Circuit test.** Form the multigraph with multiplicities `2x`.
Partition its edge copies into closed trails, with no repeated edge copy on a trail.
Use each trail of length two as a unit edge. Use the other trails as cycles on their visits.

* If the other lengths are three and five with exactly two pentagons, the Lean theorem above applies.
* Use [triangles and squares](MixedFourThirds.lean) with an [optional pentagon](PentFourThirds.lean).
* The [three-cap test](ThreeCaps.md) and [contraction test](CapContractions.md) apply to these same visits under their respective hypotheses.

Only one such partition is necessary. The transfer from the multigraph description is a written argument.
The [split cover lift](RailMatchingWalk.lean) and the [two-pentagon theorem](TwoPentagons.lean) permit paths of zero steps in Lean.

**Proof.** The multigraph has degree four. Unit edges from the trails of length two have degree at most two.
A cycle of such edges is a connected component. Connectivity then implies that the point is a tour.

If no such cycle exists, the unit edges give disjoint paths. Include a path with one city for each isolated vertex.

The internal cities of each path have no other visits.
Each end has one visit to the other trails. A city on a path of zero steps has two visits.
Use these visits as the two ports. The two visits can belong to one trail or to different trails.

The sum of the path costs plus half the sum of the side costs is `c·x` for each symmetric cost table.
Each nonconstant cut of the paths crosses four or more sides by subtour feasibility.
This gives the required input for [two pentagons](TwoPentagons.lean).

For a theorem that needs distinct ports, replace a path of zero steps by two copies of its city with one unit edge.
Repeat this for each such path. The permutation of ports stays the same.
The [four-side bound](PermutationPoint.lean) gives feasibility for the new point.
Its fractional cycles are vertex-disjoint.

Identify the two copies again in each walk and discard the new edge.
Identification preserves connectivity and even degrees. Sum multiplicities for equal pairs of cities.
This gives the same bounds with the same number of walks.
Exact aggregate counts stay exact. The [cost projection](UniformWalkLift.lean) also preserves the walk budget in Lean.

Metric shortcuts after identification give tours for the initial cities.

A useful special case has no paths of positive length.
In a simple quartic graph of minimum cut four, give each edge weight one half.
It suffices to partition the edges into triangles and two pentagons.
Each city then has two visits. No choice of a matching in the given graph is necessary.

### An extreme point with a shared city

Use the pentagon orders `v A B C D` and `v B′ C′ D′ A′`.
Join each letter to its primed copy by a unit path of two or more steps.
The four paths have disjoint interiors. The fifth path is the single city `v`.
Give each pentagon side weight one half.

The [three-walk theorem](TwoPentagons.lean) applies to this family.
The following extremality and gap arguments are written proofs.

Each degree is two. Two path steps across a cut suffice for feasibility.
One step implies a split pentagon because the pentagons share `v`.
With no such step, the pentagons see the same five labels. Each supplies one or more units.

In a strict convex decomposition the zero and unit entries stay fixed.
The degree equations imply alternating changes on the pentagons. They start with `t` and `−t` at `v`.
The shore of the complete C and D paths is tight.
The four sides `BC, Dv, B′C′, D′A′` all change by `t`. Tightness gives `4t = 0`.
Thus the point is extreme.

Use the shortest-path metric with length one on the support.
The subtour optimum on `n` cities is `n` by the degrees.
A tour of this cost would use all unit paths in full. Each has an internal city of degree two.

At `v` it must use two sides from the same pentagon. One from each would leave three unpaired ends on each.
The two induced pairings would agree on `AD, BC` or on `AB, CD`.
This gives two components.

The walk `v A A′ v D D′ C′ C B B′ v` uses the four complete paths and has length `n+1`.
Shortcut the second visit to `v`. The tour optimum is `n+1`. The smallest member has gap `14/13`.

## Match the paths

A cap is a square or a pentagon. Each vertex of a fractional cycle is a port.
The unit edges form disjoint paths between pairs of ports. Feasibility excludes a unit cycle disjoint from the ports.
If there are no ports, the unit edges give a tour.

Contract each triangle to a vertex. Replace each cap by a tree of vertices of degree three, with the ports as external incidences.
Use two vertices for a square and three for a pentagon.
In cyclic order, group ports `0,1` at one end and the last two at the other end.
For a pentagon, put port `2` at the middle vertex.
Use one real edge for each unit path and one virtual edge for each internal tree edge.

This connected cubic multigraph has no bridge. A real bridge would give a cut of one unit edge in `x`.
A virtual bridge would split one cap into two intervals. That cut has only two half edges.
A loop at a cubic vertex requires a bridge on its third incidence.

Use a [perfect matching distribution](RationalSplitCover.lean) with probability `1/3` on each edge.
Use two copies of each path in the matching and one copy of each other path.

On a triangle select the two sides at the matched port. Each triangle side has mean use `2/3`.
Each triangle stays connected.

At a cap, change the selection bit between consecutive sides at a port if and only if its real edge is single.
The number of single ports is even by parity on the tree.
It is positive since the tree has `r−2` vertices for `r` ports.
Thus two complementary choices exist. Use independent fair bits, one for each cap after the matching.

Each port has probability `2/3` of a change. Each side has mean use `1/2`. All degrees are even.

## One test for all prices

Contract the paths and triangle sides. Keep each cap as a cyclic word of vertex labels.
Keep all positions, loops and parallel edges in the words.
Each cut has four or more sides by feasibility. The selected sides have even degree at each label.

For a set `P` of sides, contract the full complement of `P`.
Let `t` be the number of labels after contraction, and `h` the number of sides between distinct labels.
Let `D` be the number of components of the selected sides minus one, with isolated labels included.
The required inequality is

```text
E[D] ≤ h/12.                                                   (1)
```

Each nonloop belongs to `P`, so `h ≤ |P|`.
In each row use a partition constant on selected sides and on the complement of `P`.
It has at most `D+1` parts.

List the equally weighted rows. Use a multiple of twelve rows, with repetitions if necessary.
For `12k` rows, (1) bounds the sum of the partition deficits by `k |P|`.
The [integral partition test](RepairLaw.lean) supplies a set of connectors for each row.
Each side occurs in at most `k` sets. The test needs no more repetitions.

Use **two copies** of each connector. This preserves parity and gives mean side use at most `1/2 + 2/12 = 2/3`.
The path steps have mean use `4/3`.

Use an Euler tour and fixed shortcuts in each walk. The same list works for all metrics.

## Two short words

Here is a proof of (1) that uses only the distribution of the changes.
Use at most two cyclic words of lengths four or five.
In each word the change set is nonempty and even. Each port has change probability `2/3`.

The total number of changes at each label is even. The two change sets can be dependent.
After these changes, use independent fair choices between the complementary selections.

If `t = 1` then `D = 0`. For `t > 1`, `2t ≤ h ≤ 10` by the cut condition.
Each label has two or more occurrences.

For `t ≥ 3` each word is nonconstant. A label is *exclusive* if only one word contains it.

One word cannot have two exclusive labels. They need four or more positions and their union would have boundary at most two.

A *single run* is a position where the label differs from each neighbor.
The two neighbors can agree with each other.
Isolation needs no change at this occurrence, an event of probability `1/3`.
For fixed changes, isolation permits at most one value for the fair bit of each incident word.

An exclusive label has isolation probability at most `1/6`.
Its four boundary sides in one short word imply a single run.

### Two labels

If the two words cross, the conditional probability of disconnection is at most `1/4`.

If only one crosses, it has four crossing sides. Two are consecutive.
The port between them must have no change for disconnection. The probability is at most `1/6`.
These bounds suffice since `h ≥ 4`.

### Three labels

The number of isolated labels is an upper bound for `D`.
A shared label with a single run in one or two words has isolation probability at most `1/12`.
The exceptions are the remaining shared labels. Each has isolation probability at most `1/4`.

* With no exception the total is at most `3/6`.
* With one exception there cannot be two exclusive labels.
  Two exclusive labels imply two labels and four boundary sides in each word. Each label then has a single run.
  Thus the total is at most `1/4 + 1/6 + 1/12`.
* With two exceptions `A,B`, each has two or more positions in each word.
  The third label `C` needs two positions, one on each word.

  In each word the consecutive pairs `AA` and `BB` and the single `C` give three runs.
  For fixed changes, a label is eligible if some choices isolate it.
  If `A` and `B` are eligible, the three sides between runs must have equal bits in each word.
  For each eligible label its two boundary sides have equal bits.

  Thus `C` has no change, an event of probability `1/3`.
  The two exceptions cost at most `(1+1/3)/4` in mean. Add `1/12` for `C`.

The total is at most `1/2 ≤ h/12`.

### A rank inequality

For two words `U,V` let `r` denote graphic rank on the `t` labels. Write `+` for union.
For fixed changes, write `A,A'` for the two choices in `U` and `B,B'` for the choices in `V`.
Put

```text
λ  = r(A) + r(A') − r(U)
λ' = r(A+V) + r(A'+V) − r(V) − r(U+V).
```

The second quantity is the first after contraction of `V`. The two quantities are nonnegative.
Submodularity gives `r(A+B) + r(A+B') ≥ r(A) + r(A+V)`.
Add this inequality for `A` and `A'` and calculate the mean. Since `r(U+V) = t−1`,

```text
4 E[D] ≤ 3(t−1) − r(U) − r(V) − E[λ + λ'].                    (2)
```

A circuit of `U` with edges in each choice gives `λ ≥ 1`.
The forests on the two parts of the circuit extend to bases of the two choices.
Their union contains the circuit.
If a label has one position in `U`, a change there gives this gain.
The two incident sides lie on one circuit since the rest of the closed word joins their other ends.

### Four labels

First suppose `U` spans all four labels. It has a label with one position. Thus `E[λ] ≥ 2/3`.
If `V` also spans, (2) gives `4 E[D] ≤ 3 − 2/3 ≤ h/3`.

If `V` does not span, it meets three labels. The exclusive label in `U` has four boundary sides.
After contraction of `V` they are parallel. A change at a single run gives `λ' ≥ 1`.
Thus `4 E[D] ≤ 4 − 2/3 − 2/3 ≤ h/3`.

If each word omits one label, the labels are `X,A,B` on `U` and `Y,A,B` on `V`.
Since `X` needs two positions, `A` or `B` has only one position in `U`.
If this occurrence has a change, the two odd vertices of the selected part of `U` are `A,B`.
The degree at `X` is even by exclusivity.

Thus `A,B` have probability `≥ 2/3` of connection.
Each nonisolated exclusive label joins one of them.
Consequently `E[D] ≤ 1/3 + 1/6 + 1/6 ≤ h/12`.

### Five labels

Each label has two positions. There are no loops and `h = 10`.
If one word spans, the two words are simple cycles.

Each has rank four. The two choices in `U` are nonempty proper subsets. Thus `λ = 1`.
Equation (2) gives `4 E[D] ≤ 3`.

If each word omits one label, `X` has two positions in `U` and `Y` has two positions in `V`.
The three shared labels each have one position in each word.
Their change bits agree across words by parity.
The number of changes at shared labels in `U` is even. Its mean is two. Thus it is always two.

The two changed labels belong to one selected component by parity in `U`.

Write `U = X w X a b`. If `w` has a change, `X` joins that component.
If `w` has no change, a specified side from `X` to a changed label is selected with conditional probability `1/2`.
Thus `X` stays out of the component with probability at most `1/6`. The same holds for `Y`.

The third shared label adds one more component only if it is isolated.
This costs at most `1/4` conditionally. Thus `E[D] ≤ 1/6 + 1/6 + 1/4 < 10/12`.

This completes (1).

## Arbitrarily many caps in separate blocks

The [stronger block test](ThreeCaps.md#arbitrarily-many-caps) permits three caps or three labels in each block.
With a choice of path parities, [five labels also suffice](CapContractions.md#five-labels-in-a-block).
The two-cap argument below uses only independent choices.

Use the graph after contraction of paths and triangles. Delete loops for the block test.
Suppose each biconnected block uses sides from at most two caps.
Parallel edges count as a circuit of length two.

For one block, contract each external part to its vertex of attachment.
Each external component attaches at only one vertex by maximality of the block.
Keep all positions of its incident words. A side in a different block becomes a loop.

All cuts on the block lift to cuts in the graph. Total selected degrees remain even.
Each incident word keeps all its changes, even next to loops.
Thus (1) applies on the block.

Use the same matching and cap choices on all blocks. Conditional on this row, sample the connectors for each block.
The union connects the graph and respects each side budget since blocks have disjoint edge sets.
The proof uses no bound on the number of blocks.

## A limit for three words

The assertion for **each** matching distribution on **each** expansion fails for three pentagons.
This refers to the connectors in (1) with independent fair choices.

Use `n ≥ 3` pentagons and `n` triangles. Use indices modulo `n`.
Join port `3` of pentagon `i` to port `1` of pentagon `i+1`.
Join ports `4,0` of pentagon `i` and port `2` of pentagon `i+1` to the three ports of triangle `i`.
Use unit paths of arbitrary positive lengths.

This point is feasible. A cut through one unit edge also crosses a fractional edge, or the unit edge is a bridge.
All paths lie on circuits.
Fractional crossings occur in pairs on each cycle.

A cut through only two fractional sides and no unit edge would split only one cycle.
But deletion of that cycle in the graph of cycles leaves a connected graph. No path joins two ports of the same cycle.
Thus all its ports must have the same cut label.

Use the trees above. Color the five real edges at each pentagon, in order, blue, red, red, red, green.
The two virtual edges have colors green and blue. Each triangle has all three colors.

Select a uniform color class as the perfect matching. All edge marginals are `1/3`.

Put only sides `01` and `23` of each pentagon in `P`. Contraction gives a ring with two parallel sides on each link.
The changes at ports `1,2` always agree. Thus the two sides of each link have equal selection bits.
Conditional on the matching, each link is missing independently with probability `1/2`.

If `k` links are missing, the deficit is `max(0,k−1)`. Thus

```text
E[D] = n/2 − 1 + 2^(−n) > n/6 = h/12.
```

For three pentagons the values are `5/8` and `1/2`.
This violates a necessary partition inequality for the specified law.
It does not contradict the tour bound.

For three caps, [joint choices](ThreeCaps.md#select-the-parity-before-prices) solve this problem with every retained list.
For four or more, the [parity obstruction](ThreeCaps.md#a-sharp-obstruction-on-four-or-more-links) survives all choices with the specified changes.

For this price set, put ports `1,2` at the same end of each tree.
The two paid sides then differ with probability `2/3` by the matching marginal of the incident virtual edge.
Each link is missing with probability `1/6`. This suffices for this partition.

Even equal prices can cause a problem for the first tree choice.
Charge all `5n` pentagon sides. The deficit cannot decrease when fewer sides are free.
For `n ≥ 12` the same lower bound exceeds `5n/12`.
Thus the individual change probabilities on all paid positions do not suffice.
Can a different distribution meet the bounds for all prices?

## Why the cap choices must communicate

Even the best distribution on doubled paths cannot always support independent fair choices.
The obstruction applies to squares. Use one or two copies of each path and doubled connectors.
The [theorem for squares](SquarePoints.md) holds.

Use `r ≥ 12` pairs of squares in a ring. For each pair `j` join the first three ports in order by paths `a,b,c`.
Join the fourth port of its second square to the fourth port of the next pair's first square by a path `Wⱼ`.
For pentagons, use two such paths between pairs on ports four and five, in order.
Path lengths are arbitrary. The proof of feasibility for the preceding ring also applies here.

Contract the paths. In the pentagon version also contract the side between ports four and five of each pentagon.
Write `Wⱼ` for the resulting single label between pairs. The two words of pair `j` are

```text
Wⱼ₋₁ a b c       Wⱼ a b c.
```

All `8r` sides in these words have price one. All other sides have price zero.
Use a distribution of path multiplicities with the required parity. Each path has probability `≤ 1/3` of a second copy.
Conditional on the paths, make independent fair choices in the two words.

### The cost in one pair

Changes at `a,b,c` agree across the two words. By parity, the changes at the two end labels also agree.
Write `e` for the event of no change at the end label in the four-letter word.
In the square version, this occurs when the path at that end has two copies.
Use the exact path marginals `1/3` for squares, as in the matching construction.

In the pentagon version, a change requires one of the two paths there to have two copies.
Thus `Pr(e) ≥ 1/3`, even with only upper bounds in the pentagon version.

Let `d` be the number of components minus one in the pair on its five labels.
Identify the two end labels temporarily to compare the bits of the two words.
Two of the four choices have complementary bits and two have the same bits.

* For complementary bits the path `a b c` is connected. An end joins it if one or two incident sides are selected there.
  Thus `d` is the indicator of `e`.
* For the same bits, start with the selected edges of the four-cycle. Add the second end with the same neighbors.
  This increases rank by one if the first end has a neighbor, and by zero if it has none.
  The ranks of the two complementary subsets of the four-cycle sum to four, for two nonempty sets.
  For an empty set and a full set they sum to three. The rank gain from the second end totals one on `e` and two on its complement.

The four deficits sum to `2 + 3·1[e] + 1[no change anywhere in the four-cycle]`.
Thus `E[d] ≥ 3/4` for each pair.

### The cost in the ring

First join the pairs in a chain. Each identification of two end labels reduces the component count by one.
At the last identification the count decreases by at most one.
It stays fixed if each pair connects its end labels.

This last event has conditional probability `≥ 4^(−r)`.
In each pair there is a choice in which the two edges to `a` are selected.
Thus independent choices give

```text
E[D] ≥ 3r/4 − 1 + 4^(−r) > 8r/12.
```

No choice of the matching distribution removes this failure.
The [construction with coordinated choices](#ordered-bundles-of-paths) below respects the same fair marginals on the cap sides.

## Ordered bundles of paths

For three intervals at each cap on a cubic graph, [unrelated orders](BundleTours.md) are possible.
The [Lean theorem](BundleTours.lean) gives one multiplier for all widths and lengths, under its exterior cut hypothesis.

**Theorem (written proof).** Use `m ≥ 2` caps in cyclic order.
Join consecutive caps by a nonempty bundle of paths of arbitrary positive lengths.
For `m = 2` the two bundles have the same pair of caps.
Each cap has three or more ports. Each path has its own port at each end.

The two bundles at a cap occupy consecutive intervals. For each bundle, the two orders agree up to reversal.
All reversal patterns are possible. The bundle sizes and the cap lengths have no upper bound.
Give each path step weight one and each cap side weight one half.
Then a fixed list of tours has mean cost at most `(4/3)c·x` for all symmetric metrics.

The proof gives the path marginals of the matching construction and a fair bit on each cap conditional on all path multiplicities.
The bits can depend on each other. This yields a direct construction on the preceding rings.
For related decompositions with small tight quotients see [degree cuts](DegreeCuts.md).

### Three rows

Use three rows `A,B,C` with equal probability. Give each path one copy and a second copy in only one row.

| Bundle size | Paths with two copies in A | In B | In C |
| --- | --- | --- | --- |
| Odd | All | None | None |
| Even | None | The first path | The remaining paths |

In each bundle the number of single paths is even in `A` and odd in `B,C`.
Call the two cap sides between the intervals links. The two link bits are equal in `A` and different in `B,C`.
At each port change the side bit if and only if the path is single. This determines the internal sides of each interval.

### How to select the bits

Order each bundle from its first path to its last path. Its two ends each have a link at each extreme.
Prescribe opposite bits for paired links at the two ends.
Then paired internal sides also have opposite bits since the change sequence is the same.

Start with a fair pair of link bits of the required parity at one cap. Propagate around the ring.
At each cap the order of the two links can reverse.
One full turn preserves the starting bits or negates the two bits, independent of the start.

In a row with a negation, select one bundle. Prescribe equal bits there.
Now a full turn returns the same bits.

Use distinct bundles for such rows.
For `m ≥ 3` there are enough bundles. For `m = 2` row `A` needs no change because two negations cancel on equal bits.
All side bits remain fair in each row.

### Cost of the connections

Two adjacent paths in a bundle are connected if one of their paired sides is selected.
Only one row can give the same bits here.
If the two sides are missing, add two copies of a uniform choice between them.
The probability of an addition on a specified side is at most `(1/3)(1/2)(1/2) = 1/12`.
Thus each bundle is connected.

At each cap one link is selected in rows `B,C`. In row `A` the two links are missing with probability `1/2`.
If the two links are missing, add two copies of a uniform choice between them.
The same bound `1/12` applies to each link.
All bundles now connect in each row. All degrees are even.

The mean side use is at most `1/2 + 2/12 = 2/3`. The path steps have mean use `4/3`.
The additions can all use the same fair bit, independent of the first bit.
Thus twelve walks suffice for all sizes, lengths and reversals.
Euler tours and metric shortcuts give the assertion.
