# The mean of two opposite projections

[Two odd cycles](TwoOddCycles.md) · [One direction](SplitTours.md) · [Limits](ProofAttempts.md#single-edges-at-every-port)

**Two opposite shortcuts can connect different components of a row.**
This permits a doubled connector in a tour construction.
For [one direction](OddCapEdges.lean), the single edges must connect the labels.

## The target

Use a loopless [rotation](SplitTours.md#a-test-on-the-contracted-graph) with two ports at each label.
Use the same path length `L` at each label. The input must satisfy the subtour constraints.
Each path step has input value one. Each cap edge has input value one half.
Count distinct copies of parallel edges.

Orient the caps by the rotation. Use the inverse rotation for the second projection.
Let `Z` be the mean of the two integral triple projections.
The [cost theorem](OppositeProjections.lean) gives `c·Z ≤ 4c·x/3` for each symmetric metric at each `L ≥ 2`.
This bound is independent of tour membership.

| Contribution to Z | Weight |
| --- | ---: |
| Path step | 2/3 |
| Skip of one path city | 1/3 |
| Direct cap edge between tips p and q | 1/3 |
| Shortcut from the inner neighbor of p to q | 1/6 |
| Shortcut from the inner neighbor of q to p | 1/6 |

Add the contributions when two entries use the same unordered edge.
For a connector, remove the end step at each of its two ports.
Add the two opposite shortcuts. Each shortcut joins the two components.

For the metric bound at four thirds, it is sufficient to prove tour membership of `Z` for the [two odd cycles](TwoCycleReduction.lean) at length four.
The paths may have cost zero for this implication.
The test only uses the mean.
The implication from the universal mean condition to [connected parity cuts](ParityCutTours.lean) remains open.

## A sufficient law for doubled connectors

Use `3k` rows with equal weights and `k > 0`.
Each row has a set `S` of single edges and a set `T` of connectors with two uses each.
Check these [conditions](BridgeSplit.lean).

* The degree in `S` is even at each label. A label is unmarked if each port has one single edge.
* The set `T` is inclusion-minimal subject to connectivity of `S ∪ T` on all labels. Each port has a maximum of one connector.
* Each label `i` is unmarked in `2k + tᵢ` rows with `tᵢ ≥ 0`.
* Write `sₑ` and `mₑ` for the numbers of rows with `e ∈ S` and `e ∈ T`. Require `sₑ + 2mₑ ≤ 2k`.
* If `e,f` meet at a port of `i`, then `2|mₑ − m_f| ≤ tᵢ`.
* For each direction of `e`, count rows with `e ∉ S ∪ T`, no connector at the tail port and an unmarked head label.
  For this count `c`, check `2c ≥ 2k − sₑ − 2mₑ`.

The last condition is automatic on an edge at its load bound.
[The tour theorem](OppositeProjections.lean) gives **36k tours** with mean `Z` for each `L ≥ 4` and each root.
The law is sufficient. The converse is open.

### Why the two lists work

Use six copies of each row in each direction.
The [fill rule](BridgeFill.lean) uses the available rows to add pairs until the load on each edge equals its bound.
Each such pair uses one direct edge and one shortcut into the same tip.
These pairs contribute to the totals. They have no role in the connection of the single components.

The [local counts](CapRowCounts.lean) assign direct edges and shortcuts.
The [connector sites](BridgeSites.lean) reserve the two end steps for each connector.
The [cut proof](BridgeCuts.lean) uses minimality of the connectors.
Together, the [row construction](CapRowJoin.lean) and the [path exchanges](PathExchanges.lean) give [tours](CapExchangeTours.lean).

At a port `p` of label `i` let `e` be the outgoing edge and `f` the incoming edge.
Set `qₚ = tᵢ + 2m_f − 2mₑ`. The balance condition gives `0 ≤ qₚ ≤ 2tᵢ`.
For the two ports `p,b`, the [schedule](BridgeSchedule.lean) specifies `3qₚ` and `3q_b` exchanges at the ends.
It specifies `5tᵢ − qₚ − q_b` at each interior position.
The [choice of exchanges](BridgeMixture.lean) also reserves a site for each required merger.

Reversal replaces `qₚ` by `2tᵢ − qₚ`.
Each position thus has a total of `6tᵢ` across the two directions.
The [path offsets](BridgeOffsets.lean) cancel.
The [edge totals](BridgeTotals.lean) give opposite shortcut corrections in the [two directions](BridgeDirection.lean).
The [combined lists](BridgeLists.lean) give the required cost identity for each symmetric table.

## When the single edges meet each port

At each label, each row uses one single edge at each port or all four edges.
In the cubic graph on the ports, this means that the deleted cap edges extend to a perfect matching.
Use the edge between the two ports of a label when no cap edge there was deleted.

Check only connectivity and the ordinary load bound.
Remove connectors until each is essential. Each port then has a maximum of one connector.
At each port the two single counts sum to `4k − tᵢ`.
Thus `2(mₑ + m_f) ≤ tᵢ`. This implies balance.

If a row omits an edge from the singles, the two labels are unmarked.
The other edge at each of the two ports is single.
The [port proof](PortBridge.lean) gives the full law.

This restriction can [fail even for a triangle and one other odd cycle](ProofAttempts.md#single-edges-at-every-port).
Use the more general law when a row must omit a port.

### A test by prices

Let `fee(S)` be the minimum price of edges that connect all components of `S`.
For each nonnegative price table `w`, select an allowed set `S` with

```text
w(S) + 2 fee(S) ≤ 2 w(E) / 3.
```

On a connected graph, this [price test](BridgePrices.lean) is equivalent to one finite law with the ordinary load bound and connected extensions.
It works for each specified class of allowed sets.
For singles that meet each port, it implies the tour result.

For a set `P` of paid edges, let `r_S(P)` be the number of components of `S ∪ (E ∖ P)` minus one.
The [rank test](RepairLaw.lean) requires `sₑ ≤ 2k` and, for each `P`,

```text
∑ⱼ r_{Sⱼ}(P) ≤ ∑_{e ∈ P} floor((2k − sₑ)/2).
```

### Two complementary choices

Use only two nonempty complementary choices `A,B`.
The [product test](TwoPriceFactors.lean) is necessary and sufficient for the price test.
For each `P ⊆ B` and `Q ⊆ A`, put `p = |P|`, `q = |Q|` and require

```text
p q ≤ d e,    d = max(0, 2p − 6r_A(P)),    e = max(0, 2q − 6r_B(Q)).
```

If `p q > d e`, use price `x = (e+1)q` on `P`, `y = (e+1)d + 1` on `Q` and zero elsewhere.
Then `dx < qy` and `ey < px`. No choice meets the price bound.
For the converse, if no choice meets this bound, the [rank witnesses](PairRankPrices.lean) give a violation of the product inequality.

On one cap, a row with one single edge at each port must alternate.
Thus the [alternating test](AlternatingBridges.lean) characterizes these laws with doubled connectors.
On two or more caps the same test is sufficient for a fixed pair of opposite choices.
If `A` connects all labels, the bound `4r_B(Q) ≤ |Q|` is sufficient for all `Q ⊆ A`.

On the [specified circuit of K₄,₄](ProofAttempts.md#one-whole-alternating-color-in-each-row), each color has two components.
All eight edges of the other color cross between them.
A nonzero rank thus requires all eight edges. The product test holds.
Doubled connectors give the mean result even though the restricted construction without repeats fails.
