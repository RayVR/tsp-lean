# Twisted lifts of cubic graphs

[Tour bounds](Rungs/Tours.lean) · [Exact walk counts](Rungs/Lists.lean) · [The fixed coloring that fails](ThreeLines.md#why-minimum-cut-three-alone-fails) · [Open conjectures](FourThirds.md)

## Result

Start with a finite connected simple cubic graph `K` without bridges. Write `n` for its order.
Give each vertex `u` two copies `u₀,u₁` and join them by a **rung**.
For each edge `uv` select a bit `t`. Use two **rails**, from `uᵢ` to `vᵢ₊ₜ`, with indices modulo two.

Each edge has its own bit. All zeros give the ordinary prism. All ones give a bipartite graph.

The [lift](Rungs/Total.lean) has `2n` cities. Give each edge weight one half to get the [feasible subtour point](Rungs/Point.lean) `x`.
Select the start of the tours. One list works for all symmetric metrics on the lift.

| Hypothesis on the base | Bound on the mean tour cost divided by the cost of `x` |
| --- | --- |
| No other hypothesis | `4/3 − 8/(3 max{32,n})` |
| Minimum cut three | `5/4` |
| One unit of vertex mass gives each shore of each two-edge cut `1/8` or more | `5/4` |

The [Lean statements](Rungs/Tours.lean) use multiplication. They include zero cost.
The last row includes each base with at most 32 vertices.
It also applies if at most eight vertices meet all shores of two-edge cuts.
The proof uses the mass test only as a sufficient condition.

The [family with an unbounded deficit](ThreeLines.md#why-minimum-cut-three-alone-fails) has the `5/4` bound.
Its proof of minimum cut three for the base is a written argument.
The [walk theorem](Rungs/Lists.lean) needs no edge coloring.

## A tree of joins with arbitrary pin orders

Start with a finite family of the lifts above. Require minimum cut three on each base.
In each of two different pieces, remove the two rails of one base edge.
Join their four ends by a bijection of your choice. Keep the remaining pairs of rails available for subsequent joins.

Each join must connect two different pieces. There is no bound on the number of joins.

**[Tour theorem in Lean](Rungs/Composition.lean).** The half-weight point `x` stays [feasible](Rungs/Admissible.lean).
For each start, one finite list of tours works for all symmetric metrics. Let `R` be the sum of the initial rung prices.

```text
mean tour price ≤ (4/3)c·x − R/6.
```

The [walk list](Rungs/Exact.lean) has `6q` rows for some positive integer `q`.
Each row is a connected even spanning **edge set**. Each edge occurs at most one time in each row.
Each initial rung occurs `3q` times. Each other edge occurs `4q` times.
This includes each edge across a new cut.

The [initial piece](Rungs/Piece.lean) uses the choice `p = 0`.
The bound of `5/4` for a single lift uses different rows.
The proof of composition does not extend that bound.

### The choices at an opening

Each pair of rails gives an opening with four pins.
A twist pairs the pins in one of two ways. Set the twist at each opening.
Select one opening, or none, before the prices. Omit its rails only from the connectivity test.

The [price test](Rungs/Ports.lean) allows a signed price on each internal edge.
At each opening give three more prices, one for each choice of active pins.

| Choice | Active pins | Required frequency |
| --- | --- | --- |
| First rail | Its two ends | `1/3` |
| Other rail | Its two ends | `1/3` |
| Both rails | All four ends | `1/3` |

The degrees must be even in the row with all active rails.
It must stay connected when the selected opening loses its rails.
Its total price must be at most the sum of the prices times their required frequencies.
Each pin has frequency `2/3`.

For the [initial price proof](Rungs/Offer.lean), write `B,F,S` for the three prices at an opening, with `B` for the pair of rails.
Give the base edge price `2B − F − S` in the matching problem.
A cheap perfect matching pays at most one third of the sum of these prices.
On a match use the two rails. On each other edge give the two single rails equal weight.
The [switch theorem](Rungs/Switch.lean) selects a row at or below this mean and corrects all parities.

If a single rail is active at the selected opening, it cannot be a bridge in the even row.
On a match, put the possible parity exception at that opening.
The base stays connected after [deletion of the two ends](Rungs/OpenEnds.lean).
Thus the remaining blocks form one component.
[The proof at the opening](Rungs/Opened.lean) puts all four pins in that component even without the rails.

### Why every bijection works

Use the [three lines at four pins](BoundaryFlags.md#the-space-at-four-ends).
Each side allows two of the three pairings.
After each permutation of the pins the two sets have a [common pairing](Rungs/Align.lean).
Select the two twists accordingly. Exchange the names of the two single rails if necessary.
The two sides offer the same three sets of active pins.

Charge the new edges on the first side. Each edge is active in two of the three choices.
The [new price target](Rungs/Fees.lean) is thus two thirds of the sum of the four prices.
Give each response a temporary price on one side and the opposite price on the other.
The mean temporary charges cancel.

[Set the temporary price](Rungs/Tariff.lean) to the minimum excess on the first side for that response.
Use a price above all possible savings if the response is unavailable.
The second side must then select an available response.
Select its cheapest partner. The combined excess is nonpositive.

[Parity](Rungs/Splice.lean) holds because the new edges use the same active pins on each side.
At most one side must omit a different opening from the connectivity test.
The other side stays connected without the rails of the join.
It [connects](Rungs/Solid.lean) the active pins of the first side. One or more new edges are active.

Thus [the same price test](Rungs/Compose.lean) holds after a join.
[Close the remaining openings](Rungs/Close.lean) with the twists of your choice.
The signed prices give [one list with exact counts](Rungs/Exact.lean).

The [cut proof](Rungs/Cut.lean) needs no case analysis of cuts across a join.
Each row uses two or more edges in each proper nonempty cut. The rates give three or more edges in that cut.
All degrees are four. Thus each cut has four or more edges.

### A join that is not a twisted lift

**Written proof.** Use two simple cubic bases of minimum cut three. Select different orders of six or more.
For example, use `K₃,₃` and the cube. Select a bijection that sends the two pins of a rung to different rungs.

Before the join each four-edge cut isolates a city.
Consider the set of base vertices with copies on opposite sides.
If it is empty, each nonconstant cut has six or more rails.
If it is full, the cut contains six or more rungs.

For a proper nonempty set the [split bound](Rungs/Point.lean) counts its size plus its base boundary.
Thus four edges require one split vertex.
After its deletion the base stays connected. A separation of the other pairs adds two or more rails.

Each cut that splits an open piece has three or more internal edges there.
A singleton loses at most one edge. If each shore has two or more cities, the cut loses at most two of six edges.
Thus a four-edge cut can split at most one piece.

If it splits one piece, each removed rail across that cut has a replacement through the other piece.
The initial cut has size at most four. Thus one internal shore is a singleton.
If the singleton lies with the other piece, three or more new edges cross in addition to the internal edges.
Thus the join itself is the only four-edge cut with two nonsingleton shores.

In a twisted lift, exchange of the two layers is an automorphism.
It maps each city to a neighbor and has no fixed point.
It must map the unique cut to itself. Each shore maps to itself because the sizes differ.

On each shore it permutes the four pins.
The only adjacencies between those pins are the two rungs.
Thus it must exchange the two ends of each rung.
This contradicts the crossed bijection.

## Exact counts

Let `H` be the total price of the rails. Let `R` be the total price of the rungs.

Select a rational `p` with `0 ≤ p ≤ 1/3`. Put nonnegative mass of total at most one on the base.
Each shore of each two-edge cut must receive `p` or more.

The [schedule theorem](Rungs/Lists.lean) gives a finite list of connected even spanning multigraphs.
The mean price equals

```text
(2 − p) H / 3 + (1/2 + p) R.
```

This identity holds for arbitrary signed prices before shortcuts.
The edge counts include repeated copies. Empty slots in Lean are loops of price zero.

| Value of `p` | Walks | Copies of each rail | Copies of each rung |
| --- | ---: | ---: | ---: |
| `0` | `6q` | `4q` | `3q` |
| `1/8` | `8q` | `5q` | `5q` |
| `4/m`, where `m = max{32,n}` | `6mq` | `(4m−8)q` | `(3m+24)q` |

In each row `q` is a positive integer. The integer can change with the instance.
There is no claim that eight walks always suffice.
The [shortcut theorem](ParityTour.lean) selects one tour for each walk, before the metric is known.
The cost of `x` is `(H+R)/2`. This gives the two ratios.

## Two choices at each edge

Select a perfect matching `M` of `K`. Each vertex has degree two in the complement.
Select `O ⊆ M` such that `K − O` stays connected.
Each base edge has two possible [local rows](Rungs/Rows.lean).

| Edge | Common edges | Choice |
| --- | --- | --- |
| Outside `M` | None | One of the two rails |
| In `M − O` | Both rails | One of the two rungs |
| In `O` | Both rungs | One more copy of one rung |

One matched edge may be exceptional. On that edge the choice column becomes **two rungs or zero rungs**.
This change retains the mean price of the two options.

Change the choice on one edge. The four lifted endpoints all change degree parity.
Thus the two vertices in each pair have equal degree parity for each selection.
Indeed, their total degree is even. The two cycle edges supply two incidences, and the other contributions are even.

The [global parity test](Rungs/Balance.lean) counts the odd pairs modulo two.
Its value is `|M| + ∑_{e ∉ M} tₑ` modulo two if no edge is exceptional.
An exceptional edge toggles the test. Use one if and only if the test is odd.

Start with the cheaper option on each edge. Let `S` be the set of pairs with odd degree.
It has even cardinality. Charge each switch the difference between its two prices.
Each odd cut for `S` has two or more edges because the base has no bridge.

The constant half vector pays for a [parity join](Rungs/Switch.lean).
Change the choice on each edge of the join. The new row has even degrees, and its price is at most the sum of the local means.

### Why the exceptional pair is safe

Each ordinary matched block connects the two layers at each of its endpoints.
A block in `O` retains the two rungs even if it is exceptional.
Thus if `O` is nonempty, select the exception from `O`.
The connected graph `K − O` then certifies connectivity.

Suppose `O` is empty. Contract each matched pair in the base.
[Delete a vertex](Rungs/Peel.lean) that leaves the other vertices connected.
Use its matched edge `uv` for the exception.
The rest of the lift stays connected.

The only possible split occurs when the block has no rung.
Each of the four vertices then has only one incident edge in the block, its rail.
Simplicity excludes a second base edge between `u` and `v`.
Even degree forces an exit at each of the four vertices.
This [connectivity argument](Rungs/Connect.lean) works for each switch set that repairs parity.

The untwisted prism on `K₃,₃` illustrates the role of the exception.
Each perfect matching has three edges. Without the exception the global parity test is always odd.

## How the prices balance

Write `Hₑ` for the sum of the two rail prices above `e = uv`.
Write `Rₑ` for the sum of the rung prices at `u,v`.
The [sum of the local means](Rungs/Total.lean) is

```text
(H + R)/2 + (1/2) ∑_{e in M} Hₑ − ∑_{e in O} (Hₑ − Rₑ).
```

The [cubic matching theorem](Rungs/Core.lean) permits `∑_{e in M} Hₑ ≤ H/3`.
Also `∑_{e in M} Rₑ = R`.

To select `O`, give each edge in `M` price `max{Hₑ − Rₑ,0}`. Give all other edges zero price.

Take a partition into two or more parts. Give each part half of `1−p` for each boundary edge.
Add its vertex mass. Each part gets one unit or more.
Three boundary edges suffice without mass. A part with two boundary edges receives `p` or more.

Thus for `k` parts and `s` edges between parts, `(1−p)s ≥ k−1`.
The [partition theorem](Rungs/Cover.lean) gives a connection for at most `1−p` of the total price.
[Omit](Rungs/Save.lean) each match with a nonnegative saving that the connection does not use.
The minimum saving is `p ∑_{e in M} (Hₑ − Rₑ)`.
Substitution gives the claimed signed price bound.
The [integer load theorem](SignedLoads.lean) converts the [signed inequalities](Rungs/Price.lean) into one list with exact counts.

Each shore of a two-edge cut has even size. Simplicity excludes size two.
Thus mass `p/4` on each vertex suffices if `pn ≤ 4`.

## Why a fixed improvement needs a hypothesis

This is a written lower bound. Take three internally disjoint paths of `m ≥ 2` edges between two hubs.

Replace each internal vertex by `K₄` minus one edge.
Attach the two path edges to the two vertices of degree two in this block, one to each.

The base is simple and cubic. Each edge belongs to a cycle. Thus there is no bridge.
It has `12m − 10` vertices. All twist patterns work.

Give each lifted city the position of its initial path vertex or hub.
Use shortest-path distance in the three paths between those positions.
The cost of `x` is `3m`. Each of the `3m` path steps has two rails of cost one.
All other edges have cost zero.

Expand the steps of a tour into shortest paths. This gives a connected even walk on the three paths.
The edge multiplicities have constant parity along each path. Each hub has even degree. Thus one or more paths have even multiplicities.

Two missing steps on one path would disconnect the part between them.
An even path costs `2m − 2` or more. Each other path costs `m` or more.

Two single paths and one doubled path with one missing step attain the lower bound.
An Euler circuit visits each position. Add all cities at that position at zero cost. Apply shortcuts.

Thus the optimum is `4m − 2`. The ratio to `x` tends to `4/3`.
For `m > 8` this rules out `5/4` on all bridgeless bases.
The obstruction applies when each rail crosses layers.

## Open step

The tree construction removes the need for one global pairing of the cities.
It still uses two choices of pairing at each opening and an internal connection on one side.
Can a piece keep the same price guarantee after rail removal at two specified openings?
The general half-integral conjecture remains open.
