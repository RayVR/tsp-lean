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

In each row `q` is a positive integer. The integer can vary with the instance.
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

The degree-parity switch uses a two-element fibre at each vertex.
Each ordinary block also supplies a local connection for each choice.
Can a different decomposition of a quartic graph give the same two guarantees without a global pairing of its vertices?
The general half-integral conjecture remains open.
