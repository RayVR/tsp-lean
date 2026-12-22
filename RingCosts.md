# A sharp metric bound for a ring of paths

[Results by question](Results.md) · [Metric bounds](MetricBounds.md) · [Proof attempts](ProofAttempts.md)

Use a cyclic list of `n ≥ 3` disjoint paths. The paths cover the cities.
Path `i` has `Lᵢ ≥ 1` edges and two distinct ends. The lengths count edges, independent of their costs.

Each path is a **rail**. A **slot** is the space between two consecutive rails.
The slots include the one from the last rail to the first.

Give each rail edge weight one. All other positive entries must connect ends across slots.
The slot weights can be nonnegative real numbers subject to the subtour constraints.

**Result.** For fixed lengths in the specified order, the smallest factor for all such points and all symmetric metrics is

```text
1 + 1/(n + P).
```

The [exact factor for one point](#the-exact-factor-for-one-point) also depends on the slot weights.
For a fixed list of lengths, one metric attains the stated ratio at a subtour optimum. It has positive distances between distinct cities.
The upper bound uses a distribution on tours that is independent of the metric.
The sharp bound for each port table also applies to [tight chains](UnitPaths.md#sharp-bounds-for-chains-on-a-ring) of the same sizes.

The sharp metric formula and the probabilities for edge deletion have written proofs.
Lean checks these results for disjoint paths of arbitrary positive lengths.

| Result | Proof |
| --- | --- |
| Each nonnegative flow of mass one on the slots gives a feasible subtour point. | [Feasibility](RailRing/Feasible.lean) |
| The maximum mass of single laps is `δ`, for real weights and on the same integer grid. | [Packing formula](RailRing/Formula.lean) |
| The point is in the tour hull if and only if `δ=1`. | [Contraction and parity](RailRing/Contract.lean) |
| At denominator `q`, membership gives `q` tours with the specified edge counts. | [Integral tours](RailRing/Integral.lean) |
| A strict gap at an LP optimum forces a single two-lap point. Each slot also bounds the gap for signed costs. | [Cost bounds](RailRing/Optimum.lean) |
| A greedy packing can use only `1/n` of the best mass. | [Sharp example](RailRing/Greedy.lean) |

The input to these theorems is the flow in the slots. For one-edge rails the [hull test](RailRing/Contract.lean) also takes the city table directly.

The [unit edge theorem](RingBound.lean) gives `1 + 1/n` when each rail has one edge.
The [three-path theorem](RailSharp.lean) gives the sharp value for `n = 3`.
See also [Zhong, Lemma 6.2 and Remark 6.3](https://arxiv.org/pdf/2102.04765#page=20) for three paths.
The bounds for [two arbitrary cyclic orders](TwoCapBound.lean) permit different neighbors on the two rims.
Here the two ends of a rail have the same two neighboring rails.

## The formula

Let `rᵢ = 1/Lᵢ`. For each slot `e = ij`, put `wₑ = max(rᵢ,rⱼ)`.
Set `W = Σₑ wₑ`. Let `k` count the rails of length one. Put `h = n−k`.
Let `a,b` be the two largest reciprocals, with repetitions.

If `h > 0`, let `u` be the largest reciprocal among the rails of length two or more.

For `n = 3` use `P = 2 Σᵢ rᵢ`.
For `n ≥ 4` use `P = max(W,D)`. The table gives `D`.

| Lengths | `D` |
| --- | --- |
| `k = n` | `n(n−1)/(n−2)` |
| `k = 0`, odd `n` | `2(a+b)` |
| `k = 0`, even `n` | `max(1+2a, n/(n−2))` |
| `0 < k < n`, odd `h` | `k+2` |
| `0 < k < n`, even `h` | `k+1+2u` |

For example, five rails of length one give `1+3/35`.
For odd `n ≥ 5` and a common length `L ≥ 2` the factor is `1 + L/(n(L+1))`.

The order can affect the result.

| Rail lengths | `W` | `P` | Sharp factor |
| --- | --- | --- | --- |
| `2,2,10,10,10` | `17/10` | `2` | `8/7` |
| `2,10,2,10,10` | `21/10` | `21/10` | `81/71` |

## Why two contacts in each slot suffice

Let `sₑ` be the total weight across a slot.
A rail has boundary weight two by the degree equations.
The union of two consecutive rails has boundary weight `4−2sₑ ≥ 2`. Thus `sₑ ≤ 1`.
The two slot totals at each rail sum to two. Thus each total is one.

These totals and the degrees suffice for feasibility.
A cut that does not split a rail crosses two or more slots.
Two split rail steps also suffice.
If only one rail step crosses the cut, the two ends of that rail are on different sides.

If the other rails lie on different sides, all edges of one slot cross the cut.
If they all lie on the same side, one end of the split rail has its full external unit across the cut.
Thus the cut has weight two or more.

### A circulation with two states

Orient each slot from rail `i` to the next rail `j`.
The two states at `i` are the two possible ends for departure.
An edge from end `v` to end `w` gives an arc from `v` to the opposite end of `w` at `j`.
Its flow is the edge weight. The external degree one at each end and the slot totals give conservation.

Subtract simple directed cycles with positive flow until no flow remains.
A cycle has one or two laps because there are only two states in each layer.
Give the cycle mass equal to the amount removed times the number of laps.
These masses sum to one by the total at a slot.

- A one-lap cycle is a Hamiltonian tour. It uses one copy of each rail.
- A two-lap cycle gives a matching of the ends in each slot. Each of its two edges has weight one half.
  The rail weights stay one.

These points are feasible by the cut argument. Their mean is the initial table.

Label the two ends of each rail by bits.
Each slot matching preserves or interchanges the bits. Passage along a rail interchanges the bits.
Thus the two-lap condition is that the number of slot interchanges and `n` have different parities.
Such matchings exist at each `n`. A change of labels preserves this condition.

**Consequence at an optimum.** If the tour minimum exceeds the subtour optimum, an optimal table on these rails must be one two-lap point.
Each term of a convex decomposition of an optimal table is optimal.
A positive one-lap cycle would give an optimal tour.

Select one two-lap cycle in the support. Each other positive arc changes the successor at one state.
Use that arc, then follow the fixed cycle for the remainder of the lap.
This changes the last state because the other transitions are bijections.
It closes a one-lap cycle, a contradiction.
On the single two-lap cycle conservation gives weight one half on each arc.

## Walks for the upper bound

Select the matchings of a two-lap point. Count each use of an edge in a closed walk.
A connected spanning multigraph with even degrees gives such a walk.
Keep the first visit to each city. The triangle inequality gives a tour with no increase in cost.

The initial totals are one on each rail step and one in each slot.
An **excess** is a count minus this initial value.
Average each construction with the reversal of all end labels and all rail paths.
This interchanges the two edges of each slot. Each gets half the total.

An **active** rail has one copy of each step.
On an inactive rail use two copies of each step or omit one step and use two copies of the others.
Select the gap with equal probability for each step.
The mean excess on a step is one without a gap and `1−2rᵢ` with a gap.

### A single inactive rail

Specify `i`. Use one edge in each slot.
At each rail other than `i`, enter one end and leave from the other.
At `i`, use the same end for arrival and departure.
This closes the lap because the change at `i` reverses the last bit.
The lap includes all the other rails and one end of `i`.

- **A at `i`.** Use two copies of path `i`. It attaches at the end on the lap.
  The only excess is one on `i`.
- **B at `i,e`.** Omit one step on `i`. Select a slot `e` incident to `i`.
  Add two copies of the edge in `e` at the end off the lap.
  It connects that end to an active rail.
  The excess is `1−2rᵢ` on rail `i` and two in slot `e`.

Each added path has even multiplicity, and each vertex belongs to the connected walk.
The construction also applies when the gap is the only step.

### Omit one slot

**C at `e,I`.** Omit slot `e` and open the cyclic order there.
Select a consecutive block `I` of inactive rails with an odd positive number of active rails on each side.
For even `n` the empty block is also possible.

Use the two edges of the first remaining slot one time each.
Alternate this choice with two copies of one edge of a slot.
At an inactive rail do not change the choice. Use each edge of each incident slot.
Use each edge of the last slot. On each inactive rail omit one step.


Each active path connects its ends. Between two consecutive active paths there is a slot with an edge or a block with two parallel paths.
The two paths through a block may interchange ends. Each piece of an inactive rail attaches to one of these paths.

Each active end has one rail edge and one edge from a slot that uses the two edges.
All other incidences come in pairs. At each inactive end there are two slot edges.
Thus the graph is connected, spans all vertices and has even degrees.

The excess is `−1` in `e` and `+1` in each other slot.
The excess on each `i ∈ I` is `1−2rᵢ`.

## The mixture

Use masses before normalization. Give each slot total excess one.
Keep the excess on each rail at most one. Add A at each rail to make its excess one.
If the total mass is `M`, division by `M` then gives mean use `(1+1/M)x` before shortcuts.

In each construction the total mass is `M = n + P`.
For each row other than A, count its mass times one minus the sum of its rail excesses.
The sum of those contributions is `M−n`. A gives zero.

### One B choice at each slot

If `P = W`, give mass `1/2` at each slot to B at an end with larger `rᵢ`.
For a tie, select one end. Each rail occurs in at most two choices. Its excess is at most one.
Each slot gets excess one. Its contribution to `M−n` is `wₑ`.

### One C choice at each slot

For `n = 3` or `k = n`, select C at each slot with each nonincident rail inactive.
For even `n ≥ 4`, `k = 0` and `P = n/(n−2)`, select C at each slot with all rails active.
Give each choice mass `1/(n−2)`. Each slot gets excess one.
Each rail is inactive in at most `n−2` choices. Its excess is at most one.

For `n = 3` each rail is inactive in one choice, which gives `2rᵢ`.
For `k = n` each choice gives `(n−1)/(n−2)`.
For all active rails each choice gives `1/(n−2)`.
Thus the contributions give `P` in each row.

### One B and one C

The remaining possibility is `P = D > W`. Use B at `i,e` and C at `e,I`, each of mass one.
Here `i` is an end of `e` and `i ∉ I`.
The slot excesses add to one, and no rail has excess above one.
The contribution is

```text
2rᵢ + 1 + Σ_{j ∈ I} (2rⱼ−1).
```

- For `k = 0` and odd `n`, the two largest reciprocals occur on adjacent rails.
  Nonadjacent rails have disjoint incident slots, which would give `W ≥ 2(a+b)`.
  Use `i` with reciprocal `a`, and put the adjacent rail of reciprocal `b` alone in `I`.
  Omit the slot at `i` away from that neighbor. The active groups have sizes one and `n−2`.
- For `k = 0` and even `n`, select `i` with reciprocal `a`, one incident slot and the empty block.
- For `0 < k < n`, the rails of length one must be consecutive.
  Two or more blocks touch `k+2` slots or more. Then `W ≥ D`.
  If `h` is odd, omit a slot at the boundary of the block.
  Use its rail of length one for `i`. Put the other `k−1` rails of length one in `I`.
  The two active groups have sizes one and `h`.
- If `0 < k < n` and `h` is even, use the full block of rails of length one for `I`.
  Pair the other `h` rails consecutively from one end.
  Select `i` with reciprocal `u` and omit the slot of its pair.
  The two active groups then have odd sizes.

For each choice the contribution is `D`. This proves the upper bound.

## Prices for the lower bound

Select the matchings of one two-lap point.
Give each step of rail `i` price `rᵢ`. The total price of that rail is one.
Give the two edges of slot `e` the same price `pₑ`.
The required total of these slot prices, one per slot, is `P`.

For a slot `e`, count the rails of length one **not** incident to `e`. Denote the count by `sₑ`.
Let `uₑ` be the largest reciprocal on the other nonincident rails. Use zero if there is none.
Define

```text
Bₑ = sₑ + 1       if sₑ and n have the same parity,
Bₑ = sₑ + 2uₑ     if their parities differ.
```

The prices must satisfy

```text
Σₑ pₑ = P,     wₑ ≤ pₑ ≤ (P−Bₑ)/2.
```

It suffices to check `2wₑ+Bₑ ≤ P` for each slot and `Σₑ Bₑ ≤ (n−2)P`.
Then the lower endpoints of the intervals sum to `W ≤ P` and the upper endpoints sum to `P` or more.
Start at the lower endpoints and distribute the difference in the intervals.

### Verification of the price intervals

For `n = 3`, each `Bₑ` equals two times the reciprocal at the one nonincident rail.
The prices are the sums of the two incident reciprocals. Their total is `2 Σᵢ rᵢ`.

For `n ≥ 4`, first take lengths all equal to one or all larger than one.

- If `k=n`, all `Bₑ = n−1`. Use `pₑ = (n−1)/(n−2)`.
- If `k=0` and `n` is even, all `Bₑ = 1`.
  The two necessary bounds are `1+2a` and `n/(n−2)`.
- If `k=0` and `n` is odd, each `Bₑ = 2uₑ`.
  The two reciprocals `wₑ,uₑ` come from different rails. Thus `2wₑ+Bₑ ≤ 2(a+b)`.
  At the two slots of a rail with reciprocal `a`, the nonincident maximum is at most `b`.
  Thus `Σₑ Bₑ ≤ 2((n−2)a+2b) ≤ (n−2)D`.

For `0 < k < n`, let `t` count the incident rails of length one. Thus `sₑ=k−t`.
The table gives upper bounds for `2wₑ+Bₑ`.

| `t` | Odd `h` | Even `h` |
| --- | --- | --- |
| 0 | `2u+k+2u ≤ k+2` | `2u+k+1` |
| 1 | `2+k` | `2+k−1+2u` |
| 2 | `2+k−2+2u ≤ k+1` | `2+k−2+1` |

Each rail of length one occurs in `n−2` counts `sₑ`.
Thus `Σₑ Bₑ ≤ (n−2)k+n`. For odd `h` this suffices because `n ≤ 2(n−2)`.

For even `h`, two or more slots have `t=1`.
At each of them `Bₑ ≤ sₑ+2u` instead of `sₑ+1`.
Thus `Σₑ Bₑ ≤ (n−2)k+n−2+4u ≤ (n−2)(k+1+2u)`.

### A positive metric at a subtour optimum

Use shortest path distances with the given prices.
All prices are positive. The support is connected.
The sum of these cut metrics agrees with the given prices on the support.
Each of its cuts has weight two at the specified point.

- On a rail of length two or more, take each pair of distinct steps.
  Use the internal interval between them with coefficient `rᵢ/(Lᵢ−1)`.
  Its two boundary steps are precisely that pair. Each step occurs in `Lᵢ−1` pairs.
- On a rail of length one, give each end a singleton cut of coefficient `1/2`.
  This gives price one on the step. It also adds `1/2` to each incident slot.
- The remaining slot prices are `qₑ = pₑ − (k−sₑ)/2`.
  They are nonnegative and sum to `P−k`.
  The upper price bound and `Bₑ ≥ sₑ` give `2qₑ ≤ P−k`.

Divide the remaining prices into pairs of distinct slots.
If their sum is positive, place intervals of lengths `qₑ` consecutively on a circle of circumference `P−k`.
Match opposite points. No interval overlaps its own opposite in positive length.
Each pair of slots receives the total length of its pairs, counted at one end only.
Thus the coefficients incident to a slot sum to its remaining price.

For each such pair use the cut of the consecutive columns between the two slots.
This completes the sum of cut metrics. It gives a lower bound for each shortest path by the triangle inequality.
It agrees with the shortest path distances on the support.
Each feasible table pays twice the sum of the coefficients or more. The specified point pays this amount, `n+P`.

## A lower bound for all tours

Replace each edge of a tour by a shortest path. The resulting multigraph is connected, even and spanning.
Its cost is unchanged. Compare the cost with `n+P`.

Along each rail all multiplicities have the same parity by the internal degree equations.
Odd multiplicities give no saving. A complete rail with even multiplicities costs two or more.
At most one step can have zero multiplicity. Two gaps would separate the intervening vertices.
An even rail with one gap has excess cost `1−2rᵢ` or more.

The two slot totals at each column have the same parity by the cut of that column.
Thus all slot totals have the same parity.

### Odd slot totals

In each slot one edge has odd multiplicity and the other has even multiplicity.
Follow the odd choices. At an odd rail the choices use different ends.
At an even rail they use the same end.
The two-lap condition thus forces an odd number of even rails.

Each slot pays for one edge or more.
At one tip of an even rail with a gap, each incident slot edge has even multiplicity.
The part of the rail at that tip cannot lead to the other end.
It must connect to the rest by an edge of positive even multiplicity.

Distinct such tips can charge distinct edges.
Use the graph of the positive even slot edges.
Each component on the specified tips has an edge to a vertex that is not a specified tip.
Without one, these tips and their attached rail pieces would be separate from the other vertices.

Use a tree in each such component and one exit. Direct the tree toward the exit.
Each tip charges its outgoing edge. These edges are distinct and cost `2rᵢ` or more at a tip of rail `i`.
Thus each even rail has excess one or more after the charge. The number of even rails is positive.

### Even slot totals

At most one slot can be empty, since two empty slots disconnect the columns.
If all slots are nonempty, their excess is `P` or more.
When `k>0`, the vertical savings are at most `k` and `P ≥ k+1`.
For `k=0` and even `n`, `P ≥ 1` and there are no vertical savings.

For `k=0` and odd `n`, some rail has even multiplicities.
The two edge multiplicities in each slot have the same parity.
A rail is odd if and only if the slot parities change at that rail. Their number is even.
One even rail costs `1−2a` or more above its initial price, and `P ≥ 2a`.

Suppose next that slot `e` is empty. The initial estimate for the horizontal excess is `P−2pₑ`.
Each nonempty slot pays for two copies in this estimate.

Take a rail incident to `e` with even multiplicities and a gap.
Each tip must connect to the other slot.
Each of the two edges there has positive even multiplicity. The two copies above the initial estimate pay `2rᵢ` or more.
The two slots available for these charges are distinct.

After these charges, each incident even rail has excess one or more.
The maximum possible saving on a nonincident rail of length one is one.
Each other nonincident even rail has excess `1−2uₑ` or more.

There are `sₑ` candidate savings of one. If `sₑ` has the parity of `n`, their sum is at most `Bₑ−1`.
If the parities differ, the number of even rails cannot be `sₑ`.
One candidate saving is lost or another rail is even.
The decrease is `1−2uₑ` or more. Thus the net saving is at most `Bₑ−1` for each parity.

Thus the total excess is bounded below by `P−2pₑ−Bₑ+1 ≥ 1`.
This proves the lower bound and the sharp factor.

The [failed price choices](ProofAttempts.md#prices-and-repairs-on-a-ring) explain the extra term `D`.
A separate [limit on edge multiplicity](#one-copy-of-each-edge) also changes the answer.

## The exact factor for one point

The same prices give a stronger statement. Select a real table `x` on this ring.
Consider each two-lap point `F`. Include patterns with edges of zero weight in `x`.
Write `d(F)` for the total slot weight of `x` on edges that are absent from `F`.
Count each undirected edge one time. Put

```text
B = n + P,     δ = min(1, min_F d(F)).
```

For each symmetric metric `c`, let `m(c)` be the minimum cost of a tour.
The smallest `ρ` with `m(c) ≤ ρ c·x` for all such `c` is

```text
ρ = (B+1)/(B+δ).
```

Thus `x` belongs to the tour hull if and only if `δ=1`.
If `δ<1`, the unique violating pattern and the weights of the tours with one change have explicit formulas.
The formula holds for the specified point, even if `x` is not optimal.

The binary part is related to the cycle inequalities for [binary marginal polytopes](https://www.cs.columbia.edu/~blei/fogm/2023F/readings/WainwrightJordan2008.pdf#page=233).
A single lap specifies a bit at each column. The slot weights give distributions on adjacent pairs of bits.
For the relation to the contextual fraction, see [Cervantes, Theorem 1](https://arxiv.org/pdf/2110.07113#page=11).
The proof below includes an integer decomposition and the metric calculation.

### One change determines a tour

For each slot arc `a` that is not in `F`, use `a` and follow `F` for the rest of that lap.
The result is a tour `Tₐ`. It closes because its one change cancels the reversal in `F`.
There is a signed identity

```text
x = (1−d(F)) F + Σ_{a outside F} xₐ Tₐ.
```

Subtract the sum from `x`. The difference is a circulation supported on the single directed cycle of `F`.
Conservation makes it constant there. The total in each slot is `1−d(F)`.
The rail entries also agree. Thus the identity holds even if `d(F)>1`.

Two different patterns differ in two or more slots by parity.
On each such slot their matchings partition the four edges.
Thus the sum of their two values of `d` is two or more. At most one pattern can have `d(F)<1`.

### How to remove two laps

The minimum total mass of two-lap points in a decomposition is `1−δ`.
A one-lap tour uses one or more arcs that are absent from `F`. This proves the lower bound.
For `δ<1` the signed identity attains it with nonnegative coefficients.

Select a decomposition with minimum two-lap mass. The finite set of cycles gives a compact set of coefficients.
Suppose that some two-lap point `F` remains.

- No other two-lap point can occur.
  Exchange the two matchings of one slot where the two points differ.
  The two new sets of transitions close after one lap.
  Each splits into two one-lap tours with equal mass. This replaces equal amounts of the original two points.
- Each one-lap tour `T` uses an odd number of arcs that are absent from `F`.
  If there are three or more, cut the circular list of slots into three intervals.
  Give the first two intervals one such arc each and the third interval all the others.
  Each interval has an odd number of changes.
  Construct three tours. Each follows `T` on its interval of slots and uses `F` to complete the lap.
  The composition closes the lap because the interval has an odd number of changes.
  Together they use the same arcs as `T` off `F` and have the same slot totals as `T+2F`.
  The signed identity gives equality on all edges. The exchange decreases the two-lap mass.

Thus each remaining one-lap tour has one change from `F`.
Their total mass is `d(F)<1`. This excludes two-lap mass when `δ=1`.

Let `q` be a positive integer with `q x` integral. The same proof works with integer counts.
Subtract unit directed cycles from the integer circulation. A two-lap cycle represents `2F`, with two units in each slot.
Minimize the number of such cycles.

The first exchange uses `2F+2F'` and the second uses `T+2F`.
Each exchange uses complete cycles.

The result has `qδ` one-lap tours and `q(1−δ)/2` two-lap cycles.
Thus `δ=1` gives a decomposition of `q x` into `q` tours without a change in denominator.

### The exact packing proof in Lean

A packing gives each one-lap tour a nonnegative coefficient. The total use of each arc is at most its weight.
The residual is the initial flow minus the load of the packing.

Select a [maximum packing](RailRing/Packing.lean). The same argument works with real coefficients or integer counts.
If a single lap remains in the support of the residual, add the smallest residual weight on that lap.
This contradicts maximality.

A positive residual thus has a [single two-lap cycle](RailRing/Flow.lean).
Select a simple cycle in the residual. It makes two laps and thus includes each state.
Each other positive arc changes the successor at its state. This arc and the unmodified steps complete a single lap.

Let `R` be the residual mass in one slot. Each state has outgoing mass `R/2`.
This number is the same for all maximum packings. It is an integer in the integer problem.

Select a tour `T` with a positive coefficient in the packing. Select an arc of `T` absent from the residual cycle.
The arc and the residual pattern in all other slots give a tour `T'`.
Move the smaller of the coefficient of `T` and `R/2` from `T` to `T'`.

- The common arc needs no new capacity. Each other arc of `T'` has sufficient residual mass.
- The total stays at its maximum. If the tours differ at one state, the outgoing residual mass there changes.
- This would contradict the fixed value `R/2`. Thus `T=T'`.

Thus each tour in the packing uses one arc absent from the residual pattern.
The total weight on the absent arcs equals the packed mass. Each tour needs one or more such arcs for each two-lap pattern.
This proves the [minimum formula](RailRing/Formula.lean) and the integer assertion.

In a tour decomposition each tour with positive coefficient must keep all unit edges.
It can use no edge with zero weight. The [slot totals](#why-two-contacts-in-each-slot-suffice) are one for each such tour.
Thus it uses the rails in one of the two cyclic directions. It gives a single lap.
In the opposite direction, each [single lap](RailRing/Rails.lean) gives a Hamiltonian tour of all the cities.
The [Lean proof](RailRing/Contract.lean) uses two cities per rail and the [unit edge test](RailRing/Face.lean).

A [maximal packing can be far from maximum](ProofAttempts.md#why-greedy-removal-can-lose-a-factor-of-n).
The exchange above needs equality of the total mass across all maximum packings.

### A bound from each slot

Allow signed symmetric costs. Let `z` be the minimum tour cost. Suppose `z > c·x`.
The [gap theorem](RailRing/Optimum.lean) gives a two-lap pattern `F` with `d(F)=δ<1` and

```
δ z + (1−δ) c·F ≤ c·x.
```

At an LP optimum `c·F ≥ c·x`, since `F` is feasible. Thus `δ=0` and `x=F`.

For an arbitrary point, give slot `i` the price difference `Δᵢ`.
Subtract the cost of the matching in `F` from the cost of the other matching.
Change the matching in that slot. The new pattern gives two single laps with total cost `2c·F + Δᵢ ≥ 2z`.
The two inequalities give the [switch bound](RailRing/Optimum.lean)

```
2(z−c·x) ≤ (1−δ) Δᵢ     for each slot i.
```

Thus the matching of `F` must be strictly cheaper in each slot.
A tie in one slot guarantees a tour of cost at most `c·x`.
The test also applies when the linear program has a cheaper point.

### Metric upper and lower bounds

If `δ=1` the decomposition gives the upper bound. Constant positive distances between distinct cities give equality.

Suppose `δ<1` and take `F` with `d(F)=δ`.
The earlier mixture for `F` has mean use `((B+1)/B)F` before shortcuts.
Give it mass `B(1−δ)/(B+δ)`. Give tour `Tₐ` mass `ρ xₐ` for each arc `a` off `F`.

These masses sum to one. The signed identity gives mean edge use `ρ x` before shortcuts.
This proves the upper bound.

For the lower bound use the prices of `F` on its support.
Give each of the two other edges of slot `e` price `pₑ+1`.
Take shortest path distances on this larger graph. The cost of `x` is at most `B+δ`.

The sum of cut metrics in the [price proof](#a-positive-metric-at-a-subtour-optimum) gives value `pₑ` on all four edges of slot `e`.
Indeed, the internal intervals contain no rail ends. The singleton prices depend only on the lengths.
The other cuts separate complete columns.

Expand a tour into shortest paths. If its walk uses only edges of `F`, the earlier lower bound gives `B+1`.
Otherwise the cut metrics charge `B` or more, since the walk crosses each cut two or more times.
An edge off `F` adds one to that charge. Thus each tour costs `B+1` or more.
Together with the upper bound, this proves the exact formula.

### A linear calculation

In each slot compare the weights off each of the two bijections. Select the smaller one.
If the transitions close after one lap, change the choice at a slot of smallest absolute difference.
A correction must change an odd number of slots. No change has negative cost. Thus a single cheapest change suffices.
This gives `δ` after the cap at one, with a linear number of comparisons and additions.

## One copy of each edge

Here a separate question has a different answer. Take odd `n ≥ 3` and common length `L ≥ 1`.
Use two ordinary rims in the same order. Replace each rail step by two parallel copies.
This gives a quartic graph. Each cut has size four or more by the feasibility proof with all weights multiplied by two.

Delete an even set of edges. Require the retained graph to be connected and spanning.
Thus the retained graph has even degrees and can use each labeled copy **at most one time**.
Let `p₌` be the largest common deletion probability on all copies.
Let `p≥` be the largest lower bound on all deletion probabilities.

```text
p₌ = (L + n(n−2))/(n(L + 2(n−2))),
p≥ = max(p₌, (n−1)/(2n)).
```

Thus `p₌ ≥ 1/3` if and only if `(n−3)L ≤ n(n−2)`.
For `L=n²` and odd `n` tending to infinity, `p₌` tends to zero and `p≥` tends to one half.

These restrictions matter even in the absence of a prescribed transition table.
A [uniform cover for TSP](https://arxiv.org/pdf/1707.05387#page=2) permits more than one use of an edge.
With repetitions, an upper bound on mean use can always become equality. Random pairs of extra copies fill each deficit.
This operation preserves even degrees and connectivity.

### Counts on the rims and rails

Let `R` count deleted rim edges and `U` count deleted rail copies.
Each vertex has deletion degree zero or two. Four deletions would isolate it.

An active rail loses one copy of each step. On each other rail a step loses zero or two copies.
A rail can have at most one gap. Two gaps isolate the vertices between them.

Record the deletions by a cyclic bit string for each rim.
At a rail the two adjacent bits differ if and only if that rail is active.
The two strings are equal or opposite. The number of active rails is even.

| Strings | `R` | Upper bound on `U` |
| --- | --- | --- |
| Equal, no deleted slot | `0` | `2(n−1)` |
| Equal, one deleted slot | `2` | `2(L+n−2)` |
| Opposite | `n` | `L(n−1)` |

With equal strings, two deleted slots would separate two arcs of the ring.
With no deleted slot all rails are inactive. One or more must connect the two rims.
With one deleted slot only its two incident rails are active.

With opposite strings, at most `n−1` rails are active by parity.
Each inactive rail has a tip with two deleted rim edges.
A gap would disconnect the part at this tip. Thus no inactive rail can lose a step.

The last two bounds are attainable.

- Delete the two edges of one slot. Delete one copy of each step on its two incident rails.
  Delete the two copies of one step on each other rail.
  The remaining rims are paths. The two active rails connect them, and all pieces of other rails attach to them.
- Use `0101…0` on the first rim and its complement on the second rim.
  Delete one copy of each step on the `n−1` active rails. Retain all copies on the last rail.
  Each rail connects its two ends. Each slot has one remaining edge. Thus the graph is connected.

In each construction choose the rotation, the exchange of rims, each gap position and each copy uniformly.
The probabilities are then constant within each of the two classes of edges.

### The two optima

Put `m = (n−3)L/(n−2) − 2`.
The line through the last two entries gives

```text
U ≤ 2(L+n−2) + m(R−2).
```

The first entry satisfies this inequality since `m ≤ L−1`.
For a common deletion probability `p`, substitute `E[R]=2np` and `E[U]=2nLp` to obtain `p ≤ p₌`.
Give the second entry mass `L/(L+2(n−2))` and the last entry the remaining mass.
The two probabilities equal `p₌`.

If `m ≤ 0`, the same bound follows from `E[R] ≥ 2np` and `E[U] ≥ 2nLp`.
If `m > 0`, the last entry has the largest `U`.
It attains `(n−1)/(2n)` on rail copies and `1/2` on rim edges. This proves the second formula.

### Simple graphs

The separation also holds for simple planar quartic graphs and, separately, for simple bipartite quartic graphs.
Two substitutions preserve the minimum cut of four.
They give the same upper bound on `p₌` and the same lower bound `(n−1)/(2n)` on `p≥`.
Use `L=n²`.

Orient the rims in the same cyclic direction. Orient the parallel copies of each step in opposite directions.
Use the last construction with a uniform rotation and a fair exchange of rims.
On active rails, select one copy of each step to make the deletions agree with the arc directions.
At one end a deleted rim edge enters, and at the other a deleted rim edge leaves.
Thus each vertex has no deletion or one incoming and one outgoing deletion.

At each vertex on an active rail, the exchange of rims replaces the deleted pair by its complement.
The rail direction reverses and the other incident rim edge is deleted at each tip.
On the inactive rail, one tip has two deleted rim edges. Its other vertices have no deletions.

Use these graphs in place of vertices. Attach the four external edges to distinct ports.

- **Planar.** Replace each internal rail vertex by a wheel with rim `0123` and center `4`.
  Use the four rim vertices as ports in the cyclic order of the external edges.
  The wheel fits in a disk in the planar drawing. Each pair of parallel copies now has distinct ends.
- **Bipartite.** Replace each vertex by the complete bipartite graph on `0123` and `4567` without the edges `04,15`.
  Use ports `0,1` for outgoing edges and `4,5` for incoming edges.
  Each external edge joins opposite classes and no two have the same ends.

Each new vertex has degree four after attachment.
A cut that splits a replacement graph has three or more internal edges across it.
For the wheel check the smaller side of size one or two.
For the bipartite graph a smaller side of size `a ≤ 4` has internal degree sum `3a` or more.
At most `⌊a²/4⌋` edges have their two ends in it. The lower bound on the number that leave is `3a−2⌊a²/4⌋ ≥ 3`.

All cuts have even size. A cut that splits no replacement graph has the size of the corresponding original cut.

Contraction gives the bound on `p₌`. The external edges of the retained graph still give a connected spanning graph with even degrees.
The common probability on all edges applies to these external edges.

For the bound on `p≥`, retain all internal edges if there are no external deletions.
Otherwise use the paths in the table. Each row partitions all internal edges into two Hamiltonian paths.
The ends of the paths are the two external pairs.

| Graph | First path | Second path |
| --- | --- | --- |
| Wheel, opposite ends | `01432` | `12403` |
| Wheel, adjacent ends | `03241` | `21043` |
| Bipartite, pairs `04,15` | `05261734` | `14270635` |
| Bipartite, pairs `05,14` | `06142735` | `17052634` |

Use rotations for other wheel labels. Make one choice for each unordered partition of the four ports.
Delete the path that joins the deleted pair. The remaining path joins the retained pair and visits all internal vertices.
This rule also applies at the tip with two deleted rim edges on the inactive rail.
Thus the retained graph is connected, even and spanning.

Conditional on an active rail, each internal edge is deleted with probability one half by exchange of the two paths.
The rail is active with probability `(n−1)/n`. This proves the lower bound on each internal edge.
Each external rail copy attains that bound, and each rim edge has deletion probability one half.

These examples have nontrivial cuts of size four. The argument does not settle the question without such cuts.
