# The exact metric factor for triangle expansions

[Metric guide](MetricBounds.md#triangles-in-a-system-of-cap-cycles) · [Pattern test](TriangleArmLaw.lean) · [Equivalence and fixed tours](TriangleArmTours.lean)

Let `G` be a connected bridgeless loopless cubic multigraph.
Replace each vertex by a triangle with three distinct ports.
For each edge `e = uv` use a path of `Lₑ ≥ 1` steps between the ports of `e`.
The paths have disjoint city sets. Each port belongs to one path.

Give each path step weight one and each triangle edge weight one half. Write `x` for the subtour point.

Use a rational number `ρ ≥ 0`. The [Lean theorem](TriangleArmTours.lean) gives an equivalence.

* For each symmetric metric `c` there is a tour of cost at most `ρ c·x`.
* One distribution on the patterns below satisfies the edge test at `ρ`.

The test uses only the graph before expansion. The number of variables is the same for all lengths.
Each feasible distribution also gives **one finite list of tours for all metrics**, with equal weights.
There is no specified limit on the list length.

For a [region with two terminals](TriangleTerminals.md), two numbers give the exact test at `4/3`.
Two triangles suffice for the same test on each exterior distribution.
The terminal result is a written proof with Lean lemmas on [parity](ParityInterval.lean) and [connectivity](TerminalCuts.lean).

## The edge test

Use a [pattern](TrianglePatterns.lean) with three sets `D,A,F`.

* The degree in `D` at each vertex is one or three. The edges in the complement of `D` form disjoint cycles.
* The active vertices `A` cover each edge. They include all vertices of the cycles.
* The full edges `F ⊆ D` have their ends in `A`. Together with the cycles they connect `A`.

Use one probability distribution for all edges together. Write

```text
dₑ = Pr(e ∈ D)        fₑ = Pr(e ∈ F)        pᵥ = Pr(v ∉ A)
sₑ = max(0, (1 + dₑ − ρ)/2).
```

The test at `e = uv` is

```text
Lₑ sₑ + max(sₑ,pᵤ) + max(sₑ,pᵥ) + fₑ ≤ dₑ.                 (1)
```

For an equivalent linear test introduce `sₑ ≥ 0` and require `1 + dₑ ≤ ρ + 2sₑ`.
Use all four choices of one argument from each maximum in (1).
This is a finite rational linear program. A feasible system admits a rational solution.
Clear denominators to get the [integer counts](TriangleArmLaw.lean) of a list of patterns.
Use more copies of the list to make `ρ` times its length an even integer.

### Why a gap has three possible locations

Replace each triangle by three arms from its ports to a new center.
A rail with its two arms has `Lₑ + 2` steps. All its internal vertices are cities. A visit to a center is optional.

For necessity, the [metric packing theorem](MetricWalkBudget.lean) gives connected even walks on the support of `x`.
The mean multiplicity of each support edge is at most `ρ` times its weight.
Replace each triangle edge by its two arms. Each arm has mean multiplicity at most `ρ`.

The [minimum step count on each rail](RailPortCuts.lean) keeps parity and the connectivity test on the ports.
In one row all counts on a rail and its arms have the same parity.
Put the even rails in `D`. Parity at the centers gives the degree condition.

[Two zeros on one extended rail](TriangleArmCuts.lean) would isolate a nonempty set of cities.
Let `A` contain the centers with a positive incident count.
Put each even rail without a gap in `F`.
Only edges in the complement of `D` and edges in `F` can connect centers.
This gives a pattern. A gap can occur in the interior, on the first arm or on the last arm.

If a step has count zero on mass `z`, its mean count is `≥ 1 + dₑ − 2z`.
Thus each step requires a gap on mass `≥ sₑ`.
An inactive center requires a gap on its arm. Gaps must use distinct rows of `D ∖ F` at this edge.
[Summation](TriangleArmLaw.lean) gives (1).

### Why the marginal conditions suffice

Use a rational solution. At each rail, first mark the mandatory arm gaps of the inactive ends.
These two sets of rows are disjoint. [Extend the sets](TriangleArmSlots.lean) to the two maxima in (1).
Keep them disjoint in the rows of `D ∖ F`.
[Use the remaining rows](RailSlots.lean) for the interior gaps, with frequency `sₑ` at each step.

Different rails can use the same rows.

Use each odd rail and its arms one time. On even rails use two copies of each step without a gap.
These choices connect all cities through the active centers. Omit centers with no positive arm.

The [local triangle construction](TriangleArmPorts.lean) replaces the arm counts by triangle edges.
It keeps even degrees at the cities and the connections between all positive arms.
For example, arm counts `2,1,1` give the two edges at the first port.
Counts `2,0,0` give no triangle edge.

For a metric, the price of the arm at port `i` of triangle `ijk` is

```text
(cᵢⱼ + cᵢₖ − cⱼₖ)/2.
```

These prices are nonnegative. The two arm prices of each triangle edge sum to its price.
The three arm prices sum to half the triangle perimeter.
Each arm and each path step has mean count at most `ρ`.
The [fixed shortcuts](RailMultiplicity.lean) thus give the required [total cost](TriangleArmTours.lean) for each metric.

## A bound on the frequency of inactive centers

The rest of this note gives written consequences of (1).
One can require `pᵥ ≤ min {sₑ : e incident to v}` without a change to `d` or `ρ`.

If `pᵥ` exceeds this minimum, select an incident edge `e` at the minimum.
In a fraction of rows equal to the excess, activate `v` and add `e` to `F`.
The other end is active by the cover condition. Each such row remains a pattern.

The increase of `fₑ` equals the decrease in the maximum for `v` on this edge.
No other edge test increases. The values of `s` stay fixed. Do this at each vertex.

With this restriction (1) reduces to

```text
Lₑ dₑ + 2 fₑ ≤ (Lₑ + 2)(ρ − 1).                              (2)
```

If `sₑ = 0`, the inequality follows from `fₑ ≤ dₑ`.
The same formula applies when the construction uses only active centers.

## The cost of mandatory visits

On `K₄` give all edges at vertex `0` length `a` and the opposite triangle length `b ≥ a`.
Write `δ = ρ − 1`. The exact optima are

| Condition | Minimum `δ` |
| --- | --- |
| All centers active | `b(3a + 2) / (3(3ab + 4a + 4b + 4))` |
| Free choice, `a ≤ b ≤ 2a` | `ab / (3ab + 4a + 2b)` |
| Free choice, `b ≥ 2a` | `b(3a + 1) / (9ab + 12a + 9b + 8)` |

Thus mandatory visits increase the optimum for **each** `b > a`.
This applies even though the graph has Hamiltonian cycles.

### Lower bounds

Let `h` be the probability that all three edges at `0` lie in `D`. Write `p = p₀`.
Their total `d` is `1 + 2h`. Their total `f` is `≥ h − p` by connectivity.
The opposite triangle has total `d` of `≥ 1 − h`.
Indeed, a cycle through `0` uses at most two of its edges.

Sum (2) on the opposite triangle and on the star. Use the connector bound on the star.
One more star inequality follows from (1) with the argument `p` at `0` and `sₑ` at the other end.

```text
3(b + 2)δ ≥ b(1 − h)
3(a + 2)δ ≥ a(1 + 2h) + 2(h − p)
3(a + 1)δ ≥ (a − 1)(1 + 2h) + 2(h − p) + 6p.
```

With mandatory visits use `p = 0` in the second inequality.
With free choice use `p ≤ h` there. Add two copies of the second inequality to the third to eliminate `p`.
The two lower bounds on `δ` from the star then have numerators and denominators

```text
a(1 + 2h) / (3(a + 2)),     ((3a − 1)(1 + 2h) + 6h) / (3(3a + 5)).
```

They agree at `h = 1/(3a + 4)`. Each increases with `h`.
The opposite bound decreases. Their intersections give the table.

### Attainment

Use a uniform Hamiltonian cycle with total probability `1 − h`.
In the other rows use the opposite triangle. Leave `0` inactive on mass `p`.
On the rest of the triangle rows add one uniform star edge to `F`.
Here the chosen cycle is the complement of `D`.

| Condition | `h` | `p` |
| --- | --- | --- |
| Mandatory visits | `2(b − a)/(3ab + 4a + 4b + 4)` | `0` |
| Free choice, `b ≤ 2a` | `2(b − a)/(3ab + 4a + 2b)` | `h` |
| Free choice, `b ≥ 2a` | `2(3b − 3a + 1)/(9ab + 12a + 9b + 8)` | `(1 + h)/(3a + 5)` |

The star has `dₑ = (1 + 2h)/3` and `fₑ = (h − p)/3`.
On the opposite triangle `dₑ = (1 − h)/3` and `fₑ = 0`.
With `p = h` the condition `p ≤ (dₑ − δ)/2` at the star is equivalent to `b ≤ 2a`.
The last row gives `p = (dₑ − δ)/2 ≤ h` there.
Substitution in (1) gives equality on all six edges.

The choice of active centers affects a metric optimum even for long paths.
The [equal-length theorem](TriangleSharp.lean) concerns a different question.
It gives a criterion for the lower factor in terms of Hamiltonian cycle marginals.
