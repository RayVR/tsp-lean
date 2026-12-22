# A unit path can absorb a city

[Results by question](Results.md) · [Tight chains](MetricBounds.md#tight-chains-and-quotients) · [Limits of the change](ProofAttempts.md#three-failures-at-a-unit-path)

A unit path can replace a tight chain on the same cities.
For a fixed set of edge weights between its two ports and the other cities, the unit path has the largest possible metric ratio.
There is no restriction on the structure at other cities. The weights can be real.

The proof constructs connected even spanning multigraphs before metric shortcuts.
It preserves the number of walks in an integer certificate. The proof uses no slack on exterior cuts.

## What Lean checks

[RailFold](RailFold/Chain.lean) proves the change for a single city and for each ordered tight chain.
The [repair](RailFold/Repair.lean) and [list bound](RailFold/Loads.lean) work with integer edge counts.
The [metric proof](RailFold/Prices.lean) includes the LP optimum and permits arbitrary real weights.
The changes compose by `Transfer.trans`.

The arguments below for distributions, exact hull membership and application to rings are written proofs.
The [split lift](ChainSplitLift.lean) takes a half-integral point with a specified port cycle structure.

## The change at one city

Let `x` be a symmetric subtour point on three or more cities.
Weights are nonnegative, each degree is two and each nonempty proper cut has weight two or more.
Count each undirected edge in one direction.

Let `P` be a simple path of one or more unit edges from `a` to `b`.
Let `u` be a city off `P` with

```
x(ua) = t,    x(ub) = 1−t.
```

Write `D` for all cities off `P` other than `u`.
The internal cities of `P` have no other positive edges.
The cut of `P` has weight two and only path steps join cities of `P`.
This follows from the cut lower bound and the two remaining units of degree.
Thus

```
x(a,D) = 1−t,    x(b,D) = t.
```

Thus `D` is nonempty.
Construct `y`.

1. Use a unit edge `ua` for `ua,ub`.
2. Move each contact from `a` to `D` onto `b`, with the same far endpoint.
3. Add weights if two contacts coincide. Keep all other weights.

The new unit path is `Q = u,a,…,b`.
It has one external unit at each end.

**Feasibility.** All degrees are two. Cuts with `Q` on one side have the initial weight.

Two or more steps across a cut suffice. Let one step cross and no other.
If all of `D` lies on one side, one external unit also crosses.
For a split of `D`, sum the initial cut bounds on the two parts of `D`.
They count the two units to `Q` in one direction. Thus the edges between those parts have weight one or more.

The change preserves each common denominator.
When `0<t<1`, no initial unit edge disappears, and `ua` becomes a unit edge.

## Results on the initial point

A walk means a connected even spanning multigraph. Its edge counts can include zeros and repetitions.

| Hypothesis on `y` | Conclusion on `x` |
| --- | --- |
| A distribution of walks with mean counts at most `ρ y` | A distribution with mean counts at most `ρ x` |
| `N` walks with total counts at most `K y`, for integral `K x` | `N` walks with total counts at most `K x` |
| A tour at cost at most `ρ c·y` for each symmetric metric `c` | A tour at cost at most `ρ c·x` for each symmetric metric `c` |

In the last line, the metric can change between the two problems.
All distributions here have finite support. Take `ρ ≥ 0` and positive integers `N,K`.

### The external contacts

Use one row for each walk. For `v ∈ D`, divide the copies of `bv` between their initial tips.
For a list, use at most `K x(av)` at `a` and at most `K x(bv)` at `b` across all rows.
Their sum is the available bound. The choices for different `v` are independent.

For a distribution, select the tip for each copy independently in proportion to the two initial weights.
This gives the required mean bounds. Omit pairs of total weight zero.

### Repair one row

Let `A,B` count the external contacts at `a,b` after this assignment. Omit links to `u`.
Let `m` count the copies of `ua` before the repair.

Each step of `P` has the parity of `m` by even degree along `Q`.
Also `A+B` has this parity, by even degree at `b` before the assignment.
At most one step of `Q` can have zero count. Two missing steps would isolate the cities between them.

For each row the repair gives forced counts `s,h` on `ua,ub` and a free count `f`, with

```
s ≤ B,    h ≤ A,    s+h+f ≤ m.
```

All splits of `f` between the two links work. Select the step counts on `P` after that split.
No step count on `P` increases.

**Odd multiplicity.** Use one copy of each step of `P`.
Put one link to `u` at the tip with an even external count.
The opposite count is odd and positive.

This gives the required bound on the forced link.
The two tips have even degree. The new link and the steps connect all cities of `Q`.

**Even multiplicity without a gap.** Use no forced links. For `m>0` set `f=2`. For `m=0` set `f=0`.

After the split, count the external contacts and the links to `u` at each tip.
These two totals have the same parity.
Use one copy of each step for odd totals and two for even totals. Each step had two or more copies.
Contraction of `P` gives the initial connections to the other cities.

**A gap in `P`.** Here `m` is positive and even. Keep the gap and all other step counts.
Temporarily remove the links to `u`. Each component contains `a` or `b`.

To see this, consider the components on the cities off `P` before the assignment.
The piece at `a` ended at the gap and had only one neighbor `u` off `P`.
Thus the component of `u` had to reach `b` by an external contact.
All other components could only reach `P` at `b`.
Each such contact ends at one of the two tips after the assignment.

If `A,B` are odd, use one link to each tip. This connects the components and gives even degrees.

For even counts and two components, use two links from `u` to the other component.
The tip in the component of `u` has a positive even external count.
For one component, use two copies of a link with positive opposite count.
Such a count exists because `A+B>0`. This proves the three bounds in all cases.

### Add the rows

The total forced count on `ua` is at most the total external count at `b`.
This gives the bound `K t`. The same argument gives the bound `K(1−t)` on `ub`.
The two capacities sum to `K`, which bounds the total of `m`.
Thus the free copies fit in the remaining capacities. All capacities are integers in the list version.

For mean counts replace `K` by `ρ` in this argument.
Split the total free mass between the two remaining capacities.
Use the same proportions for each free copy, with a random choice of tip. This gives a finite distribution of walks.

## A direct metric proof

Take a symmetric metric `c` on the initial cities. Put `l = min(c(ua),c(ub))`.
Give the support of `y` these nonnegative prices.

| Edge | Price |
| --- | --- |
| `ua` | `l` |
| `bv` from `av`, `v ∈ D` | `c(av) + c(ub) − l` |
| `bv` from `bv`, `v ∈ D` | `c(bv) + c(ua) − l` |
| Other edges | Initial cost |

Keep parallel copies separate. The two external masses give total price `c·x`.
The shortest-path metric `d` satisfies `d·y ≤ c·x`.
Expand a tour for `d` into its shortest paths. The selected copies specify the initial tips of all contacts.

Use the row repair. Give all free copies the cheaper link.
Each forced copy costs `l` plus a premium paid by a different contact at the opposite tip.
The walk costs at most the tour for `d`. Metric shortcuts give a tour for `c` within the same bound.

For positive metrics, add the same positive constant to each off-diagonal distance of `d`.
Let this constant decrease to zero. There are finitely many tours.

This proves the real-weight comparison directly, even for irrational entries.
The proof applies to points that need not be optimal.

## The change preserves an LP optimum

Suppose `x` minimizes `c·x` over the subtour polytope.
For the metric `d` above, `y` minimizes the new objective and `d·y = c·x`.
The minimum tour cost cannot decrease. These claims hold for nonnegative distances, even with zero between different cities.

For the lower bound, take a subtour point `z` for `d`.
Expand each pair along a shortest path, with its weight in `z`.
Each nontrivial cut has weight two or more. Each path between opposite sides must cross.

Let `m` be the weight on `ua`. Let `μ` be the smallest step weight on `P`.
The cut of the prefix of `P` up to this step gives `m+μ ≥ 2`.

Use the selected copies to put the contacts back at their initial tips.
Let `H` contain these contacts and all edges with no endpoint on `P`.
Omit the links from `u` to the tips.
Write `A,B` for the weights at `a,b` in `H`.

Let `λₐ` be the minimum boundary weight in `H` of a set that contains `a` and excludes `u,b`.
Define `λᵦ` with the tips exchanged. Singletons give `λₐ ≤ A` and `λᵦ ≤ B`.

**Joint bound.** The union of two minimizing sets contains the two tips and excludes `u`.
Its boundary in `H` has weight at most `λₐ+λᵦ`.
Use the same set off `P` in the expanded graph before the contacts move.
Put only the suffix of `P` after the selected step in the set.

The link `ua` does not cross. The boundary counts the same external edges, since the union had the two tips.
Thus `λₐ+λᵦ+μ ≥ 2`.

Use these lower bounds on the two links.

```
s = max(0, 2−μ−λₐ),    h = max(0, 2−μ−λᵦ).
```

The two cut bounds imply `s+h ≤ m`, `s ≤ B` and `h ≤ A`.
Give the rest of `m` to the cheaper link. The contact prices cover the two reserves.

One or more steps of `P` cross each cut between the tips.
On the side without `u`, the external boundary and the corresponding link supply `2−μ` or more.
For each other cut the total weight stays the same.

Thus the new edge weights satisfy each cut lower bound at cost at most `d·z`.
[Metric splitting](MetricSplit.lean) gives a subtour point at no greater cost.
Thus `c·x ≤ d·z` for all `z`. The reverse bound at `y` gives equality.

The [five-city tests](ProofAttempts.md#why-the-metric-needs-a-correction) show why the metric and the contact prices must change.

## Exact tour hull membership in both directions

At `ρ=1` each mean degree is at most two. Each row has all degrees two or more.
Thus each positive row is a Hamiltonian cycle. The mean equals the bound on each edge.
The same argument with `N=K=q` gives `q` tours for integral `q x`.

For the converse, use an exact mixture for `x`.
Each positive tour contains `P` and has two edges across the boundary of `Q`.
The two ends of `P` thus have one link to `u` and one to `D` in total.
Replace this segment by the path from `u` through `a,…,b` to the same city in `D`.
The resulting tours have mean `y`. The change preserves the number of rows in an exact list.

## All tight chains on the same cities

Order a proper block as `v₁,…,vᵣ`. Let each nonempty suffix have boundary weight two.
The difference of two consecutive cut equations gives

```
x(vᵢ,{vᵢ₊₁,…,vᵣ}) = 1   for i < r.
```

The last two cities give a unit edge.
Apply the change in reverse order.
Each city before the suffix keeps its total weight to the suffix.
When its turn comes, only the two tips can receive that weight.

The final block is a unit path. Its first city keeps its external contacts.
All other external contacts end at its last city.
For disjoint blocks the changes preserve each weight between the two ports of one block and those of another.
The two ports are the first city and the set of all other cities in the block.
Leave singleton blocks unchanged.

Select a factor. A strict metric violation persists on the same cities when unit paths replace the chains.
The order, block sizes and port weights are unchanged. The result makes no assumption on the quotient between blocks.
If the initial point minimizes the LP, each change preserves optimality at the same LP value in the new metric.

For a fixed number of cities, a fixed grid and a strict violation, select a violating point with the most unit edges.
No such point can have a unit path with a shared neighbor of total weight one and two positive links.
The same choice works without a grid because the number of unit edges takes finitely many values.

### Sharp bounds for chains on a ring

Use `n ≥ 3` such blocks, each of size `Lᵢ+1 ≥ 2`.
Require contacts between distinct blocks to join neighbors in the cyclic order.
Use the [ring formula](RingCosts.md#the-formula) with these `Lᵢ` and the [port weights](RingCosts.md#the-exact-factor-for-one-point) of the chains.
Write `B=n+P` and let `δ` be the maximum mass of one-lap tours in the port table.

- Each symmetric metric gives a tour of cost at most `((B+1)/(B+δ)) c·x`.
- For fixed lengths and port weights this factor is sharp for the class. The unit paths with these data give equality.
- The initial point is in the tour hull if and only if `δ=1`.
  For integral `q x` this is equivalent to an exact list of `q` tours.

The upper bound can be strict at a specified chain point.
For three blocks no restriction on contacts between blocks is necessary.
The sharp factor for all port tables is then

```
1 + 1 / (3 + 2/L₁ + 2/L₂ + 2/L₃).
```

If the initial point minimizes the LP and all tours cost more, the same holds after the change.
The [ring optimum theorem](RailRing/Optimum.lean) forces one twisted two-lap pattern on the ports.
In particular, positive one-lap mass excludes a strict gap at an LP optimum.

The [internal cost estimate](MetricBounds.md#four-thirds-on-three-tight-chains) gives a different bound.
It can be stronger when the metric charges most of the cost between blocks.
The [six-city example](ProofAttempts.md#two-paths-can-lose-a-parity-constraint) excludes the same substitution for a second unit path.
