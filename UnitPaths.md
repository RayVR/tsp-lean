# A unit path can absorb a city

[Results by question](Results.md) · [Tight chains](MetricBounds.md#tight-chains-and-quotients) · [Failed lifts](ProofAttempts.md#three-failures-at-a-unit-path)

A unit path can replace a tight chain on the same cities.
For a fixed set of edge weights between its two ports and the other cities, the unit path has the largest possible metric ratio.
The other cities can have any feasible structure. The weights can be real.

The proof constructs connected even spanning multigraphs before any metric shortcuts.
It preserves the number of walks in an integer certificate. The proof uses no slack on exterior cuts.

This page gives a written proof. The [previous split lift](ChainSplitLift.lean) takes a half-integral point with a specified port cycle structure.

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

Let `A,B` count the external contacts at `a,b` after this assignment. Exclude the links to `u`.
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
The opposite count is odd and positive, so it pays for the forced link.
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

Fix a symmetric metric `c` on the initial cities. Put `l = min(c(ua),c(ub))`.
Give the support of `y` these nonnegative prices.

| Edge | Price |
| --- | --- |
| `ua` | `l` |
| `bv` from `av`, `v ∈ D` | `c(av) + c(ub) − l` |
| `bv` from `bv`, `v ∈ D` | `c(bv) + c(ua) − l` |
| Other edges | Initial cost |

Keep parallel copies separate. The two external masses give total price exactly `c·x`.
The shortest-path metric `d` satisfies `d·y ≤ c·x`.
Expand a tour for `d` into its shortest paths. The selected copies specify the initial tips of all contacts.

Use the row repair. Give all free copies the cheaper link.
Each forced copy costs `l` plus a premium paid by a different contact at the opposite tip.
The walk costs at most the tour for `d`. Metric shortcuts give a tour for `c` within the same bound.

For positive metrics, add the same positive constant to each off-diagonal distance of `d`.
Let this constant decrease to zero. There are finitely many tours.

This proves the real-weight comparison directly, including irrational entries.
The proof applies to points that need not be optimal.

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
Apply the change from the end of the list toward the start.
Each earlier city retains its total weight to the suffix.
When its turn comes, only the two tips can receive that weight.

The final block is a unit path. Its first city keeps its external contacts.
All other external contacts end at its last city.
For disjoint blocks the changes preserve each weight between the two ports of one block and those of another.
The two ports are the first city and the set of all other cities in the block.
Leave singleton blocks unchanged.

Fix a factor. A strict metric violation persists on the same cities when unit paths replace the chains.
The order, block sizes and port weights are unchanged. The result makes no assumption on the quotient between blocks.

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

The [internal cost estimate](MetricBounds.md#four-thirds-on-three-tight-chains) still gives a separate bound.
It can be stronger when the metric charges most of the cost between blocks.
The [six-city example](ProofAttempts.md#two-paths-can-lose-a-parity-constraint) excludes the same substitution for a second unit path.
