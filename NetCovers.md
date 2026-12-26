# From a metric tour to a local assignment

[Open statements](FourThirds.md) · [Assignment test](AssignmentTargets.lean) · [Neighborhood test](NetTargets.lean) · [Integer boxes](BoxCovers.md)

## What the equivalences remove

**Theorems in Lean.** Each test below is equivalent to the half-integral conjecture at denominator `d = 2`.
For the general conjecture, use all positive integer denominators above a fixed cutoff of choice.
The two existence questions remain open.
The [cyclic label test](CyclicLabels.md) permits a fractional assignment. Its equivalent price test uses unit distances.

A partial assignment can omit cities. It can have many components.
Each selected arc earns a reward. Each city can start one arc and end one arc.
A lower bound on the length of a cycle replaces the condition that one tour visit all the cities.

The second test allows walks to miss cities. One visit can cover an entire group.
It suffices to pay for the walks and one fee for each walk.

## Scales and input

Select a function `g` on the natural numbers that tends to infinity at an arbitrary rate.
For each integer threshold `t ≥ 3`, select integers `r,s ≥ t` and a size threshold `N₀`.
Set `R = rs` and `D = R²`. These choices must work for **all** inputs below.

* Use `N ≥ max(3,N₀)` distinct integer points in `{0,…,L−1}ᴰ`. Use only multiples of `s` for `N`.
* Use `D ≤ min(N,g(N))` and `Lᴰ ≤ N g(N)`.
* Charge the maximum coordinate difference `c`. For each pair use `c ≤ 2` or `c ≥ r`.
* Use a feasible subtour point `y` with bipartite support. Each positive entry is `1/d`.
* Each support edge has length one or a length in `[r,R]`. The long edges form an induced matching.
* Two successive support edges give a shortest path. Three do too if the middle edge is long. Exclude reversals on consecutive steps.

The [box conditions](NetCover.lean) include the [shortest path equalities](ShortestTurns.lean).
The scales can stay fixed as `N` increases. Only one choice above each threshold is necessary.
For `r ≥ 5`, distance less than `r` is an equivalence relation. The triangle inequality and the gap give transitivity.

## The assignment test

Select a set `P` of cities and a successor `f(i)` for each `i ∈ P`.
Select distinct successors. Use only arcs of length less than `R`.
Each directed cycle must have `s` or more cities. There is no restriction on the length of a path.

The arcs can use all pairs. The support of `y` does not limit the selection.
Use this lower bound on the total reward.

```text
∑ᵢ∈P (R − c(i,f(i))) ≥ NR − (4/3)c·y − Nr.
```

The [Lean definition](LocalAssignment.lean) tests each nonempty subset of `P` that contains the successors of all its members.
Each such subset contains a cycle. Each cycle gives such a subset.

**From a tour.** Select `r = s = t`. The tour has `N ≥ s` cities.
Discard all steps of length `≥ R`. The reward can only increase.
The additive allowance is unnecessary in this direction.

## The neighborhood test

Find a list of open walks. For each city, some vertex of the walks must have distance less than `r` from that city.
The walks can overlap and repeat vertices. A single city can form a walk.

```text
total length + R × number of walks ≤ (4/3)c·y + 2Nr.
```

**From an assignment.** [Delete one arc from each cycle](OpenAssignment.lean).
There are at most `N/s` such arcs. The loss of reward is at most `NR/s = Nr`.
Include isolated vertices as singletons.

A path on `k` vertices has `k−1` arcs.
The total length plus the fees is `NR` minus the remaining reward.
This proves the [bound](AssignmentTargets.lean) even with exact visits.

## Why neighborhoods suffice

The proof uses the [path test](EqualPaths.md).
For each requested multiple `q ≥ 2`, select `h = 256q`, `n = h²` and `B = h+1`.
The base instance has `n` cities, positive integer distances `f ≤ B` off the diagonal and subtour cost `T`.
A tour of cost at most `(4/3)T + n` suffices. Open the tour and divide it into `h` paths.

### Copies of the distances

Select the threshold before the box test supplies its scales.
With `a = 64dr` and `K = a+2`, the [choice](NetTargets.lean) ensures

```text
D > n + 4d − 1,    64B ≤ a,    112KB + 2 ≤ R.
```

Use a [cycle](GridCycle.lean) through `m = bᴰ` sites in a grid of side `b`.
Each step changes the first coordinate and changes each coordinate by at most two.
At each site, move one unit of weight at the root to the next site as in the [box proof](BoxCovers.md).
This preserves feasibility, the denominator and the bipartition.

Give each axis `j` a base city `vⱼ`. Reserve `4d−1` axes for local names.
Keep an unreserved axis for each base city and keep the first axis unreserved.
For city `v` at site `i`, use the coordinate `12B iⱼ + f(v,vⱼ)`.
Multiply the unreserved coordinates by four.

At a single site, the maximum difference is `4f`.
On a support step between sites, the first coordinate differs by `32B` or more.
The reserved coordinates differ by at most `28B` on each support step.
Thus an unreserved axis attains the maximum on each step.
The [distance bounds](DistanceAxes.lean) give support lengths at most `112B` and total subtour cost at most `4m(T + 28B)`.

### Force the local equalities

At each position replace the city by a [complete bipartite graph](TurnPorts.lean) on `2d−1` centers and `2d` ports.
Each port has one external edge. All edges have weight `1/d`.
The construction gives `N = mn(4d−1)` cities.

Multiply the coordinates by `K`. Use these [offsets](PortOffsets.lean).

* On an unreserved axis each center has offset one. Each port adds the sign of the displacement to its external partner to one.
* On the axis for one local name give that vertex offset two.
  Give other vertices on its side offset zero. Give the opposite side offset one.

The distance in one group is one between sides and two on the same side for distinct vertices.
Between groups the distance is `≥ K−2 ≥ r`.

Let `p` be the distance between positions on an external edge before multiplication by `K`.
Between the two ports the distance is `Kp−2`.
Replacement of one port by a center adds one. Replacement of the two adds two.
These identities give the [shortest paths](ShortestTurns.lean). No two ports in the same group are adjacent.

The box side is `L = 48KBb`. The ratio `Lᴰ/N` is independent of `b`.
Select a multiple `b` of `s` such that the size, dimension and volume bounds hold.
Thus `s` divides `N`. This also permits [consecutive labels on a full tour](ShiftTours.md). This is where the order of the quantifiers matters.

### The base tour

Project each group to its position. The walks visit all positions because distinct groups have separation `≥ r`.
For each site keep its own cities and send the other sites to the base root.
Let `p` denote the sum of these projection distances for all sites.

For each pair the box distance dominates `4ap`. Also `4ap ≤ 8aB ≤ R`.
Thus [one fee for each walk](GridCover.lean) pays for all joins and the closing step in the sum of the projected metrics.
Apply shortcuts after projection. The [subtour cost](NetProjection.lean) in the box is at most `4Km(T + 28B) + 2N`.
The [strict estimate](NetMargin.lean) uses `T ≤ Bn`, `256B ≤ n` and `16Nr ≤ amn`.

```text
(4/3)(4Km(T + 28B) + 2N) + 2Nr < 4am((4/3)T + n).
```

Thus some [projected tour](NetSites.lean) meets the base bound.
The strict estimate absorbs the error before the passage to the [exact metric statements](NetTargets.lean).

## Why short cycles matter

**Written obstruction to deletion alone.** Set the base problem, `d` and `r` in the construction.
Increase `s` and then select `b` as above. Put a directed cycle through the `w = 4d−1` vertices in each group.
Each arc costs at most two. These cycles meet the reward bound without any step between groups.

Opening each cycle loses `(R−2)N/w` or more in reward. This exceeds `Nr` for large `s`.
The fees alone are `≥ NR/w`.
The target for each city is at most `(4/3)(112KB+2) + 2r`, independent of `s`.
Thus deletions alone cannot convert this assignment to the required walks. A change of successors remains possible.

The [fractional path obstruction](RailWindows.md) also permits a change in the choice of paths.
The question here is how to coordinate the local choices before the loss occurs.
