# One vector equation without edge prices

[The conjectures](FourThirds.md) · [The test and the equivalences](PackingNetworks.lean) · [The construction](CurrentPacking.lean) · [The support graphs](ExpanderTours.md)

## What remains to prove

**Theorems in Lean.** For simple bipartite graphs of degree and minimum cut four, the test below is equivalent to half-integral four thirds.
At all sufficiently large even degrees it is equivalent to general four thirds.

The open step is to assign one vector to each edge.
The input has no metric, price or terminal set.
The output has one local capacity for each edge and one vector equation at most vertices.
Each coordinate can have disconnected support.

## The test

Select an integer `d ≥ 2`. Use degree and minimum cut `2d`.
For each [expansion factor](ExpanderTours.md#the-theorem) `K ≥ 1` and each `t ≥ 2` select integers `s ≥ t`, `k ≥ 1` and `N₀`.
Set `L = (d+1)s`.

Use all simple bipartite graphs of that degree and minimum cut with `N ≥ max(3,N₀)` vertices.
The smaller side of each cut must have size at most `K` times its boundary.
Give each edge an arbitrary direction.

Give each edge `e` a vector `zₑ` of `k` residues modulo `2s`. Set

$$
 \rho(a)=
 \begin{cases}
 0 & a=0,\\
 1 & a\text{ odd},\\
 2 & a\ne 0\text{ even}.
 \end{cases}
$$

Use the same allowed set of vectors on each edge.

$$
 3d\sum_{i=1}^k\rho(z_{e,i})\le (4+1/L)k.
$$

Select a set `B` of at most `N/L` vertices. At each vertex `v ∉ B` impose

$$
 \sum_{e\text{ out}}z_e-\sum_{e\text{ in}}z_e=(2,\ldots,2).
$$

The [definition](CurrentPacking.lean) uses a **common** set `B` for all coordinates.
The alphabet can be large. It stays fixed as `N` increases.

At degree four the mean copy count on each edge must be at most `2/3 + 1/(6L)`.
Each correct vertex has even degree in each coordinate with these copy counts.
A component disjoint from `B` must have size divisible by `s` by the [current identity](CyclicCurrent.lean).

## From a tour bound to vectors

Use the [tour budget](JoinTests.lean) on the graph. Select a root `r`.
For each nonnegative price table `w` there is a [single current](CyclicCurrent.lean) correct except possibly at `r` with

$$
 \sum_e w_e\big(3d\rho(z_e)-4\big)\le 0 .
$$

After `j` coordinates let `aₑ` be the accumulated sum of `3dρ−4` at edge `e`.
For the next coordinate use `wₑ = max(aₑ,0)`.
Write `uₑ` for the new increment. Each `|uₑ| ≤ 6d`.
The [square estimate](CurrentPacking.lean) uses

$$
 ((a_e+u_e)_+)^2\le (a_e)_+^2+2w_e u_e+(6d)^2 .
$$

The middle terms have nonpositive sum.
After `k` coordinates the sum of the positive squares is at most `k|E|(6d)²`.
Each edge above capacity has `aₑ > k/L`.
Thus there are at most `L²|E|(6d)²/k` such edges.

Use `k = 4L³d(6d)²` and `N ≥ 2L`. Since `|E| = dN`, at most `N/(4L)` edges exceed capacity.
Set their vectors to zero. Include their ends and the root in `B`.
Then `|B| ≤ 1 + N/(2L) ≤ N/L`. All equations at `v ∉ B` stay correct.

The proof is conditional on the tour bound. It uses no independence of the coordinates.

## From vectors to tours

Apply **one** packing to all integer price tables with `1 ≤ wₑ ≤ s`.
For each such table, averaging gives a coordinate `i` with

$$
 3d\sum_e w_e\rho(z_{e,i})\le(4+1/L)\sum_e w_e .
$$

The price margin is at most `sdN/L`. Incorrect vertex equations cost at most `sN/L`.
The sum is at most `N` by the choice of `L`.
This coordinate alone supplies the [positive product bound](CurrentNetwork.lean).

The [proof for expanders](NetworkTours.lean) gives the exact tour bound.
The coordinate can change with the prices. The packing stays fixed.

## Why common coordinates matter

**Written obstruction.** On the [expander family with a nonzero total request](NetworkCurrents.md#why-exact-local-constraints-cause-a-problem), the order can be nonzero modulo `s`.
Each coordinate has an exception. The stronger test with equations at all vertices fails.

At a vertex a single coordinate can put odd values on only two incident edges.
Agreement of the individual edge laws with those at adjacent vertices gives no global choice.
The open test needs one assignment on the graph with a small common set of exceptions.
