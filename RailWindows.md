# The cost of disjoint paths on three rails

[The path test](EqualPaths.md) · [Direct partitions](FourCityPaths.md) · [Exact checks](experiments/rail_windows.py)

## What the fractional cover loses

Use the [square orders and integer prices](EqualPaths.md#the-path-test) at denominator two.
Let `W = f·x`. Let `I` be the minimum cost of a partition into `p` paths of `p` cities each.
For `F` allow nonnegative weights on simple paths of `p` cities. Each city must have total weight one.
The total path weight is then `p`.

There are examples with

```text
F/W → 1,     I/W → 4/3,     (I−F)/p² → ∞.
```

The ratio `4/3` persists even if the fractional paths use only support edges.
Two more equalities are possible. At each city the endpoint weight is **`2/p`**. Each edge has weight **`(1−1/p)xₑ`**.
These are the frequencies that deletion of each `p`-th edge with a uniform start would give from a tour distribution of mean `x`.

The examples satisfy the conjecture. The allowance `p²` alone does not cover the passage from fractional paths to disjoint paths.
A construction can use the difference between `4W/3` and the fractional cost.

The arguments below are written proofs. The [checker](experiments/rail_windows.py) tests the constructions at four lengths.
It uses full groups of layers and one period of each long cycle. The formulas give the optima.

## The metric and the exact values

Use three internally disjoint rails from `A` to `B`, each with `L ≥ 3` unit steps.
Use shortest distances. These are the sites of the [envelope example](https://www.or.uni-bonn.de/tspbook/book.pdf#page=49) after identification of each end triangle.
Give each rail its own block of eight cities at each of its `L+1` sites.
Thus `A` and `B` each have 24 cities. Each interior site has eight.

Use the parameters

```text
n = 24(L+1)       cities per layer
p = 8nL           cities per path
m = p²/n          layers
h = p/(2L)        scale of the site distances.
```

In one layer use the site distance `C`.
Between layers use the sum of the distances to `A`.
To obtain the same metric, project onto each layer and send all other cities to `A`. Add all projected distances.
Use `f = 1 + hC` off the diagonal and zero on it.
This is a metric with integer distances from 1 to `p+1`.

For the [support below](#three-cycles-on-the-support), the exact values are

```text
W = p² + 3Lhm
F = p² − p + h(3Lm − 2p)
I = p² − p + h((4L−2)m − 2p(L−1)).
```

Subtraction gives

```text
I − F = h(L−2)(m−2p) = p²(4L−9+2/L).
```

The formulas for `I` and `F` depend only on the metric.
Since `h = 4n` and `m = 8Lp`, the ratios have the stated limits.
The formulas also apply to each multiple `p` of `2n` with `h = ⌊p/(2L)⌋`.
At fixed `L` the loss then has order `p³`.

## Three cycles on the support

Number the rails `0,1,2` cyclically.
For each `i` make one long cycle.
In each layer traverse rail `i` from `A` to `B` and rail `i+1` from `B` to `A`.
Continue in the next layer at `A`. Close after the last layer.

Use these orders in each block. The left cities are `0,1,2,3` and the right cities are `4,5,6,7`.

```text
outward   0 5 1 6 2 7 3 4
return    1 4 2 5 3 6 0 7
```

In the two directions each block starts on the left and ends on the right.
The two paths have disjoint edges and four distinct ends.
Their union is `K₄,₄` without `04` and `17`.
Each new edge between blocks joins a right end to a left end.
Thus the graph is simple, bipartite and quartic. Each city lies on two cycles.

The cycles of each pair meet and cover all cities.
If a cut splits at most one cycle, the other two force all cities onto the same side.
Thus each proper nonempty cut splits two or more cycles and has size `≥ 4`.
Weight `1/2` on each edge gives a subtour point `x`.
Each cycle has site cost `2Lm`, which gives the stated value of `W`.

### Exact edge and endpoint frequencies

Use each window of `p` consecutive cities of each long cycle, with weight `1/(2p)`.
Each cycle has `2p²/3` distinct cities. Each window is a simple path.
A city occurs in `p` windows on each of two cycles.
It is an end in two windows on each cycle.
An edge occurs in `p−1` windows on its unique cycle.

The resulting cost is `(1−1/p)W`. The edge equalities force this cost even if all simple paths are available.
Thus the ratio of `I` to this stronger fractional optimum also tends to `4/3`.
The loss divided by `p²` tends to infinity.

## The integral optimum

A closed walk through all sites in one layer costs `≥ 4L−2`.
All step counts on one rail have the same parity. An even number of rails have odd counts.
An odd rail costs `≥ L`. An even rail costs `≥ 2(L−1)`.
A walk that misses two steps on one rail cannot reach all its interior sites.

The bound is exact. Traverse two rails one time. Use `L−1` steps of the third in each direction.

Each path has more cities than one layer. Thus its projection onto each layer visits `A`.
In a fixed layer the union of the projected walks is connected at `A`.
Let `e` count the initial path endpoints in this layer.

* For `e = 0` the combined walk is closed.
* For `e = 1` the walk can start at `A` and finish at the endpoint site.
  A return to `A` costs at most `L−1` unless the site is `B`.
  For `B` there are one or three odd rails. The walk costs `≥ min(5L−4,3L) ≥ 3L`.
* For `e ≥ 2` pair the ends in the layer. If one remains, join it to `A`.
  All degrees are now even. This gives a closed walk through all sites.
  The cost is at most `⌈e/2⌉L ≤ e(L−1)` because the diameter is `L` and `L ≥ 3`.

Thus the cost in each layer is `≥ 4L−2−e(L−1)`.
The sum of the endpoint counts is `2p`. The unit charges total `p²−p`. This proves the lower bound on `I`.

For equality, group `p/n` full layers for each path.
At the first and last layers use the walk from `A` along two full rails and then out along `L−1` steps of the third.
It costs `3L−1`. In the first layer start at the interior end and finish at `A`.
In each middle layer use the closed walk of cost `4L−2`.

The transitions at `A` cost zero in `C`. Include the cities at each site and shortcut repeated visits.
The analogous closed construction on all layers gives a tour of cost `p²+hm(4L−2) ≤ 4W/3`.

## The fractional optimum

Project one path onto each layer and expand each step to a shortest walk.
Each such walk visits `A`.
On one rail let `k` count its distinct interior sites in the walk.
Each visited segment reaches a rail end. Thus the walk uses `k` or more distinct rail steps.

Without a walk endpoint interior to this rail, the step counts have equal parity.
The cost is `≥ L` for odd counts and `≥ 2k` for even counts.
The two cases give a cost `≥ Lk/(L−1)`.
With an interior endpoint, the weaker bound `k` loses at most one.

Each initial endpoint is interior to at most one rail in all projections together.
The loss is at most two for each path.

Choose one city at each interior site. The paths through that city have weight one.
Summation on `3m(L−1)` sites gives the site cost bound `3Lm−2p`.
All fractional covers pay `p²−p` in unit charges.

### Equality with half weights

Put `s = 3p/(2n) ≥ 3`. Use pairs of batches of `s` layers each. There are `p/3` such pairs.
In each batch index three paths by `i = 0,1,2`.
Also number its layers from zero.

Start with a path that uses rail `i` outward and rail `i+1` on return in each layer.

In the first three layers make two changes.

1. In layer `i` split that path into two tails. Each tail uses the cities of one rail from `A` to the last interior site.
   Exchange the return tails between the two batches for the same index `i`.
2. In this layer the other two paths each visit **all** 24 cities at `B`.
   This adds eight cities to each of them at no site cost.

Use the two tails as the ends of each path.
Start at the interior end of the initial tail and go to `A`.
Put the `s−1` complete visits between the tails. All transitions use `A`.
The two tails lie in different layers. No city repeats in a path.

Each path has `2s` rail visits with `8L` cities each before the blocks at `B`.
At `B` it uses `16(s−1)+16` cities in total. Its length in cities is `16s(L+1) = p`.
Its site cost is `2Ls−2`. Each city occurs in two of the six paths.
Give every path weight `1/2`. This attains the lower bound on `F`.

## Why the two costs can differ in the limit

The difference has a general form on the [sum of projected metrics](EqualPaths.md#distances).
Start with a fixed metric on `n` cities. Select a root `r`.
Let `D` be the maximum distance to `r` and `T` the minimum tour cost.

For a nonempty subset `S` of the other cities, let `t(S)` be the minimum cost of a tour through `S` and `r`.
Allow the tour to a single city to return along the same edge.
Let `R` minimize `Σ λ(S)t(S)` with nonnegative weights and total weight one at each city other than `r`.
This is the fractional cover by tours through one root.
Its linear program is dual to the allocation inequalities for the [traveling salesman game](research/Literature.md#fractional-paths-and-tours-through-one-root).

Use `m ≥ p ≥ 2` layers with one copy of each city in each layer. Let `N = mn` and `p ∣ N`.
Use the sum of projected distances without the integer scale and the unit charges.
Write `F₀,I₀` for the costs of fractional covers and disjoint partitions into paths on `p` cities.

```text
mR − 2DN/p ≤ F₀ ≤ m(1−1/p)R
mT − 2DN/p ≤ I₀ ≤ m(1−1/p)T.
```

**Lower bounds.** Project each path onto each layer.
Join the two ends to `r`. An end has positive distance to `r` in at most one projection.
Thus the added cost is at most `2D` for each path.
In each layer the resulting tours give a fractional cover after shortcuts.
For a partition all these tours join at `r` and give a full tour.
Sum on the layers and use total path weight `N/p`.

**Upper bounds.** For `S` list the cities other than `r` in tour order.
Repeat this list across the `m` layers with the corresponding copies. Close the list cyclically.
The cost is `mt(S)`. Each transition between layers has the cost of a return to `r` and the next departure.

Give each cyclic window of `p` cities weight `λ(S)/p`.
Each city of the list occurs in `p` windows. Each step occurs in `p−1` windows.
Use windows of weight `1/p` on the cycle of all root copies at zero cost.
This proves the upper bound on `F₀`.

For `I₀` concatenate full tours across layers at the root copies.
Keep one occurrence of each city. This gives a tour of cost at most `mT`.
Delete the edges in one residue class modulo `p`. The cheapest choice costs at most the mean after deletion.

Thus the limits after division by `m` are `R` and `T` as `p` tends to infinity.
The proof works for a fixed base metric. It gives no uniform rate independent of the base order.
The [three rails](#the-metric-and-the-exact-values) give finite formulas when the base order also grows.

## Verification

Run `uv run --no-project python experiments/rail_windows.py`.
The checker compares the exact costs and tests the city counts in the two constructions.

| Rail length | Path order | Subtour cost | Fractional optimum | Integral optimum |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 2,304 | 196,411,392 | 194,639,616 | 214,103,808 |
| 4 | 3,840 | 722,534,400 | 718,844,160 | 829,436,160 |
| 5 | 5,760 | 2,023,833,600 | 2,017,192,320 | 2,395,416,960 |
