# Four thirds on subsets of an integer box

[Open statements](FourThirds.md) · [Equivalences in Lean](GridTargets.lean) · [Cover test](BoxCovers.lean) · [Path test](EqualPaths.md)

## The reduction

Use a function `g` on the natural numbers that tends to infinity.
There is no minimum rate of growth. Select the function before the instances.

**Theorem in Lean.** The general metric four-thirds conjecture is equivalent to the cover test below for all positive integer denominators `d`.
It suffices to test all `d` above a specified cutoff.
The test at `d = 2` alone is equivalent to the half-integral conjecture.

### Input

* Use `N ≥ 3` distinct integer points in a box `{0,…,L−1}ᴰ`.
* Require `D ≤ N`, `D ≤ g(N)` and `Lᴰ ≤ N g(N)`.
* The cost `c(u,v)` is the maximum of `|uⱼ−vⱼ|` over the axes `j`.
* Use a feasible subtour point `x` with bipartite support. Each positive entry must equal `1/d`.
* Require `c(u,v)² ≤ D` on the support of `x`.

The support is a simple graph of degree `2d` and minimum cut `2d`.
The walks can use all pairs.

### Required output

Find a list of open walks that covers all the points.
Use at most `⌊N/D⌋` walks. Apply this bound to the total cost.

```text
sum of walk costs ≤ (4/3)c·x + N/4.
```

A single vertex counts as one walk of cost zero.
The walks can have different lengths. Repeated vertices and common vertices are permitted.
Each walk in the list has weight one. There is no prescribed order of the walks.

For example, take `g(N)` to be the number of binary logarithms needed to reduce `N` to one or less.
The same slow function limits the dimension and the ratio of box sites to cities.
The proof also permits `g(N) = 0` up to a specified size.

The [cover test](BoxCovers.lean) is open. The dimension can increase with `N`.
The [neighborhood test](NetCovers.md) can omit visits and replace the limit on the number of walks by a fee.
A [partial assignment](AssignmentTargets.lean) also suffices.

## How to use a cover

The [open path reduction](EqualPaths.lean) accepts one positive multiple `h` of each specified integer `q ≥ 2`.
It tests a base instance on `h²` cities with a uniform bipartite point `x` of denominator `d`.
The distances `f` between distinct cities are integers from one to `h+1`.
It needs `h` disjoint paths of `h` cities each with total cost `≤ (4/3)f·x + h²`.

Take `h = 64q`. Write `B = h+1` and `D = h³`.
Select an integer `s ≥ 2`. Put one copy at each site of `{0,…,s²−1}ᴰ`.
Write `m = (s²)ᴰ` for the number of copies. Then `N = mh²`.

### The same axes encode the translations and the local distances

Assign one base city `aⱼ` to each of the `D` axes. Use each base city on one or more axes.
At site `i` put the copy of city `v` at the [integer coordinates](GridDistance.lean)

```text
u(i,v)ⱼ = 3B iⱼ + f(v,aⱼ).
```

At the same site the maximum coordinate difference equals `f(v,w)`.
The triangle inequality gives the upper bound. An axis with `aⱼ = w` gives equality.
At different sites one coordinate changes by `≥ 3B − B = 2B`.
All the points are distinct.

The side length is `L = 3B s²`. The important cancellation is

```text
Lᴰ / N = (3B)ᴰ / h².
```

The right side is independent of `s`.
Increase `s` until `g(N) ≥ max(D,(3B)ᴰ)`.
The [size proof](BoxCovers.lean) makes this choice before the base instance.
This choice works even if `g` tends to infinity without monotonicity.

### Connect the copies at one city

Use a [cyclic order](GridCycle.lean) of the sites with maximum coordinate step two.
In one coordinate, visit even numbers in increasing order and odd numbers in decreasing order.
At the end of each cycle advance the other axes by one step in their own cyclic order.
The bound holds at the return to the start.

Select one base city `r`. Select `d` incident support edges of total weight one.
In each copy, move their ends at `r` to the copy of `r` at the next site.
The [cyclic lift](CyclicLift.lean) preserves subtour feasibility, the denominator and the bipartition.

Write `y` for this point on the grid.
Each moved edge has length `≤ 2·3B + B = 7B`, and `(7B)² ≤ D`.
The [cost bound](GridLift.lean) is

```text
c·y ≤ m(f·x + 7B).
```

Only one unit of weight moves in each copy. The other edge lengths stay the same.

### Pay for the connections after projection

For site `i` send each city `(i,v)` to `v`. Send all other cities to `r`.
Let `C` be the sum of the resulting `m` prices on pairs.

* At one site, `C` agrees with `f`.
* Between two sites the price for cities `v,w` is `f(v,r) + f(r,w) ≤ 2B`.
  Thus `C ≤ c` and the diameter of `C` is `≤ 2B`.

Apply the cover test. Concatenate the walks in the price `C` and close the result.
For `p` walks the [additional cost](GridCover.lean) is `≤ 2Bp`.
The bound `pD ≤ N` gives `2Bp ≤ N/4`, since `8B ≤ D`.
Shortcuts remove repeated cities.

Project this tour to each site and remove repeats again.
Each projection gives a tour of the base. The sum of their costs is at most the cost in `C`.
Thus [one base tour](GridPaths.lean) costs at most

```text
(4/3) f·x + (28/3)(h+1) + h²/2 < (4/3) f·x + h².
```

The strict inequality holds for `h ≥ 64`.
Cut the tour into `h` consecutive paths of `h` cities each.
This gives the required disjoint paths. The argument applies to each positive denominator.

In the other direction, open a tour at one edge.
This gives one walk that meets the bound since `D ≤ N`.
The [two equivalences](GridTargets.lean) give the two statements about tours.

## The open step

The cover test requires only one type of metric.
The walks can overlap and have different lengths. Their number must meet the bound.
The [fractional cover obstruction](RailWindows.md) explains why expected incidence one at each city does not give an integral cover.

Each translated copy contains the full base metric.
A density argument that uses only nearby sites can miss the cost in one copy.
For example, if the translation step were one, copies of the same nonroot city at adjacent sites would have distance one.
Their projected price would be `2f(v,r) ≥ 2`.
Thus the key comparison `C ≤ c` would fail.

A useful next question is how much cost a cover needs in groups of nearby points.
A proof must also bound the total number of open walks after the groups are combined.
For each dimension and site density, a sublinear error in `N` suffices.
The rate can differ for each pair of parameters.
