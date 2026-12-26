# A sum of positive local weights

[The two open statements](FourThirds.md) · [Equivalences](NetworkTours.lean) · [Test](NetworkWeights.lean) · [Product formula](CurrentNetwork.lean) · [Edge variables](CyclicCurrent.lean)

## The question

Can a lower bound on a sum of products give the exact tour bound?
Each factor examines one edge or one vertex and its incident edges.
All assignments contribute. All factors are positive.

**Theorems in Lean.** The [inequality below](NetworkWeights.lean) at `d = 2` is equivalent to half-integral four thirds.
For the general conjecture use all integer denominators above a fixed nonnegative cutoff.
The [proof](NetworkTours.lean) works with finite graphs. The inequality remains open.

The [test without prices](CurrentPacking.md) uses one bounded vector on each edge. It implies this lower bound.

## The network

Fix an [expansion factor](ExpanderTours.md) `K ≥ 1`.
For arbitrarily large integers `s ≥ 2`, select an order threshold `N₀`.
Use each simple bipartite graph of degree and minimum cut `2d` on `N ≥ max(3,N₀)` vertices.
Require the smaller side of every cut to have at most `K` times the number of cut edges.
Select a direction for each edge. Give each edge an integer weight `1 ≤ wₑ ≤ s`.

Set `b = 1/(2s)`. Put one residue `zₑ` modulo `2s` on each edge.
At a vertex `v` let `∂z(v)` be the sum of outgoing residues less the sum of incoming residues.

| Entry | Number of copies `ρ` | Edge factor |
| --- | ---: | ---: |
| Zero | 0 | `1` |
| Odd | 1 | `b^(3d wₑ)` |
| Even and nonzero | 2 | `b^(6d wₑ)` |

The vertex factor is one if `∂z(v) = 2`. For a different value use `bˢ`.
Write `D(z)` for the number of vertices with a different boundary.

The [partition function](CurrentNetwork.lean) sums the products of the factors.
The required lower bound is

$$
 Z = \sum_{z:E\to\mathbb Z/(2s)}
 b^{sD(z)+3d\sum_e w_e\rho(z_e)}
 \ \ge\ b^{N+4\sum_e w_e}.
$$

The graph can have arbitrarily many vertices with the same fixed alphabet and the same price range.
There is no requirement on `N` modulo `s`.
The test has no terminal classes, permutation, repairs or connected support.

## What a vertex equation buys

* **Parity.** Reduction modulo two gives the even degree condition at each vertex that passes.
  The odd residues supply one copy each. Double copies have zero effect on parity.
* **Size.** In a set with no nonzero edge across its cut, the boundary sums cancel.
  If all its vertices pass, `2|S| = 0` modulo `2s` for this set `S`.
  Thus the size is a multiple of `s`.

The [two assertions](CyclicCurrent.lean) use only equations on the specified set.
The [binary test](ClassJoins.md) uses one separate parity equation for each terminal class.

## From tours to the sum

The [graph budget](JoinTests.lean) for a given denominator permits arbitrary nonnegative prices on support edges.
Use the shortest path metric and [compress the walk](ParityCharacter.lean).
This gives an even edge set `S` and a set `F` of double edges.
Their union connects the graph and

$$
 3d(w(S)+2w(F))\leq 4\sum_e w_e.
$$

Give the edges of `S` residue one. The difference between the requested and actual boundary is even.
At one root change the request to `2−2N`. The sum of the requests is zero.

Send each residual demand to the root on `S ∪ F` with even coefficients.
The [construction](CyclicCurrent.lean) keeps each coefficient on `S` odd.
Each other nonzero coefficient costs two copies on `F`.
Thus at most one vertex fails. For `N ≥ s` a single term of the sum gives the lower bound.

## Why the errors disappear

Start with a [uniform bipartite point](EqualPaths.md) on `n ≥ 3` cities with positive entries `1/d`.
If the claimed bound fails, use a [normalized metric](MetricMaximum.lean) with `c·x = 1` and a tour lower bound `T > 4/3`.

Use `d ≥ 2` and fix `K = 33n`. For general four thirds the denominator cutoff can be at least one.
Make `m` copies. Move half the root edges by [two cyclic orders](LayerExpansion.lean).
The graph has `N = mn` vertices and `dN` edges.
Select `m` with `mn ≥ max(3,N₀)`.
For each layer keep its cities and send all other vertices to its root.

Give an edge `e` the sum `pₑ` of its projected distances.
The [cost identity](JoinTests.lean) gives `∑pₑ = dm` and `0 ≤ pₑ ≤ 1`.

### One incorrect vertex costs at most one tour

Let `s > n`. Use a copy with all its nonroot equations correct.
The edges with multiplicities `ρ(zₑ)` give even degrees away from the projected root.
The root degree is also even.

A component that misses the root comes from a closed set of size `< s` in this copy.
The size condition excludes it. Thus this projection gives a tour after shortcuts.
The [projection theorem](CurrentProjection.lean) charges `T` for each incorrect vertex in the other copies.

$$
 mT\leq \sum_e p_e\rho(z_e)+T D(z).
$$

### The cost of a sum of many terms

There are `(2s)^{dN}` terms.
The [largest term](CurrentNetwork.lean) gives an assignment with

$$
 sD(z)+3d\sum_e w_e\rho(z_e)\leq 4\sum_e w_e+N+dN.
$$

Select the price scale `k` first. Then select an available `s` above `n`, `k` and `3dkT`.
Use [integer weights](NetworkWeights.lean) `wₑ = ⌊k pₑ⌋+1`.
Multiply the projection bound by `3dk`.
The vertex penalty pays for all errors. The change to integer prices costs at most `4dN`.

$$
 3dkmT \leq 4kdm + (1+5d)mn.
$$

This gives a contradiction for `k > (1+5d)n/(d(3T−4))`.
The choice of `m` can follow the price scale and alphabet.

## Why exact local constraints cause a problem

**Written obstruction.** If all vertices pass, `s` divides `N` by cancellation of all boundary terms.
For each `s ≥ 3` there are arbitrarily large inputs with `s ∤ N`.

Use `d ≥ 2`. Choose `a` from `2d, 2d+1` with `s ∤ 2a`. The possible values of `2a` differ by two.
Take two copies of the residues modulo `a`.
Join left `i` to right `i+j` for `0 ≤ j < 2d`.
Each pair of consecutive shifts `2a,2a+1` gives a Hamiltonian cycle.
Thus the graph is simple and bipartite, with degree and minimum cut `2d`.
Apply the [two cyclic orders](ExpanderTours.md#the-graph-and-its-projections) with arbitrarily large `m ≡ 1` modulo `s`.
The order `2am` is nonzero modulo `s`. The same factor `K = 33(4d+2)` works for all these graphs.

Even the local marginal conditions can miss this problem.
At each vertex use the uniform law on ordered pairs of distinct incident edges.
Give the first a uniform odd outgoing value `a` and the second `2−a`. Give all others zero.

The vertex passes. At each end an edge is odd with probability `1/d`, uniform on the odd values.
The laws at the two ends agree after reversal.
No common law with these vertex constraints exists on this family.

The penalty in the positive product permits exceptions.
A lower bound for the **joint** sum remains necessary.

## Relation to the filtration

The [two circle theorem](ResidueLabels.md) controls the error on the same cities.
It uses varying increments and a condition at each price level.
The network uses the same equation at each vertex.
The price of incorrect equations replaces the requirement that each solution be connected.

The sum is a finite tensor contraction with a factor at each vertex and edge.
Ordinary finite sums suffice for the proof.
