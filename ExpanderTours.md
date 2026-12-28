# Four thirds on expander families

[The two conjectures](FourThirds.md) · [Asymptotic test](ExpanderTours.lean) · [Graph construction](JoinTests.lean) · [Local equation test](NetworkCurrents.md)

## The theorem

**Lean equivalence.** A proof of an asymptotic tour bound on expanders would give the exact bound on all inputs.
Each expansion rate and each error in the ratio can have a different order threshold.

Select an integer `d ≥ 2`. Use simple bipartite graphs of degree and minimum cut `2d`.
The subtour point has value `1/d` on graph edges and zero elsewhere.

For each integer `K ≥ 1` and real `ε > 0` select a threshold `N₀`.
Use all such graphs with `N ≥ max(3,N₀)` vertices that satisfy

$$
 \min(|U|,|V\setminus U|)\le K|\delta(U)|\qquad(U\subseteq V).
$$

For each symmetric metric on the cities, ask for a tour of cost at most

$$
 \left(\frac43+\varepsilon\right)\frac1d\sum_{uv\in E}c(u,v).
$$

* At `d = 2` this [test](ExpanderTours.lean) is equivalent to the half-integral conjecture.
* For general four thirds use all denominators above a fixed positive integer.
* The same restriction to expanders applies to the [sum of local products](NetworkWeights.lean).
  Set `K` before the alphabet size. Select the order threshold last.

**Open.** The construction gives no bound on the tour ratio for the expander families themselves.
A proof for only one fixed expansion rate would give no result for slower expansion.

**[A bound at all degrees](GirthTours/README.md).** For each fixed `K` and positive error, one girth threshold gives ratio at most one plus the error.
The [tour list](GirthTours/Expanders.lean) works for all symmetric metrics. The proof also permits graphs with odd cycles.
At girth six [the ratio](GirthTours/Limits.lean) is at most `4/3 − 2/n` if `12K ≤ d+3`.
Two [projective planes](GirthTours/README.md#a-limit-at-girth-six) show why the width proof needs a restriction on `K` at girth six.

**[Short cycles](GirthTours/ShortCycles.md).** A sparse set of edges can meet the short cycles, even with a square through each edge.
The [joint price](GirthTours/Cover.lean) counts the ends of the selected edges at vertices of high paid degree.
Deletion can give more than one component. The degree and expansion tests apply to the full graph.

**[Three tours at degree four](StableTrees/README.md).** For each fixed expansion bound, one girth threshold suffices for all pairs of complementary factors.
The [exact turn counts](StableTrees/Walks.lean) permit arbitrary path lengths after a choice of alternate edges on each cap circuit.
The [cut version](StableTrees/Tours.lean) also permits girth four. It requires wide cuts without edges of the first factor.
The [three tours across sparse cuts](SparseCuts/README.md) allow a cut of width sixteen between two arbitrarily large shores.
The proof uses girth six and two other cut conditions.

**[Sparse cuts](GirthTours/Logarithmic.md).** At degree four, logarithmic girth permits each ratio between one and four thirds if `K` has no upper bound.
The [conditional proof](GirthTours/Logarithmic.lean) uses a [published graph theorem](GirthTours/Logarithmic.md#the-graph-input).
The [restriction to degrees one more than a prime](GirthTours/PrimeDegrees.lean) in the expander test needs no such hypothesis.

**[A test at degree four](ThreeLines.md#the-expander-test).**
Even when all cuts with at least two cities on each side have size at least six, the two cubic cut conditions can fail for every coloring.
[Two insertions](TripleLines/Expanders.lean) force this conflict and increase `K` by at most three.
Starting with a graph that meets those conditions, choose three edges of distinct colors.
The [strict tour bound](TripleLines/Series.lean) survives both insertions by a separate choice of paths for each complementary pair.
The [written construction](ThreeLines.md#initial-graphs-of-unbounded-order) gives unbounded orders with `K ≤ 103`.

**[A linear number of failed cuts](OddRings/README.md).** For each `m ≥ 2`, a simple bipartite quartic expander on `72m` cities has `K ≤ 2334`.
Each proper coloring repeats a left color on `m` disjoint balanced shores of width six.
The cut edges are also disjoint. Thus the first cubic condition alone can fail at a positive density.
The [same Lean theorem](OddRings/Family.lean) gives `11/9` with eighteen fixed tours on these graphs.

The [six-edge join theorem](ThreeLines.md#twelve-tours-across-a-six-edge-join) gives twelve tours for two pieces of arbitrary orders.
It permits all bijections of the selected triples. Its hypotheses concern the two inputs before the join.
A single six-edge cut does not give those hypotheses.

[One family of repeated joins](TripleLines/README.md#a-family-with-three-losses-at-each-join) has three new row components at each join.
The [price estimate](TripleLines/Repeated.lean) gives [eleven ninths](TripleLines/FactorRank.lean) on this family.
The ring does not give a uniform expansion bound as the number of pieces increases.

**[Networks of bounded blocks](SixBlocks/README.md#expanders-on-which-every-coloring-fails-the-joint-test).**
Start with a six-regular quotient of minimum cut six and expansion parameter `K`.
Replace each vertex by a block with the [internal cut bounds](SixBlocks/Separation.lean).
If each block has at most `a` cities, the new [expansion parameter](SixBlocks/CutProjection.lean) is at most `a(K+1)`.
[The tour ratio](SixBlocks/Network.lean) is at most `4/3 − 1/(3(2a−3))`.
These bounds apply even when three even shores of width six prevent every proper coloring from passing both cubic tests.

**[A girth bound for each expansion rate](CycleMixtures/README.md#the-expander-case).**
At degree four and minimum cut four, let the smaller shore size be at most `K` times the cut size.
For integers `L ≥ 25` and `r ≥ 0` require `6+2r ≤ L` and `8K < 4+3^r`.
Girth at least `L` gives [ratio at most `(67L−82)/(51L−80)`](CycleMixtures/Expansion.lean) on loopless graphs.
[Substitutions](CycleMixtures/Insertion.lean) can restore short cycles with the same margin. Arbitrary short cycles remain open.

The [unweighted test](CurrentPacking.md) permits the same expander restriction. It has no metric or edge prices.

## Why one cycle fails

Start with a simple bipartite graph on `n` cities of degree and minimum cut `2d`.
Make `m` copies. Select a root and `d` incident edges.
Move the root end of each selected edge in copy `i` to the root in the next copy.

**Written obstruction.** Use even `m`. Take `m/2` consecutive copies.
Their boundary has `2d` edges. The smaller side has `mn/2` vertices.
Thus `K ≥ mn/(4d)`.

The [single cycle](CyclicLift.lean) keeps the minimum cut.

## Two cyclic orders

Select two full cycles `σ, τ` on the set of copies. For a Boolean function `f`, let `bσ(f)` count indices with `f(i) ≠ f(σi)`.
For each `m ≥ 2` the [count in Lean](CyclicBoundaries.lean) gives a choice with

$$
 \min(|f^{-1}(0)|,|f^{-1}(1)|)\le32\big(b_\sigma(f)+b_\tau(f)\big)
 \qquad\text{for all }f .
$$

Use `σ` as the first cycle. For `1 ≤ k ≤ m/2` let `A` be the family of `k`-sets with at most `ℓ = ⌊k/32⌋` changes.
At `ℓ = 0` this family is empty. For `ℓ > 0` set `j = 2ℓ+1`.

The changes and one bit at a fixed position specify the set.

Encode two members of `A` and a marked position.
A `j`-set contains the two sets of changes and the marked position.
Its three subsets and two bits specify the data. Thus

$$
 m|A|^2\le {m\choose j} 2^{3j+2}\le {m\choose k}.
$$

For the last inequality use $2\binom{m}{a-1}\le\binom{m}{a}$ for `j < a ≤ 4j+2`.
Indeed `3(4j+2) ≤ m`. From that index to `k` the coefficients cannot decrease.

For a uniform permutation the image of each `k`-set has the uniform law on `k`-sets.
The probability that some member of `A` has its image in `A`, is at most `1/m`.
The number of sizes is `⌊m/2⌋ < m`. Conjugate `σ` by a permutation that avoids all these events to obtain `τ`.

## The graph and its projections

Use `σ` for one selected edge and `τ` for the other `d−1` edges.
All other edges stay in their copies.
The [edge map](RewiredLayers.lean) preserves simplicity, the two colors and all degrees.

Let `Bᵢ` count cut edges with initial index `i`. Write `Rᵢ` for the color of the root in copy `i`.
Let `Jᵢ` count selected edges with a change of root color after the move.

* A constant copy gives `Bᵢ = Jᵢ`.
* A split copy had a minimum of `2d` cut edges. Only `d` edges can move. Thus `Bᵢ ≥ d ≥ Jᵢ`.

If the root colors differ, each of the `d` full cycles contributes a minimum of two changes.
If they agree, the moves keep each contribution fixed. Each nontrivial cut then splits a copy.
The two cases give the minimum cut bound `2d`.

Write `B = ∑ Bᵢ`. Some root color occurs at all but at most `32B` indices.
At most `B/d` copies split.
Thus at most `33nB` vertices can have the other color.
This gives [expansion with `K = 33n`](LayerExpansion.lean) for all `m`.

For copy `i` retain its cities and send all other vertices to its root.
Sum the resulting metrics across the copies.
Only the initial copy contributes to each edge cost, even after a move.
The [graph cost](JoinTests.lean) is `m` times the initial graph cost.
Each tour projects to a [tour in each copy](LayerMetric.lean) after shortcuts.

Thus each strict gap on the initial graph persists at all these orders with the same expansion factor.
The reduction from arbitrary inputs to simple bipartite supports uses the [uniform point theorem](EqualPaths.lean).

## How the formal proof uses a small error

The [proof in Lean](ExpanderTours.lean) also treats the local equation test.
For a fixed alphabet scale `s` use `ε = 1/(6sd)` and `N ≥ 2s` vertices.
Each edge weight is at most `s` and there are `dN` edges.
The error in the exponent is at most `3ε·sdN = N/2`.
One incorrect root equation costs at most `s ≤ N/2`.
One assignment supplies the full [lower bound](CurrentNetwork.lean).

The [converse](NetworkTours.lean) applies the equation test at `K = 33n`.
Its proof uses the same projections. It also permits a small number of incorrect vertex equations.
