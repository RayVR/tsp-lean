# Exact tours and relaxation gaps

A gap ratio is the minimum tour cost divided by the minimum relaxation cost.

A feasible value `v > 0` with `ρv < tour optimum` proves a strict gap above `ρ`.
The directed limit below also proves that the two minima exist.

## The balanced asymmetric problem

[Watson, Section 4](https://cjtcs.cs.uchicago.edu/articles/2014/1/cj14-01.pdf#page=18)
asks if the lower bound of 3/2 is tight for the family in Theorem 1.1.
**The answer is no. The limit is 2.**
The result concerns one round of the Lovász–Schrijver operator `N` on the balanced asymmetric relaxation.

The balanced relaxation has equal inflow and outflow at each vertex.
Each proper nonempty set has a minimum outflow of one. Each arc has a value in `[0,1]`.
A symmetric protection matrix certifies the first round.
Each arc gives two conditional points, one for each value of the arc.
The proof checks the scaled constraints even when a condition has weight zero.

### The family and its parameters

The [network](DirectedNetwork.lean) has width `r` and depth `K = k + 2`.
It is [Watson's graph L](https://cjtcs.cs.uchicago.edu/articles/2014/1/cj14-01.pdf#page=9)
with indices `K,r`. The base block is a path with arcs in both directions.
Each larger block has `r` copies of the previous block. Two opposite rows connect their terminals.
An arc at level `j` costs `r^j`, with level zero at the bottom.

At the root, the rows close into cycles. The cost matrix contains all directed shortest path distances.

- [`above_three_halves`](WatsonGap.lean) gives a finite example at width 120 and depth 6.
- [`watson_limit`](WatsonLimit.lean) gives one threshold for each `ε > 0`.
  If `r` and `k` are each above this threshold, the ratio lies in `(2 − ε, 2]`.
- [`network_sharp`](WatsonLimit.lean) gives four ratios for one matrix and one tour optimum.
  The ratios apply to balanced `N` at one round and the three standard directed systems below.

For the last result, take integers `H ≥ 346`, `K ≥ H + 3`, and `d ≥ 1`.
The sufficient width is `r ≥ H(H + 4)²(d + 1)⁶`.
The four ratios are above `2 − 346/H` and are at most two.
The standard systems use Sherali–Adams level `d`, Lovász–Schrijver `N₊` level `d`, and Sum-of-Squares order `d + 1`.
These systems need one unit of flow at each vertex.

### Proof structure

1. Expand a tour into a [circulation on the network](DirectedPrice.lean).
   Count the arcs that the circulation must traverse in the recursive blocks.
2. Construct [fractional moments](NetworkLayers.lean) on the same network.
   The [price estimate](NetworkRate.lean) compares their cost with the circulation bound.
3. Use [nested cuts](DirectedDual.lean) to bound the tour cost by two times the cost of each balanced point.
4. Prove [attainment](DirectedAttainment.lean) for the lifted systems.
   Apply the two bounds to their minima.

The [threshold equivalence](DirectedLimits.lean) uses a different construction.
Let `ρ ≥ 0`. One strict balanced LP gap above `ρ` implies arbitrarily large standard examples with gaps above `ρ`.
The reverse implication also holds.

One constant `C ≥ 1` works for all sizes in the latter family.
Sherali–Adams and `N₊` have level `t` with `Ct ≤ n`. Sum-of-Squares has order `r` with `Cr² ≤ n`.
The moment tables agree for each set of size at most `min(t + 1, 2r)`.
The width bound for the recursive network applies to the first construction only.

## Symmetric metrics

### Standard relaxations

[`StandardSA.Feasible`](StandardSA.lean) uses sets of unordered edges.
It stores moments through degree `t + 1`.
The tests multiply the box, degree and subtour constraints by products of at most `t` edge literals.
A literal is an edge variable or its complement.
[`SAEquivalence`](SAEquivalence.lean) gives the equivalence of these moments and the signed tests on ordered pairs.

[`StandardSOS.Feasible`](StandardSOS.lean) uses moments through degree `2r`.
The moment matrix of order `r` must be positive semidefinite.
Each box and subtour constraint has a positive semidefinite localizing matrix of order `r − 1`.
The tests include the degree equations with multipliers through degree `2r − 1`.

### One input for the exact algorithm and the lower bounds

[`PrismBounds.simultaneous`](PrismBounds.lean) applies to each integer `d ≥ 1`.
Let `k = 6d + 7`, `p = 2k + 1` and `n = 2p`.
A city has a column and a row. The distance charges three for a change of column and one for a change of row.
Each permutation of the cities gives an admissible input.

| Method | Result on this matrix |
| --- | --- |
| Exact machine | An optimal tour of cost `4p + 1` in `2n² + n + 2` transitions |
| Sherali–Adams | The minimum is `4p` if and only if `t < k`. All levels have a lower bound of `4p`. |
| Sum-of-Squares | The minimum is `4p` for `1 ≤ r ≤ d + 1`. |
| Half-integral cuts | The minimum is `4p + 1`. |
| First Chvátal–Gomory closure | The minimum is `4p + 1`. |

The machine reads `3n²` bits. It receives no column or row labels.
The [closure theorem](PrismClosure.lean) proves the last two rows and the simultaneous gap witnesses.

The [odd matching threshold](MatchingLift.lean) applies to the perfect matching equations.
On `2k + 1` vertices with `k ≥ 1` and `r ≥ 1`, its moment constraints are feasible if and only if `2r ≤ k`.
For three vertices at order one, the lifted degree equations already give a contradiction.
This equivalence does not give an exact Sum-of-Squares threshold for tours.

### Relative gaps

The prism gap is additive. [A parity construction](ParityMachine.lean) gives a ratio `≥ 1 + 1/340000`.
The two standard hierarchies have this gap through linear order.
A fixed machine gives the incidence matrix of a minimum tour in `2n² + 2` transitions on the same input.
Each input symbol encodes one integer matrix entry.

The construction uses a parity system for which the zero assignment minimizes the error.
The machine does not check that promise.

[Graphic metrics](RoundRates.lean) give larger ratios at different orders.
For each `ε > 0`, each sufficiently large size has a tour instance with a ratio above `4/3 − ε`.
A different path instance gives a ratio above `3/2 − ε`.
The levels grow linearly for Sherali–Adams and as the square root of the size for Sum-of-Squares.

[The symmetric lift theorem](SymmetricLift.lean) gives an exponential lower bound on the matrix dimension for a class of semidefinite lifts.
A finite group must act by congruences and realize each even permutation of the city names.
The theorem has no conclusion for unrestricted lifts.
For a different model, see [the formulation bounds of Pelleriti and Pokutta](research/Literature.md#nico-pelleriti-and-sebastian-pokutta-on-formulation-size).

### Relation to the four-thirds conjecture

[`four_thirds_iff_no_shared`](SymmetricLimits.lean) gives an equivalence.
A counterexample to the metric four-thirds bound implies arbitrarily large examples with a strict gap above four thirds in the two hierarchies.
The reverse implication also holds.

The witnesses share the first moments.
One constant `C ≥ 1` suffices for all levels `Ct ≤ n` and all orders `r ≥ 2` with `Cr² ≤ n`.
The conjecture remains open.
[The metric cut bounds](MetricBounds.md) give a different approach to the upper bound.
