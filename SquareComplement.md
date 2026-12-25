# A Hamiltonian cycle and a complement of squares

[Metric theorem](SquareComplement.lean) · [Walks with a prescribed cycle](PrescribedCycle.lean) · [The eight-vertex expansion](BipartiteWalks.md)

**The full half-integral metric conjecture is equivalent to a test on Hamiltonian graphs.**
Each graph is simple, bipartite and quartic, with minimum cut four.
The other edges form disjoint squares.
In the metric test only one step in four on the Hamiltonian cycle can have positive cost.
Thus the metric can charge only one eighth of the support edges.

For the walk test there are no port constraints.
The [fixed-count theorem](SquareComplement.lean) keeps the number of walks.
A [second equivalence](#prescribe-copies-of-the-hamiltonian-cycle) gives the exact cost of each specified copy of the cycle.

## The metric test

Use two permutations `H,S` of the vertices.
The permutation `H` has one cycle. Each cycle of `S` has length four.
Take the undirected edges of the two permutations, with weight one half.
Require distinct edges and minimum cut four.

Label the vertices by positions `0,1,2,3`.
The position increases by one modulo four on each step of each permutation.
Thus the graph is bipartite by position parity.

Use a symmetric metric `c`. Distinct vertices can have distance zero.
Give zero cost to the square edges and to each `H` step out of position zero, one or two.
For a proposed factor `ρ` find a tour of cost

```text
≤ (ρ/2) Σᵤ c(u,H(u)).
```

The tour can use edges of the complete graph.
The [equivalence](SquareComplement.lean) holds for each real `ρ`.
At four thirds the right side is two thirds of the cost of `H`.

The weight of the specified Hamiltonian cycle is one half in the input.
Its cost alone can be two times the input value.
Thus this cycle alone need not meet the metric test.

## The construction

Start with a half-integral subtour point `x` on three or more cities.
Use `2x` as multiplicities in a quartic multigraph `G`.
Use an [Euler circuit](SingleRotation.lean). Each city has two visits.

Replace the visits at a city by two paths `a₀ a₁ a₂ a₃` and `b₀ b₁ b₂ b₃`.
Keep the circuit order between visits. This gives `H`.
The subscripts give the positions.
Add the two squares in this table.

| First | Second |
| --- | --- |
| `a₀ b₁ a₂ b₃ a₀` | `b₀ a₁ b₂ a₃ b₀` |

These are the [two permutations](CompactCircuits.lean).
Each city gives a group of eight vertices. Its internal graph is `K₄,₄` without the two edges `a₀a₃,b₀b₃`.
The exterior edges join distinct terminals. Thus the expansion is simple even when `G` has parallel edges.

A cut that splits a square has two or more edges of each permutation.
A cut that splits a group but no square has all six internal path steps of the group.
A cut of full groups has the same size as the related cut of `G`.
This also proves the [minimum cut bound](CompactUniformLift.lean).

Use the initial distances between copies of cities.
The [objective identity](CompactExact.lean) holds for all symmetric costs with zero diagonal.
The expansion has eight times as many vertices. Its only exterior edges are the steps from position three to position zero.

[Project a tour](DirectedProjection.lean) to the initial cities. Use shortcuts.
The cost cannot increase. This proves sufficiency of the restricted test.
Necessity follows because the half point on the new graph satisfies the subtour constraints.

## Prescribe copies of the Hamiltonian cycle

For a third of the rows the [quotient test](ShortCycleQuotient.md) applies to all complements with cycles of length at most five.
Three disjoint spanning trees after contraction give three walks, one of which is `H`.
The next test applies to each fraction in the eight-vertex expansion.

A walk is a connected spanning multigraph with even degrees.
Count the individual edge copies. Use integers `m,B ≥ 0` with `m ≤ 2B`.

**The initial graph has a list in the first row if and only if the expansion has one in the second row.**

| Graph | Walk count | Load limit on each edge |
| --- | ---: | --- |
| Initial `G` | `m` | `B` |
| Expansion | `m` | `B` on `H` and `max(B,2m − 2B)` on the squares |

The tests have no port constraints.
The [theorem in Lean](PrescribedCycle.lean) gives a single expansion for all the counts and limits.
For `2m ≤ 3B` the limits coincide. This includes the [uniform test](BipartiteWalks.md).

Use `3k` walks on the expansion, with load limit `2k`.
Prescribe `r` copies of `H`, where `0 ≤ r ≤ k`.
Apply the table with `m = 3k − r` and `B = 2k − r`.
The square limit is `2k`. Thus the requirement is equivalent to

```text
3k − r walks on G with load limit 2k − r.
```

At `r = k` each walk on the initial graph must be Hamiltonian.
In fact each walk on `G` has `|V(G)|` edges or more by the degrees.
The `2k` walks can use at most `k |E(G)| = 2k |V(G)|` in total.
Equality forces degree two at each vertex in each walk and full use of each edge budget.
For three rows with one copy of `H` this is equivalent to a decomposition of `G` into two Hamiltonian cycles.

Consequently a third of the rows can equal `H` if and only if the initial half point is in the tour hull.
For sufficiency use a rational combination of the tours.
Such a combination exists by rationality of the finite linear system.
Clear the denominators and double the list if necessary.
For parallel edges divide the occurrences between the copies.
The same degree count excludes more than a third of the rows.

Let `q` be the least possible maximum mean load on an edge copy of `G`.
Suppose that `q ≤ 2/3`. The largest possible fraction `p` of copies of `H` in the expansion is

```text
p = (2/3 − q)/(1 − q).
```

In fact the residual budget per row is `(2/3 − p)/(1 − p)`.
The degree bound gives `q ≥ 1/2`.
Each walk can reduce multiplicities above two by pairs without loss of connectivity.
Thus the optimum is rational by finite linear programming.
Clear denominators to apply the table at equality.

### Why the two budgets suffice

Contract the groups to get the initial walks. All exterior edges belong to `H`. Thus the initial budget holds.

For the converse record the terminals with odd external multiplicity in each group.
The number of these terminals is even in each walk.
In each group use connected spanning edge sets. Require odd degrees only at the specified terminals and at all of them.
The [substitution lemma](RegionParity.lean) gives even degrees and connectivity on the full graph.

* A [triple of rows](CompactThreeParities.lean) can use two copies of each internal edge in total.
* A [pair of rows](CompactThreeParities.lean) can use one copy of each internal `H` edge and two copies of each square edge.
  One member can use `a₂a₃,b₀b₁`. The other can use `a₀a₁,b₂b₃`.
  The two members can omit all middle steps. Lean checks eight choices of the terminal set in each column.

For `2m ≤ 3B` use triples and then at most two single rows as in the [uniform construction](CompactExact.lean).
For `2m > 3B` use `2B − m` triples and `2m − 3B` pairs.
Their total is `m` rows. They use at most `B` copies of each visit step and `2m − 2B` of each square edge.
The [proof of the two limits](CycleAllowance.lean) treats the two ranges together.

## A limitation on the prescribed fraction

**The maximum fraction of copies of the given cycle can approach zero.**
The obstruction applies even if the distribution must meet only one price test on support walks.

For an integer `L ≥ 2` use two triangles.
Join the three pairs of opposite tips by three paths of length `L`, with two copies of each step.
This graph is quartic with minimum cut four.
A cut that splits a triangle has two edges of it and two or more other edges.
A cut of full triangles crosses all three paths or enters and leaves a path.

Give each path step price one and each triangle edge price two.
Use the expansion above. Keep these prices on the exterior edges. All internal edges are free.

The total price of the edge copies is `6L + 12`.
A walk contracts to a walk of the same price. The cycle `H` has price `6L + 12`.

Each path has constant multiplicity parity along its steps.
At the triangle cuts the number of odd paths is even. Thus there are two or zero.

* With two odd paths, these paths cost `2L` or more.
  The other path has at most one omitted step by connectivity.
  With an omission it costs `2L − 2` or more. Each triangle needs two or more edges to include the third tip.
  Without an omission the path costs `2L` or more. A triangle with one edge must use the direct edge between the odd tips.
  If the two triangles do this, the third path is a different component. Thus the triangle edges cost six or more.
* With zero odd paths let `o` count the paths with an omission.
  The paths cost `6L − 2o` or more.
  After suppression of the paths and deletion of their detached sections, the six tips have a connected graph.
  It has `3 − o` path edges. Thus `2 + o` triangle edges or more are necessary.
  The total is `6L + 4` or more.

Thus each walk costs `4L + 6` or more.
If `H` has probability `p`, the mean price requirement gives

```text
p(6L + 12) + (1 − p)(4L + 6) ≤ (2/3)(6L + 12),
p ≤ 1/(L + 3).
```

This bound is sharp even with all edge budgets.
On the initial graph select one path. Give each path probability one third. Use one copy of each of the other two paths.

On the selected path start with two copies of each step.
With probability `L/(L + 2)` omit one step at a uniform position.
With an omission use the two-edge path through the selected tip in each triangle.
Without an omission use the direct edge at one uniform end and the two-edge path at the other.

These are connected walks with even degrees.
Balance each single step between the two parallel copies.
Each path edge copy has mean `2/3 − 1/(3(L + 2))`.
In each triangle the mean number of edges is `2 − 1/(L + 2)`, with equal use by symmetry.
This gives the same mean for each edge.

Clear denominators and use the [two budgets](#prescribe-copies-of-the-hamiltonian-cycle) with `r/(3k) = 1/(L + 3)`.
The resulting distribution has the required fraction of `H`.

The upper bound and the sharp family have written proofs.
The existence of a distribution at four thirds remains open for the full class.
