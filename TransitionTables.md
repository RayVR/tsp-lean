# Fixed transitions and edge deletions

[Results by question](Results.md) · [Proof attempts](ProofAttempts.md) · [Matching covers](PetersenSplit.md)

A transition table partitions the four incident edge copies at each vertex into two pairs.
The pairs separate the edges into circuits. One table can give many different deletions.
Each deletion must be a union of complete circuits of that table.

**Rule.** Delete an even edge set `D`. Keep the complement connected on all vertices.
Require `Pr(e ∈ D) ≥ 1/3` for each edge copy. The probabilities can be arbitrary real numbers.
Each outcome uses one table from a fixed list.

The complement is a connected even spanning graph. Its mean load on each edge is at most two thirds.
This gives four thirds against the half-weight point for all nonnegative metric costs.
The argument uses an Euler walk and [shortcuts](ParityTour.lean).
A tour proof can also repeat edges or use other operations.

## Results

Use a connected bridgeless simple cubic graph `H` with `n` vertices and `m` edges.
Replace each vertex by a triangle. Use one port for each incident edge.
Replace each edge by a path of `L` steps between its two ports. Give each step two edge copies.

The paths have distinct interior vertices. Each path is a rail.

| Tables | Condition on the deletions | Conclusion |
| --- | --- | --- |
| One | Lower bounds, `L ≥ 4` | Possible if and only if `H` has a proper three-edge coloring. |
| At most three | Lower bounds, `L > 3(9m + 1)(n + 2)` | Each edge of `H` occurs in two of six perfect matchings. |
| At most six | Equality, `L > 15(n + 1)` | Equivalent to a six-matching double cover of `H`. |
| Petersen, `L ≥ 133` | Lower bounds or equality | Minimum of **four** for lower bounds and **six** for equality. |

The matching condition is that of the [Berge–Fulkerson conjecture, Conjecture 1.2](https://math.gsu.edu/gchen/files/2022/Tokar22.pdf#page=2).
These results do not prove the conjecture.
The number of tables differs from the [number of tours](SixTours.lean).
Many subsets of the circuits in one table can have positive mass.

These are written proofs. The links to Lean identify related results.
The numerical thresholds on `L` are sufficient. No minimum length is claimed.

## What a rail fixes

The expansion is quartic. Each nonempty proper cut has four or more edges.
If the cut splits two triangles, each contributes two.

If the cut splits only one triangle, the rest of the expansion connects its three ports.
A cut vertex in a cubic graph forces a bridge. Thus `H` stays connected after removal of one vertex.
Thus a doubled step also crosses the cut.

If no triangle splits, the cut must divide two steps or more.
A single such step would give a bridge in `H`.
This is the [triangle expansion with doubled paths](CubicInflation.lean).

Each vertex has degree zero or two in `D`. Degree four would isolate it in the complement.
Along one rail, the numbers of deleted copies at successive steps have the same parity.
On an **active** rail the deletion uses one copy at each step.
On an **inactive** rail the deletion uses two copies at a maximum of one step.
Two such steps would isolate the interval between them.

For `L > 2`, let `b = L/(3(L−2))`. If a rail has inactivity probability `p`, the deletion bounds give

```text
2L/3 ≤ E[number of deleted copies on the rail] ≤ L(1−p) + 2p,
p ≤ b.
```

A base vertex has zero or two active rails by parity.
If two are active, the deleted triangle edges connect their ports.
This uses the direct edge or the two edges through the inactive port.
The second choice is a detour.

Let `a` be the probability of zero active rails at a specified vertex.
The mean number of inactive rails there is `1 + 2a ≤ 3b`. Thus `a ≤ 1/(L−2)`.

A **full outcome** has two active rails at each base vertex.
Its inactive rails give a perfect matching. Write `q` for the total probability of full outcomes.
The union bound gives `q ≥ 1 − n/(L−2)`.

A **direct outcome** is full and uses the direct edge at each triangle.
If the mean number of deleted triangle edges is at most one at each triangle, then

```text
q₀ = Pr(direct outcome) ≥ 1 − 2n/(L−2).
```

The lower bound for the mean at a triangle is `1 − a + Pr(detour)`.
Thus the detour probability is at most `a`. Equality on all edge copies implies this condition.

## How a choice propagates

At a port of an active rail the table pairs the selected rail copy with a triangle edge.
The other pair contains the two remaining edges.
Thus no outcome of this table can have a detour through that port.
At each interior vertex the selected copy must continue to the next step.
Thus the table fixes the copy at the far end for each initial copy on an active rail.

**Agreement.** Suppose two direct outcomes of one table have a common matching edge.
At its endpoints they use the same direct triangle edge.
From a vertex where the choices agree there are two cases.

- An inactive rail belongs to the two matchings. Thus the choices also agree at the other endpoint.
- At an active port the common direct edge determines the rail copy.
  This determines the copy and the direct triangle edge at the other end.
  That triangle edge determines the local matching choice.

Connectivity propagates agreement to all of `H`.

Consequently two distinct direct matchings from one table are disjoint.
Two disjoint perfect matchings in a cubic graph give a proper three-edge coloring.
The remaining edges give the third matching.

**Local variation.** Use all the full outcomes of one table.
At a base vertex with two or more possible matching choices, each port is active in some outcome.
Thus all full outcomes of this table go directly through that triangle.

If all three choices occur at one vertex, they occur at each neighbor.
For their common rail, one choice makes it inactive and the other two use different copies.
The neighbor also has an inactive and an active choice on this rail.
Thus all its choices are direct.

The two copies force different direct edges. Thus the neighbor also has three choices.
By connectivity all full outcomes are then direct, and distinct choices give disjoint matchings.

## One table

For `L ≥ 4`, the bound `b < 1` forces each rail to be active in some outcome.
Thus a single table must pair the two triangle edges at each port with different rail copies.

The deletion uses at most one edge in each triangle. The three lower bounds force one such edge with probability one.
Each of the three choices has probability one third.
These are direct outcomes. Agreement gives a three-edge coloring.

Start with a proper three-edge coloring.
For each of the three colors, use its matching for the inactive rails and use the direct choice at each triangle.
On each active rail, use a different copy in its two active outcomes at each step.

The three deleted sets partition the edges. Each is even.
At each vertex, pair the two incident edges in the same set.
This gives one common table.

Each complement contains a path through each triangle and a copy of each rail step.
It is connected. Equal weights give equality on all edges.

**A prescribed table can fail.** On `K₄`, interchange the two strands at one interior vertex of one rail.
The unchanged rails force the same matching color at their ends.
They connect all base vertices. Thus each direct outcome must have one matching color on the full graph.

For the two colors active on the modified rail, the table forces different colors at its ends.
That rail can no longer be active in a direct outcome.

## Six tables with exact loads

Suppose that `H` has no proper three-edge coloring. A coloring would give six matchings by repetition.
Thus each pair of perfect matchings intersects.
Agreement implies that one table gives at most one distinct matching from direct outcomes.

Give each such distinct matching its total direct mass.
The sum is `q₀`. Each edge has matching mass at most `b`.
For `L > 15(n + 1)`, the estimate above gives `5q₀ > 13b`.

Suppose that an edge occurs in only one matching of mass `p`.
The other two edges at its endpoint have total mass `q₀ − p ≤ 2b`.
Each other matching meets this matching, so its mass is at most `b − p`.
There are at most five other matchings. Thus

```text
q₀ ≤ p + 5(b − p) = 5b − 4p ≤ 13b − 4q₀.
```

This contradicts the strict inequality. Each edge occurs because `q₀ > 2b`.
Thus each incident edge occurs two or more times in the list of distinct matchings.
Each matching uses one edge at that vertex. The list has size six and each edge occurs in two matchings.

Given a six-matching double cover, use the six matchings with equal probabilities.
For each matching delete one copy of each step on the other rails and the direct triangle edge at each vertex.
Each rail is active four times. Split these uses equally between the two copies at each step.
The direct choice gives two deletions of each triangle edge.

Each complement is connected, and each outcome needs only one table.
This direction works for each positive length.

## Three tables with lower bounds

Here the full outcomes can have detours. Suppose `L > 3(9m + 1)(n + 2)`.
Assume that `H` has no proper three-edge coloring.

In one table with positive full mass, each vertex has one or two matching choices by local variation.
Some vertex has only one. If each vertex had two choices, all full outcomes of this table would be direct.
Agreement would then give a three-edge coloring from two distinct matchings.

Use `t` as the index of the three tables. Add empty tables if necessary.
Let `aₜ` be the full mass in table `t`.
Let `xₜₑ` be its full mass with base edge `e` in the matching.
The single choice at some vertex implies `aₜ ≤ b`.

At each vertex the three tables and three incident edges give a matrix of masses.
Each row sum is `aₜ`. Each column sum is at most `b`. The total is `q`.
Thus all row and column sums are in `[b−δ,b]`, with

```text
δ = 3b − q ≤ (n+2)/(L−2).
```

Each row has at most two positive entries. The same entry `xₜₑ` occurs at the two ends of `e`.

### Select one threshold for all vertices

If `δ = 0`, use `s = 0`.

If `δ > 0`, one of the `3m+1` disjoint intervals `(jδ,(j+1)δ]`, with `0 ≤ j ≤ 3m`, contains no entry.
There are only `3m` entries before repetition at the other endpoints.
Take `s = jδ` for such an interval.
The length hypothesis gives `(9m+1)δ < b`. Thus `3s < b − δ`.

Keep the entries above `s`. Each retained entry exceeds `s + δ`.
Each row and column retains an entry because its sum exceeds `3s`.

Suppose a row retains only one entry. The row had at most two positive entries.
Thus the retained entry has weight `b − δ − s` or more.
The rest of its column has sum at most `s + δ`.
Thus this column also retains only one entry.

Remove all such rows and their columns from the local matrix.
If two rows remain, each has two retained entries. Thus each remaining column also has two.
One row cannot remain. If all three remain, each row retains all its positive entries.

In this case each column also retains two entries.
A column with one positive entry would give that entry weight `b − δ` or more.
Its row would have at most `δ` for the second entry, a contradiction.
Thus each remaining column has two entries.

### Extract six perfect matchings

In a given table, assign multiplicity two to each sole retained choice and one to each member of a retained pair.
The multiplicities agree at the two ends of each edge.
A retained entry in a pair has weight strictly below `b − s − δ`.
A sole choice has weight `b − s − δ` or more.

Each table gives a multigraph of degree two.
Its double edges are separate components.
Each other component is an even cycle. At its vertices the two retained choices exhaust all positive entries of that table.
Thus one full outcome of positive mass supplies a perfect matching on the cycle.

Use the two alternating matchings on each cycle.
Give one copy of each double edge to each matching.
Each table gives two perfect matchings.
The column counts show that each edge occurs in two of the six matchings.
The argument puts no bound on the number of outcomes assigned to a table.

## Petersen needs four tables for lower bounds

Use the outer pentagon `u₀,…,u₄`, inner star `v₀,…,v₄` with step two, and spokes `uᵢvᵢ`.
Indices are modulo five. Write `S` for all the spokes. Write `Mᵢ` for the perfect matching with only spoke `i`.

These are the [six perfect matchings](PetersenFactors.lean).
Each pentagon has odd order. Thus the number of spokes is odd.
Three spokes would require the two remaining indices to differ by one and by two up to sign modulo five.
One spoke forces the two matchings of the remaining paths.
For `M₀` the other edges are `u₁u₂, u₃u₄, v₂v₄, v₁v₃`.
Rotate the indices for `Mᵢ`.

Each edge then belongs to two matchings.
Two matchings with different single spokes have one common edge.
It is an inner edge for index difference `±1` and an outer edge for `±2`.
The matching `S` meets each `Mᵢ` in its spoke. Thus no two perfect matchings are disjoint.
There is no proper three-edge coloring.

### Lower bound

Let `L > 82`.
Write `pᵢ` for the full mass of each of the six matchings.
For each distinct pair, `pᵢ + pⱼ ≤ b` by their common edge.
Thus five matchings have total mass at most `5b/2`.
Here `q ≥ (L−12)/(L−2) > 5b/2`. Thus all six occur.

No table supports three distinct full matchings.
At each vertex three distinct matchings give two or more choices because each edge belongs to only two matchings.
Thus all three outcomes must be direct. This contradicts agreement.

With three tables, each table must support two different matchings.
The three pairs partition the six matchings.
Each pair has one common edge. At a vertex the number of these common edges is zero, one or three.
The six matchings use each incident edge two times. Thus agreement in two pairs forces agreement in the third.

Some vertex has exactly one common edge.
If this were false, the six ends of the three distinct edges would all lie at two vertices.
The graph is simple. Let the unique common edge there belong to the pair `M,N`.
Use the triangle edge opposite its port.

- In the other two tables all full outcomes at this triangle are direct and omit this triangle edge from the deletion.
- In the table of `M,N`, full outcomes of at most one of them can delete this triangle edge.
  If both matchings can delete this edge, their direct choices send the same copy along an active rail.
  At its other end their matching choices differ, since they share only one edge.
  Both choices there are direct and require different copies.

Summation of the five pair bounds at a given matching gives `4pᵢ + q ≤ 5b`.
Thus the deletion probability on the specified triangle edge is at most

```text
max pᵢ + 1 − q ≤ (5b − q)/4 + 1 − q
              ≤ (L + 78)/(6(L − 2)) < 1/3.
```

This contradicts the required lower bound. Three tables fail even with arbitrarily many outcomes and real probabilities.

### A construction with four tables

Use the six matchings with equal probabilities. Each matching gives one deletion.
The last column gives the only detour of each deletion.

| Table | Matching | Detour at |
| --- | --- | --- |
| A | `S` | `u₀` |
| A | `M₀` | `v₀` |
| B | `M₁` | `v₀` |
| B | `M₂` | `v₃` |
| C | `M₃` | `u₀` |
| D | `M₄` | `v₃` |

On each active rail delete one copy at each step. On each inactive rail delete none.
Each rail is active in four outcomes.
Use one copy in two outcomes and the other copy in the other two.

If two outcomes of one table use the same rail, give them different copies.
The four active outcomes contain zero, one or two such pairs. They are disjoint.
Split each pair between the two copies. Divide the remaining outcomes equally.

**Table compatibility.** The matchings of A share only `u₀v₀`. Those of B share only `v₀v₃`.
At each end of a common edge, one outcome uses the direct edge and the other uses a detour.
At all other triangles their direct edges differ.

Thus the two deletions of a table have no common edge. Each deletion has degree zero or two at each vertex.
Pair its incident edges there. The pairs for the two outcomes are compatible. Pair the remaining edges arbitrarily.

**Connectivity.** A direct triangle keeps a path through its three ports.
Each rail keeps a copy at each step.
At the one detour, two ports stay together and the inactive port has no remaining triangle edge.

Temporarily omit this port and its rail.
The rest is connected because removal of one edge leaves the Petersen graph connected.
The omitted rail connects the port to that component. Thus the complement is connected on all vertices.

**Counts.** Direct choices alone give two deletions of each triangle edge.
Each affected triangle has two detours through different inactive ports.
At `u₀` these ports correspond to the spoke and `u₄u₀`.
At `v₀` they correspond to the spoke and `v₃v₀`. At `v₃` they correspond to `v₃v₀` and `v₁v₃`.

Each detour removes one direct edge and adds the other two.
Thus the three deletion counts at that triangle are `2,2,4`.

All other triangle edges and all rail copies have count two.
The construction works for each positive length.

### Why exact loads need six tables

With equality, use the direct mass `q₀ ≥ (L−22)/(L−2)`.
For `L > 132` this gives `q₀ > 5b/2`. Thus all six matchings occur in direct outcomes.
By agreement each table supplies at most one.
The construction with six direct outcomes gives equality.

The four-table construction uses the freedom to delete three triangle edges more often than required.
It is the inequality on mean use that matters for nonnegative costs.
The example gives no lower bound on the number of tables for an algorithm that can repeat edges.
