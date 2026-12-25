# Walks after contraction of short cycles

[Quotient theorem](CycleQuotient.lean) · [Short cycles](ShortCycleLoads.lean) · [Omission budgets](OmissionHall.lean) · [Hamiltonian reduction](SquareComplement.md)

**Contract disjoint cycles of length at most five.**
The quotient keeps the number of walks if each cycle edge can have one use for each walk on average.
The exterior edges can have different budgets.
This gives a test for one third of the walks to equal a specified Hamiltonian cycle.

## The quotient theorem

Let `K` be a union of disjoint cycles of lengths two through five.
Let `X` be the set of all other edges. Form `Q` by contraction of each cycle to one vertex.
Keep parallel edges and loops. Keep each exterior edge label.

Use an integer `m ≥ 1`. Give each exterior edge `e` a total budget `b(e)` in nonnegative integers.
At each initial vertex the sum of incident budgets must be even. Count each loop at its two ends.
A walk is a connected spanning multigraph with even degrees. Repetitions are permitted.

The [equivalence in Lean](CycleQuotient.lean) has these two sides.

* On `Q` there are `m` walks with total load at most `b(e)` on each edge.
* On the initial graph there are `m` walks with the same exterior budgets and total load at most `m` on each cycle edge.

The proof uses a one-vertex cycle at each vertex that belongs to no cycle of `K`. Its loop can be deleted.

**The application to half-integral inputs.**
Let `G` be quartic with minimum cut four. Each edge copy has weight one half.
Suppose that `X` is a connected spanning even subgraph. For example, `X` can be a Hamiltonian cycle.
Use an integer `k ≥ 1`.

| Graph | Walk list | Budget for each edge copy |
| --- | --- | ---: |
| `G` | `3k` walks that include `k` copies of `X` | `2k` |
| `Q` | `2k` walks | `k` |

The two requirements are equivalent.
Remove the copies of `X` and contract `K` to get the second list.
For the converse apply the quotient theorem with `m = 2k` and `b(e) = k`. Then add `k` copies of `X`.

The mean cost on `G` is at most four thirds of the half point for all nonnegative edge costs.
For a symmetric metric, shortcuts give a fixed list of tours with this bound.

## Three walks from a partition

For `k = 1` the test asks for a partition of `Q` into two connected spanning even edge sets.
The edges that occur in neither walk form an even set. Add them to one walk.

**Three disjoint spanning trees suffice.** Give the first tree one color and the second tree the other color.
Use a subset of the third tree to correct the parity of the first color. Give all other edges the second color.
Each color is connected and even.
The [binary flow proof](ThreeTreeFlow.lean) and the [lift](CycleQuotient.lean) give three walks, one of which is `X`.

A minimum cut of six in `Q` suffices. A weaker hypothesis also suffices.
Assume minimum cut four or more in `Q`. Require at most three pairwise disjoint nonempty shores of cuts of size four.
The number of nested cuts can be arbitrary.

For a partition into `p ≥ 2` parts, at most three parts have boundary four.
Each other part has boundary six or more by parity.
Thus there are `(6p − 6)/2 = 3(p − 1)` edges or more between parts.
The [tree packing theorem](ThreeConnections.lean) applies.

The [charge proof in Lean](CycleQuotient.lean) allows six units in total to cover deficits from six on the shores.
For the stated hypothesis, put two units at one vertex of each minimal shore of size four.
These shores are disjoint. In fact the two differences of intersecting minimal shores would have total boundary at most eight.
Each difference would be a smaller shore with boundary four.

## The parity correction

Contraction preserves connectivity and even degrees.
For the converse, add the remaining exterior capacity to one quotient walk.
This preserves parity because the budgets and the total used loads have even degrees on `Q`.

On each cycle, let `Oⱼ` mark the vertices of odd exterior degree in row `j`.
Each `Oⱼ` has even size by parity on `Q`. Each vertex belongs to an even number of the sets by the exterior totals.
The [local theorem](ShortCycleLoads.lean) connects each cycle in each row with the specified parities.
The quotient then gives global connectivity.

### An exact test for cycle omissions

On a cycle of arbitrary length choose `Dⱼ` with odd-degree set `Oⱼ`.
Require even multiplicity on `Dⱼ` and odd multiplicity on the other edges in row `j`.
This gives the specified vertex parities, because the full cycle has even degrees.

Count `n(e)` rows with `e ∈ Dⱼ`.
Start each edge of `Dⱼ` at two copies and each other edge at one.
A connected spanning row on the cycle can omit at most one edge.
For a total budget `b(e)` on this cycle edge the number of necessary omissions is

```text
k(e) = ceil(max(0, m + n(e) − b(e)) / 2).
```

Thus the [exact condition](OmissionHall.lean) for these choices is

```text
Σ_{e ∈ S} k(e) ≤ number of rows j with Dⱼ ∩ S nonempty
```

for each set `S` of cycle edges.
Use Hall's theorem to match the requests to distinct rows.
Delete the assigned edge in each such row.
In this test each cycle must stay connected internally.

### Why pentagons work

For length at most five select the smaller of the two complementary sets for each `Dⱼ`.
It has at most two edges.
If each set has size at most one, omit it in its row.

Suppose some set has size two.
The symmetric difference of all `Dⱼ` is empty or the full cycle, since each vertex occurs an even number of times in the odd sets.
If the difference is full, replace one set of size two by its complement.
Then all `n(e)` are even. At most one set has size three. The rest have size at most two.

With `b(e) = m` the request count is `n(e)/2`.
If `r` rows meet `S`, the total number of occurrences on `S` is at most `2r + 1`.
That total is even. Thus it is at most `2r`.
This proves [Hall's condition](OmissionHall.lean) without a second copy of the list.

For a hexagon, prescribe all six vertices as odd in each of two rows.
Each set `Dⱼ` has three alternate edges.
Each row needs seven edge occurrences or more to stay connected on the hexagon.
The total budget is twelve. This refutes internal completion at mean one.
Exterior connections can help.

## Why the exterior walks must vary

**Even with all exterior budgets used, a given quotient list can force mean one on a square edge.**
This obstruction has a written proof.

Use three squares `A,B,C` with positions `0,1,2,3` in cyclic order. Use the Hamiltonian cycle

```text
A0 B1 C2 A3 B0 C1 A2 B3 C0 A1 B2 C3 A0.
```

The graph is simple, bipartite and quartic.
Each step advances one position modulo four.
A cut that splits a square has two or more edges of each permutation.
Contraction gives a triangle with four edges on each side and minimum cut eight.

On the quotient use the exterior edges as follows.

* In the first row double the four edges at `A0` or `A2`. Omit all other edges.
* In each of the other two rows use the remaining eight edges once.

Each row is connected and even on the quotient. Each edge has total load two.

In the first row `A1,A3` have no exterior edges. In the other rows this holds for `A0,A2`.

The two vertices in each pair are nonadjacent on the square. Each needs degree two or more.
Thus each row needs four or more edges on `A`, even with exterior connections.
Some square edge has mean load one or more. The quotient theorem attains one.

With a different choice of walks, the [three-tree result](#three-walks-from-a-partition) gives mean load at most two thirds on all edges.
The [general problem](SquareComplement.md) permits all walks to change.
The [bound on copies](SquareComplement.md#a-limitation-on-the-prescribed-fraction) shows why the restriction to a third of the rows cannot apply in general.
