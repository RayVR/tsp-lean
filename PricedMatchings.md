# Perfect matching covers at one price table

[Price test](CheaperColor.md) · [Three subsets](PairedPrices.md) · [Two cycle double covers](CycleCovers.md)

**A single price table can make six subsets necessary.**
A construction on each connected bridgeless loopless cubic graph gives these equivalences.
The graph in the price test is simple, bipartite and quartic. Its minimum cut is four.

Let `m` be the number of cubic edges. Let `n` be the number of steps on each path.

| Restriction on the price test | Condition on the cubic graph | Sufficient length |
| --- | --- | --- |
| `3k` equal weights, `k ≥ 1` | `3k` perfect matchings, each edge in `k` of them | `n > 2mk + 2` |
| At most five subsets, arbitrary weights | Three disjoint perfect matchings | `n > 10m + 2` |
| At most six subsets, arbitrary weights | Six perfect matchings, each edge in two | `n > 10m + 2` |

The construction and the estimates below are written proofs.
The [last incidence argument](RailRigidity.lean) has a Lean proof.
The [six-matching conjecture](CycleCovers.md#the-distance-test) remains open.

The [subcubic link proof](SubcubicPrices.md) gives the sufficient direction for `3k` rows on arbitrary groups with free internal trees.
It permits different path lengths, arbitrary circuits and all nonnegative wire prices.
The converse for the price inequality uses the lengths and marks below.

## Paths and marks

Select a spanning tree `T` of the cubic graph `H`.
Replace each edge by a path of `n ≥ 4` steps. Give each step two parallel copies of price one.
On each path for an edge off `T`, mark one internal vertex at distance `≥ 2` from each end.
All internal block edges have price zero.

Use two colors for a bipartition. Each external edge has contacts of opposite colors at its ends.
Select the subset of `T` with odd degree at each cubic vertex.
Remove leaves in order and use the last edge at each leaf if its current parity requires it.
The order of `H` is even. Thus the last vertex also has the necessary parity.

On the chosen paths each pair of contacts at one end of a step has one of each color.
On other paths give those contacts the same color.
At each cubic vertex one or three incident paths have mixed pairs.
With one mixed pair, give opposite colors to the two other pairs. Thus each cubic vertex has three contacts of each color.

* Replace a cubic vertex by `K₄,₄` minus three edges of a matching.
* At an unmarked internal vertex with two contacts of each color use `K₄,₄` minus two edges of a matching.
* At an unmarked internal vertex with four contacts of one color use `K₄,₃`. Put the four contacts on the larger side.
* Keep a mark as a single vertex. Its four contacts have one color.

All deficient block vertices receive one contact each.
At each mark select one color. There is an unmarked position between each mark and each end of its path.
The two choices at such a position can agree or differ. Thus the colors at the ends and marks are compatible.

The result is simple and bipartite. All degrees are four.
A cut that splits a block has `≥ 3` internal edges. It has even size in the full graph.

For the internal bound use the smaller shore. Each vertex has internal degree at least three.
A shore of size `s ≤ 4` contains at most `⌊s²/4⌋` edges.
Its boundary size is `≥ 3s − 2⌊s²/4⌋ ≥ 3`.
The other cuts come from a subdivision of a bridgeless graph with each edge doubled.

Split each mark into two vertices. Give each the two edges on its side.
The graph stays connected through `T` and has even degrees.
Use an Euler circuit and identify the two halves of each mark.
Each visit to a mark returns on the same side.
Keep this circuit and the specified prices for the rest of the proof.

## What one row costs

A subset gives two complementary even colors on the circuit.
The two copies of a step **split** if they have different colors.
The cut of an internal block or mark shows that the split bit is constant along a path.
At a mark this bit is its change bit.

At a cubic block the three split bits sum to zero modulo two.
Thus the unsplit paths have degree one or three at each cubic vertex.

A split path costs `n` for each color before repair.
An unsplit path costs `≥ 2n − 2` after repair.
Each step in use on an unsplit path costs `≥ 2`.
Two steps of cost zero would isolate the intervening positions.
For the upper bound add two copies to each empty step on each unsplit path.
This costs at most `2n` per unsplit path in total and suffices for connectivity with the free blocks.

The total edge price is `2mn`. The mean allowance is `4mn/3`.

## Equal weights

Each row has `≥ m/3` unsplit paths by the degree sum.
Let `km + h` count all unsplit paths in the `3k` rows, with repetitions.
The total cost has the lower bound

```text
3kmn + (n − 2)(km + h) = 4kmn − 2km + (n − 2)h.
```

For `n > 2km + 2` the budget implies `h = 0`.
Thus each row gives a perfect matching.
Each edge off `T` is unsplit `k` times by the quota at its mark.
At each leaf of `T` the matching equations give the count on the last edge.
Repeat to obtain count `k` on each tree edge.

For the converse, start with the matching list.
Select a mark in a row if the matching omits its edge.
Give each other vertex the same selection as one fixed mark. There is a mark since `H` is cubic.
Remove leaves to obtain the tree bits from the split equations.
Thus the unsplit paths in each row give the selected matching.
The upper estimate for a row is `(2m/3)n + (m/3)2n = 4mn/3`.

## Arbitrary weights

For each edge `e` let `1/3 + d(e)` be the probability that its path does not split.
The marks give `d(e) = 0` off `T`.
For each vertex `v` let `q(v)` be the probability that all three incident paths stay unsplit.
Put `Q = Σᵥ q(v)`. Then

```text
Σ_{e incident to v} d(e) = 2 q(v)
Σₑ d(e) = Q
(n − 2) Q ≤ 2m/3.
```

The last line uses the mean cost bound with `m/3 + Q` unsplit paths in expectation.
Sum the first equality on each side of the tree bipartition.
Each side has `q`-sum `Q/2`.
Remove a tree edge `e` and take the alternating sum on one shore.
Internal edges cancel. Only `±d(e)` remains. Hence `|d(e)| ≤ Q`.

If `n > 10m + 2` then `Q < 1/15`. The unsplit probability on each path is `< 2/5`.
[Odd degree and this strict bound](RailRigidity.lean) give three disjoint perfect matchings or six perfect matchings that cover each edge two times.
The second alternative needs six subsets.
The equal-weight construction proves each converse.

For the [Petersen graph](PetersenMarked.lean) use `m = 15` and `n = 153`.
Six subsets suffice and five fail, even with real weights.

Without a limit on the number of subsets, this construction satisfies the price test.
The [even-set law](ManyPairs/ParityRates.lean) gives each edge frequency `2/3` on `H`.
The degree in a sample is zero or two. Its mean is two. Thus each sample has degree two at each vertex.
Use the complementary matching list as above.

## Why mixtures of triples can fail

This proof applies to each Euler circuit on the expanded graph, also without marks.
Use a triple of subsets in which each vertex occurs an even number of times.
The three edge color bits sum modulo two to a constant along the circuit.
Thus the split bits on each path have zero sum modulo two.
This includes each triple `V, D, V ∖ D`.

If each cubic edge splits in two rows, its first two bits give a nonzero label in the binary plane.
The three labels at a cubic vertex sum to zero. Thus they are all distinct.
This would give a proper three-edge-coloring.

On a graph without such a coloring some edge stays unsplit in all three rows.
The other edges stay unsplit in one or three rows each.
The triple has `≥ m + 2` unsplit paths.
Its total cost has the lower bound

```text
3mn + (n − 2)(m + 2) = 4mn + 2(n − m − 2).
```

For `n > m + 2` this exceeds the full allowance.
Each mixture of such equal-weight triples fails.
On the Petersen graph `n = 18` suffices.
This excludes a restriction on the distribution. The [general price inequality](CheaperColor.md) remains open.
