# One cycle double cover for a list of perfect matchings

[Two covers](CycleCovers.md) · [Four bits](FourBitFlows.md) · [Sources](research/Literature.md#planarity-and-the-number-of-bits)

Let `G` be a finite connected loopless cubic bipartite multigraph.
A list of `3k` perfect matchings is balanced if each edge occurs `k` times. A matching can occur more than one time.

A cycle double cover **generates** the list if each matching complement is a symmetric difference of classes of that cover.
A class is an even edge set. Each edge must occur in two different classes.
There is no bound on the number of classes.
Use complements since each matching has odd degree and its complement has even degree.

**Theorem.** These statements are equivalent.

1. `G` is planar.
2. One cycle double cover generates all balanced lists on `G`.
3. For each balanced list of nine perfect matchings on `G`, some cycle double cover generates that list.

This is a written proof.
The [obstruction on three paths](ThetaObstruction.lean) has a Lean proof when the change occurs at the last edge.

## Two cycles that cannot come from one cover

The face boundaries of a plane graph span its binary cycle space. A regular bipartite graph of degree three has no bridge.
In fact the difference of the two degree sums on a shore is divisible by three. A bridge would give difference one.

Thus the face boundaries give the cover in statement 2. Statement 2 implies statement 3.

Suppose that `G` is nonplanar. By Kuratowski's theorem it contains a subdivision of `K₃,₃`.
Use one copy of each parallel edge for the planarity test. A subdivision of `K₅` needs degree four.
Name the two sides of the abstract `K₃,₃` as `r,s,t` and `a,b,c`.
These need not give the bipartition after subdivision.
Use this notation for the two cycles, with each step along its full path.

```text
X = r b t c r
Y = r a t c r
```

No cycle double cover generates `X` and `Y` by symmetric differences.
This is the obstruction of [Hušek and Šámal, Observation 3.12](https://arxiv.org/pdf/2607.24724#page=11).
Here is a proof with the [two functions on class names](FourBitFlows.md#the-obstruction-on-a-theta).

Give each class a bit for its selection in `X` and a bit for its selection in `Y`.
On an edge the sum of the two names gives the membership bits.
At each cubic vertex the three pairs of classes form a triangle.
The triangle has three different classes. Their two bits can agree.

On the three paths from `r` to `s` through `a,b,c` the sums are `01,10,11` up to `a,b,c`.
From there to `s` they are `00`.

Use the first bit on the path through `a` and the second on the path through `b`.
Use their sum on the path through `c`. The selected function agrees on the two classes of each edge of its path.
Adjacent pairs share a class. Thus each function has a constant value along its path.

At `s` all three classes have equal bits. The three constants sum to zero.
At `r` add the six incidence values of the product of the bits.
Each class occurs two times. Thus the result is zero.
The three incident edges contribute the three constants plus one on the third edge.
Thus the constants sum to one, a contradiction.

## From two cycles to nine matchings

Give the edges of `X` alternate signs `+1,−1` and give the other edges zero. This gives `D`.
Do the same for `Y` to get `E`.

The cycles have even length by bipartiteness. Their intersection is a single path through `c` from `r` to `t`.
Select the signs to cancel on this path. Thus `D + E` has entries in `{−1,0,1}`.

Use these three integer multiplicities, where `1` denotes one copy of each edge.

```text
1 + D,     1 + E,     1 − D − E.
```

Each multiplicity is nonnegative. Each gives a cubic bipartite multigraph since the signs at each vertex sum to zero.

By the bipartite edge coloring theorem each graph splits into three perfect matchings.
The nine matchings use each edge of `G` three times.

The symmetric difference of the first three matching complements is `X`.
The parity of the number of complements on an edge is `3 − (1 + D)` modulo two.
The next three give `Y`.
A cover for this list would thus generate `X` and `Y`.
This disproves statement 3 for each nonplanar `G` and completes the proof.

## Six matchings on the complete bipartite graph

On `K₃,₃` use the six permutations as perfect matchings.
Each edge belongs to two permutations. No two edges have the same pair.
In fact two distinct permutations can agree at only one position.

A cycle double cover has total length eighteen. A nonempty even class has four or more edges.
Thus the cover has at most four nonempty classes. Their unordered pairs give at most six different patterns of membership.
Each list that they generate also has at most six patterns across its edges.
The nine edges of the specified list need nine patterns, even after complementation.

This refutes generation of a **specified** list of six.
The same graph has a different balanced list of six that one cover generates.
Use two copies of one three-edge-coloring. The three matching complements give the classes.

## The sharp result

The [six-matching theorem](MatchingPlanarity.md) proves the equivalence with six matchings.
Its proof uses the [sign of the permutations](MatchingSigns.md) and the structure theorem for Pfaffian braces.
The argument for nine uses only the two cycles and bipartite edge coloring after the subdivision is available.
Three cannot suffice. For a list of three, the three complements themselves form a cycle double cover.

The [Berge–Fulkerson problem](CycleCovers.md) requires a balanced list of six on each bridgeless cubic graph.
The distance test can use two different covers.

For bipartite cubic graphs two copies of one edge coloring give the list.
The stronger question for **each specified** list distinguishes planar graphs from all other graphs in the class.
