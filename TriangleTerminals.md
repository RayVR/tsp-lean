# Exact replacement of a region of triangles

[Metric guide](MetricBounds.md#triangles-in-a-system-of-cap-cycles) · [Triangle arms](TriangleArms.md) · [Edge frequencies](ParityInterval.lean) · [Connectivity](TerminalCuts.lean)

At the factor `4/3`, **two numbers suffice for a region with two terminals**.
They specify which distributions of exterior walks admit an extension.
Two triangles can replace the region. For some regions a path suffices.

For [separated squares](SquareTerminals.md), the order of the four ports also matters.
Two triangles and one square suffice for that class. A [sharp example](SquareTerminals.md#at-most-three-fractional-cycles) needs all three.
For [consecutive squares with shared paths](SquareRuns.md), both numbers still suffice.
The number of squares in an exact replacement by a chain can be arbitrarily large.

This is a written proof. Lean proves the parity and connectivity lemmas below.
The number of walks can change.

## The graph and the test

Use a finite connected loopless multigraph `G` with two distinct terminals `x,y` of degree two.
All other vertices have degree three. The cubic graph `G + xy` must have no bridge.
The added edge is virtual. Parallel edges are permitted.

Replace each vertex by a triangle. Give each incidence a different port.
Replace each edge `e` of `G` by a path of `Lₑ ≥ 1` unit steps between its ports.
Join distinct exterior vertices `u,v` to the free ports of `x,y` by paths of lengths `a,b ≥ 1`.
Use distinct new cities for all ports and path interiors.

A row is a connected even spanning multigraph. Edges can have multiplicity zero.
The mean limit is `4/3` for each unit step and `2/3` for each triangle side.
The exterior can have its own limits.

Delete the bridges of `G`. The remaining components form a chain from `x` to `y`.
Each bridge has the two terminals on different sides, since the closure has no bridge.
The tree of components thus has all edges on one path.

Each component has two attachments, with the exterior paths included.
Each vertex has degree three before removal of these attachments.
A component with one vertex would need a third attachment, since loops are excluded.
The attachments cannot meet at one vertex. Its one internal edge would be a bridge.

Write `k` for the number of components. The first number is

```text
F = a + b + sum of the bridge lengths + 2k.
```

For the second number work in each component `B`.
Use its two attachment vertices as its terminals. A separating cut has one terminal on each side.

* Put edges `e,f` in the same class if `e = f` or `{e,f}` is a cut.
* In a class put distinct edges in the same part if their cut has the terminals on one side.
* Retain only the classes with two parts `A,B′`.

These rules follow from symmetric difference of cuts.
In a connected graph a cut has only two complementary shores.
Separation adds modulo two. Relative to one edge, the separation bit gives at most two parts.
The cut at the first terminal gives a class with two parts.

```text
D(A) = (∑ over e in A of (Lₑ + 2)) − 2.
P    = min { 1,  2/3 + (2/3)(1/D(A) + 1/D(B′))  for each retained class in each component }.
```

**Replacement theorem.** Replace the region and its two attachment paths by one edge `uv`.
Use multiplicities `0,1,2` on this edge. Put `p = Pr(1)` and `q = Pr(0)`.
A law on the exterior rows has an extension if and only if it satisfies

```text
p ≤ P,                  2q ≥ F(2/3 − p).                    (1)
```

In the extension, count one for odd passage through the region.
For even passage count two if the region connects `u` to `v`. Count zero if it does not.
Each row keeps all other exterior counts. These requirements specify the meaning of extension.

The second inequality and `F ≥ 4` imply `2 − p − 2q ≤ 4/3`, the limit on the replacement edge.
The statement holds for finite probability laws. Rational input gives a rational extension.
A finite list can change length. No fixed denominator follows.

## Consequences

**Compression.** Select a pair of parts that attains the minimum before the cap at one.
Use two triangles with two paths of lengths `D(A), D(B′)` between them.
Give the two attachment paths lengths `1,F−3`. This graph has the same `F,P`.
The two directions of the theorem give equivalence for each exterior.

If `P = 1`, a single path of length `F` suffices.
Indeed, all steps have one parity. Two gaps isolate cities.
Thus the mean limits imply the second inequality in (1).

For the reverse implication, omit one step at random in a zero row.
Give all positions equal probabilities. Double the other steps.
Use the prescribed count on all steps in each other row.
Each step has mean `2 − p − 2q/F ≤ 4/3`.

**Positive use.** For `q = 0` the exact interval for single passage is `[2/3,P]`.
The proof gives internally connected rows for this interval.
For an edge with positive counts in all rows, change each odd count to one and each even count to two.
This keeps connectivity and cannot increase costs. At mean `≤ 4/3` the single frequency is `≥ 2/3`.

If the cubic closure is three-edge-connected, each part has one edge.
A bridge of `G` or a pair in the same part would give a two-edge cut in the closure.
For uniform internal length `L` this gives

```text
P = min(1, 2/3 + 4/(3L)).
```

Thus `Lₑ ≤ 4` on each internal path suffices for single passage in each row.
The exterior paths can have arbitrary positive lengths.

**Multiple regions.** For regions with disjoint interiors, make all replacements on the same distribution.
Test (1) at each new edge. Lift one region at a time.
The other edge counts do not change. The tests must hold on the same law.

This gives a fixed exterior form of the [exact quota condition](CheaperColor.md#why-exact-quotas-are-available).
Assume the exterior admits all choices of regions on specified edges.
Use the two-triangle examples with all four lengths tending to infinity.
Then (1) gives the limit `2/3` for each single probability.

Change each other positive count to one or two with the same parity.
This gives a finite set of possible exterior rows.
Use a limit of a convergent subsequence of distributions. Change each zero on a specified edge to two.
This gives positive use and mean `4/3` on each such edge.

In the other direction, that one law suffices for all the substitutions.
These two conclusions use only upper bounds on the other exterior means.

## Necessary frequencies

At a port let its *arm count* be the sum of the two incident triangle side counts.
This equals the multiplicity of the arm if each triangle side goes through a new center.
Centers are auxiliary vertices. A center can have degree zero.
Use of the center keeps all connections between cities and gives an arm mean of at most `4/3`.

An internal path and its two end arms form an extended path. All its positions have the same parity by even degrees.
A position of count zero is a gap. For even probability `d` and gap probability `z` the count satisfies

```text
mean ≥ 1 + d − 2z.                                          (2)
```

The attachment paths, the bridges and the terminal arms give the `F` positions in series.
They have the same parity by the cuts of the successive components.
Two gaps there would isolate cities between the gaps.
For example, a gap at an arm adjacent to a missing step isolates a port.

Each gap prevents passage. An odd row must connect the two exterior vertices through the region by the degree sum in each connected piece.

Project each row as in the theorem. Even degrees and exterior connectivity persist.
If the region does not connect `u` to `v`, the exterior must connect them.
Apply (2) at the `F` positions with `d = 1−p`. Summation gives the second inequality.

Use a retained class in a component. Paths in one part `A` have the same parity.
A cut between two such paths has a shore with no terminal.
Across parts, the parities differ if and only if passage is odd.
Let `d_A` be the probability of even parity in `A`. Thus `p ≤ d_A + d_B′`.

At most one gap can occur in the `D(A)+2` positions in `A`.
Two on one extended path isolate cities.
Two on distinct paths would isolate the shore with no terminal.
By the degree sum, that shore has an internal edge.
Its ports are cities even if the centers are inactive.

A gap implies even parity. By (2),

```text
(D(A)+2)(d_A−1/3)/2 ≤ d_A,       d_A ≤ 1/3 + 2/(3D(A)).
```

Add the two bounds to obtain `p ≤ P`. The proof also applies if the part of a row in the region is disconnected.

## Two lemmas in Lean

**Parity.** In a loopless graph without bridges, prescribe the set `T` of odd-degree vertices.
Prescribe rational edge probabilities between one third and two thirds inclusive.
The [middle third theorem](ParityInterval.lean) gives an exact criterion for a distribution of edge sets.

* Each shore with no exit contains an even number of vertices of `T`.
* On a two-edge cut the two probabilities agree for an even count of `T` in the shore.
  They sum to one for an odd count.

The [endpoint theorem](Prescribed/SmallCuts.lean) treats probabilities one third and two thirds.
For interpolation, start with one edge set with odd set `T`.
For edges in this set, round to the upper endpoint on initial intervals of one uniform parameter.
For other edges, use intervals at the other end. Select the interval lengths to give the specified means.

On a two-edge cut the intervals agree or are complementary as specified above.
Each rounded problem thus has a solution. One denominator gives a finite list.

**Connectivity.** In a connected graph without bridges, delete edges from two-edge cuts between the same terminals.
Delete at most one edge from each class. The [deletion theorem](TerminalCuts.lean) gives connectivity.

For a contradiction, assume a nonempty cut consists of deleted edges.
For each such edge `e` select a separating pair `{e,i}`. Use its shore `Xₑ` at the first terminal.
These shores are nested. The intersection of two has boundary in the union of their pairs.

For each mate in the boundary of the intersection, use symmetric difference with its shore.
Only the two deleted edges can occur in the new boundary. It must be empty.
The new shore omits the second terminal. Thus it is empty.

The intersection contains the first terminal. Thus one cancellation occurred. The intersection equals one of the shores.

Order the shores by inclusion. The first two have disjoint boundaries.
Only the first edge of the proposed cut can have two ends in the second shore.
It has two ends there, since the two pairs are disjoint.

Intersect the proposed shore with the second shore.
The new boundary contains the first edge. Only edges of the second pair can also occur.
Cancel the second mate if necessary. The first edge remains in a cut with at most two deleted edges, a contradiction.

## Construction for high single frequency

Let `2/3 ≤ p ≤ P`. First use rational probabilities.
Use `t = p−2/3`. In each component use the same symbol `x,y` for its two terminals.
Close the component by the edge `r = xy`.

In each retained class select nonnegative increments with

```text
δ_A + δ_B′ = t,           δ_A ≤ 2/(3D(A)),           δ_B′ ≤ 2/(3D(B′)).
```

This is possible by the definition of `P`. Use increment zero off these classes.

### One law of parities

Select a set `M` of even paths. Count the virtual edge in `M` for even passage.
The complement uses odd counts. At a cubic vertex the number of incident edges of `M` must be odd.

* With probability `1−3t` use a perfect matching on the closure with each edge probability `1/3`.
  The parity lemma with all vertices prescribed gives this law.
  Each two-edge cut has an even shore size by the degree sum.
  The selected degree is odd with mean one. Thus it is one in each row.
* With probability `3t` omit `r`. Omit this law at `t = 0`.
  Prescribe odd selected degree at each vertex in the open component.
  Use probability `1/3 + δ_A/(3t)` on part `A` and the corresponding value on the other part.
  Use `1/3` elsewhere.
  On a two-edge cut with odd shore size, the degree sum puts the terminals on different sides.
  Thus the probabilities sum to one. For even shore size the probabilities agree.

Each graph has an even number of vertices. Each is connected and has no bridge.
Thus the parity lemma applies to each law.

The mixture gives `d_A = 1/3 + δ_A` and `Pr(r ∈ M) = 1/3−t`.
For each opposite pair of edges from the two parts, add `r` to get a three-edge cut.
The number selected is odd with mean one. Thus the cut contains one edge of `M` in each row.
At most one part of each retained class has even parity.

### One choice of gaps for all parts

Use a single copy at all odd positions. Use two copies at even positions without gaps.
On each part `A` with positive increment use a gap at each position with conditional probability

```text
w_A = δ_A/(2d_A)            given that A has even parity.
```

This gives gap mass `δ_A/2` and mean count `4/3` at each position.
The total conditional probability is `(D(A)+2)w_A ≤ 1`. No other internal gaps are necessary.

Put the parts on one side of a bipartite graph and the vertices on the other.
Each end arm of an edge in `A` gives an incidence of weight `w_A`.
The sum at a part is at most one. The sum at a vertex is at most `3/4` since `δ_A ≤ 1/3`.
Clear denominators with one multiple `N`.
Use one edge for each unit of integer weight.

To color the edges with `N` colors, first complete the graph to degree `N`.
Add isolated vertices until the two sides have equal size.
Pair vacant incidences across the two sides.
The resulting regular bipartite multigraph has a perfect matching by Hall's condition.
Remove a perfect matching for each successive color. No color repeats at a vertex.

For each part use distinct vacant colors for its physical step gaps, `Nw_A` colors per step.
Draw one uniform color independently of the parity law.
Use the indicated gaps only on even parts.
At most one arm vanishes at a vertex. At most one gap occurs in a retained class.

The connectivity lemma shows that the paths without gaps connect all centers.
Each city on a path with a gap can reach one end or the other.

### The terminal arms

Give each terminal arm count one for odd passage or two for even passage.
Its mean is `4/3−t`. In each odd passage row, one internal edge at the terminal is even and the other is odd.
This follows from the cut at that terminal. The two arm gaps there have total probability `t/2`.
Thus odd passage with two positive internal arms has probability `p−t/2 ≥ t/2`.

On mass `t/2` of those rows, increase the terminal arm from one to three.
Make this choice at each terminal. The actual count on the exterior path stays one.
Only the triangle side counts will use the new arm value.
Each arm has mean `4/3`.

## Construction for low single frequency

Let `p < 2/3`. For the endpoint `p = 2/3` use the matching law above.
At `p = 0` apply the parity lemma in the open component.
Prescribe odd selected degree only at the vertices other than the two terminals.
Use probability `1/3` on each internal edge.
Each two-edge cut has an even number of prescribed vertices by the degree sum.

In the law at zero, include the virtual edge to make each terminal degree odd.

Mix the two laws to obtain the required `p`. Each internal path and its two end arms have mean `4/3` without gaps.
At the `F` positions give each odd row one copy and each even row two copies before gaps.
Use only rows with replacement count zero for gaps. For the `F` positions select disjoint sets of rows, each with mass

```text
(2/3−p)/2
```

in the full law. Inequality (1) makes this possible.
Omit the two copies at each position on its selected set.
In all other zero rows omit the first step from `u`.
Each terminal arm has mean `4/3`. Each physical step has mean at most `4/3`.

## Assembly

Draw each component law conditional on the parity of the replacement count.
Use the high construction for `p ≥ 2/3`. Use the low construction for `p < 2/3`.
For high frequency, give the bridges and exterior paths count one for odd passage or two for even passage.
In the high construction omit the first step from `u` in each zero row.

A gap on a step or arm of the chain prevents passage.
Each added city can reach `u` or `v`.
The exterior connects the two in each zero row.
In a positive row the region connects the two vertices.

Remove the centers.
The arm counts at each triangle are a permutation of one of these triples.

```text
(1,1,2)    (2,2,2)    (0,1,1)    (0,2,2)    (3,1,2).
```

At a vertex with arm counts `i,j,l` give the side between the first two ports `(i+j−l)/2` copies.
Use the other two formulas by permutation.
These counts are nonnegative integers. The sides connect all positive arms.

Port degrees are even because the path count and arm count have the same parity.
Each side has mean `2/3`. This proves the extension.

For real probabilities, split the finite exterior list into a convex combination of rational laws that satisfy (1).
This is possible because the simplex on those rows with (1) is a rational polytope.
Mix their extensions with the same coefficients. This gives the specified exterior law.

## Why the two numbers matter

**Short individual paths can fail.** Join the terminals by two parallel chains.
On each chain put `s` pairs of vertices in series. Use two parallel edges in each pair.

Use `s+1` single links on this chain. These join consecutive pairs and give one link at each terminal.
Give all edges length one. The cubic closure is bridgeless.

A separating pair must break the two chains. One edge of a parallel pair cannot break its chain.
Thus all single links form one retained class, with one part for each chain.
Each part has `D = 3s+1`. Hence

```text
P = min(1, 2/3 + 4/(3(3s+1))).
```

At `s = 2` the sharp value is `6/7`. The limit is `2/3`.
Thus short paths alone do not suffice for single passage in each row.

**Distinction by an exterior.** Use one other unit edge between `u,v`.
Give it count one with probability `p`, two with probability `q` and zero with probability `1−p−q`.
Use replacement counts `1,0,2` in that order. The rows are connected and even.

In each extension, parity gives the same `p`.
Absence of passage has probability at most `q`.

To distinguish unequal values of `P`, use `q = 0` and `p` between the two values.
To distinguish `F₁ < F₂`, use `p = 2/3−ε` and `q = F₁ε/2`.
Select `ε > 0` such that `p+q ≤ 1` and `p+2q ≤ 4/3`.
Only the first region admits this exterior distribution.
Thus the two numbers are necessary even if only the distribution on all other edges must stay fixed.
