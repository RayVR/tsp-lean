# Twelve tours across crossing cuts of size ten

[Tour theorem](MatchingCuts/Tours.lean) · [Prescribed heads](NestedCutTours.md) · [Half-integral target](FourThirds.md)

## Result

Let `G` be a bipartite quartic graph.
For a cut with smaller side of order `s > 0` require `2 min(s,4) + 2` edges or more.
A cut is **major** if it has ten edges and each side has five or more vertices.
Require [distinct endpoints](MatchingCuts/Corners.lean) on the ten edges of each major cut.

**[Theorem in Lean](MatchingCuts/Tours.lean).**
The point `x` with weight one half on each edge satisfies the subtour constraints.
For each start there is one list of twelve tours with mean cost at most `(4/3)c·x` for all symmetric metrics `c`.

The major cuts can cross. There is no limit on their number.
In the [ring with five direct links per gap](TenCutTours.md#why-the-choice-matters), each major cut consists of two full gaps.
The ring has arbitrarily many disjoint balanced shores with a matching boundary.
Thus the ring fails the limit of six and the laminarity test.

**Stronger conclusion.** Orient the edges with two heads at each vertex.
Color each edge by the class of its head. Each color then gives a 2-factor.

Select one major cut and one side `C` before the construction.
Of the 252 choices of five edges with heads in `C`, **246 or more** give a pair of factors that meet all major cuts.
Each choice can use a different pair.
[The Lean statement](MatchingCuts/Tours.lean) records the colors. The class at the head fixes the direction.

A nontrivial cut below twelve that misses a factor must have ten edges and [eight or more vertices on each side](TenCutSizes.lean).
Thus six copies of each factor have the [disjoint connectors](QuarticWide.lean) that give the twelve tours.

The [mixture theorem](CycleMixtures/README.md) permits repeated endpoints on crossing ten-edge cuts.
It uses a separate condition on two factors. At minimum cycle length twelve, the ratio is at most `301/226`.
That theorem gives a distribution with no specified number of tours.

## Which boundary choices to keep

A port of `C` is an edge of `δC`. Its class is the class of its endpoint in `C`.
Each vertex receives two heads. The internal edges account for `2|C| − 5` of the heads.
Thus five ports have their heads in `C`. Write `T` for this set.

A proper major subshore `A` of `C` has trace `δA ∩ δC` on the outer cut.
The trace has size at most five. If the trace has size five, `A` and `C ∖ A` are **halves**.
All halves give the [same unordered partition](MatchingCuts/Halves.lean) of the ten ports.

A **protected** boundary satisfies two rules.

- Do not use a full class as `T`. This restriction applies only if each class has five ports.
- Do not use the trace of a half as `T`.

The [four-block example](NestedCutTours.md#a-legal-choice-that-cannot-extend) explains the second rule.
Five heads on the same outer bundle force all five links at the next bundle to point the same way.
This can give a constant color at an inner cut.

**[Extension theorem](MatchingCuts/Join.lean).**
Each protected choice gives an extension with each color on each major subshore.
For a half, the five links in the parent must include each color.
This conclusion gives witnesses on cuts that cross the parent.

The two sides of the initial cut have complementary sets of heads.
A constant color on one side gives the same constant color on the other.
Thus the color rule costs at most two choices. The trace rule costs at most two for each side.
This gives the [bound of 246](MatchingCuts/Boundary.lean).

## How to handle a crossing

Two major cuts can cross only in four large corners.
At each vertex of a corner, each cut removes at most one incident edge.
The remaining degree is two or more. The [cut bound](MatchingCuts/Corners.lean) excludes a nonempty corner of order below five.

The sum of the four corner boundaries is forty minus two times the number of common cut edges.
Each term is ten or more. Thus [all four are ten](MatchingCuts/Crossing.lean), with no common cut edge.

For a cut that crosses `C`, the corner in `C` is a half.
A witness of each color on its internal links gives the two colors on the crossing cut.
The same [argument in a parent](MatchingCuts/Coverage.lean) applies after each split.

Suppose `C` has a half `A`. Split into `A` and `C ∖ A`.

The direction count on their five common links depends only on the outer heads.
The second protection rule puts this count between one and four.
Thus there are five or more choices for the directions.

- At most two choices can make the common links constant in color.
- Each child has a nonempty proper choice on its outer bundle.
  At most one choice on the common links can then give a trace of a half in that child.

[Select a remaining choice](MatchingCuts/Five.lean) and [join the two extensions](MatchingCuts/Splice.lean).
The common links alone give each color at each child.

## How to handle a region without halves

The [maximal proper major subshores](MatchingCuts/Parts.lean) and the residual singletons partition `C`.
The union of two incomparable overlapping subshores would also be a major shore.
If that union were `C` then a half would exist.
Each major child `X` shares at most four edges `D` with `δC`.
Each strict intermediate shore between `X` and `C` has boundary size twelve or more.

Use the [head assignment](TenCutAssign.lean) with `2|X|` slots for each child.
Assign all edges in `W = E(C) ∪ T`. An edge must touch the child that receives it.
A singleton needs only two heads.

At a major child `X`, the two protection rules exclude at most two partitions into sets of five.
Write `U = δX`. Reserve four slots for ports of `X`.

* If two sides from different partitions share four or more ports, choose [four common ports](MatchingCuts/Quotas.lean) `R ≠ D`.
  The opposite sides have the same overlap size. Thus such a choice exists.
  Require one head in `R`, two in `U ∖ R` and one anywhere in `U`.
  Five heads must then include between one and three in `R`, which rules out each of the four sides.
* If all four overlaps have size three or less, reserve one head on each of the four sides.
  A redundant partition can supply the second partition if necessary.

If `m` unavailable ports block `ℓ > 0` reserved slots then [`m ≥ 2ℓ + 2`](MatchingCuts/Reservations.lean).
Equality requires one of three cases.

| Unavailable ports | Blocked slots | Condition |
| ---: | ---: | --- |
| 4 | 1 | The unavailable four differ from `D`. |
| 6 | 2 | The available four differ from `D`. |
| 10 | 4 | No port is available. |

## Why the reservations fit

For `F ⊆ W` let `u(X)` count its available slots and `d(X)` its incidences at child `X`.
Write `s(X) = 2u(X) − d(X)` and `t = |F ∩ δC| ≤ 5`.

The [local estimate](MatchingCuts/Slots.lean) gives `s(X) ≥ 0`.
A child that touches `F` and loses a slot has `s(X) ≥ 2`.
Here `u(X) ≥ 2|X| − ℓ` and `d(X) ≤ 4|X| − m`.

Suppose `Σ u(X) < |F|`.
The [ordinary count](TenCutHall.lean) gives a child `X` that loses slots and touches more edges of `F` than it has available slots.
This excludes the last row of the table at equality.
Since `Σ d(X) = 2|F| − t`, the [total slack](MatchingCuts/Slack.lean) is at most `t − 2 ≤ 3`.

Let `A` be the union of the other children that touch `F`.
All have full slot counts. Let `J` contain all edges that touch `A` and are absent from `F`. Then

`|J| ≤ Σ_{Y ≠ X} s(Y) ≤ t − 4 ≤ 1.`

Compare the [two shores](MatchingCuts/Middle.lean) `C ∖ A` and `X ∪ A`.

| Edges | Cut of `C ∖ A` agrees with | Cut of `X ∪ A` agrees with |
| --- | --- | --- |
| In `F` | `δX` | `δC` |
| Absent from `F ∪ J` | `δC` | `δX` |

Their sizes thus sum to at most `20 + 2|J| ≤ 22`.
Two strict intermediate shores would need 24.
Only two positions remain.

* If `A` is empty, `F` selects the same ports at `C` and `X`. All are in `D`.
  Then `t = 4`, `s(X) = 2` and the four selected ports equal `D`.
* If `A = C ∖ X`, all omitted ports of the two cuts are in `D ∪ J`.
  The parent omits five or more. Thus `t = 5`, `|D| = 4`, `|J| = 1` and `s(X) = 2`.
  Each member of `D` is omitted. The child omits at most five ports, hence only the four in `D` by the table.

Each conclusion contradicts the equality conditions.
[Hall's inequality](MatchingCuts/Slack.lean) thus holds.
[Assign the heads](MatchingCuts/Assign.lean), apply the extension at each child and [join their colors](MatchingCuts/Join.lean).

## Scope

The [pair theorem](TenCutColors.lean) can split all requests at repeated endpoints by itself.
The remaining question is how to keep the joint boundary choices with such endpoints.
A move of one vertex with two cut edges can keep the same cut size.
It can give a small corner, where the proof above uses a large one.
The general half-integral conjecture remains open.
