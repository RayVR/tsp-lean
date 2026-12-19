# Extreme square points of the subtour relaxation

Use three or more cities. Let `x` satisfy the degree equations and all subtour inequalities.
The fractional edges occur in vertex-disjoint squares. Each edge of a square has weight one half.
The other edges have weight zero or one. The list of squares can be empty.

**Theorem.** A point of this type is extreme if and only if each square has two distinct partners.

A cut splits a square along an axis if the cut separates one pair of opposite sides.
Two different squares are [partners](SquareAxes.lean) if a cut of weight two splits each along an axis.
The cut can use a different axis on each square.
It uses two edges from each square and no other positive edge.

The [extremality theorem](SquareExtremes.lean) concerns the full subtour polytope.
For `m` squares, the same file gives an exact equal-weight average of `2^m` extreme square points.
The list can contain repetitions. Each member keeps the initial values of all zero and unit edges.

## Why the cuts occur in classes

The degree sum on a tight shore gives an integer internal weight equal to the size of the shore minus one.
Thus the number of [internal half edges](SquareInterior.lean) is even.
A square has an odd internal count if and only if the cut splits it along an axis.
Thus one odd count requires a second odd count.
Each costs one on the cut. The two squares use the [full cut weight](SquareSeparation.lean).

Let `S` be a tight cut for squares `i,j`. A second cut `T` splits `i` along the other axis.
Each of the four intersections of their shores contains one corner of `i`.
The table gives [lower bounds on the weight of T](SquareCorners.lean).

| Action of T on j | Minimum weight of T |
| --- | ---: |
| All corners on one side | 3 |
| Same axis as S | 4 |

For each row, select two intersections with no corner of `j`, one on each side of `S`.
The sum of their cut weights is four or more.
On each edge, the sum of the two cut indicators is at most `2δ(S) + δ(T)`.
The difference on square `i` is one. On `j`, the difference is two in the first row and three in the second.
Since `S` has weight two, the table follows.

Thus two tight cuts with partners `i,j` and `i,k`, where `j ≠ k`, use the same axis at `i`.
Their [symmetric difference](SquarePartners.lean) gives a tight cut for `j,k`.
Thus the partner relation, with equality included, partitions the squares into classes.

## Why the test is exact

A strict convex decomposition fixes all entries of value zero or one.
On a square, each degree equation makes the changes on consecutive edges opposite.
One real parameter remains for each square.

If a class contains three or more squares, select three of them.
Measure the changes on the edges across the common axis at each square.
Each pair cut forces the sum of the two changes to be zero.
The [three equations](SquareTriangles.lean) force all three parameters to vanish.
Apply this argument to each square. If each class has three or more members, the point is extreme.

[Boyd and Elliott-Magwood, proof of Theorem 2.12](https://www.site.uottawa.ca/~sylvia/publications/boydelliottmagwoodsubtourptsKyoto2010.pdf#page=8)
use a small alternating change on one fractional four-cycle.
Here a [full change of one half](SquareAdjust.lean) works on one square or on two partner squares.

- In a class of size one, no tight cut changes weight. Each other proper cut has integer weight three or more.
  Its weight changes by at most one.
- In a class of size two, use opposite changes relative to the two axes of one pair cut.
  Each tight cut has zero change.
  A [change of two units](SquareMoves.lean) requires a different axis on only one square.
  Such a cut has weight four or more.

[The two choices of sign](SquareFreedom.lean) preserve all subtour inequalities.
Each sign makes the selected squares integral and leaves all other edges unchanged.
The point is the [midpoint of two smaller square points](SquareHalves.lean).
Iteration gives the equal-weight average.
For each cost table, a member exists with cost at most the cost of `x`.

## The row graph

Select an axis on each square. The rows are the two sides that do not cross that axis.
Contract all unit edges and rows. Replace the two remaining edges of each square with one graph edge.
Each such edge has a square label.

A [cut of this graph](SquareQuotient.lean) has size equal to its initial weight.
Thus each nontrivial cut has two or more edges.

Two labels give a two-edge cut if and only if their squares share a tight cut along the selected axes.
The [graph criterion](SquareSeries.lean) gives a unique choice of rows at an extreme point.
With this choice, each label belongs to a series class of size three or more.
Here two distinct edges belong to the same series class if they give a two-edge cut.
Each choice with this property gives the two required partners for each square.

A series class need not be a path of consecutive squares.
The [square-chain construction](MetricBounds.md#square-chains-with-no-degree-bound) assumes actual chains.
The extremality test alone gives no tour bound.
