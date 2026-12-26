# Four thirds for path bundles in unrelated orders

[Tour theorem](BundleTours.lean) · [Exterior list](BundleExterior.lean) · [Substitution](BundleCover.lean) · [Binary exchange](BinaryPairExchange.lean)

## The theorem in Lean

Start with a finite simple three-edge-connected cubic graph `H`.
Replace each vertex with a fractional cycle (a cap).
Give each edge `e` a nonempty bundle of `d(e)` paths.
Each path has one port at each of the two caps of `e`.

At a cap, each of the three bundles occupies a consecutive interval.
The two ends of a bundle can use unrelated permutations of the paths.

Give each step of a path weight one and each cap side weight one half.
A path of zero steps identifies its two visits at one city.
The paths must cover the cities. The resulting point `x` must satisfy the subtour constraints.

**Theorem.** There is a positive integer `n` that is fixed by the exterior incidence system of `H`.
For each choice of bundle sizes, orders and nonnegative path lengths, there are `3n` connected even spanning walks.
Their aggregate edge counts equal `4n x`. On three or more cities one list of `3n` tours has mean cost at most `(4/3)c·x` for each symmetric metric `c`.

The [Lean statement](BundleTours.lean) puts `n` before the sets of labels and the orders.
The choices of walks and tours can change with these data.

The proof gives no upper limit on the number of cycles or their lengths.
The restriction is the specified arrangement of paths.

The proof has two independent parts.

* The [exterior](BundleExterior.lean) supplies a uniform pair of odd sides at every label.
* The [interior](BundleCover.lean) replaces each such label by two paths through the new labels. This part applies to other graphs too.

## What the result adds

The [ordered ring](PentagonRanks.md#ordered-bundles-of-paths) uses one order or its reversal on each bundle.
Here the underlying graph can branch. The two orders can have no common consecutive pair.

For an infinite family, give all edges of `H` the same odd width `d ≥ 5`.
At one end use increasing order. At the other, list the even numbers in increasing order, then `1`, then the remaining odd numbers in decreasing order.
For `d = 5` these orders are `12345` and `24153`.
The end labels of the two orders are disjoint. Each cap has odd length `3d`.

Give the labels disjoint unit paths of two or more steps. These points are feasible.

* A nonconstant cut of the labels has two or more mixed caps. Delete a cap. The other caps still form a connected graph and contain all labels.
  If they are all monochromatic, all labels agree. Each mixed cap contributes two or more sides.
* A cut through two unit steps costs two or more. A cut through only one step separates its ports.
  If no cap crosses, all caps agree since `H` stays connected after deletion of that bundle edge. This contradicts the separation.
  Hence two or more cap sides cross.

The points are extreme. A convex decomposition of `x` fixes its zero entries and its unit entries.
The degree equations on each odd cap then force the remaining entries to be one half.

For the shortest path metric of the support with all lengths one, the subtour optimum equals the number of cities.
A tour at this cost must use all unit paths because each has an internal city of degree two.
This makes a perfect matching necessary on each odd cap. Thus the metric gap is positive.

Even the [contraction test](CapContractions.md#the-operations) cannot start on this representation.
There are no parallel sides. Edges in one bundle have different consecutive pairs in the two orders.
Two distinct bundles share at most one vertex in `H`.
All runs are singletons and each word has more than five runs.

The last operation of that test permits one representative side from each cap.
Their graph has maximum degree two since each label occurs at two caps.
On `t ≥ 2` labels the requirement `2m ≥ 3(t−1)` with `m ≤ t` permits only a parallel pair or a triangle.

A triangle cannot use an internal side. The two other sides must then come from the other cap of the same bundle.
A triangle of exterior sides needs a label at the end of the two orders. This excludes the last operation.

## The exterior pairs

Contract the unit paths to labels. First replace each bundle by one label.
There are three labels on a triangle at each vertex of `H`.
A row gives multiplicity zero, one or two to each triangle side.
At a label the four incidences have a **uniform pair** if each two-element subset is the odd set with probability `1/6`.
An even incidence can have two copies.

Use a [list of perfect matchings](RationalSplitCover.lean) with probability `1/3` for each edge.
A cut of size three has one edge in each matching, by parity and the mean.
After contraction of the complementary cycles, each nontrivial cut has size at least four.
Two disjoint sets of matching edges can each connect these cycles.

For each matched edge select one end independently with equal probabilities.
At the selected end use the two triangle sides incident to the mark. At the other end take the side opposite the mark.

A matched label has two odd sides at the same end.
An unmatched label sees a fair choice at each end. The two choices are independent because the two marks differ.
This gives the [six equal probabilities](TriangleUniformPorts.lean).

Select one of the two connections. Add two copies of one available side at each required end.
The [four disjoint repairs](FourTriangleRepairs.lean) give each side probability at most `1/12` of a double.
The side mean is at most `1/2 + 2/12 = 2/3`. The [exterior list](BundleExterior.lean) retains every odd pair.

The [written proof for cubic line graphs](CubicLineGraphs.md#the-induction-at-cuts-of-size-two) also supplies uniform pairs for simple bridgeless cubic graphs.
Thus the substitution gives the same bound for that class. The Lean theorem above uses minimum cut three.

## A binary exchange

Let `B` be a binary matrix with a nonzero kernel. Identify a subset with its indicator `x`.
Prescribe a column sum `b`. Count pairs `(x,u)` in the binary field that satisfy

```text
Bx = b,     Bu = 0,     B(x · u) = 0.
```

The dot here denotes coordinatewise multiplication.
For fixed `x` with `Bx = b` the solutions in `u` form a vector space.
Its size is odd if and only if the columns in each of `x` and its complement are independent.
The two zero sums mean that the dependence vanishes on each class.

For fixed nonzero `u`, add `u` to `x`. This pairs the solutions since `u · u = u`.
For `u = 0`, add a fixed nonzero kernel vector to `x`.
The total is even. Thus the number of independent pairs with the prescribed first sum is even.
The [binary proof](BinaryPairExchange.lean) applies to each additive map on binary vectors.

Let `L,R` be the two paths through the same `d` labels. Keep parallel sides distinct.
For `d ≥ 2` the incidence matrix has `2(d−1)` columns and rank `d−1`.
A partition into two independent sets must give two spanning trees.

Thus the initial partition has a [different partition](GraphicPairExchange.lean) `T,Tᶜ` with the same two boundaries.
The boundary of `L ∖ T` equals that of `R ∩ T`.
It is nonempty since `L ∖ T` is a nonempty forest.
For the graph precedent with prescribed degrees, see [Berman's theorem](research/Literature.md#two-trees-and-prescribed-degrees).

## Twelve choices for each bundle

A label changes the parity bit of the side in its interval if its path is single.
Use two copies of a path with no change. The two orders must change at the same labels.
At each end the two exterior bits specify the first and last sides of its interval.

| Exterior odd pair | Probability | Changes |
|---|---:|---|
| Two at one end | `1/3` | An even set `U` |
| One at each end | `1/3` | First odd set |
| One at each end | `1/3` | Second odd set |

For odd `d` use `L,R` as the two trees and set `U = ∅`.
The two odd sets contain all labels.
For even `d` use the exchanged trees and let `U` be the common nonempty boundary above.
Split `U` into two odd sets, for example a singleton and the rest.
Adjoin the complement of `U` to each.
Each label belongs to two of the [three sets](BundleParity.lean).

In the first row of the table use `T` for two left bits of one. Use `Tᶜ` for two right bits of one.
These choices are connected. Relative to the full left path, the changes on the left occur at the boundary of `L ∖ T`.
On the right they occur at the boundary of `R ∩ T`. Complementation preserves all changes.

In each of the other rows the initial bits are independent fair bits.
They give four choices, with complementary internal sides in each order.
All internal sides are odd with probability one half.

## Why one repair on each side suffices

Let `P` be the set of paid internal sides. Let `r(S)` count components minus one when the free sides are `S ∪ Pᶜ`.
If `A ∪ B` connects all labels, rank submodularity gives

```text
r(D ∪ A) + r(D ∪ B) ≤ r(D).
```

Hold the left choice fixed and apply this to the two right choices. Then apply it to the two left choices.
The [sum for four choices](BundleRepair.lean) is at most `r(∅)`.
The paths `L` and `R` span. They are disjoint. Thus `2r(∅) ≤ |P|`.

Use two copies of each of the first two connected rows. Include four rows for each odd set.
The sum of the twelve ranks is at most `|P|` for each `P`.
The [integral repair theorem](RepairPack.lean) gives a connector in each row. Each internal side occurs in at most one connector.

Add two copies of each connector edge with count zero. Omit redundant repairs.
Each side has at most `6 + 2 = 8` uses in [twelve rows](BundleRows.lean).

## How the lists combine

Each exterior pair has two occurrences in the twelve local rows.
Use two copies of the exterior list. Use one common bit to choose between the two rows at each bundle.

The [frequency identity](BundleCoupling.lean) holds at each bundle. No independence between bundles is necessary.
Keep each exterior multiplicity unchanged.

The [interval calculation](BundleIntervals.lean) gives the two equal port parities.
The [substitution](BundleRotation.lean) keeps the rows connected since each bundle is connected.
The [split cover](BundleCover.lean) gives each path one copy in two thirds of the rows and two copies elsewhere.

Thus each step has mean `4/3`. Each side has mean at most `2/3`.
The [walk proof](RailMatchingWalk.lean) permits lengths of zero. The [exact count theorem](CycleExpansion.lean) fills the remaining capacity before metric shortcuts.

## Further substitution with prescribed pairs

**[Extension in Lean](RootDivisions.md).** Each new label can specify straight or crossed incidences.
A straight pair contains the two edges of the same order. A crossed pair contains one from each order.
Count the exterior edges at the ends of each path.

The split probability must be `2/3` for the specified division at each label.
The argument below gives uniform pairs at all but at most one new label.

Use a pair of spanning paths with the specified division at the exterior.
There are two input laws.

* Law A selects each exterior pair with probability `1/6`.
* The second law selects the two ends of one path with probability `1/3` for each path.
  It selects the empty and full sets with probability `1/6` each.

For each law use probability `1/6` for each full path with its two exterior ends.
In the remaining mass, the four initial bit pairs are equally likely.
The last bits differ from the initial bits for A. They agree for the second law.
Thus the change set must have odd size for A and even size for the second law.

If the required parity equals that of `d`, use all labels for changes.
If the parity is different, omit one crossed label.
At a label with a change, the two full paths and the four mixed choices give the uniform pair law.

At the omitted label the two bits of each path agree.
Each pair of that division has mass `1/3`. Empty and full have mass `1/6` each.
Each crossed division splits with probability `2/3`.
Two applications of the same rank bound pay for the repairs.

If no label is crossed and `d ≥ 2`, first use the binary exchange.
Each new tree has the same two odd vertices as the corresponding initial path.
A tree with only two odd vertices has two leaves and is a path.

At a label in the common nonempty boundary, the new left path keeps only one initial left incidence.
The specified division there is crossed in the new decomposition. This supplies the omission.
For `d = 1`, law A passes directly to the only label.

**Consequence for the [three parent laws](DegreeCuts.md#parity-at-a-boundary).**
For `d ≥ 2`, suppose two different divisions at the exterior root each admit two spanning paths.
Order the root ports so these divisions correspond to B and C.
For each input law use the applicable paths in the preceding argument.
Each child receives A or one of its two permitted alternatives. The child orders stay fixed.

The [substitution theorem](ShoreSubstitution.lean) then applies at arbitrary depth.
The [path criterion](PathQuotient.lean) requires two divisions at the root in one realization.
One division suffices at the top.

## Limits

A uniform pair cannot always pass to every child.
The complement of the seven-cycle is the union of the Hamiltonian cycles with steps two and three.
Delete a root to get two paths on six labels.
The [seven-vertex obstruction](SevenTurnObstruction.lean) rules out uniform pairs at all seven vertices, even without a repair budget.

The exterior division matters for the second law.
Use two labels and two parallel internal sides. Put exterior ports `0,2` at the first label and `1,3` at the second.
If the exterior selects `02`, `13`, all or none, the sum of the two internal counts is even.
Interior connectivity forces a sum of two or more, above the budget `4/3`.

This arrangement excludes that division. The other two divisions stay available.

The unresolved step for the three boundary laws is to supply two permitted divisions at a root with only one path division.
For the tour bound, the [triangle test](SixTreeTours.md#when-one-decomposition-suffices) can avoid the second division at internal splits.
For the half-integral conjecture, an arbitrary degree block need not even have one decomposition into two spanning paths.
