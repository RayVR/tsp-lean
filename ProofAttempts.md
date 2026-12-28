# Where the four-thirds proofs stop

[Proof guide](README.md) · [Results by question](Results.md) · [Quartic graphs](Complementary.md)

The general metric conjecture and the half-integral conjecture remain open.
Use [a research brief](research/README.md) to check the assumptions, witness and scope of a related obstruction.
For example, `uv run research/brief.py "two distant comparisons"` shows why two specified comparisons can conflict.
A counterexample to a rule can have an optimal tour at the subtour value.
A rule can limit the number of walks, the allowed edges or the stage at which costs must decrease.

| Question | Restriction that fails | What remains possible |
| --- | --- | --- |
| Can independent lists of three neighbors always cost at most three fractional paths? | [A separate exit for each edge](TourAmplification/README.md#why-the-lists-can-cost-more-than-three-times-the-fractional-path) forces a Hamiltonian path on the groups. | [The exact split cost](TourAmplification/Spanning.lean) allows the allocation of all four units to change. |
| Do equal root frequencies and two full rank tests suffice for a join? | [Two laws on five vertices](Complementary.md#why-the-rank-test-deletes-the-root) give a mean deficit of `8/3` with allowance `7/3` for all port couplings. | [Four spare edges](TurnJoins/Reserve.lean) pay for [deletion of one root](TurnJoins/Law.lean) and [repeated joins](TurnJoins/README.md) of bipartite pieces with small shores below ten. |
| Can the six factors of each proper coloring pay for a chain of separated blocks? | A [monochromatic cut](LinkPairs/README.md#a-monochromatic-cut) costs six units from four links. | [Select the coloring](LinkPairs/Colors.lean) by a balanced orientation. The [network theorem](LinkPairs/Triples.lean) gives twelve walks with all quotas. |
| Does a simple quotient of minimum cut eight suffice if each color occurs two times at each block? | A [ring of complete graphs](LinkCuts/README.md#minimum-cut-eight-with-a-fixed-coloring) has a monochromatic partition. The doubled price needs `6(m−1)` from `4m` edges. | [Select the coloring](LinkCuts/Spread.lean) and [check all cut prices](LinkCuts/Rates.lean). |
| Can two regions spend only four links on the join for all colors? | A single color misses three rows. Each needs two links, even with all internal edges free. | The [exact test](LinkOrder/Join.lean) permits six links of one color or two available links with [a selected pair](LinkOrder/Requests.lean). |
| Does a joint budget imply an internal budget on each shore? | [Three matchings](CubicLinks/Separate.lean) need a doubled budget of `3s−6` on `3s/2` internal edges in a cubic block of order `s`. | [Joint repairs](CubicLinks/README.md) suffice even if this test fails on each side of the cut. |
| Do two disjoint connectors for each cycle quotient suffice without a joint test? | [Two graphs of order twelve](CubicLinks/Partitions.md#a-limit-on-independent-choices) need fourteen links for the three quotients. | The [joint test](CubicLinks/Sharing.lean) counts each available link one time in the union of the boundaries. |
| Does girth six give factor width for all expansion rates? | A factor in [two incidence graphs](GirthTours/README.md#a-limit-at-girth-six) misses a minimum cut. | The [proof](GirthTours/Limits.lean) uses the expansion constant. Other factors remain possible. |
| Is a sparse cover automatic? | [Two ports](GirthTours/ShortCycles.md#a-dense-obstruction-to-deletion) can keep two common neighbors. | [The tour theorem](GirthTours/ShortCycles.lean) permits some squares. |
| Does logarithmic girth suffice? | [Large pieces](GirthTours/Logarithmic.md#two-roles-for-expansion) with four exits permit ratios near four thirds. | [Lean proof](GirthTours/Logarithmic.lean) · [Graph input](GirthTours/Logarithmic.md#the-graph-input) |
| [Does the even part count pay for all levels?](ThreeLines.md#why-the-part-count-fails) | One free matching leaves `3n/2 − 3` paid edges. The count needs `2n − 4`. | [Three binary lines](TripleLines/Plane.lean) give the rank saving on graphs with the stated cut properties. |
| [Can a choice of coloring always meet both cubic cut conditions?](ThreeLines.md#why-a-choice-of-coloring-cannot-suffice-for-the-cut-test) | Three even shores of width six force a conflict for every coloring. [Two insertions](TripleLines/Expanders.lean) give such bipartite expanders. | [Six rows](TripleLines/Rows.lean) with different local splits preserve the [strict tour bound](TripleLines/Series.lean) on this construction. |
| [Can one coloring give distinct left colors on all balanced cuts of size six?](OddRings/README.md) | No. The two groups of four gaps require disjoint sets of three colors. | The [fixed list of tours](OddRings/Family.lean) uses different internal repairs. |
| [Can three even shores rule out the tour construction itself?](ThreeLines.md#twelve-tours-across-a-six-edge-join) | A join can create the three shores at an adjacent pair. No coloring can then pass the joint test. | [Twelve tours](TripleLines/JoinedTours.lean) still work for every order of the two triples under the separate input hypotheses. |
| [Must the host paths reconnect for a repeated join?](TripleLines/README.md#a-family-with-three-losses-at-each-join) | In a ring of bipartite pieces three rows each acquire a new component at each join. | [Seven cut counts](TripleLines/SevenCuts.lean) pay for all losses on each new piece. [Eighteen tours](TripleLines/FactorRank.lean) give `11/9` on the ring. |
| [Can one repeat the same interior for a fixed boundary color choice?](SixBlocks/README.md#why-the-interiors-must-have-a-choice) | Two red ports on one side force a missed city in one color. Three repetitions need six units on four edges. | [Change the interior](SixBlocks/PortParity.lean) so that the three possible exceptions occur at different cities. The [joint cost](SixBlocks/InternalPrice.lean) leaves one spare edge per block. |
| [Do two connected quotient colors always pay for internal repairs?](SixBlocks/README.md#why-two-boundary-colors-do-not-suffice) | On seven cities, two red links at one city force even internal red degrees. The six rows require twelve units on eleven edges. | [The local degrees](SixBlocks/README.md#exact-extension-criterion) remain possible. [Three boundary choices](SixBlocks/README.md#the-block-on-seven-cities) suffice on this example. [Binary cycles](SixBlocks/README.md#arbitrary-pairs-of-links) also allow distant links. |
| [Can adjacent cities omit the same class in fixed rows?](LinkPaths/README.md#equal-omissions-can-exhaust-seven-edges) | Four rows can miss two adjacent cities. Eight repairs cannot fit on seven edges. | [Three classes](LinkPaths/Prescribed.lean) on the three paths prevent the second charge. |
| [Can two colors handle four marks in each graph?](LinkPaths/Crossings.md#limits-for-two-and-three-colors) | Two pairs of opposite edges in a square of the complete graph on four vertices require the same diagonal. | [One more mark than colors](LinkPaths/Coordination.lean) works with arbitrary groups across graphs. |
| [Can one partition separate two triples in three spanning trees?](FiveMarks/README.md#why-six-can-fail) | [Two triples on a triangle with doubled spokes](FiveMarks/Sharp.lean) would force three stars. | [Five marks](FiveMarks/Theorem.lean) always work. With six, [change at most one mark](SixMarks/README.md) with the omitted label. The groups can cross cuts. |
| [Can each triple have three distinct connected classes?](LinkPaths/Groups.md#eight-triples-can-prevent-a-connected-partition) | Four copies with two triples each force four cycles. The partition has only three spare edges. | [Three arbitrary triples](LinkPaths/GroupTours.lean) work. [Two connected colors in each order](LinkPaths/SpokeTours.lean) give twelve tours for all copies. |
| [Do four unmarked exits suffice for three connected classes at minimum cut six?](LinkPaths/README.md#a-decrease-of-one-unmarked-exit) | A cycle of blocks with antipodal pairs in one class needs more unmarked edges than it has. | [Five exits](LinkPaths/Extension.lean) suffice. [One constant assignment](LinkPaths/Universal.lean) tests all prescriptions on the same marked set. |
| [Does minimum cut three in each color triple suffice?](ThreeLines.md#why-minimum-cut-three-alone-fails) | On a family of simple bipartite atoms the fixed coloring needs `14m − 12` repairs on `12m` paid edges. | [A change of rows](Rungs/Lists.lean) gives `5/4` on this family. |
| [Does every join preserve a global layer exchange?](Rungs.md#a-join-that-is-not-a-twisted-lift) | Two different orders force both shores to stay in place. A crossed bijection makes their rung exchanges incompatible. | [Two available pairings](Rungs/Align.lean) on each shore suffice for [repeated joins](Rungs/Piece.lean). |
| [Does one ratio below four thirds hold for all twisted lifts?](Rungs.md#why-a-fixed-improvement-needs-a-hypothesis) | Three paths of `m` steps with diamond blocks give ratio `(4m−2)/(3m)`. | [Five fourths](Rungs/Tours.lean) holds with a cover of the two-edge cuts. |
| [Do exit counts suffice at length ten?](CycleMixtures/README.md#why-the-length-estimate-stops-at-twelve) | The two cut estimates give `a ≤ 4/9` and `a ≥ 32/69` for the uniform probability. | A [length bound of twelve](CycleMixtures/Lengths.lean) gives `301/226`. Actual component counts can cost less. |
| [Does the two-thirds frequency bound also suffice at girth eight?](FactorSwaps/README.md#what-fails-at-girth-eight) | The weight estimate `2/9` exceeds the limit `7/37` from two cut tests. | [Uncrossing](FactorSwaps/SixFactors.md) and a [joint frequency bound](FactorSwaps/SixWeights.lean) give a [strict margin from girth six](FactorSwaps/SixTours.lean) with the same small shores. |
| [Can all disjoint shores share ten units of deficit at width eight?](FactorSwaps/EightCuts.md#the-limit-of-this-estimate) | Six disjoint leaf blocks cost twelve units. | [Five disjoint shores](FactorSwaps/EightTours.lean) suffice. The obstruction ignores which sets can occur together in one layer. |
| [Will each pair of factors work at width ten?](TenCutTours.md#why-the-choice-matters) | Six copies of one color require `6(m−1)` links among `m` blocks. Only `5m` exist. | Another pair gives twelve tours on the same rings for all even `m ≥ 8`. |
| [Can each mixed outer choice extend through crossing ten-edge cuts?](NestedCutTours.md#a-legal-choice-that-cannot-extend) | Five incoming edges in one gap force five heads of a single class at a smaller shore. | Mixed choices extend through laminar cuts. With distinct endpoints on all major cuts, [protected choices](TenCutBoundaries.md) extend through crossings. |
| [Can the translated copies use unit spacing?](BoxCovers.md#the-open-step) | Copies of the same nonroot city at adjacent sites have distance one. Their total projection price is at least two. | Use a step of three times the base distance bound. The ratio of box sites to cities stays constant as the number of copies increases. |
| [Can a partial assignment use cycles of all lengths?](NetCovers.md#why-short-cycles-matter) | A cycle in each group costs at most two for each city. The fees after deletion alone can exceed the entire bound. | Coordinate the choices of successors. A minimum cycle length suffices to pay for the deletions. |
| [Can the labels follow the height functions?](CyclicLabels.md#why-the-order-of-choice-matters) | Cyclic cancellation gives mean drop zero at each position. Cones of height one give drop `N` against each fixed map. | Select integral labels first. Then a [fractional assignment](CyclicTargets.lean) suffices. |
| [Can a group homomorphism supply the labels?](ShiftTours.md#a-limit-of-linear-projections) | On admissible inputs the group order can be one modulo the number of labels. Each such map is constant. | A nonlinear map can give equal classes. Consecutive labels work in the example. |
| [Can the Hamming length be smaller on all matrices?](Hamming.md#why-pointwise-domination-fails) | Matrix rank gives a target of length `≥ n−1`. A Hamming length bounded by one on all outer products has value `≤ 4` everywhere. | The [step constraints](HammingRank.lean) allow target length `n` on the same example. |
| [Can a small set of labels keep all cut metrics?](DemandBits.md#why-the-logarithm-is-necessary) | Two distinct sets with equal sums force [zero value on a cut metric](ProjectionLoss.lean). | [Logarithmically many bits](SilentCuts.lean) suffice at fixed accuracy relative to `c·x`. |
| [Can one data bit suffice after the metric is known?](DemandBits.md#two-bits-after-the-metric-is-known) | On the unit metric at odd order, [all short lengths](OneDemand.lean) give at most `n−1`. Degree two gives LP value `n`. | [Two data bits](LaminarBits.lean) suffice for the LP optimum. |
| [Can the metric select a fixed number of bits for the exact tour price?](TourBits.md) | On a [family of metrics](TourBits.lean) the sign excludes a tour of unit steps. For each label assignment, two cycles with zero sums use only unit steps. | The same points have [common tours](PairedCover.lean) below four thirds. A fixed relative error is a different test. |
| [Can long cycles pay for a connection on the same cities?](ResidueLabels.md#why-large-cycles-alone-fail) | Two distant sets each admit a cycle of cost zero and arbitrary length. A tour needs two crossings. | [Two small circles](ResidueTours.lean) can control all price levels at once. The cost of the assignment remains open. |
| [Does every factor pair have light vertex weights?](CycleMixtures/README.md#why-the-pair-matters) | On a ring of layers of size three, alternate gaps give six-cycles. At `2/25` per city one cycle has room for only `12/25` of its unit. | The two shifts give long cycles. [The mixture theorem](CycleMixtures/Profile.lean) also permits mean bounds across pairs. |
| [Can the common set of exceptions be empty?](CurrentPacking.md#why-common-coordinates-matter) | The total current vanishes in each coordinate. If `s` does not divide the graph order, each coordinate has an error. | The [packing test](PackingNetworks.lean) permits the same small set of vertices in all coordinates. |
| [Can one cycle give uniform expansion?](ExpanderTours.md#why-one-cycle-fails) | Half the copies have only `2d` edges out, independent of the number of copies. | [Two cyclic orders](CyclicBoundaries.lean) give uniform expansion while [projected costs](RewiredLayers.lean) stay fixed. |
| [Can exact boundary equations replace the penalty?](NetworkCurrents.md#why-exact-local-constraints-cause-a-problem) | Bipartite circulants can give consistent local marginals with no common solution. The total prescribed boundary is nonzero. | [Positive weights](CurrentNetwork.lean) permit errors. One root suffices in the forward direction. |
| [Can each parity join minimize its own cost?](ClassJoins.md#why-individual-minima-fail) | On complete bipartite graphs the unique individual minima cost `6d`. The allowance is at most `88d/15`. | Joint choices reduce the bill to at most `22d/5`. Three uses cost only one copy. |
| [Can the repair heights change with each level?](RepairHeights.md#why-individual-levels-fail) | With no initial edges, [individual tests](SingleHeight.lean) give only fractional cover inequalities. They pass on paired complete bipartite graphs where the mean initial size must be `≥ 4d/3`. | Allow new choices for each chain. Use one system of heights along that chain. |
| [Does one hub price pay for insertion after deletion?](MetricEmbedding.md#a-price-reduction-that-fails) | In the Petersen metric each city permits two discounts in one tour. The cost increase exceeds four thirds of the guaranteed credit for each permitted price. | Control the number of discounts or the actual surplus. The [projection](SubtourSubset.lean) itself keeps the denominator. |
| [Do half-integral vertices suffice by convexity?](#a-half-integral-point-can-be-alone-on-an-edge) | The optimal face can have no half-integral vertex. | An [expansion](#what-changes-on-a-larger-graph) gives a half-integral optimal vertex on four times as many cities. |
| [Can more copies reduce the denominator?](#copies-do-not-reduce-the-denominator) | The examples require a multiple of the initial denominator. | A change to the distances or the target cost can change this test. |
| [Does a cyclic cover multiply the tour minimum?](EqualPaths.md#why-an-arbitrary-cyclic-cover-fails) | Two Hamiltonian cycles survive, but the minimum is `16m+2` in place of `18m`. | [Move only ends at one root](CyclicLift.lean). A sum of projected costs gives a separate bound for each layer. |
| [Can the allowance pay for disjoint paths from a fractional cover?](RailWindows.md) | The ratio tends to `4/3` even with exact edge and endpoint frequencies. | Use the gap below the target, or construct [disjoint paths](FourCityPaths.md) directly. |
| [Can all cuts pay for each merge of paths?](FourCityPaths.md#what-the-next-merge-must-preserve) | On the unit metric the singleton bounds cost `≥ (N−b)/2` at each stage with `b` blocks. | The [terminal selection theorem](PathSelector.lean) needs only cuts with an odd number of terminals. |
| [What limits a midpoint proof?](#midpoints-of-half-integral-points) | A count on the changed cycles can omit complete components. | A second choice of the cycles excludes these components. Three unit edges still permit large extreme points. |
| [Can a walk absorb a missing vertex?](#one-missing-vertex) | Two exact exchanges, a common cycle choice and the four-walk rule. | [Eight walks](#four-walks-fail-on-the-petersen-graph-with-long-rails) meet the same mean limits on the obstruction. |
| [Do bounded exchanges suffice?](#some-exchanges-must-change-a-whole-path) | A path of length `L` can require `L−1` deletions in one exchange. | Changes to a complete path meet the edge bounds. |
| [Can a local law pay for connectivity?](#parity-and-connectivity) | A single terminal or a limit of two exceptional vertices. | The joint partition test permits correlated repairs. |
| [Can dependent cap choices repair any list?](ThreeCaps.md#a-sharp-obstruction-on-four-or-more-links) | On four doubled links, fixed parities can force six side uses on a budget of `16/3`. | [Three caps](ThreeCaps.md) admit every retained list. Larger blocks can use different path parities. |
| [Can a uniform pair pass to every label in two paths?](BundleTours.md#limits) | The complement of a seven-cycle has two Hamiltonian cycles and no such law. | The [construction](PathLaws.lean) needs at most one exception and meets each prescribed split. |
| [Does a Hamiltonian decomposition allow two divisions at each vertex?](RootDivisions.md#a-forced-division) | A cubic line graph with no nontrivial cut below six can have only one division at a vertex. | [One division](PathQuotient.lean) suffices at the top. Two at the root suffice at any depth, even with a forced child. |
| [Can a marked root use independent choices on the other marks?](CubicRoots.md#a-triangle-at-the-root) | At a triangle the three division probabilities at a child can be `1/3, 1/2, 1/6`. | Couple the external mark to the marked root. Opposite biases in two matchings cancel. |
| [Do a few samples or a binary basis suffice?](#colors-and-euler-circuits) | Three or five samples in the tests below. A basis change that removes only two obstructions. | The Euler equations on actual bipartite atoms remain open. |
| [Which comparisons are possible after removal?](#two-distant-comparisons-can-conflict) | Two distant comparisons can conflict. [Fixed frequencies on a simple atom](#fixed-frequencies-on-a-simple-atom) can exceed the budget. | [One comparison](Complementary.md#one-comparison-after-removal) suffices. [Joint optimization](RepairBalance.md) permits mixtures. |
| [Can a standard construction give the right price?](#cost-before-shortcuts) | Some tree, matching and two-factor laws before shortcuts. | Other distributions and metric shortcuts can cost less. |
| [Can one transition table give many deletions?](#fixed-transitions-and-excess-deletions) | One table can force a three-edge coloring. A lower bound of six tables fails if excess deletions are possible. | Four tables suffice on the Petersen expansions even when three fail. |
| [Which choices fail on rings?](#prices-and-repairs-on-a-ring) | A single inactive rail, a fixed matching and equal deletion rates. | One slot can have zero use. Edge bounds permit extra deletions. |
| [Does greedy removal find all laps?](#why-greedy-removal-can-lose-a-factor-of-n) | One choice can use all arcs of one type and force an odd number of flips. | A maximum packing uses the original denominator. |
| [Can a unit path absorb another path?](#three-failures-at-a-unit-path) | A fixed link can violate parity or disconnect a tip. Two paths can lose an odd cut. | A [single city](UnitPaths.md) can always be absorbed at total contact weight one. |
| [Which data must a second choice keep?](#what-the-three-walks-must-share) | Independent choices can miss a port. A fixed outer cycle can cost too much. | [Two correlated lists](Spine.md) give four thirds for a sequence of tight chains. |
| [Can each sample pay for its own walks?](#the-cost-of-a-separate-law-for-each-graph) | A graph on 134 vertices has minimum cost 18,478 on a budget of 18,477⅓. | The original point has larger cuts than some samples. Correlation across samples remains possible. |
| [Must the two sides select the same contacts?](#why-a-common-pair-can-be-impossible) | On the prism the first choices require opposite levels on one side and equal levels on the other. | [Three rows](Graft/Theorem.lean) use the two pairs and their sum. |
| [Does the local label test survive a split?](#why-the-inherited-labels-can-block-the-next-split) | On eight cities the next split needs a contact in every outcome. Its mean allowance is only `4/5`. | A change to the initial labels gives 15 walks at exact counts. [Two separate orders](Spine.md#two-orders-across-a-tight-cut) avoid the local test. |
| [Does the projection give the bound?](#projection-and-tour-assembly) | Fixed proportions at the best factor and some integral decompositions. | The four-thirds factor permits more choices. |

**Checks.** A Lean reference identifies a checked statement. A written proof gives the argument on this page or at the link.
An exact check uses finite enumeration or integer arithmetic. A sample can identify a counterexample but cannot prove a universal claim.

## A half-integral point can be alone on an edge

**Question.** Can each half-integral optimum be replaced by a convex combination of half-integral subtour vertices?

**Failure.** On [14 cities](HalfFaces.md#two-cuts-prevent-the-changes-on-14-cities), each alternating change has a cut of weight zero at the next half-integral value.
On [13 cities](HalfFaces.md#a-tight-cut-forces-a-double-change-on-13-cities), the degree and tight cut equations force changes of two different magnitudes.
The two midpoints have three short walks. The tour bound holds in each example.

**Consequence.** A [unit-edge splice](HalfFaces.md#the-restriction-persists-near-the-worst-ratio) preserves each strict ratio violation at a half-integral point beyond this convex hull.
It can preserve optimality with no half-integral vertex on the optimal face.
Thus the distinction persists even for positive metrics with ratios arbitrarily close to four thirds.

### What changes on a larger graph

The [expansion at the same denominator](HalfFaces.md#a-larger-graph-retains-the-denominator) permits more cities.
It avoids the obstruction to convexity on a fixed set of cities. Three further shortcuts fail.

**Use one of the two specified tours.** Each tour contains all external edges.
At the projected cost, the vertex uses these edges with weight `1/d` and pays zero on the internal edges.
Each specified tour costs `d` times the vertex cost.
For `d ≥ 2` and positive vertex cost, each ratio is greater than four thirds.

**Apply the square theorem at denominator two.** The four ports of each city form a square on `M ∪ H`.
Two opposite edges have weight one. The [square theorem](SquareFourThirds.lean) requires squares of half edges.
Here the half edges form a single cycle of length `4n`.

**Preserve optimality for an arbitrary input point.** Take the shortest-path metric of a unit square with cyclic order `0,1,2,3`.
The tour `0,1,3,2` costs six. Its lift still costs six.
A tour that visits all copies of each city together in cyclic order costs four.
No fixed additive perturbation can reverse this strict order for all large multiples of the projected cost.

The [unique optimum conclusion](FixedLift/Violation.lean) requires optimality on the initial cities.

### Copies do not reduce the denominator

**Method.** Give each city more copies at distance zero.
Use a half-integral optimum on the larger table and project a tour.

**Failure.** Choose `d = 4` in the [exact ratio theorem](FixedLift/Exact.lean).
The initial optimum has an edge of weight `1/4`.
[Contraction and splits](FixedLift/Contract.lean) turn each half-integral competitor on the copies into a half-integral competitor on the initial cities.
The cost cannot increase. A tie would contradict uniqueness at the original optimum.

The [quantitative bound](HalfFaces.md#exact-ratios-and-copies-of-cities) gives the same positive excess `γ/2` for all numbers of copies.
The same lower bound holds for each convex average of these half-integral costs.
This excludes exact preservation of the LP optimum. It does not compare the excess to the remaining tour budget.

Two local choices also fail in a proof that must retain a specified denominator.

- **Divide each incident weight equally.** An edge of weight `1/2` becomes two edges of weight `1/4`.
  [Divide the incident units](FixedLift/Pull.lean) into equal totals instead. Individual edges need not split equally.
- **Remove one unit on a repeated arm.** At denominator two take edge counts `4,2,2` on a triangle.
  The degrees are `6,6,4`. Delete one copy of the first edge.
  Each proper nonempty cut has size four or more. The two degrees of five invalidate the even-cut argument.
  Removal of two copies gives the valid counts `2,2,2`. A repeated arm needs two available units.

### Optimality on all finer grids does not imply an optimal tour

**Question.** A cost attains its subtour minimum on the half and third grids.
An entry on the two grids must be integral. Can the two optima give one integral optimum?

**Failure.** The [14-city metric](HalfFaces.md#the-optimum-on-each-grid) has minimum 21 on each `k`-grid for `k ≥ 2`.
On one edge the half-grid optimum uses `1/2` and the third-grid optima use `1/3` or `2/3`.
The intersection of the grids contains none of these optima.
Each tour costs 22 or more, and one costs 22.
This refutes the inference even with all the finer grids available.

**Why integer combinations fail.** On that edge write `x = 1/2` and `y = 1/3`.
The integer combination `3y − 2x` gives zero. It has the correct total coefficient one.
The six edges across one cut all have this value. Thus the cut has weight zero.
A convex combination stays in the interval `[1/3,2/3]` and cannot give an integer.

**Proof check.** An initial proof checked all `2¹⁴` subsets. It gave the bound but needed one calculation for each cut.
The [shorter argument](HalfFace14.lean) uses the two pairs of cycles.
A cut with no exit in one pair must be one of its two cycles. The proof checks each such cut directly.

## Midpoints of half-integral points

The [midpoint theorem](CycleMidpoint.md) changes only internal edges of a tight shore with no internal unit edge.
The [uniform decomposition](CycleMidpoint/Dyadic.lean) ends with a unit edge in each nonsingleton tight shore.
On [14 cities](HalfFace14.lean) the procedure can stop at the midpoint of a segment.
A proper shore `S` with no unit chord contains at most `|S|−1` cycle edges.
Its internal weight is at most `(|S|−1)/2`. For `|S| ≥ 2` this is below the value `|S|−1` for a tight shore.

**Missing step in the first argument.** A change to two cycles can leave one other cycle split by a bad cut.
The other neighbors of the chosen pair have one common color.
Components that attach only to the split cycle can have a different color.

Thus the count on the opposite side lacked a bound.
The [fourth choice criterion](CycleMidpoint.md#the-split-cycle-cannot-hide-another-component) compares two ways to divide the same edges into cycles.
This rules out those components.

The [Lean proof](CycleMidpoint/SwitchedScore.lean) counts binary vertex labels.
It compares the label sets before and after an exchange.
A count on the contacts alone would omit the vertices on the far side of the split cycle.

**Location of a change.** Select a region for the changes.
An unrestricted choice of a minimal tight shore can select a disjoint shore.
Then the proof does not keep the entries of the specified exterior fixed.
[ShoreLift](CycleMidpoint/ShoreLift.lean) uses only the shores in the specified region for the minimum.

**A direct proof for small shores.** An initial proof encoded all possible edges on four and five vertices.
It used higher recursion and proof search limits. The necessary implication has a shorter proof.
With one more edge than vertices, a cycle remains after removal of one edge from the first cycle.
The [symmetric difference](CycleMidpoint/DenseSet.lean) of two odd cycles has even size.

### The two sides of a midpoint cannot always keep the same exterior colors

Consider `K₅` with a root and four other vertices in cyclic order `0,1,2,3`.
In one graph double edges `01,23` and remove `12,30`. In the other, double `12,30` and remove `01,23`.
Each graph is quartic with minimum cut four. A side of size two has at most two internal edges.
The midpoint is `K₅`.

Fix the same colors on the four root edges and the two diagonals in each graph.
At each vertex of the square, add the colors of the root edge and the diagonal modulo two.
Parity makes this bit equal to the sum on the doubled pair.
It must agree at the two ends of each doubled pair.
The two choices together force all four bits to agree.

Opposite vertices share a diagonal. Thus the two root edges have the same color.
This permits only the monochrome state and one split at the root.
The [prescribed law](MarkedProfiles.lean) needs three states of positive probability.

This argument excludes a common exterior coloring for this **fixed** midpoint.
The [midpoint theorem](CycleMidpoint.md) needs only a convex average. The colors can differ in the two graphs.

### A change after contraction can fail at the two ports

Start with weight one half on the edges of `K₄,₄`.
Each cut with two or more vertices on each side has six edges or more.
For a shore of size `s = 2,3,4` the count is `4s − 2ab`, where the two classes have sizes `a,b` in that shore.

Select a square. Increase one opposite pair by one half and decrease the other pair by one half.
The reverse change also works. Each table has degree two.
The maximum decrease at a cut is one unit. The singleton cuts do not change.
Thus the two tables are feasible.

Before the change, split one vertex of the square into two cities.
Give each city two of the four incident edges and add one unit edge between the cities.
Give the two square edges to different cities. This [split](FixedLift/Pull.lean) preserves feasibility.

Keep the attachments fixed and apply the change on the contracted graph.
The two cities have external totals `1/2` and `3/2`.
Their degree equations give two different weights for the same internal edge.
One of these weights is `3/2`. The pair cut permits at most one.
Thus a valid midpoint on the contraction need not give a midpoint with the initial attachments.
This does not exclude a change that respects those attachments.

### Why the protected pair must be adjacent at order five

Start with a complete graph on `u,v,a,b,c`.
Delete `uv` and `ab`. Each triple of vertices induces a connected graph.

Protect `u,v`. Contraction of `ac` or `bc` leaves four vertices without the edge `uv`.
The result is not 3-connected. The [selection argument](CycleMidpoint.md#select-one-cycle-or-two-adjacent-cycles) retains a clique at the boundary.

### Three unit edges suffice for arbitrarily large extreme points

**Question.** Does the absence of a midpoint force the number of unit edges to grow with the number of vertices?

**Counterexample.** For each `m ≥ 3`, use three arms with vertices `a,b,t₁,…,tₘ` in each arm.
Use this doubled graph. Divide the multiplicities by two to get a subtour point.

- Use two copies of `ab` and one copy of each of `at₁,at₂,bt₁,bt₃`.
- Add `tᵢtᵢ₊₁` for `1 ≤ i ≤ m−1` and `tᵢtᵢ₊₃` for `1 ≤ i ≤ m−3`.
- Join the three vertices `tₘ` in a triangle.
  Connect `tₘ₋₁` in each arm to `tₘ₋₂` in the next arm, in cyclic order.

The cut of each arm prefix `{a,b,t₁,…,tᵢ}` has size four. This includes `{a,b}`.
The quotient on the three arms is a triangle with each edge doubled.
Expand each prefix in order of decreasing size.
Split the vertex into two vertices with two parallel edges between them.
Give two initial edges to each new vertex.

Each split preserves minimum cut four.
A cut through the new pair gets the two parallel edges.
If the rest of the graph lies on one side, the cut has size four.
If the rest splits, add the initial cut bounds on its two parts.
They count each attachment one time and each crossing between the parts two times.
Thus two or more edges connect the parts.

**Extremality.** Let a strict convex combination of two feasible points give the stated point.
Their difference is zero off the support. Its sum is zero on each vertex star and on each tight prefix cut.

At each `tᵢ`, subtract consecutive prefix equations and use the degree equation.
The two edges to the preceding prefix sum to zero. The other two edges also sum to zero.

At the ends `tₘ`, the latter equations force zero on the triangle by odd parity.
Each arm cut gives zero sum on the other two links.
These links form a triangle on the arms. Thus each link has value zero.

At `tₘ₋₁` and `tₘ₋₂`, one of the other edges is a link. Thus the edge to the next index has value zero.
Proceed down the arm.
For `i = m−3,…,1`, the two edges to the preceding prefix at `tᵢ₊₃` include the known zero edge from `tᵢ₊₂`.
Thus `tᵢtᵢ₊₃` and then `tᵢtᵢ₊₁` have value zero.

The pair equations at `t₂,t₃` give zero on `at₂,bt₃`.
The unit edge `ab` stays fixed because its value is at the upper bound.
The degree equations at `a,b` finish the proof.

This gives extreme points on `3m + 6` vertices with exactly three unit edges.
A bound for violations of four thirds alone could be stronger.

## One missing vertex

Use a loopless quartic multigraph `G = (V,E)` with four or more edges across each proper nonempty cut.
Each parallel copy is a distinct edge. Give the edges nonnegative prices `w` and let `W = w(E)`.
An even set has even degree at each vertex. A full set is even, connected and spans `V`.
Each edge copy can occur zero or one time in a set.

**Method.** Delete a vertex `t` and pair its four incident edges. Give each new edge the sum of the two prices.
A full set on the smaller graph lifts at the same price.
If it uses no new edge, the lift `J` spans only `V − {t}`.
The lift connects all those vertices and has even degrees.

A possible repair would give a full set `H` with

```text
4 w(H) ≤ 2 W + w(J).
```

If `3 w(J) ≤ 2 W`, then `3 w(H) ≤ 2 W`.
This is the required budget against the point with half a unit on each edge.
The graph can then supply a metric tour by an [Euler walk and shortcuts](ParityTour.lean).
**The repair inequality is open.** The rules below impose stronger conditions.

### Why the split for two-edge connectivity needs a parity argument

[Boyd and coauthors, Lemma 8 and Theorem 3](https://arxiv.org/pdf/2008.03327#page=7) omit one specified edge `uv`.
Write `vx,vy,vz` for the other three edges at `v`.
The first split replaces the four edges by `ux,yz` and omits `ux`.
Each edge name refers to one edge copy.

If the smaller subgraph uses `yz`, the lift replaces it by `yv,vz`.
If the subgraph omits `yz`, the published lift adds `vx,vy`.
This preserves two-edge connectivity but changes parity at `x,y` when they are distinct.
An average of two splits cannot make the degrees even in each sample.

Use a connected even spanning multigraph on the smaller graph without `ux`.
Its Euler walk permits a different lift.
Replace each copy of `yz` by the path through `v`.
If the walk omits `yz`, add two copies of `vx`.
Each resulting walk is connected, spans `G` and has even degrees.

Let `m` count uses of `yz` and suppose `E[m] = 2/3`.
The new mean load is `2/3` on each of `vy,vz`.
The mean load on `vx` is

```text
2 Pr[m = 0] = 2/3 + 2 E[max(m − 1, 0)].
```

Thus one split suffices if each smaller walk uses `yz` zero times or one time.
A positive probability of a second use puts `vx` above budget.
The lift can use an edge two times.
Thus the hypothesis on the number of uses need not hold at the next split.

### A pair of walks with insufficient total price

**Method.** Combine `J` with a full set `U` that uses all four edges at `t`.
Replace them with two full sets of equal or lower total price.

**Counterexample with nonnegative prices.** Use vertices `0,…,5` and `t = 1`.
Each occurrence in the table gives one edge copy at the specified price.

| Price | Edges |
| ---: | --- |
| 0 | `02, 05, 12, 35` |
| 1 | `14, 14, 45, 45` |
| 2 | `01, 23, 23` |
| 6 | `03` |

Take `J = {02,05,23,35,45,45}` and `U = {01,05,12,14,14,23,35}`.
Their prices are 4 and 6. Each has the specified degrees and connections.

**Written proof.** Each vertex has degree four. A pair contains at most two edges.
Only the triple `145` contains two doubled pairs. It has no edge `15`.

Each triple thus contains at most four edges. Each cut has size four or more.

Each full set has price 6 or more. Edge `03` alone has price 6. Use a set without it.
Vertex 3 must use one or two edges `23`. Vertex 4 must use two or more edges of price one.
These edges suffice for the bound if `01` or a second `23` occurs.

If each of those edges is absent, vertex 0 must use `02` and `05`.
Vertex 2 then has edges `02` and `23`. Parity excludes `12`.
Vertex 1 must use the two copies of `14`.

To connect 4 with even degree, the set must use the two copies of `45`.
These edges give a lower bound of `2 + 4 = 6`.

Thus two full sets have a total price of 12 or more, above the available 10.
For each positive integer `b`, the same shortfall occurs. Compare `4 + 6b` with `6(b+1)`.
The proposed repair inequality holds here. Set `H = U` and use `W = 16`.

### A signed version with one excluded edge

**Method.** Exclude one edge away from `t`. Allow signed prices.
Replace `J` and `U` by two full sets. Each must use two edges at `t`. The pairs must be disjoint.

**Counterexample.** Use vertices `0,…,5` with `t = 0`. Exclude `12`.
The four edges `13, 23, 45, 45` have price `−1` each.
The other permitted edges `01, 02, 03, 04, 15, 25, 34` have price zero.

The full graph includes `12`. It is quartic with one doubled pair. Each cut thus has size four or more.

Start each set with all four negative edges. Add `15,25` to `J` and `01,02,03,04,34` to `U`.
Each set has price `−4`. Each replacement set must use all four negative edges.

**Written proof.** Parity at vertices 3 and 4 forces `03,04,34` to have the same selection bit.
Without `03`, the two selected root edges are `01,02`.
Parity at 1 and 2 excludes `15,25`. This isolates the pair `45`.

Thus each replacement set must use `03,04`. This contradicts the specified split.
The previous example also excludes price preservation with nonnegative prices.

### A common choice on the cycle fails for six or more vertices

**Method.** Let `J` be a cycle `C` on `V ∖ {t}`. Let `K = E ∖ C`.
Pair full sets that use the same edges of `C` and complementary subsets of `K`.
The pair automatically gives each edge of `K` probability `1/2`.
To get the proposed prices, the omission probability of each edge of `C` must be `1/4` or more.

**Family.** Take `m ≥ 5` and vertices `0,…,m`. The missing vertex is `0`.

- Let `P` be the path `2,3,…,m`.
- Let `C` be the cycle `1,2,3,…,m,1`.
- Let `K` contain `0,2,3,…,m,0` and two parallel edges `01`.
- Keep the copies of `P` in `C` and `K` distinct.

The graph is quartic. The graph `K` is connected and even.
Each cut that splits `C` has two or more edges from each of `C` and `K`.
The other nontrivial cut isolates 0 and has four edges.

**Written proof of failure.** If the pair omits two different edges of `C`, select the interval between them that avoids 1.
This interval lies on `P`. The cut of this interval has two edges of `K`.
Each full set must cross the cut two or more times. The pair has only two edges in total.

Thus a pair omits at most one cycle edge. The mean number of omissions in a set must be `m/4` or more, but `m/4 > 1`.
This also rules out mixtures of such pairs.

**Construction.** Four full sets give the required marginals. Write `a,b` for the two copies of `01`.
Each entry for `P` includes all edges of the indicated copy.

| Set | Copies of `P` | Other edges |
| --- | --- | --- |
| First | `C` | `12, 0m, a` |
| Second | `C` | `02, 1m, b` |
| Third | `K` | `12, 1m, a, b` |
| Fourth | `C` and `K` | `12, 1m, 02, 0m` |

The first two sets are cycles through all vertices.
The third set joins a cycle to a digon at 1. The fourth set has degree four on `P` and degree two at 0 and 1.

All four sets are connected and even. Each edge of `C` occurs three times. Each edge of `K` occurs two times.
Their total price is `2 W + w(C)`. A set of minimum price satisfies the repair inequality.

### Scope of the finite search

A separate search excluded one edge `e` in `E ∖ J` with no end at `t`.
The test calls for four full sets without `e`. Their edge counts were three on `J` and two on all other permitted edges.

The search found such sets in 12,632 tests on graphs with 4 to 14 vertices. Some graphs had parallel edges.
Each test uses a graph, a missing vertex, an excluded edge and a set `J`. The same graph can occur many times.

A second check reconstructed each set from its edge list and verified degrees, connectivity and multiplicities.
The [Petersen family below](#four-walks-fail-on-the-petersen-graph-with-long-rails) disproves the rule despite this sample.

Use this command at the repository root for the [sample](experiments/vertex_exchange.py).
The program enumerates even sets, pairs omission masks and checks the selected edge sets as multigraphs.

```sh
uv run --no-project --python 3.12.12 --with networkx==3.7 --with numpy==2.5.5 --with scipy==1.18.1 python experiments/vertex_exchange.py
```

### Symmetric differences of one cycle double cover

Use eight even classes of one cycle double cover of a cubic graph.
Each row is the symmetric difference of a subset of these classes.
The number of rows and the probabilities are arbitrary.

If each edge has probability `≥ 2/3`, the [graph of the names](CycleCovers.md#four-colors-for-the-names) admits four colors.
The cubic graph then has a three-edge-coloring.
On the Petersen graph this is false even if each cycle gets its own name.
The total cycle length is thirty and each cycle has length five or more.

The [two-cover criterion](PairedCycleCovers.lean) permits two different families of classes.
It requires a joint bound on each edge. The existence of a pair with that bound remains open in general.

### Two matchings that each extend

**Refuted.** A perfect matching double cover can contain either of two specified perfect matchings and no such cover can contain the pair.
The [examples of order `8k+6`](MatchingExtensions.md#one-common-edge) are simple Hamiltonian cubic graphs.
The two matchings have one common edge. Their symmetric difference is one circuit.
Each cut that has a cycle on each side has size four or more.
All nontrivial cuts of the remaining four-row multigraph also have size four or more.

The [parity constraint](MatchingExtensions.md#the-parity-constraint) on the crossing graph excludes the pair for all positive `k`.
Disjoint perfect matchings always extend together.
The [joint distance test](CycleCovers.md) leaves all six matchings free.

### One cycle double cover for a specified matching list

**Refuted.** On `K₃,₃` the six permutations give a perfect matching double cover.
Each edge has a different pair of matchings. The nine patterns stay different after complementation.
A cycle double cover has total length eighteen. Each nonempty class uses four or more edges.
Thus there are at most four nonempty classes and six pairs of classes.

For each nonplanar connected cubic bipartite graph, [six matchings](MatchingPlanarity.md) suffice to give a failure.
The [four-bit theorem](FourBitFlows.md) also excludes a universal translation for nowhere-zero four-bit flows on such graphs.
The [two-cover test](CycleCovers.md) needs one successful choice of two flows.

### Positive permutation sign guarantees generation

**Refuted.** A balanced list of six perfect matchings has [positive sign](MatchingSigns.lean) if one cycle double cover generates all six complements.
The Heawood graph is Pfaffian. Thus the sign is positive for each list.
The [two-cycle construction](MatchingPlanarity.md#the-heawood-graph) gives a list there with no such cover.

For connected cubic bipartite graphs the two universal tests distinguish [Pfaffian graphs from planar graphs](MatchingSigns.md).
A pair of covers can generate the same six complements in groups of three.

### Two edge colorings detect each negative sign

**Refuted.** On a [twelve-vertex brace](TaitFlips.md#a-limit-of-the-kempe-test), a balanced list of six has negative permutation product.
All Tait colorings belong to one Kempe class. Thus two colorings always give positive product.
The [arc test](AlternatingArc.lean) still excludes a cover for a specified pair.
The [block equations](TaitPairs.md) decide generation of each pair without a sign hypothesis.

### A shared cycle index on each piece suffices

**Refuted.** At a peripheral flip the odd exterior path test characterizes existence of a cover for some pair of extensions.
For all extensions, each piece must have a shared cycle index.
This condition suffices through cycle length eight.
A [cycle of length ten](PeripheralCovers.md#the-first-possible-length) forces opposite letters at one path and violates parity.
The [incidence equations](PeripheralPieces.lean) give the missing condition.
If each pair has a cover, one cover serves all pairs for that flip.

### Four walks fail on the Petersen graph with long rails

**Result.** [Eight is the minimum](PetersenEight.lean) with equal weights on this family.
The lower bound permits multiple uses of each edge and access to the excluded copy.
Eight sets meet the exact counts without the excluded copy.

**Construction.** Start with the Petersen graph. It has two five-cycles and five spokes.
Replace each vertex with a triangle. Replace each edge with a rail of length `n ≥ 3`.

A rail is a path with two copies of each step.
Attach the three rails at each original vertex to distinct vertices of its triangle.
The [graph](PetersenRails.lean) has `15(n+1)` vertices, degree four and four or more edges across each nontrivial cut.

Use two copies of each spoke step and one copy of each other step.
In each triangle use the two edges at the spoke. Delete both copies of each of the first two steps on one spoke.
This gives `J`. Only the vertex `t` between those steps is isolated. The rest is connected and even.

The stronger test forbids the copy absent from `J` at the first step of one outer rail. This edge has no end at `t`.

**Lower bound.** Limit the mean load to `3/4` on each copy in `J` and `1/2` on all other copies.
Take `m` walks of equal weight.

The four edges at `t` have `2m` or more crossings in total.
Each permits at most `⌊m/2⌋`. Thus `m` is even. Put `r = ⌊m/4⌋`.

1. A walk can omit at most one step on each rail. With two gaps the vertices between the gaps have no exit.
   A gap gives four or more crossings at the ends of the rail. A walk without a gap needs two or more.
2. At a spoke, the four triangle edges at its ends allow `2m + 4r` crossings in total.
   At each other rail the limit is `2m + 2r`.
   Thus at most `2r` walks have a gap on a given spoke. The limit on each other rail is `r`.
3. If `n > 2r`, each rail has a step that all walks use. The parity of a walk is constant along a rail.
   Each even use of the common step costs two or more copies.
   The step permits at most `m + 2r` copies on a spoke and `m + r` elsewhere.
4. Each triangle has one or three even rails in each walk.
   The three limits on even uses sum to `2r + r + r = 4r ≤ m`.
   Equality follows. The even rails give a perfect matching in each walk.
5. Across these matchings the spokes occur `10r` times.
   Each Petersen matching has one spoke or five. If `a` matchings have five, then `10r = 4r + 4a`.
   Thus `r` is even and `8` divides `m`.

[The denominator proof](PetersenRepair.lean) applies if `n > 2⌊m/4⌋`. This includes all positive `m < 8` for `n ≥ 3`.

**Upper bound.** Use three copies of the matching with all five spokes.
Use one copy of each of the five matchings with one spoke.
In each row, use two copies on matched rails and a single copy on all other rails.
Use the two triangle edges at each matched port.

- Four matchings contain the spoke at `t`. Two omit its first step and two omit its second step.
- Two matchings contain the rail with the excluded copy. These two rows omit its first step. All other rows use the permitted copy there.
- At each other step, assign the single uses to the two copies to meet the counts.

The gaps affect at most two rails. No two edges disconnect the Petersen graph.
Each triangle stays connected, and each rail vertex reaches an end.

[Lean checks](PetersenEight.lean) the counts on each copy, parity and connectivity for all lengths.
Each member of `J` occurs six times. Each other permitted edge occurs four times.

**What survives.** For all real prices, one row satisfies `4 w(H) + 2 w(e) ≤ 2 W + w(J)` for the excluded edge `e`.
The proposed repair inequality holds on this family for nonnegative prices.
Its validity on all quartic graphs remains open. The minimum above concerns equal weights.

## Exchanges on a spanning cycle

**Method.** Start with a Hamiltonian cycle `C`. Let `K` contain the remaining edges of the quartic graph.
If `w(C) > 2 w(K)`, can a cheaper walk always result from a matching exchange?

This exchange removes a matching from `C` and adds a matching from `K` on the same endpoints.
It keeps degree two. Connectivity is a separate test.

**Exact counterexample.** Use the ten-cycle `0,1,…,9,0` for `C`. Use three cycles for `K`.

```text
6,2,3,0,6
8,5,4,8
9,7,1,9
```

Give price one to `12,34,67` on `C` and `17` on `K`. All other edges have price zero.
The prices of `C` and `K` are 3 and 1.
A cut that splits a cycle of `K` has two or more edges from each factor.
Each nonempty proper union of those cycles has four or more edges of `C` in its cut.

To check the exchange, enumerate the subsets of each ten-edge list.
Discard a subset if two edges share a vertex.
Pair subsets with the same endpoint set. Keep only connected results after the exchange.
The 20 possibilities, with the empty exchange included, give 18 results of price 3 and two of price 4.

**Construction.** Remove `01,67` and add `06,79,19`.
The result is connected and even, of price 2. Vertex 9 has degree four.

A zero-price Hamiltonian cycle is `0,1,9,7,8,4,5,6,2,3,0`.
It changes two edges at some vertices. The local matching restriction prevents these changes.

### Even a different Hamiltonian cycle can cost too much

**Method.** Use a different Hamiltonian cycle on the support. Keep degree two at each vertex.
Does such a cycle always exist at price `2 W / 3` or less?

**Counterexample.** Let `C` be the cycle `0,1,…,10,0`.
Add two parallel edges for each pair `26,49,58,(3,10)` and the triangle `0,1,7,0`.
The only edges of price one are `34,45,56,17`. All other edges have price zero.

The graph is quartic. A cut that splits an added cycle has four or more edges in total.
For a union of added cycles, the four pairs and the triangle are the five possible groups.
The cut of each group or union of two groups has four or more edges of `C`.
Complementation covers the remaining cuts.

**Exact count.** A Hamiltonian cycle can use at most one copy of a parallel pair.
Identify parallel copies for this count. The resulting simple graph has 17 edges.
Vertex 7 has degree four. Each other vertex has degree three.

For a 2-factor, omit two edges at 7. At their other ends, keep all remaining edges.
The remaining eight vertices must omit one incident edge each.
Count perfect matchings of the graph on these eight vertices. Discard a choice if it disconnects the retained edges.

| Neighbors retained at 7 | 2-factors | Connected | Price of each connected choice |
| --- | ---: | ---: | ---: |
| 0, 1 | 1 | 1 | 3 |
| 0, 6 | 1 | 0 | — |
| 0, 8 | 2 | 1 | 3 |
| 1, 6 | 2 | 1 | 3 |
| 1, 8 | 3 | 2 | 3 |
| 6, 8 | 3 | 1 | 3 |

All six Hamiltonian cycles cost `3 > 8/3`.

**A full set of price zero exists.** Use the cycle `0,1,2,3,10,9,8,7,0`.
Add two copies each of `26,49,58`. This covers the three missing vertices and preserves parity.
This example concerns edge prices on the support. Its shortest-path distances are all zero.

### Two fixed omission colors can disconnect a row

**Method.** Use each edge of `C` in three of four rows and each edge of `K` in two rows.
Omit the odd edges of `C` in one row and its even edges in a second row.

**Counterexample.** Use the cycles `C = 0,1,2,3,4,5,0` and `K = 4,5,1,3,2,0,4`.
Each cycle contributes two or more edges to each nontrivial cut. Keep distinct copies of common edges.

One row must keep exactly `01,23,45` from `C`. Parity requires a perfect matching from `K`.
Each of its two perfect matchings contains `23` or `45`. The two copies of that edge give an isolated component.

**What survives.** With flexible omissions, these four connected even sets meet the counts.

| Edges from `C` | Edges from `K` |
| --- | --- |
| `01,12,23,34,45` | `51,13,32,20` |
| `01,23,45,50` | `13,20,04` |
| `12,34,45,50` | `45,51,32,04` |
| `01,12,23,34,50` | `45` |

### Some exchanges must change a whole path

**Method.** Fix a connected spanning even edge set `C`. Write `K = E ∖ C`.
An exchange removes some edges of `C` and adds some edges of `K`.
Require a connected spanning even set after each exchange. An edge copy can occur only once.

Give each exchange a nonnegative multiplier.
Give each edge of `C` a total removal weight of one or more.
Permit total addition weight at most two on each edge of `K`.
If `C` has minimum price, these bounds give `w(C) ≤ 2 w(K)` by addition of the price inequalities.

**Obstruction.** For each `L ≥ 4`, use three paths of length `L`.
Use two copies of each step. Connect the three initial vertices in a triangle. Connect the three other ends in a second triangle.

The graph is quartic. A cut that splits a triangle gets two edges there and two more on the paths or the other triangle.
If no triangle splits, the cut crosses all three paths or one path two or more times.

Give price one to each path edge and zero to each triangle edge.
Omit a single step of the first path.
Include two copies of each other step of this path in `C`.
Use one copy of each step on the other two paths.
In each triangle use the two edges incident to the first path. This gives a connected even set.

In each legal result, the parity of the number of copies stays constant along a path.
At most one step can be empty on each path. Two empty steps would isolate the vertices between them.
The number of odd paths is even, by the cut at the initial triangle.
Thus the minimum price is `4L − 2`, which `C` attains.

Let an exchange keep the first path even and remove an edge there.
It must remove both copies of one step.
It must also add the two copies at the initial gap. The total multiplier for these exchanges is at most two.
They give a maximum removal weight of four on the first path.

The required removal weight there is `2(L−1)`.
Thus some exchange must make the path odd. It removes one edge at **each** of the `L−1` full steps.
More precisely, their total multiplier is `≥ 2 − 4/(L−1)`.

**What survives.** Give each path probability one third to be the doubled path. Use a fixed gap on that path.
On the two other paths, select one copy of each step by a fair coin.
Use the triangle edges through the doubled path.

Each edge has probability at most two thirds. Use three times the probability of each result for its exchange weight.
Thus no fixed upper bound on the exchange size works for all graph orders.

It also applies if the initial set must be a Hamiltonian cycle.
Use an Euler tour of `C`.
Split each vertex of degree four in `C` into two vertices, one for each visit.
Add a pair of parallel edges between the two vertices. Each receives two initial edges.

The edges of `C` form a Hamiltonian cycle.
A cut that separates a split pair has the two new edges and two or more cycle edges.
All other cuts retain their initial sizes. Give the new edges price zero.

Contraction gives a legal result on the initial graph.
It keeps the counts on the initial edges. The same lower bound follows.

## Parity and connectivity

### One square can change the replacement test

The [triangle formula](TriangleTerminals.md) depends on the path lengths and cuts.
At a square the cyclic order also matters.
In the [simple example](SquareTerminals.md#sharp-examples-and-compression), each path to the square has length four.
Alternating ports permit single passage in each row.
Adjacent pairs give a [price inequality](SquareTerminalBound.lean) with sharp upper bound `26/27`.

The [chain theorem](SquareTerminals.md) adds a constraint at each adjacent square.
It assumes two pairs of incident paths from consecutive pieces.
It leaves open the case of one square internal to a piece.

### A contraction can have no first operation

On the [four squares of a complete bipartite graph](CapContractions.md#a-limit-of-the-operations), no two sides are parallel.
No three words meet the four-side cut condition on their joint support.
One representative side for each word cannot meet the partition test.
The [bound for squares](MixedFourThirds.lean) applies to this input. Only the proposed operations fail.

### Short paths and single passage through triangles

A bound on each path length does not suffice for single passage in all rows.
In the [two-chain example](TriangleTerminals.md#why-the-two-numbers-matter) all lengths are one.
Two pairs on each chain give a sharp upper bound of `6/7` on the probability of odd passage.
Increasing the number of pairs gives a limit of `2/3`.

All paths in one part of a two-edge cut class have the same parity.
Two gaps in that part would isolate cities. Thus the **sum** of the lengths and arm counts matters.
The [replacement test](TriangleTerminals.md#the-graph-and-the-test) also gives sufficiency.
For a three-edge-connected closure each part has one edge, and lengths at most four suffice.

### Small cuts in the paid subgraph

The [terminal search](Complementary.md#a-search-with-groups-of-terminals) uses an even set `Z` of edges of the paid graph `H`.
At fixed frequencies, the complement can miss a mark with positive probability.
The six-edge condition on the full graph permits small cuts of `H`.

* If `{a,b}` is a cut, parity requires `a` and `b` to have equal frequencies in `Z`.
  Thus, the two edges cannot have frequencies `1/3` and `2/3`.
* If `{a,b,c}` is a cut, only zero or two of the three edges can occur.
  Thus `2 Pr(a,b ∈ Z) = Pr(a ∈ Z) + Pr(b ∈ Z) − Pr(c ∈ Z)`.
  If all three frequencies are `1/3`, the probability of a miss at the mark `{a,b}` is `1/6`.
  A frequency of `2/3` on `c` removes this conflict.

**Two finite checks.** Each line gives a graph on `0,1,…,9,A,B`. Each pair of symbols specifies one edge.

```
04 05 06 07 12 15 18 1A 23 28 29 37 39 3B 45 48 4A 56 69 6B 7A 7B 89 AB
02 05 06 0B 12 14 15 16 23 2A 35 39 3A 47 48 4A 59 67 68 78 7B 8B 9A 9B
```

Each graph is simple and quartic. The selected free vertices have disjoint neighborhoods.
For each graph of order `n`, enumerate the vertex subsets of size `1` through `⌊n/2⌋`.
For each size, minimize the number of edges with one end in the subset.

| Free vertices | Full graph, sizes 1 to 6 | Paid graph, sizes 1 to 5 | Cut in the paid graph |
| --- | --- | --- | --- |
| `3,4` | `4 6 6 6 6 8` | `3 4 3 3 4` | `{2,8,9}` has edges `12,18,69`. Two meet at vertex `1`. |
| `0,4` | `4 6 6 6 6 6` | `3 4 3 2 3` | `{1,2,3,5,9,A}` has edges `16,9B`. |

**Cost of the repair.** Calculate the [charge](TerminalSearch/Groups.lean) on the same sets.
The two graphs have ten paid vertices, eight exits, two groups and two interior vertices.
The charge before the loss is `8 + 8 + 4 = 20`.

* In the first graph only vertex `1` costs one unit. The other interior vertex is `6`.
* In the second graph each of the edges `16,9B` costs one unit. Interior vertices `3` and `9` have zero charge.

Thus the charges are 21 and 22. Each is below the limit of 24.
The [degree bound](TerminalSearch/Prices.lean) gives `3D ≤ 74` on the first graph and `3D ≤ 76` on the second.
Since all degrees are even, each graph gives `D ≤ 24`. The graph counts come from a separate enumeration in Python.

The charge is sufficient. It can be too large even on a graph with a Hamiltonian cycle.
For example, take one side of `K₄,₄` as the paid set.
There are sixteen exits, one group, no interior vertices and no loss.
The charge is 20 against a limit of 12.
A [different bound](ManyPairs/VertexWalk.lean) applies because the edges with a free endpoint connect all vertices.

### Shared neighbors can exhaust the search reserve

The initial frequencies of a full [search](Complementary.md#a-search-that-delays-entry-to-selected-cities) can fail for an independent free set.
The obstruction below applies to each root, search sequence and selection of low edges.
The example has nontrivial cuts of size four. The question on atoms stays open.

Use a ring of `k ≥ 6` copies of `K₃,₄`.
Each copy has three free vertices and four paid vertices `L₁,L₂,R₁,R₂`.
Connect each `Rᵢ` to `Lᵢ` of the next copy. These `2k` links are a matching.
The graph is simple and quartic. Give each edge a price equal to the number of paid ends.

**Cuts.** A split copy with `a` free and `b` paid vertices on one side contributes `4a+3b−2ab` internal edges to the cut.
This sum is three or more. Two split copies give six or more.
With one split copy, parity gives four or more.
With no split copy, each nonconstant cut crosses two or more interfaces, each with two links.

**Price.** Let `s,d` count links in the singleton set and in the low-frequency set.
Select an internal edge from each search group that has one.
All edges of a group have the same center. Thus the group has at most one link.
Thus this selection uses `s` links.

[Each such selection connects the graph](SearchLaw/Groups.lean). Thus `s ≥ k−1`.
The two sets are disjoint. Thus `d ≤ 2k−s`.
Consequently `2s−d ≥ k−3`.

Let `W` be the total edge price. Let `C` be the mean walk cost before shortcuts.
The links cost two. All other edges cost one.
The [full search count](SearchLaw/Count.lean) gives `|D| = 2|S| + 2` for the low edges `D` and the singletons `S`.
Thus

```
3 C − 2 W = −2 + 2s − d ≥ k−5 > 0.
```

The same inequality holds for mixtures of these searches.
One row or a different law can meet the target.
For example, use the path `L₁ a L₂ b R₂ c R₁` in each copy, where `a,b,c` are the free vertices.
The links of index one complete a Hamiltonian cycle of cost `8k = W/2`.

### Cost of isolated children

**Method.** Use the [split graph](DegreeCuts.md#a-graph-with-two-vertices-per-child) to select odd edges.
Use two copies of each repair edge to connect the children.
Local parity holds by [the degree theorem](DegreeParity.lean). The price of connectivity depends on the sample.

**Written count.** Let `r` be the number of children, with four distinct neighbors of the root.
There are `2r − 2` internal edges. The [repair test](DegreeCuts.md#exact-test-for-the-cost-of-connectivity) permits `(r − 1)/6` doubled edges on average.

At a child with four active ports, split the ports into two pairs and write `b` for the edge between the pairs.
All five bits have mean `2/3` before the common coin flip.
If `b = 1`, each pair contains one selected port by parity.

Each pair has mean size `4/3`. The event `b = 0` has probability `1/3` and must supply the remaining `2/3`.
On this event each pair has two selected ports with conditional probability one.
After the fair coin flip the child is isolated with probability `1/6`.

**Correction.** An initial count applied `1/6` to all `r` children.
[Inactive root ports](SplitDegrees.lean) invalidate that count.

At a child with an inactive port, the other half has two active ports.
If `b = 0`, the half with the inactive port has no selected port. The other half has two.
If `b = 1`, each half has one. Thus this child always has two selected ports after the coin flip.

Only one port can connect to the root. Thus one or more selected ports are internal.

| Root law | Children with four active ports | Mean isolates | Remaining mean budget |
| --- | ---: | ---: | ---: |
| A | `r − 1` | `(r − 1)/6` | 0 |
| B or C | `r − 2` | `(r − 2)/6` | `1/6` |

There is always a component with an edge. Each isolated child adds one to the component count minus one.
For law A, the full test permits only one component with edges in each sample of positive probability.

Equality leaves the tests on smaller edge sets open. This count applies to the specified split construction only.

### Why two trees do not give the same estimate

The [proof with three trees](Complementary.md#three-spanning-trees-after-contraction) uses a change of colors on an even edge set `Q`.
The set `Q` connects the graph and leaves a second connected set fixed.
This permits a second division of the bound by two.

Give all internal edges price one. Delete the root. Write `h+1` for the number of vertices that remain.
The graph has `2h` edges.

A connected even set has degree two or more at each vertex.
Thus `|Q| ≥ h+1`. The complement has at most `h−1` edges. It cannot connect all vertices.

One application of the exchange inequality also costs too much.
Pair a sample with its change on `Q`. Let `A` and `B` be the red and blue edges in the complement of `Q`.
For each color the union of the two samples connects the graph. Their intersection is `A` or `B`.
Thus the estimate for the mean cost of the two repairs is `(f(A)+f(B))/2`.

Each edge can decrease the number of components by at most one.
Consequently the estimate satisfies

```
(2h − |A| − |B|)/2 ≥ (h+1)/2 > h/3.
```

The budget is `h/3`. The actual mean cost can be smaller than this estimate.

A [trace estimate](Complementary.md#a-trace-bound-with-two-spanning-trees) gives the cost bound with coefficient three without this second change of colors.

### Why the uniform root extension needs a vertex price term

An equal probability on all even extensions gives [one quarter](RootColorings.lean) to each state at each nonroot vertex of an atom.
This gives a [bound on the mean repair cost](Complementary.md#a-trace-bound-with-two-spanning-trees).
It can give a positive mean vertex price.

Set all edge prices to zero. At one nonroot vertex use state prices `(2,2,−1,−1)`. Give the other vertices zero prices.
The split sum and the median test each give zero. The uniform mean at the selected vertex is `1/2` for each root input.

Thus the uniform average exceeds the budget. The [minimal cut proof](BondPrices.lean) gives a reply on the same instance.

### The quadratic trace can cost too much for each color law

**Written proof.** In `K₄,₄`, delete one root and give all interior edges price one.
The result is `K₃,₄`, with rank six and rank budget two.
The [trace proof](Complementary.md#a-trace-bound-with-two-spanning-trees) bounds the rank deficit by a quadratic expression.
Even a choice of colors that minimizes this expression costs too much.

Each edge goes from a row to a column. The gradient space consists of tables `uᵢ + vⱼ`.
Its unit-scale orthogonal projection `L` adds the row mean and column mean and subtracts the grand mean.
Thus

```
Lᵢⱼ,ₖₗ = [i=k]/4 + [j=l]/3 − 1/12.
```

For each sign table `s`, write `D = diag(s)`.
Let `Rᵢ` and `Cⱼ` be its row and column sums. Expansion gives

```
tr((LDL)²) = 2 + Σᵢ Rᵢ²/48 + Σⱼ Cⱼ²/18 + (Σᵢ Rᵢ)²/144 ≥ 20/9.
```

Each column has three entries and thus an odd sum. The bound applies without parity conditions.
A direct check of all 4,096 sign tables gives the same minimum.

The diagonal limit `1/2` in the trace proof also forces this projection after a change of scale.
Let `S` be a positive diagonal scale and `P` the projection onto the range of `SL`.
If `Pᵢᵢ ≤ 1/2` for all edges, equality holds by the trace.
Then `PSL = SL`. The squared Frobenius norms of `PS` and `SL` each equal `tr(S²)/2`.

The orthogonal decomposition `PS = PSL + PS(I−L)` gives `PS = SL`.
Consequently `P` commutes with `S²` and with `S`. Hence `P = L`.

This also holds in the limit as the diagonal cap decreases to `1/2`.
Normalize each scale by its largest entry and select a convergent subsequence of scales and projections.
The same norm argument gives `PS = SL` in the limit. No diagonal entry of `S` can vanish.
A zero entry would give a zero column of `SL`, but each entry of `L` is nonzero.

The actual deficit can be smaller. Color the six off-diagonal entries of the first three columns red. Color the other edges and the root edges blue.

Red has a cycle and an isolated column after root deletion. Blue is a tree. The deficit is one.
This obstruction applies only to the balanced quadratic bound.

### A marked square forces positive correlation

**Written proof.** The [root estimate](UniformRank/Root.lean) uses zero mean sign products on distinct interior edges.
Four [marks](MarkedProfiles.lean) can require a mean sign product of `1/3` or more.
The same graph admits a law that meets the rank bound.

Take a square with a mark on its two edges at each vertex. Each marked pair must have different colors with probability `2/3`.
Write the colors as signs.
Let `A` count unequal adjacent pairs on the square and `B` count unequal opposite pairs.
Let `p` be the probability of an odd number of red edges.
Then some opposite pair has mean sign product `≥ p − 1/3`.

The six pairs include at most four unequal pairs. With an odd number of red edges, only three pairs have different colors.
Thus `E[A + B] ≤ 4 − p`. The marks give `E[A] = 8/3`.
The mean of the two opposite sign products is `1 − E[B] ≥ p − 1/3`.

**Example with `p = 2/3`.** Use the complete bipartite graph on `{0,1,2}` and `{3,4,5,6}`. Add edges `35` and `46`.
Each vertex has degree four.

For a cut with two or more vertices on each side, the smaller side has two or three vertices.
Two vertices have at most one internal edge. Three vertices have at most three internal edges. Thus each such cut has six or more edges.

Take root `0`. Give each split into two pairs probability `1/3` and give the monochrome state probability zero.
At each vertex of the square `1,3,2,5,1`, mark the two square edges.

- Parity at `3` and `5` cancels edge `35`. The square has an odd number of red edges if and only if `03` and `05` have different colors.
- This event has probability `2/3` and gives `A = 2`, `B = 1`.
- Thus all remaining mass must have `A = 4`. Each opposite pair then has one color and `B = 0`.

Hence `E[B] = 2/3` and some opposite pair has mean sign product `≥ 1/3`.

**Sharpness.** Give each row equal mass. Each row shows the red edges. All other edges are blue.

```
05 06 13 14 15 16 23 24
04 06 14 15 23 26 35
04 05 13 16 24 26 35
```

Each red degree is even. The three rows give the three root splits.
At vertex `1`, the pairs `13,16` and `14,15` have equal colors in all three rows.
All other incident pairs have different colors in two rows. This includes all four marks. At `4` and `6` all choices of marks work.

Delete the root. Only blue in the first row has two components. Each other color graph is connected.
Contraction cannot increase a component count. For each partition into `m ≥ 2` parts the mean deficit is at most `1/3 ≤ (m−1)/3`.
For one part the deficit is zero.

Apply the eight permutations from independent swaps of `1,2`, `3,5` and `4,6` to the three rows.
The 24 equally likely rows keep the marks and the [rank bound](PairFold.lean).
Of the 45 interior edge pairs, four have different colors in eight rows, 24 in twelve rows and 17 in sixteen rows.
The maximum mean sign product is `1/3`.

### Why a fixed sequence of merges can prevent the pair law

The [joint parity proof](ManyPairs/Frequencies.lean) uses pairs at one vertex.
A possible extension merges two connected sets at a time.
Put all edges between the two sets in one group.
In each group with two or more edges, mark one pair.
Give each marked edge and the parity of each marked pair frequency `2/3`.
Give the other edges in that group frequency `1/3`.

**An obstruction on eight vertices.** Use vertices `a,b,c,d,m,w,u,v`.
The rows give the groups in sequence. Each entry is a different edge copy.

```text
ab ab
cd cd
ac bd
am cm
bw dw
uv uv
mu mv wu wv
```

Each vertex has degree four. For sets of size one to four, the maximum internal edge counts are `0,2,4,6`.
Thus each nonconstant cut has four or more edges. Each of the first six groups has only one possible pair.

Two bits with individual frequencies `2/3` and parity frequency `2/3` cannot both be zero with positive probability.
In fact the sum of the bits and their parity is two unless the two bits are zero.
The prescribed mean of this sum is two.

Even degree at `a` makes the parity of `ac,am` equal the parity of the two copies of `ab`.
At `c` the parity of `ac,cm` equals that of the two copies of `cd`.
Thus, if the row omits `ac`, it must include `am,cm` with probability one.
This event has probability `1/3`.

The pair `ac,bd` forces the use of `bd` on this event.
Each parallel pair at `ab` and `cd` has odd parity.
Even degree at `b,d` forces the absence of `bw,dw`.
This contradicts the pair condition in the fifth group.
The contradiction is independent of the last group. It applies to this sequence of merges.

### The price of an edge cover can be too high

The [edge cover bound](Complementary.md#one-bound-from-the-total-price-of-an-edge-cover) pays for connection and parity in two estimates.
It gives `W/2 + C` for total edge price `W` and edge cover price `C`.

Use the complete graph on five vertices. Give one edge price one and all other edges price two.
Each cut with two or more vertices on each side has six edges.
The ten prices sum to 19. An edge cover needs three or more edges and costs five or more.
Use the cheapest edge and a path through the other three vertices to attain five.

The bound is `29/2`, above `38/3`. A tour through the cheapest edge costs nine.
Thus this sum can be more than the budget with a minimum edge cover.
The [matching proof](ManyPairs/RateTours.lean) applies to this example.

### Why a pair of low frequencies needs a cut bound

The [parity test](ManyPairs/ParityRates.lean) alone gives no separation of two low edges.
Take two vertices and two parallel edges of frequency `1/3` each.
Each frequency equals half the total on the only cut. Each even set has zero or two edges.
The two edges must occur together in one third of the rows.

The [second split](ManyPairs/LowSplit.lean) uses a stronger hypothesis.
Each nonconstant cut before this split has total frequency `4/3` or more.
The two-edge example has only `2/3`.

### Why a cheap component cannot always stay connected internally

The [one-price proof](ManyPairs/Contraction.lean) contracts edges of price zero.
For two positive prices, a rule that connects each cheaper component with its own edges can cost more than the budget.
The obstruction concerns walks on the support before shortcuts.

Use cities `0,…,13`. The tree below has price 11 on each edge and spans cities `0,…,8`.

```text
0-1  1-2  0-3  0-4  1-5  2-6  2-8  7-8
```

Add these edges of price 12.

- Connect `9` to `0,1,2,8`.
- Connect each `i ∈ {3,4,5,6}` to the three cities in `{10,11,12,13} ∖ {i+7}`.
- Connect `7` to `10,11,12`. Connect `8` to `13`.

Give all other pairs of different cities price 22. This is a positive metric.
The support graph of the 28 listed edges is simple and quartic.
For the finite cut check, use all subsets of `0,…,12` of size two to twelve.
Count edges with one end in the subset. This gives one representative for each cut with two or more cities on each side.

| Cut size | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Count | 34 | 188 | 728 | 1824 | 2532 | 1909 | 776 | 154 | 26 | 6 |

The half weight on each support edge gives a subtour point of cost `164`.
The budget is `656/3`.
The five exterior vertices `9,…,13` are independent. A connected even spanning walk requires ten or more copies of edges of price 12.
Internal connectivity requires all eight tree edges.

If the walk uses nine or more tree copies, its cost is `219` or more.
With only eight, the tree gives degree three at `0,1,2`.
Each of these cities requires a link to `9`.
Then `9` has degree four or more. This gives twelve or more edges of price 12.

A walk attains the lower bound of `219`. Use the tree, a second copy of `2-6`, and these edges.

```text
0-9  1-9  3-12  4-12  5-10  7-10  3-11  3-11  4-13  4-13
```

Without the internal connectivity rule, the cycle below costs `164`.
It uses four tree edges and ten edges of price 12.

```text
0 1 2 6 10 4 12 3 13 5 11 7 8 9 0
```

These are direct arguments and finite checks outside Lean. The four-thirds bound is consistent with each example.

### When no search balances the edge prices

This written argument concerns the [edge frequencies from depth-first search](Complementary.md#tours-from-one-search-on-each-atom).
It tests the mean cost of the walks before shortcuts. The walk cost attains the formula before the shortcut step.

Take ten copies of `K₃,₃` in a ring. Give the vertices on each side the labels `0,1,2`.
Connect each right side to the next left side by three links between equal labels.
Give the 30 links cost 100 and the 90 internal edges cost one.
Shortest-path distances give a positive metric with these edge costs.
A path between different blocks needs one or more links.

**Cuts.** The graph is simple, bipartite and quartic.
A cut that splits two or more blocks has six or more internal edges across it.
A nonconstant cut of full blocks has two or more changes and thus six or more links.
If the cut splits only one block, that block contributes three or more internal edges.

If full blocks occur on each side, three links cross along the path of full blocks.
If all full blocks lie on one side, the other shore lies in one block.
With `x` left vertices and `y` right vertices, its cut has size `4(x+y)−2xy`, six or more when `x+y ≥ 2`.

**The necessary counts.** Let `s` count links in one-edge groups and `c` count links in the set of selected back edges.
The links are a matching. Thus each group has at most one link.

Select an internal edge when possible.
These choices connect all ten blocks. Thus `s ≥ 9`.

A price bound of four thirds requires

```text
2w(S) − w(D) = 99(2s−c) − 2 ≤ 0.
```

Thus `c ≥ 2s ≥ 18`. Let `p` count links of the tree.
The tree omits all `c` selected links. Thus `p ≤ 12`.

The internal tree edges give a forest of `p+1` components. Each of ten blocks needs a component.
Thus at most three blocks contain more than one component.

**The search tree.** On each side of one block, at most one vertex other than the root can be the ancestor endpoint of a selected link.
Such a vertex has three edges to descendants. The search visits only one neighbor before it. This neighbor is its parent on the opposite side of the block.

Two such vertices would have the same parent. This is the first of the three neighbors on the opposite side.
At the first of these vertices, the other vertex is reachable through two unvisited neighbors.
The other vertex must then be a descendant. This contradicts the fact that the vertices have the same parent.

If the tree connects each of two adjacent blocks internally, their two subtrees are disjoint.
In an undirected depth-first search, the endpoints of each edge are comparable in the tree.
Contraction of the two subtrees keeps the ancestor relation.
Thus all links between these blocks have the same direction from ancestor to descendant.
Thus at most one selected link joins these blocks, with one possible exception for the root in the full graph.

At most six interfaces touch blocks with more than one component.
Each such interface permits at most two selected links, one from each side, with the same root exception.
Consequently `c ≤ 10 + 6 + 1 = 17`, a contradiction.

**Scope.** Each actual depth-first search fails this price test, as does each mixture of these searches.
A tour can use the path `L₀ R₁ L₁ R₂ L₂ R₀` in each block and the ten links of label zero.
Its cost is 1,050 against a half-point cost of 1,545.
Different frequencies, savings from shortcuts and a proof for vertex prices remain possible.

### A positive reserve can fail at a prescribed pair

Use the [interior charge inequality](Prescribed/Charge.lean) with arbitrary nonnegative internal prices.
Let `r` be the root of a simple quartic atom. Let `u` be a neighbor of `r`.
Set the prices of the three internal edges at `u` to one. Set all other prices and all vertex prices to zero.

Prescribe a pair at `r` that omits `ru`. The root charge is zero.

After root deletion the walk must include `u`. Its degree there is even.
Thus the walk costs two or more. The inequality for a reserve `b` gives `6 + b ≤ 6`.
No positive reserve works for this vector. Zero reserve remains possible.

### A vertex sequence with one source and one sink

Use the [ring of ten blocks](ProofAttempts.md#when-no-search-balances-the-edge-prices).
Give each vertex a different rank. Each interior vertex must have neighbors of higher and lower rank.
Each edge points from lower to higher rank. Apply the rule at the tail.

- With one or two outgoing edges, mark all of them high.
- With three outgoing edges, mark one high. The unique incoming edge must be high.
- Mark two edges high at the source. All other edges are low.

Give a sole outgoing edge score `+2`, a low edge score `−1` and the other edges score zero.
The rule uses frequency `2/3` for high edges and `1/3` for low edges.
On each omission of a sole outgoing edge, add two copies.
Thus the weighted score equals three times the expected cost minus two times the total price.
The total unweighted score is `−2`. The counts of vertices with one and three outgoing edges agree.

In each block without the source, the first vertex needs a high incoming link.
In each block without the sink, the last vertex needs a high outgoing link.
These two lists have nine entries each. Let `d` count links in their intersection.

For a link in the intersection, the last vertex of one block precedes the first vertex of the next block.
All three links at that interface point forward.
Thus each interface supplies at most one link to the intersection. At most one leaves the source block.

At each other such interface, suppose the two remaining links are low.
Their tails each have three neighbors of higher rank and one internal neighbor of lower rank.
That internal neighbor is the same vertex, the first on the opposite side of the block.
Its third internal neighbor is the tail of the link in the intersection, last in the block.

Thus all three internal neighbors have higher rank.
The vertex can supply only one high outgoing edge. Each of the two tails needs a high incoming edge, a contradiction.

Thus `d−1` or more interfaces have one more high link that the two lists omit.

There are `18−d+d−1 = 17` or more high links and at most 13 low links.
The link score is `2 × 9 − 13 = 5` or more. The weighted score is `99 × 5 − 2 = 493` or more.
Thus mixtures of these orientations and their admissible reversals also fail.
The [split before the search](Complementary.md#arbitrary-prices-on-a-perfect-matching) prevents the conflict.

### Two directions can force four edges at the last vertex

Give each vertex a different rank. Each vertex below the maximum must use an edge to a neighbor of higher rank.
This rule gives connectivity. For some sequences, all mixtures of the two directions cost more than the budget.

Use the graph on the sixteen binary vectors of length four. Adjacent vertices differ in one coordinate.
Give price one to the two constant vectors, zero to the others.
The price of an edge is the sum of its endpoint prices.
Sort by the number of ones, with arbitrary ties.

All four neighbors of the last vertex have it as their only neighbor of higher rank.
Thus the last vertex has degree four or more. An even spanning walk also needs degree two or more at the first vertex.
The opposite direction exchanges their roles.
Each mixture has price six or more. The half-edge point has price four, with budget `16/3`.

The graph is a quartic atom. Split the cube into two cubes of dimension three with a matching between them.
Each smaller cube has minimum cut three. This follows by a split into two squares with a matching.
A cut that splits the two smaller cubes has six or more edges.

If the cut splits only one smaller cube, use the side in that cube.
A side of size two has six or more cut edges by simplicity.
A larger side has three or more internal cut edges and three or more matching edges.
The cut between the cubes has size eight.

This argument tests only the two specified sequences. A Hamiltonian cycle has price four.
To construct one, join cycles in opposite faces along matching edges, with squares as the base.

### Two links can cost too much on a two-edge cut

This graph proof tests an extension of the [matching price theorem](Complementary.md#arbitrary-prices-on-a-perfect-matching).
Write `C` for the cubic graph and `M` for the perfect matching.
The proposed rule retains two or more links of `M` on each two-edge cut of `C`.
The price of the retained links must be at most half the total link price.
The prices here measure the increase above the base price.

**Six diamonds.** Block `i` has vertices `4i,…,4i+3`.
In each block use a complete graph without the edge between its left and right terminals.
The local terminal pairs, in block sequence from zero, are

```
(0,1) (2,3) (0,3) (2,3) (2,3) (2,1)
```

Connect each right terminal to the next left terminal, with indices modulo six.
These edges and the block edges give `C`.
Use these twelve links, with indices from zero.

```
(17,4) (16,13) (15,19) (0,9) (2,14) (11,5)
(18,23) (20,1) (8,12) (3,22) (21,7) (6,10)
```

**Cut sizes.** The graph is simple and quartic.
After contraction of each block the graph has degree six.
The links of price two have indices `0,3,4,6,8,10`.
They give two triangles on the block sets `{0,2,3}` and `{1,4,5}`.
The links of price one give two copies of each pair `05,12,34`.

On two blocks there are at most three internal edges.
On three blocks there are at most six. The ring contributes at most two.
With a doubled pair there is at most one triangle edge, since the pair connects different triangles.
Without a doubled pair there are at most three triangle edges.
Thus each nontrivial cut of the quotient has six or more edges.

Let a nontrivial cut have at most four edges in the full graph.
Each split block contributes two or more internal cut edges.
With two split blocks, each must isolate one terminal internally. No external edge crosses.
Move each such terminal to the side of its block. This changes at most four external edges.

With one split block, move its smaller part to the other side.
A single vertex changes at most two external edges.
For two vertices, three or more internal edges cross. At most one external edge crosses before the move.
The move changes at most four external edges.

After these moves the quotient cut has at most five edges. Thus all blocks are on one side after the moves.
The initial smaller shore has at most two vertices.
Two vertices have cut size six or more in a simple quartic graph.
Thus each cut with two or more vertices on each side has six or more edges.
Thus this graph is an atom.

**Price bound.** Use the six single blocks and the three doubled pairs of blocks as shores.
Each has two cut edges in `C`. For each doubled pair `uv`, let `k` count the retained links between its two blocks.
Let `d(u)` and `d(v)` count the retained triangle links at the blocks.
The proposed rule gives

```
d(u) + k ≥ 2,    d(v) + k ≥ 2,    d(u) + d(v) ≥ 2.
```

The contribution `d(u) + d(v) + k` has lower bounds `4,3,4` for `k = 0,1,2`.
These contributions sum to the price. A price of nine forces `k = 1` on each pair and degree one on each triangle.
An odd triangle has no perfect matching. Thus the price is ten or more, above half of 18.

**Scope.** The [retained graph test](ManyPairs/MatchingPrices.lean) permits a single link on a two-edge cut of `C` if the three edges have six distinct endpoints.
For example, retain links `0,1,3,7` of total price six.
Each two-edge cut of `C` separates consecutive blocks. A split block would isolate a terminal and add a ring edge to the cut.
The counts for intervals of lengths one, two and three, by first block, are

```
2 1 1 1 2 1
3 2 2 1 3 1
2 3 2 2 3 2
```

In each entry of one, the link has no endpoint among the four endpoints of the two ring edges.
A three-edge cut of `C` with exactly two edges at one vertex cannot give a violation.
If no link crosses, a change of side at that vertex gives a two-edge cut of `C`.
It has no link or a single link at that vertex, a contradiction.

The graph also splits into two Hamiltonian cycles. Thus the obstruction concerns only the proposed rule.

```
0 3 2 1 6 5 4 7 8 9 10 11 14 13 12 15 18 17 16 19 22 20 23 21 0
0 2 14 12 8 10 6 4 17 19 15 13 16 18 23 22 3 1 20 21 7 5 11 9 0
```

### The retained graph test can also fail

Keep the [six diamonds](ProofAttempts.md#two-links-can-cost-too-much-on-a-two-edge-cut) and the same twelve links in the same sequence.
Change the terminal pairs and the link price increases as follows.

```
(3,0) (0,1) (2,0) (2,3) (0,2) (1,0)
3 1 1 4 4 2 2 2 2 2 4 2
```

No link is a ring edge. The cut proof above applies because the block quotient is the same.

For a positive metric, give the edges of `C` price four.
Add each increase to four for the link price.
Give each other pair of distinct vertices price eight.
Each distance between distinct vertices is between four and eight. Thus the triangle inequalities hold.

**Claim.** The cut conditions of [`retained_walk`](ManyPairs/MatchingPrices.lean) need retained links of total increase 15 or more.
The price condition permits only `29/2`.

Use the six single blocks and the three pairs `05,12,34` as shores.
Each has two ring edges in its cut.
A cut with no retained link violates the two-edge condition.
If the only retained link meets a ring edge at a vertex, the other ring edge violates the three-edge condition.

The table gives the links in each cut.
A link with an asterisk touches none of the four endpoints of the two ring edges.
Thus a row needs two retained links or one with an asterisk.

```
0    3  4* 7  9
1    0  5 10* 11
2    3* 5  8 11
3    1  2  4  8
4    0* 1  2  6
5    6  7  9 10
05   3  4* 6 10
12   0  3  8 10*
34   0* 4  6  8
```

**Count.** Select the triangle links by six bits. A one retains the link.
The row bits give the choices for `3,4,8`. The column bits give the choices for `0,6,10`.

Use the binary sequence from `000` to `111` on each axis.
A dash shows a failure on one of the last three cuts.

For a single block, give each selected triangle link one unit. Give it two units if it has an asterisk.
The deficit is two minus this count, with a minimum of zero.
For each doubled pair, the larger of its two deficits gives the necessary number of links between its blocks.

These links cost two each for `05,12` and one each for `34`.
Add their costs to the selected triangle costs. This gives these lower bounds.

```
 -  -  -  -  -  -  - 19
 -  -  - 15  -  -  - 18
 -  -  - 15  - 18  - 18
 - 16  - 15 15 17 15 17
 -  -  -  -  - 15 15 17
 -  - 15 15  - 16 16 18
 -  -  - 15 18 18 18 18
20 18 19 17 19 19 19 19
```

The links `0,1,2,3,5,6,7` attain 15. Each two-edge cut of `C` has two or more of these links.
To check this, use the intervals of one to three blocks and their complements.
The vertex flip above then gives the three-edge condition.

**Limit.** This argument rules out the cut conditions with the stated price allowance.
The edges of `C` alone give a Hamiltonian cycle through the blocks.
Thus the tour bound holds on this graph. This count is a written proof.

### Why exact edge counts can prevent a rank bound

[The pair theorem](Complementary.md#edge-frequencies-and-one-pair-at-each-vertex) permits a frequency of two thirds for all edges and all selected pairs.
This is a written argument. Set the terminal set to `∅`. A row gives its edges the color red and all other edges the color blue.
This argument on the **full graph** applies before deletion of the root.

Each vertex has red degree two or four. Its mean red degree is `8/3`.
Thus each vertex has probability `1/3` of red degree four.
It is then an isolated blue component. All other blue components are cycles.

Let `Z` count isolated blue vertices. Let `A` be the event that all edges are red.
For the partition into `n` singletons, the sum of the two component counts minus two satisfies

```text
c(red) + c(blue) − 2 ≥ Z − 1_A.
```

The mean of `Z` is `n/3`.
The [rank bound](PairFold.lean) would give a mean of at most `(n−1)/3` on the left.
Thus `Pr(A) ≥ 1/3`. At each vertex, red degree four has probability only `1/3`.
All inequalities must be equalities.

In each row of positive mass with a blue edge, each color must then be a Hamiltonian cycle.
Each selected pair must have different colors in all these rows to get its frequency of two thirds.

**Failure on five vertices.** In `K₅`, mark the two triangle edges at each vertex of one triangle.
Select arbitrary pairs elsewhere. Two of the three triangle edges have the same color.
Thus the law with all frequencies two thirds fails the rank bound for these marks.

The marked problem leaves the individual edge frequencies free.
A direct tour construction can use one color and more edges.

### A limit on fixed patterns for two long paths

The [atom bound](Complementary.md#all-eight-even-patterns-at-a-root) permits all eight even patterns at a specified root.
Two doubled paths can prevent this freedom.
It is a mathematical argument without a Lean proof.

Start with `K₅` on `r,x,y,a,b`. Replace each of `y,a` with a path of `L ≥ 7` segments.
Each segment has two parallel edges. At each path, put the root edge and the edge `ya` at the same end.
Put the edges to `x,b` at the other end.

Each substitution keeps degree four and the cut bound of four.
For one split, the two new vertices have a double edge between them.
A cut that separates these vertices uses the two new edges.
If one side is a singleton, the cut has size four.

For each other cut of this type, contract the pair to one side.
The resulting cut has two nonempty sides and size four or more.
Contraction can add at most two edges apart from the double edge that it removes.
Thus the cut before contraction has size four or more.

In a connected even spanning walk, the total number of copies on each segment of a path has the same parity.
The path is **odd** if this total is odd. An odd path needs `L` or more copies.
An even path needs `2(L−1)` or more copies. Two segments with no copies would isolate the vertices between them.

Let the root edges `ry` and `ra` have different parities.
At the first end of each path, add the root bit and the bit on `ya` modulo two to get the path parity.
Thus one path is odd and one is even. The two paths need `3L−2` or more copies.
Their combined allowance at two thirds for each edge is `8L/3`.
For `L = 7`, this gives `19 > 56/3`.

Let `s` be the probability of different root bits.
The mean cost is `2L + (L−2)s` or more.
Thus the allowance gives `s ≤ 2L/(3L−6)`, which tends to two thirds.

This excludes an independent response to each specified pair for arbitrary path prices.
A joint choice of the root pattern and the walks can change `s`.
The example gives no violation of the four-thirds tour bound.

### Why a fixed split can cost too much after root deletion

Consider connected even edge sets in a shore.
Each edge has at most one copy. The calculation uses a finite enumeration without Lean.

Use the vertices `u,v,x,y,a,b,c` and the edges below.

```text
1   2   3   4   5   6   7   8   9   10  11  12
ua  ab  bu  uv  ac  ax  bc  by  vx  xy  yc  cv
```

Add a root adjacent to `u,v,x,y`. This gives a simple quartic graph.
For each side size from one to four, the minimum cut sizes are `4,6,6,6`.
Complements give the other sizes. Delete the root.

Split each of `a,b,c` into two pairs with a connector.
Use a perfect matching in the cubic graph.
Delete its initial edges from the shore to get the red graph.
The red degree is two at each contact and two or four elsewhere.

| Vertex | First split | Second split |
| --- | --- | --- |
| a | (1,5), (2,6) | (1,2), (5,6) |
| b | (2,7), (3,8) | (2,7), (3,8) |
| c | (5,11), (7,12) | (5,12), (7,11) |

**First split.** The split graph is the Petersen graph.
Give edges four through eight price one and the rest price zero.
Test all `4096` deletion sets.
Keep a set if each remaining degree is positive and even and each pair keeps one or two edges.

These tests describe the perfect matchings. Use a connector in the matching if all four initial edges at that vertex remain.

| Connected red graph | Deleted edges of price one | Count |
| --- | ---: | ---: |
| Yes | 1 | 4 |
| No | 1 | 1 |
| No | 5 | 1 |

Thus each connected choice costs four. The budget is `10/3`.
The five edges of price one make a cut. Their removal disconnects the shore.

**Second split.** Delete one of the six sets below with equal probabilities.

```text
4 10            2 4 6 8          1 6 11 12
2 3 5 9 11      3 7 10 12        1 5 7 8 9
```

Each set satisfies the same tests. Each red graph is connected. Each initial edge occurs in two deletion sets.
The mean cost is two thirds of the total for all prices.
Thus a change of pairs restores the bound on this shore.

### Why three marks can require positive correlation

**Written proof.** The [two-mark result](UniformRank/TwoMarkPrice.lean) has a sharp limit.
Use the seven-vertex graph and the root law in the [square example](ProofAttempts.md#a-marked-square-forces-positive-correlation).
Keep the marks at `1,2,5`. Remove the mark at `3`.

The mean number of unequal pairs on the square is at most `4 − 2/3 = 10/3`.
Three marked pairs contribute `3(2/3) = 2`. The three other pairs contribute at most `4/3` in total.

Thus one of these three pairs has unequal colors with probability at most `4/9`.
Its mean sign product satisfies `1 − 2p ≥ 1 − 2(4/9) = 1/9`, where `p` is its separation probability.
The two edges are interior edges.
If the unmarked pair at `3` has separation probability `1/2`, one opposite pair has mean sign product `≥ 1/6`.

**Sharpness.** This law gives `1/9`. The four states at unmarked vertices can have different masses.
Use these nine rows with equal mass. Each row shows the red edges.

```
03 06 14 16 24 25 35
03 06 14 15 23 24 25 26
03 06 13 16 23 24 25 26 35 46
03 05 15 16 23 24 46
03 05 14 15 25 26 35 46
03 05 13 16 25 26
03 04 15 16 24 26 35
03 04 14 16 23 26
03 04 13 14 15 16 23 26 35
```

All degrees in red are even. Each root split occurs three times.
Each of the three marked pairs has different colors in six rows. No incident pair exceeds six.
Of the 45 interior edge pairs, 31 have different colors in four rows. The other 14 have different colors in six.

**Finite check.** Delete the root. For each of the 203 partitions of the six other vertices, contract its parts.
Count the components of each color in each row. Subtract two from their sum. Add the nine deficits for the same partition.

For `m = 1,…,6` parts, the maxima in order are `0,2,4,6,7,9`. Each is at most `3(m−1)`.

Thus these rows meet the rank bound. The sign condition excludes this law.

### Local rules that fail at a boundary

| Method | Evidence and reason | What survives |
| --- | --- | --- |
| Use each admissible parent distribution at the children. | [Three bits](DegreeCuts.md#the-obstruction) have at most two unequal pairs. Two child demands of `2/3` leave at most `2/3` for the root pair. A permitted parent can demand probability one. | A smaller triangle of boundary laws is sufficient for the proved blocks. |
| Connect the two colors through one terminal. | On the [prism line graph](Complementary.md#a-free-choice-of-one-terminal-can-fail), the mean number of monochrome stars must be `8/3` or more. The proposed law permits `7/3`. | The exact terminal test can use more vertices. |
| Allow only two exceptional vertices in connected colorings. | An [18-vertex atom](Complementary.md#two-exceptions-do-not-suffice-for-connected-colors) forces a third exception with positive probability for this law. | The connected-color test permits more exceptions. |
| Test only cuts into two parts. | A [larger partition](Complementary.md#limits-of-the-two-connectivity-tests) can fail for the same colors. Separate cut tests do not control the joint number of components. | The [full rank inequality](Complementary.md#a-rank-bound-without-an-order) suffices. |

### A switch on a simple cycle of the incidence graph can miss an improvement

**Written example.** Start with two factors of degree two, one red and one blue.
Make a node for each cycle and an incidence edge for each vertex of the quartic graph.
On a simple cycle of this incidence graph, select one of the two arcs between the two contacts at each node.
Exchange colors on these arcs. The degrees stay even, but a vertex can become monochrome.

Use three red rings of length 18. Number positions from 0 through 17.
Use these five blue triangles in each ring.

```
(1,3,5)  (7,9,11)  (13,15,17)  (2,8,14)  (4,10,16)
```

At each of positions 0, 6 and 12, connect the three rings by a blue triangle.
The graph is simple and quartic. The sum of component counts starts at 21.

The minimum cut with two or more vertices on each side has size six.
Here is a finite check of that statement. For each of the `2¹⁸` subsets of a single ring, record its size and three contact bits.

For each record, minimize the boundary count on the ring plus two for each split internal triangle.
Sum three such minima and add two for each mixed contact column.
For total sizes 2 through 52, the minimum is six.
The records suffice because each contribution between rings depends only on the contact bits.

**No strict decrease.** Each internal triangle has only one neighbor in the incidence graph.
A cycle through it has length two. Each color has a closed walk through the two contacts.

Each other component that joins that walk contains an interior vertex of the opposite arc.
That vertex loses its initial color and becomes isolated in it. Thus the sum cannot decrease.

A longer simple cycle uses `j = 2` or `3` rings and the same number of contact triangles.
On each selected ring a short arc isolates five red vertices and does not touch two of the internal blue triangles.
A long arc isolates ten red vertices and does not touch one of the internal blue triangles.
Each unselected ring retains its five internal blue triangles. Each color has one or more components through the contacts in addition to these counts.
Thus `7j + 5(3−j) + 2 ≥ 21` is a lower bound for the sum.

**Two Hamiltonian cycles.** Use this path on the first ring.

```
0,1,3,2,8,7,9,10,11,12,13,14,15,17,16,4,5,6
```

Add 6 modulo 18 on the second ring and 12 on the third.
Connect each path to the next at the contact position that they share. Include the last pair.
This gives a Hamiltonian cycle. On the first ring the remaining internal edges give this path

```
0,17,13,15,16,10,4,3,5,1,2,14,8,9,11,7,6
```

and an isolated vertex at 12. The other two rings use the same shifts as before.
Each remaining pair of contact edges joins two paths through an isolated vertex.
Thus the complement is also Hamiltonian. Thus a rule that requires a strict decrease at each simple switch fails.

## Colors and Euler circuits

An atom here is a simple quartic graph with six or more edges across each cut with two or more vertices on each side.
The [two price inequalities](Complementary.md#the-two-price-inequalities) on atoms suffice for the half-integral bound.
A counterexample to a proposed construction can satisfy the inequalities.

| Method | Why it stops | Scope of the evidence |
| --- | --- | --- |
| Use three fixed walks on two copies of the edges. | On the [bipartite Petersen construction](BipartiteWalks.md), the required perfect matching counts are impossible for three walks. Six walks work on four copies. | Lean. The denominator matters. |
| Use three even colorings to meet all marks. | The [Petersen line graph](Complementary.md#three-even-colorings-can-fail-on-a-simple-graph) can require six or more. The [line graph construction](Complementary.md#prices-on-cubic-line-graphs) applies to it. | The sample bound fails. The price conclusion survives. |
| Remove the marks and allow five weighted colorings. | [Simple bipartite graphs](Complementary.md#five-colorings-can-fail-without-prescribed-pairs) can require six or more for the repair test. | A bound for all graphs cannot follow from five samples alone. |
| Select the smallest connected overlap for a prescribed first factor. | [Three boundary paths](Complementary.md#three-boundary-paths) force one more choice. The example permits a larger overlap. | The choice rule fails even with a fixed first factor. |
| Use matrix rank, column counts and total unimodularity alone. | [Bipartite incidence matrices](Complementary.md#why-the-cycle-space-matters) satisfy the size bounds. The ratio in the price formula tends to `3/2`. | Lean. These examples use the cut space. The TSP formula uses the cycle space. |

### A different obstruction can appear at each basis

**Method.** Fix two directions of failure in the [Euler equations](Complementary.md#a-binary-system-on-one-euler-circuit).
Change the basis to exclude the two directions, then infer that the equations have a solution.

[Binary duality](TurnAlternative.lean) identifies an obstruction for a fixed basis.
[The change of basis](TurnEscape.lean) avoids the span of any two fixed directions modulo constants when the two specified vertices are adjacent.
The basis can depend on those directions. A different direction can obstruct that basis.
This leaves existence on bipartite atoms open.

### A binary matrix that does not come from a chord diagram

**Method.** Keep only symmetry, odd off-diagonal row sums and the lower bound of four on combined support.
Use this binary matrix `B`. The rows are integers. Column 0 is the least significant bit.

```text
26  99  224  169  209  46  86  156
```

**Exact check.** For nonzero binary columns `x`, the number `|supp(x) ∪ supp(Bx)|` is 4, 6 or 8.
The respective counts are 42, 168 and 45.
For each of the 256 binary diagonal matrices `D`, set `A = I + DB`.
Exactly 104 choices give an invertible `A`.

For each such choice, set `M = BA⁻¹`. Take `N` to be the nonzero positions of column 0 of `M`, except 0 itself.
Test each odd subset of `N ∖ {2}`. Its indicator `s` must satisfy `(Ms)ᵢ = 1` at each `i` outside `N`.
All 104 choices fail.

**Lean proof.** [The cube certificate](EulerCube.lean) gives a collision or an inverse with an obstruction for each of the 256 masks.
For a permitted change, injectivity identifies each inverse column with the checked column.

The obstruction selects an odd number of equations. Their sum is zero on each permitted variable.
The right sides sum to one. Thus no choice of inverse columns and switch variables solves the system.

**Scope.** The off-diagonal graph of `B` is the cube.
It cannot be the interlacement graph of chords in a circle.
Chord 0 would cross the three mutually disjoint chords 1, 3 and 4.
Their orders on the two arcs of chord 0 would have to be reverses.

A chord that avoids 0 can meet only a consecutive interval of the three in this order.
Chords 5, 6 and 7 avoid 0 but require the three different pairs `13,14,34`.
Only two pairs are consecutive. The matrix test discards this geometric information.

**Correction to a search on `K₄,₄`.** An initial search reversed the order of the two exits at each changed vertex.
For a mixed marked pair, this can select a transition that is not permitted.
The search also missed a permitted transition that reverses a segment of the circuit.
The corrected test rejected that proposed counterexample. The existence question on bipartite atoms remains open.

## One repair and one prescribed comparison

The [cycle count](Complementary.md#one-repair-from-a-count-of-cycle-pairs) permits an arbitrary repair edge and a local comparison together.
The conclusion is false for some atoms.

Use the complete bipartite graph with parts `{r,a,b}` and `{p,q,s,t}`. Add `pq` and `st`.
This simple quartic graph is an atom. A smaller side of size two contains at most one edge.
A smaller side of size three contains at most three edges. Each case gives six or more cut edges.

Make all root edges blue. Use `ap` as the only repair edge after deletion of `r`.
Require `ap` and `aq` to have the same color.

* Parity at `a` gives the same color on `as` and `at`.
* Parity at `p,q` gives the same color on `bp` and `bq`. The same argument applies to `bs,bt`.
* If `qa` and `qb` have the same color, parity gives that color to `pq` too.
  The other color misses `q`, even with the repair. The same argument applies at `t`.

Thus each pair `{p,q}` and `{s,t}` must use one color for `a` and the other for `b`.
The color of `ap` cannot connect `a` to `b`. The repair adds no new edge to that color.

Without the comparison, use the red cycle `a,q,b,s,t,a` and give all other edges blue.
The edge `ap` attaches `p` to red. Blue connects all six vertices.
This direct argument only excludes the rule with a prescribed comparison.

## Why an arbitrary correction can fail

The [connected join construction](Complementary.md#a-connected-join-for-each-exterior-walk) can use each correction `J` of the interior degree parities if the residue is two.
The same rule fails on some atoms without the residue hypothesis.
This is a graph argument. The [Petersen cycle obstruction](CorePetersen.lean) has a Lean proof.

Use a simple cubic graph `Q` with vertex connectivity three and no Hamiltonian cycle, for example the Petersen graph.
Let `G` be its line graph. The vertices of `G` are the edges of `Q`.
Each vertex of `Q` gives one triangle in `G`. These triangles partition the edges of `G`.

**The cut bound.** The graph `G` is simple and quartic.
Color the edges of `Q` red and blue, with two or more edges of each color.
Each vertex with two colors contributes two cut edges in `G`.

If at most two vertices had two colors, each color would have a monochrome vertex.
Without a red vertex, for example, all red edges would connect those two vertices.
Removal of the vertices with two colors would disconnect the two monochrome sets. Thus the cut has six or more edges.

**The correction.** Delete a vertex `r` from `G` to get `H`.
Each triangle at `r` retains one edge. The two edges `a,b` are disjoint.
Use one more copy of each for `J`.

The multigraph `H + J` is quartic. Prescribe the empty odd set.
Two connected even spanning parts would each have degree two at each vertex. Thus each part would be a Hamiltonian cycle.

A Hamiltonian cycle cannot use two parallel copies. Each cycle must use one copy of `a` and one of `b`.
In the first cycle replace `a` by the two edges through `r`. In the second, replace `b` in the same way.
This gives a partition of `G` into two Hamiltonian cycles.

This contradicts [Kotzig’s theorem, as stated by Bryant et al.](https://arxiv.org/pdf/2012.00988#page=1).
The necessary direction has a short proof.

Each cycle must use one or two edges of each triangle. All three edges give a cycle on only three vertices.
If a cycle uses two edges of a triangle, the edges are adjacent on the cycle.
Thus the first cycle visits the triangles in a cyclic sequence, each in one interval.

Two successive triangles share a vertex of `G`. Thus the two vertices in `Q` are adjacent.
This gives a Hamiltonian cycle in `Q`, a contradiction.

The argument excludes one correction for one prescribed parity set.
A distribution that selects its corrections to fit the prescribed parities remains possible.

### Why cut bounds can fail to pay for a join

Delete one vertex of the octahedron. The interior is a wheel with hub `h` and rim `12341`.
Give equal mass to each ordered partition of its eight edges into spanning trees `T,U`.
Each nonempty cut has three or more edges.
Thus [the rounded count](CutExchange.lean) of `T` has mean at most two thirds of the cut size.

Give each edge price one. Let `J(T)` be an edge set of minimum price with the same odd vertices as `T`.
The table is a graph argument.

| Spokes in the first tree | Ordered partitions | Price of J(T) | Price of J(U) |
|---|---:|---:|---:|
| One | 8 | 1 | 2 |
| Three | 8 | 2 | 1 |
| Two at adjacent rim vertices | 8 | 1 | 1 |
| Two at opposite rim vertices | 4 | 2 | 2 |

With one spoke, the omitted rim edge must touch its rim vertex for the complement to connect.
This gives eight paths with adjacent ends. The complement has four odd vertices that two edges can pair.
Interchange the trees for the second row.

With spokes at 1 and 2, the first tree must omit 12 and include 34.
Each choice of a second rim edge gives two paths with adjacent ends.
With spokes at 1 and 3, the two rim edges must be opposite, or one tree has a cycle.
Each path then has opposite ends. Rotation gives the counts in the table.

The mean correction price is `40/28 = 10/7`. Thus the mean price of the connected even graph is
`4 + 10/7 = 38/7 > 16/3`. No choice of corrections for this distribution meets the interior edge budget.

A different law works. Give equal mass to the twelve partitions in the last two rows.
In the third row add the rim edge between the ends of the first path.
In the last row use the two spokes to the path ends as the correction.

The first tree has mean load `1/2` per edge by symmetry between the trees.
The corrections use eight spokes and eight rim edges in total. By rotation each edge has extra load `1/6`.

The example tests the interior with no exterior edges. It does not test corrections in the full octahedron.

### Why equal mass on tree partitions can cost too much

The [tree law](Complementary.md#one-tree-law-for-all-cuts) meets the rounded bound on each cut.
**Even with an optimal parity correction, the mean price before shortcuts can be more than four thirds of the subtour value.**
This is a graph proof. The count on six vertices below also has an independent enumeration.

Use two reserved edge copies. The prices can determine their distribution.
For each reserve, give equal mass to all partitions of the other copies into two spanning trees.
Select one tree `T` after the partition. Add a multiset `J` of graph edges to give `T + J` even degrees.

The correction can include reserved edges. Each metric edge can expand into a shortest path at the same price.

**Graph.** Use the cubic prism on `r = 512` vertices.
It has two cycles of length 256 with corresponding vertices adjacent.

Apply three rounds of triangle replacement. Each vertex becomes a triangle with one initial edge at each corner.
Each prism vertex gives a block of `N = 27` leaves. Its hierarchy has `1 + 3 + 9 + 27 = 40` nodes.

Replace each leaf by a triangle. Each link between these leaf triangles becomes a bundle of two parallel edges.
The graph has `3Nr = 41,472` cities, each of degree four.

Triangle replacement keeps edge connectivity three.
A cut through one triangle uses two triangle edges and one or more other edges.
Indeed, deletion of a vertex from a cubic graph of edge connectivity three keeps the remaining graph connected.
Thus a cut through one leaf triangle uses its two triangle edges and a bundle.
A cut through two or more leaf triangles has four or more edges.
A cut through no leaf triangles has six or more edges.

**Metric.** Give each leaf triangle edge length two.
Each of the `L = 40r` nodes has three bundles to the exterior.
Give each bundle copy length 27 times the number of node boundaries it crosses.
Use shortest path distances.

No edge has a shorter route. The boundary charges give a lower bound on each path between the ends of a bundle.
All edges have length two or more.

Give each edge copy weight one half in `x`. Then `c·x = 3Nr + 81L`.
Follow one row of the prism in order and return along the other row.
Extend that cycle through each triangle by a path of two edges.
It crosses each node boundary twice. This tour has price `4Nr + 54L < c·x`.

**Conditional count.** A block is free if it has no reserved copy on a leaf triangle or a bundle incident to a leaf.
This includes bundles internal to the block.
There are `r−4` or more free blocks.

Each bundle without a reserved copy has one copy in each tree.
For a free block contract these bundles in the two trees. The three exterior contacts stay distinct.

At each node with `m` leaves the local graph has `q = (3m+3)/2` vertices and `3m = 2q−3` edges.
Each forest component must meet an exterior contact. These are the only points of attachment to the rest of the graph.
The edge count gives three components in total. One forest is a tree. The other separates one contact from the other two.

The full tree and the single contact specify six states.

Give the three contacts labels 0, 1, 2.
Child `i` has the exterior contact of label `i`.
Children `i,j` share a contact with the third label.
At a leaf the single contact is the unique odd corner of each tree before contraction.
It has one edge of its bundle and zero or two edges of its triangle in each tree.

Condition on the exterior of the node and its state.
Each internal partition in that state permits the same exterior, since the connections of the contacts are the same.
Thus each has equal conditional probability. Use an independent fair order for the trees in this count.
The odd corner stays the same if the rule subsequently selects a tree from the pair.

By symmetry each child has the same number of partitions in each of its six states.
Given their states, the internal partitions of the children are independent.
For single label 0 of the parent, the table counts the triples of child states.

| Counts of single labels 0, 1, 2 for the three children | Multiplicity |
|---|---:|
| (3,0,0) | 2 |
| (1,1,1) | 4 |
| (2,1,0), (2,0,1), (0,1,2), (0,2,1) | 2 each |

To check the table, replace each child by a triangle.
Use the edge opposite its single label in its two-component forest and the remaining edges in its tree.
The full side of the parent has five edges. It has one edge at one child and two at each other child.

Test the three choices of this child and the 27 triples of labels.
Keep a choice if the full side is a tree and the other forest has exterior partition `0 | 12`.

**Correlation.** Write `uᵢ = eᵢ − (1,1,1)/3` for the centered coordinate vectors.
For parent label `i` the sum of the three child vectors has mean `(3/7)uᵢ` and mean squared norm two.
The squared norm of each vector is `2/3`. Thus the expected sum of cross terms is zero.

Let `X` count the single labels at the leaves of a node.
At height `h` the centered sum has mean `(3/7)ʰ uᵢ` and mean squared norm `2m/3`.
These identities follow by induction from a leaf.
For the second, the conditional cross terms equal the child cross terms times `(3/7)^(2h−2)`.
Their mean is zero. The three child second moments add.

For a full block, take the scalar product of the centered sum with `uᵢ`.
Cauchy–Schwarz gives

```
E[max Xᵢ] ≤ N/3 + √(2/3) √(2N/3) = 9 + 2√3 < 12.5.
```

**Cost.** Mark a bundle if its multiplicity in `T + J` is even.
At each node one or three of the three exterior bundles have marks, by parity.
Let `b` count the nodes with three marks.

In a block with one mark at each node, the marked label is the same at all leaves.
At each split the two children without an exterior mark must mark the contact they share.
For a free block this forces a triangle edge of `J` at `N − max Xᵢ` or more leaves.
At those leaves, the odd corner of `T` differs from the corner of the marked bundle.

Each node with three marks can invalidate the lower bound for at most 27 leaves.
No independence between the correction and the labels is necessary.
Let `A` count leaf triangle edges in `J`, with multiplicity. Then

```
E[A + 27b] > (r−4) · 14.5.
```

Let `B` count all crossings of the node boundaries in the walk, with multiplicity.
A marked bundle of positive load has two or more uses. An unmarked bundle has one or more.
Thus each node contributes four or more crossings, plus two for three marks, less two for each bundle of load zero.

A bundle of load zero must have a reserved copy. Each such copy is on at most eight node boundaries.
Thus `B ≥ 4L + 2b − 32`.

A tree has `3Nr−1` edges and uses at most one copy of each of the `3Nr/2` bundles.
Thus the mean price of the walk satisfies

```
E[c(T + J)] ≥ 3Nr − 2 + 2 E[A] + 27 E[B]
            > 4Nr + 108L + 2r − 982
            = (4/3) c·x + 42.
```

For the stated values the budget is `2,267,136`. The explicit tour costs `1,161,216`.
The example has parallel edges and tight cuts.
It permits other distributions on tree partitions. The question on simple atoms remains open.

### A new vertex can change the conditional probabilities

A stronger target uses only edge subsets in the [connected join](ShoreJoins.lean).
Delete an edge set `F` of prescribed odd set. Give each edge deletion probability `1/3`.
The edges that remain must connect all vertices.
A rule that reuses the conditional probabilities from a smaller graph fails on a wheel.

Start with `K₄` on `a,b,c,d`. Prescribe two odd vertices `p,q` for `F`.
The set `F` must be a path from `p` to `q`. Degree three would isolate a vertex in the complement.
With four vertices there is no space for a disjoint cycle.

Only the direct path uses `pq`. Thus it has probability `1/3`.
Each path of length three uses the edge between the other two vertices.
These two paths have equal probability because the two edges from each intermediate vertex to `p,q` have equal means.
Thus the paths of length three have probability `1/6` each. The same then holds for the paths of length two.

Replace `ab` by `av,vb` and add `vc`. Prescribe odd set `{v,d}` for deletion.
Delete one edge at `v`. Each has probability `1/3`.

Test this rule. Use the indicated path law on `K₄`. Apply the condition, discard `ab`, then add the selected edge to `F`.

| Selected edge | Path ends | Condition | Possible edges of the path after removal of `ab` |
|---|---|---|---|
| `va` | `b,d` | uses `ab` | `ad` or `ac,cd`, each with probability `1/2` |
| `vb` | `a,d` | uses `ab` | `bd` or `bc,cd`, each with probability `1/2` |
| `vc` | `c,d` | avoids `ab` | `cd` with probability `1/2`, or `ca,ad` or `cb,bd` with probability `1/4` each |

All three rows delete `cd` with probability `1/2`. The target is `1/3`.

The wheel itself has a solution. Give equal probability to the six paths
`vad, vbd, vacd, vbcd, vcad, vcbd`.
Each edge occurs two times. Each complement is connected. The last row needs different probabilities.

## A quadratic price on a tight cut

Let `K` count the sampled edges of a four-edge cut.
Suppose `K` has the law of one sure success and three independent trials with mean total count two.
The [affine estimate](AdaptivePrices.md) allows the price of this cut to depend on all edge indicators in a projection law.

Try the quadratic price `(K−2)²`.
The [Lean proof](QuadraticCut.lean) puts at least `7/9` of its mean on odd counts.
For a nonconstant count this exceeds the `2/3` allowance for a single cut.
The [equality example](AdaptivePrices.md#a-quadratic-price-fails-on-every-nonconstant-tight-cut) also gives a failure with only two edge observations.

The calculation above tests one cut. The following construction tests all shared edge capacities at once.

## Shared capacities and the fixed tree law

**Written proof.** Use the [chain of doubled horizontal edges](AdaptivePrices.md#shared-capacities-on-a-chain) with `30000` blocks.
The tree off the root maximizes entropy at half marginals. The root pair is uniform and independent.
Singletons and odd runs use the basic capacity.
Six-edge cuts at specified pairs of changes use the slack.
The expected lower bound for the join exceeds the full budget by `1013/3072`.
Each price on a four-edge cut needs at most four indicators.

The failure concerns this tree law before shortcuts.
It leaves the joint quadratic test open.
The [six-tree proof](SixTreeLaw.lean) keeps all half marginals and the uniform root pair.
It changes the dependence and gives a partition of all edge copies into joins on every cycle-cut graph.

## One prescribed path in a third of the trees

The four-edge test for [three tours](ReserveOmission.lean) can fail to give the prescribed frequency with half marginals.
On [two triangles with an alternating cycle](OnePath.md#a-six-edge-cut-that-prevents-the-prescribed-frequency), the frequency of this path is at most one quarter.
The argument uses no repair costs.
The example is a written construction. Lean proves the [general frequency inequality](PathFrequency.lean).

The [converse](ReserveTrees.lean) pays the full repair cost when the complement meets all four-edge and six-edge cuts.
The [extreme point restriction](OnePath.md#limit-at-an-extreme-point) rules out the four-edge test on a fractional extreme input.
The test still applies on [individual blocks](ReserveJoin.lean). Different prescribed pairs can use common internal edges.

## A reserve outside the repeated vertices

For [one repeated vertex](OneRepeat.md), its incident edges need no share of the reserve.
The two remaining rows can accept the required degrees there before the parity repair.

For two repeated vertices the [ordinary vertices can be disconnected](OneRepeat.md#two-repeated-vertices-can-disconnect-the-reserve).
This occurs even in a simple quartic graph with no nontrivial four-edge cut.
The same root pair admits a different first trail. The example only rules out the specified location of the reserve for the first choice.

## Cost before shortcuts

The first four rows apply to fixed constructions on edge copies.
Metric shortcuts can decrease the cost of a walk.

| Method | Why it fails | Surviving result |
| --- | --- | --- |
| Sample a uniform spanning tree, then use a minimum join of its odd vertices. | On the [ring of pairs](TreeJoins.md#a-ring-of-pairs), the mean edge load exceeds `2/3` from 192 cities and tends to `27/40`. | The [exact calculation](TreeJoins.md#a-finite-check-for-all-even-sizes) applies to this distribution. Two complementary Hamiltonian cycles exist on the graph. |
| Use this tree law on graphs without squares. | On the [520-city example](TreeJoins.md#a-square-free-example), tree degrees alone force a mean degree of `2.66854` or more at one vertex, above `8/3`. | Exact counts for uniform trees. The calculation applies to uniform tree laws only. |
| Use two perfect matchings and two copies of each connector edge. | The [50-city metric](SquarePoints.md#a-limit-of-the-two-matching-construction) gives a lower bound of 23,600 against a budget of 23,533⅓. Dependence between the matchings cannot help. | The subtour and tour optima equal 17,650. |
| Give each cubic perfect matching three disjoint connections and preserve one third on each edge. | On [two crossing ladders](CubicShores/README.md#crossing-ladders), disjoint odd events must each have probability above one half. | The [price theorem](CubicShores/Weighted.lean) permits a joint distribution with different conditional repair rates. |
| Bound the closed and open costs by independent multiples of the fractional path cost. | [Paths and cycles](TourAmplification/README.md#why-the-two-constants-do-not-suffice) force coefficients of two and three halves. Their sum with the open cost counted two times is five. | [One joint inequality](TourAmplification/Tours.lean) with coefficient four suffices. The [ratio increase](TourAmplification/Increase.lean) rules out a finite maximum but permits a finite limit. |
| Select the cheaper closed parity independently in two tables. | [Opposite preferences](TourAmplification/README.md#what-two-different-sides-must-share) can need 61 with two allowances of 30. This is a numerical example only. | [The two orders](TourAmplification/Orders.lean) work with a common convex combination. Compatibility on actual graphs is open. |
| Use only complementary 2-factors. | On the [48-city bipartite ring](Complementary.md#a-bipartite-ring-with-48-cities), the joint repair price is 48 or more against a budget of 46. | If degrees zero and four are allowed, the minimum falls to 15. The graph has parallel edges. |
| Sample uniformly from all even edge sets. | On the [square of a cycle](Complementary.md#the-square-of-a-cycle), the expected excess component count exceeds `n/6` for `n ≥ 24`. | A [triangle exchange](Complementary.md#all-price-sets-on-the-square-of-a-cycle) changes the distribution. This family has written proofs. |

The [seven-vertex example](SevenPair.lean) also rules out a restriction to degree two for a local probability test.
Let `L` count the specified pairs with unequal colors. Let `M` count monochrome stars.
Each sample satisfies `L + 3M ≥ 5`.
The required mean of `L` is at most `14/3`. Thus the mean of `M` must be `1/9` or more.
Two complementary 2-factors always give `M = 0`.

### Why a fixed reserve of tree edges can cost too much

**Method.** Select a spanning tree. Put some tree edges in a reserve `N`.
Add the other tree edges in order. Give each such edge `xy` a distinct alternative `xz` in the tree complement.
Before this addition, the reserve and the tree edges in use must connect `y` to `z`.

Let `P` be a random even set that uses each edge with probability `1/2`.
Let `P` use at most one edge of each alternative pair.
Use one copy of each edge of `E ∖ P` and two copies of each edge of `N ∩ P`.

All degrees are even. The result contains all reserve edges.
At each merge one of the two alternatives connects the same components. Thus the result is connected.

The mean price is `W/2 + w(N)`. Thus `w(N) ≤ W/6` is necessary.

**Counterexample on atoms.** Use a ring of `r ≥ 3` blocks.
In each block start with a complete bipartite graph on vertices `a₀,…,a₃` and `b₀,…,b₃`.
For `i = 0,1,2`, replace `aᵢbᵢ` by an edge from `aᵢ` to `bᵢ` of the next block.
Give price one to each new edge and price zero to each internal edge. Thus `W = 3r`.

The graph is simple, bipartite and quartic. Each vertex has at most one external edge.
Contract the blocks for the count of external edges in `N`.
An alternative pair cannot connect two separate components of the contracted reserve.

If the contracted reserve is disconnected, select the first tree edge `xy` between its components.
The path from `y` to `z` puts them in the same component.
Then `x` would have two external edges `xy` and `xz`. This contradicts the construction.
The contracted reserve must be connected.

This forces `w(N) ≥ r − 1 > r/2 = W/6`. A mixture of these choices with the same conditional probabilities also fails.

**Cut check.** A split block contributes three or more internal edges to a cut.
Its smaller side has size `s ≤ 4`. Each vertex has three or more neighbors in the block.

The side spans at most `⌊s²/4⌋` edges. Thus `3s − 2⌊s²/4⌋ ≥ 3` edges cross the cut in the block.
Two split blocks suffice for six edges.

With no split block, a proper nonempty cut crosses two or more links of three edges each.
With one split block and complete blocks on each side, a link between complete blocks supplies three more edges.

The last possibility has one side in a single block.

For a side of size `s = 2,…,6`, the cut has `4s − 2⌊s²/4⌋ ≥ 6` edges or more.
A side of size seven spans at most ten edges because it contains two or more deleted pairs.
A complete block has six external edges. This proves the atom condition.

**Scope.** The graph has a Hamiltonian cycle of price `r`.
In each block use the path `b₀,a₃,b₂,a₁,b₃,a₂,b₁,a₀`. Connect these paths with the external edges of index zero.
The obstruction applies to the choice of a fixed reserve.

### Why a fixed conditional bound on deletions fails

**Method.** Select a random spanning tree `T`. Delete an even subset of the other edges.
Then the remaining graph is connected and even.
For each fixed tree, limit the conditional deletion probability of each edge to two thirds.

A mean load of two thirds or less needs a deletion probability of one third or more.
An even set cannot use a bridge of `G ∖ T`.
Thus each edge must lie on a cycle of `G ∖ T` with probability one half or more.
A quartic graph on `n` vertices has `2n` edges. Its tree complement has `n+1` edges.
Thus the mean number of bridges in the complement cannot be more than one.

**Obstruction.** Use a 3-edge-connected cubic graph on `k ≥ 6` vertices.
Replace each vertex by a triangle with one port per incident edge.
Replace each cubic edge by a path of `L ≥ 2` steps. Use two copies of each step.
This is the [cubic inflation](CubicInflation.lean).

Let `s` be the number of steps where the tree uses neither copy.
It uses one copy at every other step. The graph has `3k + (L−1)3k/2` vertices.
Subtraction from the size of the tree gives `3k/2 − 1 + s` tree edges on the triangles.
Each triangle contains at most two tree edges. Thus `k/2 − 1 + s` or more triangles contain two.

At the common port of the two tree edges, the complement has no triangle edge.
Unless the adjacent step is empty in the tree, that port has degree one in the complement.
The adjacent steps are distinct because `L ≥ 2`.
At most `s` such ports escape this count. Each other port supplies a distinct bridge.

Thus each tree complement has `k/2 − 1 ≥ 2` or more bridges.
The contradiction concerns the conditional cap. A law can use a higher deletion probability for some trees.

## Fixed transitions and excess deletions

**Question.** Can a few fixed pairings at the vertices supply all the walks?
In the [deletion rule](TransitionTables.md) each outcome deletes complete circuits of one table.
The complement must stay connected. Each edge must have deletion probability one third or more.
The written proofs apply only to these rules.

**One table with many outcomes.** Arbitrary probabilities do not suffice.
Replace each vertex of a bridgeless simple cubic graph by a triangle.
Replace each base edge by a path of four or more doubled steps.

A single table forces a [proper three-edge coloring](TransitionTables.md#one-table).
The Petersen graph has no such coloring. A change to the probabilities cannot remove the obstruction.

**False step in a lower bound of six.** Two perfect matchings with a common edge can use the same table.
The [agreement proof](TransitionTables.md#how-a-choice-propagates) applies only to direct paths in the triangles.
A detour can change the pair of edges that the deletion uses.

In the [four-table construction](TransitionTables.md#a-construction-with-four-tables), two matchings share a spoke.
One deletion takes a detour at the outer end. The other takes a detour at the inner end.
The deleted edge sets are disjoint. The same table works for the two choices.

**Why three pairs fail.** A third pair must also meet the lower bounds on the triangle edges.
In the [Petersen example](TransitionTables.md#lower-bound), some triangle has only one pair with a common matching choice.
That pair can delete the opposite edge in at most one of its two matching choices.
The other pairs omit it from each full deletion.
For paths of more than 82 steps the deficit exceeds the total probability of all outcomes without a full matching.

**What works.** Use two pairs and two individual tables.
On three triangle edges the construction deletes four times in six outcomes. On each other edge it deletes two times.

This construction fails the equality test.
For 133 or more steps, the [minimum for equality is six](TransitionTables.md#why-exact-loads-need-six-tables).
The minimum for the lower bounds is four.

## The even path can disconnect a shore

**Written obstruction.** The [disjoint six-edge construction](Complementary.md#disjoint-six-edge-shores-on-all-atoms) uses an even path for two edges of each boundary triple.
The rest of the shore must stay connected.
There are counterexamples at eight and ten edges, even on atoms.

Use the square of a cycle on eight or ten vertices. The edges join vertices at cyclic distance one or two.
For a cut with `s` vertices on its smaller side, let `2 ≤ s ≤ n/2`.

If two successive vertices are missing from that side, open the cycle there.
The first vertex on the side has no previous neighbor on the side. The second has at most one. Each other vertex has at most two.

Thus there are at most `2s−3` internal edges. If there is no such gap, the two sides occur in turn and give only `s` internal edges.

Thus the cut has six or more edges.
The induced graph on the even positions is a square or a pentagon. Each vertex has two cut edges.
From each choice of six boundary edges, select three with distinct interior ends.
An internal parity set for two of these ends is one of the two arcs between them.

An even arc has two or more edges. Its removal isolates an interior vertex.
The [circuit theorem](CircuitFactors/Tours.lean) handles these shores because each has one spanning 2-factor.
The failure applies to the path argument.

## Three pair conditions on a triangle

**Written example.** At each vertex, [all large six-edge cuts](Complementary.md#six-edge-cuts-with-a-common-endpoint) specify one pair or its complement.
The conditions at different vertices can conflict.
The lower bound of `2/3` for each pair is sharp, even on an atom with two complementary Hamiltonian cycles.

Use the union of these two edge-disjoint cycles.

```text
0 5 2 4 3 6 1 7 0
0 3 1 5 7 2 6 4 0
```

This simple quartic graph has no clique of size four.
Each vertex has a neighborhood without a triangle, as the two lists show.
Thus sides of size two, three and four have at most one, three and five internal edges, in that order.
Each cut has six or more edges.

The triangle on `3,4,6` gives three cuts. Each side in the table has five internal edges.
The two cut edges at the indicated vertex must have different colors for a split.

| Side | Vertex | Cut edges | Other edges at that vertex |
| --- | --- | --- | --- |
| `0,3,4,6` | 6 | 16, 26 | 36, 46 |
| `1,3,4,6` | 4 | 04, 24 | 34, 46 |
| `2,3,4,6` | 3 | 03, 13 | 34, 36 |

Each color has degree two. Thus a split of the cut edges forces a split of the other edges in the row.
Three splits would give the three triangle edges three different colors. At most two conditions can hold in a sample.
Their probabilities sum to at most two in each law on factor pairs.

The two cycles meet each nonempty cut. The pair conditions fail even when no repair is necessary.

## Two distant comparisons can conflict

Let `r₁,r₂,r₃,r₄` and `r₃,e,f,t` each have even sum.
Let `d(a,b)` be one for different bits and zero for equal bits.
The [inequality for two stars](ForkPrices.lean) is

```text
d(e,r₁) + d(e,r₂) + d(f,r₁) + d(f,r₂) + d(t,r₃) + d(t,r₄) + d(r₁,r₂) ≤ 4.
```

If `r₁ ≠ r₂`, parity gives `r₃ ≠ r₄`.
The first six terms sum to three and the last term gives one.
If `r₁ = r₂`, then `r₃ = r₄`.
The first six terms sum to `2(d(e,r₁) + d(f,r₁) + d(t,r₃))`.
A sum of six implies `e = f` and `t ≠ r₃`. That contradicts parity at the second vertex.

Thus a minimum probability of `2/3` for each of the first six differences forces `r₁ = r₂` with probability one.
Only two root states have this equality. A law with equal mass on three root states cannot have the six probabilities.

On `K₅` with root zero, use `rᵢ = 0i`, `e = 13`, `f = 23` and `t = 34`.
The marks are `(r₁,e)`, `(r₂,f)`, `(r₃,t)` and `(r₄,t)`.
The two other comparisons are `(r₂,e)` and `(r₁,f)`.

Put one vertex on edges `01` and `23`. Put a second vertex on edges `02` and `13`.
The result is a simple quartic graph on seven vertices.
The smaller side of each cut with two or more vertices on each side has two or three vertices. Thus each such cut has six or more edges.

Give each path the color of its edge. At each new vertex, mark two ends from different paths.
The initial four comparisons stay local. The two new marks give the two distant comparisons on `K₅`.
This fixed sequence fails for all repair budgets.
This calculation gives no conclusion for other sequences or for laws that change colors along a path.

### Different pairings for the same two vertices

The conflict above uses fixed paths. Keep the same vertices for removal and change their edge pairs between rows.
Vertex 5 is on `01,23`. Vertex 6 is on `02,13`.

At vertices 1 and 2 mark the edges to 5 and 6.
At vertices 3 and 4 mark the root edge and edge `34`.
At vertices 5 and 6 mark the root edge and the edge to 3.

A choice `ab` pairs `05` with `5a` and `06` with `6b`. Pair the other two arms at each vertex.
The colors of each marked pair must differ in two thirds of the rows **in each group**.
This excludes 3 as a partner.

If `a ≠ b`, the two-star inequality forces the colors of `05,06` to agree.
If `a = b`, that comparison is the mark at vertex `a`. Its separation rate is then `2/3`.

Use the root edge order `05,06,03,04`.
Omit the split that pairs `05` with `03`. Give each other state mass `1/3`.
The required separation rate on `05,06` is `1/3`.
Thus half the rows must have `a = b`. This conclusion uses the rate in each group.

Here is one integer certificate.
Read the ten color bits in the order

```text
05 06 03 04 12 14 24 34 X Y
```

The first two bits give the colors on the root paths through 5 and 6.
Bit `X` gives the color on the other path through 5. Bit `Y` does the same for 6.
The six repair bits use the last six positions. Parallel copies have different positions.
The last column gives the repair edges on the seven vertices.

```text
ab  colors      repair  original edges
12  0000010101  001000  24 15
12  0000100011  010000  14
12  0000101101  100000  12 25
12  0000110110  000100  34 26
12  0011001010  000001  16 36
12  0011100111  000010  35
22  0011010001  001000  24 25
22  0011101010  100000  12 26
22  0110001100  000010  15 35
22  0110011010  000000  -
22  0110011010  000000  -
22  0110110111  000101  34 16 36
```

After deletion of vertex zero, the same repair set connects each color.
For each column of repair bits, at most one of the six rows in each group uses that edge.
The same bound holds for each initial repair edge.

In each group, the marked colors differ four times. The colors of each other local pair differ at most four times.
In the order monochromatic, partner `06`, partner `03`, partner `04`, the counts are
`(4,2,0,0)` and `(0,2,0,4)`. Their sum gives the required frequencies.

The table is a finite example. The [general repair theorem](Complementary.md#different-pairings-in-different-rows) allows the group rates to vary too.

### How much the pairing must depend on the root

Keep the seven vertices, the marks and the bit sequence above.
Use the comparison rates and repair limits on the full list.
Use `B` for the event `a = b`. Use `D` for the event that `05,06` differ in color.
Write `δ = Pr(D)`.

**Half or more of the rows in D must use equal partners.**
Let `S` count the marked pairs with different colors at the six vertices other than the root.
The [weighted inequality](ForkMixture.lean) `fork_share_weight` starts from

```text
S + 1[D] ≤ 4 + 2 · 1[B ∩ D].
```

For unequal partners this is the two-star inequality.
For equal partners, one mark at 1 or 2 compares `05,06`. The other compares `35,36`.
On `D`, parity makes `03,04` different. Only one of them differs from `34`.

Suppose `05,06` have the same color. If `35,36` differ, only one differs from that color.
If `35,36` agree, the marks at 1 and 2 contribute zero.

The six rates give a mean of four for `S`. Hence `fork_share_le` gives
`δ ≤ 2 Pr(B ∩ D)`. This proof uses only two parity equations and the mean of `S`.
If the choice of equal partners is independent of `D` and `δ > 0`, then `Pr(B) ≥ 1/2`.
If each group meets all six rates, `fork_share_eq` gives the stronger identity `δ = (2/3) Pr(B)`.

**A restriction on the root distribution.**
Equal partners give two parallel root edges to the same vertex.
After root deletion, that vertex has only two interior edges `e,f`.
When the root colors agree, parity makes the interior colors agree.
The other color requires a repair on one or more of the two edges.
Thus in each such group,

```text
Pr(D) + Pr(repair e) + Pr(repair f) ≥ 1.
```

The [cut theorem](ForkMixture.lean) `two_root_edges` proves this for each cut with the stated parity and two interior edges.
A limit of `1/6` for each repair edge in the group gives `Pr(D) ≥ 2/3` in that group.
If the target has `δ = 1/3`, such a group must occur.
The target root distribution then conflicts with the repair limits in that group.
This conclusion holds even with comparison rates for the full list only.

**Minimum for the full list.**
Let `u` be a root distribution with each state of mass at most `1/3`.
Then the minimum possible `Pr(B)` is `δ/2`.
The lower bound follows from `Pr(B ∩ D) ≤ Pr(B)`.
The table below attains it with only the choices `12` and `22`.

Use one of the four count columns.
The first omits the monochromatic state. The other columns omit the split with partner `06`, `03` or `04` for `05`, in that sequence.
Each column has twelve rows with repetitions.

```text
ab  colors      repair  edges   counts
12  0000001110  100000  12 16   0 0 1 1
12  0000010101  000010  15 25   0 0 1 0
12  0000010101  001000  24 15   0 0 0 1
12  0000011011  000001  36      0 0 1 1
12  0000100011  010000  14      0 0 1 1
12  0000101101  100000  12 15   0 2 0 0
12  0000110110  010000  14 16   0 2 0 0
12  0101010011  000000  26      2 2 0 1
12  0101110000  000100  34 25   0 0 0 1
12  1001001011  000000  25      2 2 0 0
12  1001001011  000000  35      0 0 1 0
12  1001101000  000001  26 36   0 0 1 0
12  1100001101  000000  16      2 0 1 1
12  1100001101  000000  26      0 0 1 1
12  1100010110  000000  15      2 0 1 1
12  1100010110  000000  25      0 0 1 1
22  0101100110  000000  -       2 2 0 2
22  1001100101  000000  -       2 2 2 0
```

Each column has four occurrences of each permitted root state.
Each mark separates eight times. Each other pair separates at most eight times.
After root deletion, the repairs connect each color in each graph.
Before the lift, the repair count for each edge is at most two. The same limit applies after the lift.

The last two rows give the counts for `B`. Their sums are `4,4,2,2`, all in `D`.

For a general `u`, give column `j` weight `1 − 3u(j)`. These weights are nonnegative and sum to one.
The mixture gives state `j` mass `u(j)` and keeps all the bounds.
This also proves sharpness with arbitrary real probabilities.

Lean proves the inequalities. The table uses integer counts and connectivity checks on this graph only.

### A fixed root distribution can prevent a removal

Use the complete graph on five vertices. Remove vertex zero and connect the pairs `12` and `34`.
The smaller graph has the six edges of a complete graph and a second copy of each of these two edges.
Set the root to one. Use the edge sequence

```text
12  13  14  23  24  34  12'  34'
```

Number the four edges at each vertex in this sequence, from zero to three.
State `i ≠ 0` pairs edge zero at that vertex with edge `i`.
Omit split one at the root.

Equal mass on the other three states forces `12` and `12'` to have equal colors with probability `2/3`.
Parity gives the same probability for `23` and `24`.
After root deletion, these are the only edges at vertex two.
Their total repair probability must be `2/3` or more. Two bounds of `1/6` give only `1/3`.

The [price test](Complementary.md#one-root-test-for-all-vertices) permits a different distribution.
Give state zero mass `1/3` and split two mass `2/3`.
Mark split one at each other vertex.
Use two copies of each color string. The last two columns give the repair for each copy.

| Edge colors | States at vertices 1, 2, 3, 4 | First | Second |
| --- | --- | --- | --- |
| `10101000` | `2201` | `34` | `34'` |
| `11100110` | `0322` | `23` | `24` |
| `01001110` | `2123` | None | None |

Each row has even degrees. Each color with its repair connects vertices two, three and four.
Each interior edge has repair probability `1/6`. The two new edges differ in four of the six rows.
At each nonroot vertex the counts in states zero and one sum to two.
The count for each other split equals or exceeds the count for split one.

Thus the fixed distribution can fail before the comparison of the new edges.
The price test can select split two and avoid this failure.

### Fixed edge frequencies can exceed the repair budget

The [construction for one comparison](Complementary.md#one-sixth-at-each-nonroot-vertex) controls the local states on a simple atom.
Its edge frequencies need not work on a graph with parallel edges after removal.

**Written proof.** Remove a nonroot vertex from the complete graph on five vertices.
Pair the arms to give new edges `e = uA` and `f = BC`. The root is `u`.
Write the other root edges as `a = uA`, `b = uB` and `c = uC`.
Write the other interior edges as `p = AB`, `q = AC` and `r = BC`.

Use bits for the colors. Omit the root split `a = b ≠ c = e`.
Mark `a,p` at vertex `A`. Set their difference probability to `2/3`.
Let `R` count interior repairs after root deletion. Each even row satisfies

```text
2R + 2 ≥ a + e + p + q + 2 [a ≠ p].
```

The four bits at `A` have even sum. A sum of four gives `p = q`, which requires a repair at `A`.
For a sum of two, only `a ≠ p` needs a proof.
If `p = q`, the same repair is necessary. If `p ≠ q`, parity gives `a ≠ e` and `b ≠ c`.

The omitted split forces `b = p` and `c = q`. Parity at `B` gives `r = f`.
Thus one of `B,C` has only one interior color and needs a repair.

Give `a,e,p,q` frequency `2/3` each for bit one. The inequality gives `E[R] ≥ 1`.
The four interior edges at unit price permit only `4/6` repairs in the mean.
In fact the required bound on these four frequencies is

```text
E[a + e + p + q] ≤ 2.
```

The lower bound of one repair at the fixed frequencies is sharp.
These three rows also give two differences between `e` and `f`.

| a | b | c | e | p | q | r | f |
|---|---|---|---|---|---|---|---|
| 0 | 1 | 1 | 0 | 1 | 1 | 0 | 0 |
| 1 | 0 | 0 | 1 | 1 | 1 | 1 | 0 |
| 1 | 1 | 1 | 1 | 0 | 0 | 1 | 0 |

Add `p` to the repair in each row. Each color with the repair connects the three nonroot vertices.
The comparison test permits a change of edge frequencies.
The [contraction of a parallel pair](Complementary.md#one-comparison-after-removal) uses that freedom.

### Fixed frequencies on a simple atom

**Written proof.** On the complete graph on five vertices, the minimum possible maximum repair probability depends on a single edge frequency.
Use root 0. Compare 03 with 01. Omit the root split that pairs 03 with 01.

Give the three splits at vertex 1 equal probabilities. At each of 2, 3 and 4 mark the edges to 0 and 1.
The marked pair has separation probability `2/3`. Other pairs at nonroot vertices have separation probability at most `2/3`.

Set bits 01 and 02 at zero. Give bit 34 frequency `h ∈ [0,2/3]` for one.
Give each other bit frequency `2/3`. The optimum is

```text
ρ(h) = max(1/12, (1/3 + h)/5).
```

**Lower bound.** At 1 and 2, color one has even degree at most two and mean degree two.
Thus the degree is two in each row of positive mass.
Root parity gives equal bits on 03 and 04.

At 3 and 4 each marked bit has mean `2/3`. The separation probability is `2/3`.
Thus the probability of two zeros is zero.

If 03 is zero, 13 and 14 are one. Thus 12 is zero.
Bits 12 and 03 have equal means. Thus they agree on the support.

* If 03 is zero, all four edges from `{1,2}` to `{3,4}` are one. Parity gives 34 zero.
  Color zero must have a repair across this cut. This event has probability `1/3`. Some cross edge has load `1/12` or more.
* If 34 is one, 03 and 12 are one. Vertices 1 and 2 each send one edge of color one to `{3,4}`.
  Parity forces these edges to meet the same vertex. That vertex has no edge of color zero.
  A repair needs a cross edge or 34.

These events are disjoint. Thus the mean repair count on the five interior edges other than 12 is `1/3 + h` or more.

**Attainment.** Read the bits in the sequence `01 02 03 04 12 13 14 23 24 34`.
Use one of the indicated repairs for the two colors after root deletion.

| Bits | Probability | Repair choices |
| --- | --- | --- |
| `0000011110` | `1/3` | 13, 14, 23 or 24 |
| `0011101011` | `h/2` | 14, 24 or 34 |
| `0011110101` | `h/2` | 13, 23 or 34 |
| `0011101100` | `1/3 − h/2` | None |
| `0011110010` | `1/3 − h/2` | None |

Divide the first mass equally between its four choices. Put `b = min(h, (1/3 + h)/5)`.
Assign mass `b/2` from each of the next two rows to 34.
Divide the rest of each mass equally between its other two choices.

Each cross edge has load `1/12 + (h−b)/4`. Edges 34 and 12 have loads `b` and zero.

**Two remedies.** With the two omissions and no other matching edge, `h = 2/3` gives `ρ = 1/5`.
Include 34 in the matching to get `h = 1/3` and `ρ = 2/15`. The threshold is `h = 1/2`.

For a mixture, give the first three rows repairs 14, 24 and 23 respectively.
Exchange vertices 2 and 4 in the colorings to make three more rows. Give these rows repairs 34, 12 and 13.
Each group has two differences. Each set of fixed frequencies forces maximum load `1/5` or more.
With mass `1/6` on each row, each interior edge has load `1/6`.

**Limit of the component counts.** Use the first group and its optimal repair distribution.
Give the five interior edges other than 12 price one. Give the other edges price zero.
The two component counts after contraction of 12 sum to three in each row.

Each paid edge has load `1/5`. If a nonempty set `K` of paid edges becomes free, the mean deficit decreases by `|K|/5` or more.
A row with its single repair in `K` then has deficit zero.

A rational calculation verifies the rows and all 31 nonempty subsets. This check is external to Lean.
The six rows rule out a [joint obstruction](RepairBalance.md) for these marks and this test.

The fixed frequencies satisfy the equalities and the strict decreases. This example shows why these conditions alone do not suffice.
The [alternative distribution test](RepairBalance.md#alternative-distributions-at-all-levels) compares the optimum with each mixture that has the specified root masses.
All edge frequencies can change before a choice of repairs.

The [chain test](RepairBalance.md#a-test-on-nested-sets-without-prices) retains this freedom even for the full list of local constraints.
A solution for each individual level can use different distributions. This alone gives no bound on the other levels.
A mixture must meet all the inequalities of one chain at the same time.
Each chain can use a different mixture.

The [ordinary price tests](OrdinaryLaw.lean) imply the repair budget for each choice of ordinary marks on the smaller atom.
The same distribution must satisfy all the local bounds for that choice.
Different choices can give different distributions. An average can lose equality at a mark.
For example, a strict separation deficit in one group persists if the other group has zero deficit.
The [signed inequality](RepairBalance.md#the-loss-for-each-choice-of-mark) retains that loss for each choice in the comparison test.

### What a change of colors must cost

With ordinary prices, use a distribution with the repair budget and nonpositive mean total star charge.
In a failure, [more than one third of its mass](RepairBalance.md#rows-that-require-a-price-increase) must have equal colors on the comparison and this property.

> Each replacement with the same root state and different comparison colors costs more before the comparison charge.

This restriction includes changes in all colors and repairs. The cost is the sum of the state and repair costs.
A replacement that keeps the repair set can increase the state cost.

At a contracted vertex a single change can reverse the agreement of the second specified pair.
[Two independent changes](TwoSwitches.lean) can meet the two targets together.
The [path inequalities](RepairBalance.md#paths-and-the-signs-of-the-state-prices) give necessary conditions for a failure.
They do not supply paths of sufficiently low price on each atom.

### Why the forest condition needs a price estimate

If each interior edge has positive price, no such edge is free for contraction.
The links then give a matching. The forest test with free edges alone always holds.

The [test with paid edges](RepairBalance.md#a-forest-of-agreement-links) applies to a set of total price below `2δ/7`.
It can also use a larger set after credit for repairs and one omitted edge.
Here `δ = 6ρ − 1` is the positive gap at the optimum before removal.

The [path bound](RepairBalance.md#a-bound-on-each-path-of-three-edges) replaces a path by one edge and joins its two middle vertices.
The outer ends must be different. For a triangle, the shortcut would be a loop.
The edge cut at the outer vertex would have size two, below the minimum of four.

In the graph with split vertices and no links, each interior circuit of price below `3δ/10` is a triangle.
[Each interior triangle](MarkTriangle.lean) is isolated, without a price limit. All three edges have equal price. One agreement in each row meets all three pair probabilities.
The [local price obstruction](#an-edge-cannot-replace-a-triangle-at-zero-cost) shows that one new edge can give too small a bound for these three charges.
For [two successive turns](RepairBalance.md#two-successive-turns), the repair can omit one edge of each color.
This can give equality of the outer prices when the other edges have small total price.
If the middle price is lower, the agreement bound applies to the two outer edges.

The turn probabilities apply to the two adjacent pairs. They give no exact probability of agreement for the outer pair.
The triangle proof uses a third turn. A general proof must also control the cost of longer circuits.

### A limit on exchanges between two rows

The [test for two replacements](RepairBalance.md#a-test-for-two-replacements) also applies when every interior edge has positive price.
An exchange on a region with equal colors on its boundary keeps the sum of star charges.
It keeps parity and the union for each color. Keep the root outside the region.

Take two costly colorings. Give the comparison different colors in each replacement.
At some color and level, each initial row has a connection absent from one or more replacements.
The missing connections can differ. The union alone gives no count of the missing connections.

An [even exchange](PaidExchange.lean) also permits vertices where all four colors differ between the rows.
The state charges can increase at these vertices.
If the rows have no extra state charge in total, a [forest of paid edges](RepairBalance.md#the-same-level-needs-a-forest-of-paid-edges) is necessary.
Each edge needs a path through an opposite difference. Two paths can use the same edge.
The forest proof gives no disjoint paths and no exchange through the specified comparison edge by itself.

### Which color changes give a strict repair saving?

Remove [two forests](RepairBalance.md#how-many-edges-can-change-together). On average, more than a third of the paid edges remain.
The same repair with all zero price edges permits these changes together.
With the repair edges excluded, more than one sixth remain on average.
These means give no even change through the comparison edge.

A [monochrome cut](RepairBalance.md#costs-and-credits-in-each-row) gives a strict credit if the change meets the cut but changes no repair in the cut.
A repair edge that changes color can supply the new connection.
The remaining repair can then have minimum cost.
The [packing inequality](RepairBalance.md#a-fractional-packing-of-changes) retains the actual credit and the signed changes of the state charges.
For a contradiction, the legal changes must give sufficient credit or a sufficient decrease in the state charges.

The [individual credits](RepairBalance.md#how-many-edges-can-replace-a-repair) have mean total above the repair rate.
A legal change can give a smaller credit than the sum.
If two alternatives replace the same repair, count its price only one time.

Parity gives another loss. This argument is external to Lean.
For each even change without root edges, omit one edge of each color present in the change.
The other edges of the change give the same connections when each initial color is free.
For a fixed free color, at most one omitted edge lacks that color.
The even change gives a path around that edge.

The omission cannot decrease the credit. It retains the same connections and can increase the cost of the residual repair.
The credit of the smaller set is at most the sum of its individual credits.
This follows from [supermodularity](BridgeExchange.lean) of the completion cost and additivity of the repair price.
Thus the joint credit is at most the sum less the largest individual credit in each color present.

The [tree construction](RepairBalance.md#joint-credit-for-even-changes) gives a positive lower bound despite this loss.
It uses one distribution of changes for all initial rows. This independence has a cost for a comparison with an interior edge.

Let the initial separation probability be `2/3`. Let the change include the interior edge with probability `a`.
The root edge stays fixed. The new separation probability is `2/3 − a/3`.

[Selection by the initial comparison](RepairBalance.md#joint-credit-with-an-exact-comparison) removes this loss.
The calculation can differ for other pairs.
Equal edge probabilities in two distributions give no equality of the separation probabilities at the pairs.

**The loss of one boundary.** Order the [turns of a color change](RepairBalance.md#common-boundaries-at-the-turns).
The change can remove a boundary from the set of choices.
There can be a different boundary with the same last vertex at the same level.
Only a loss of the last vertex increases its price.
Other last vertices can then give a decrease.

In the [comparison obstruction](RepairBalance.md#a-necessary-loss-at-one-turn), one last vertex loses all choices, even at a higher level.
Different orders can give different vertices.

**The choice of witnesses.** For a fixed set of [binary equations](RepairBalance.md#binary-equations-for-a-repair-budget), one cut can prevent all permitted changes.
The choice of even sets in those equations matters. A second repair can use different witnesses at the same price.
To prove that all repairs cost too much, the [cut obstruction](RepairBalance.md#one-cut-test-for-an-even-change) must hold for each selection of permitted prices and witnesses.
The [signed test](RepairBalance.md#the-signed-cost-of-the-split) also permits an exchange of the two permitted root splits.
The open step is to select a replacement that avoids the loss and meets the state and repair budgets.

**Choice of independent pairs.** The [parity count](RepairBalance.md#independent-comparisons-with-the-same-repair) gives a set of pairs with all assignments at one repair.
The size bound is the rank of this repair. It permits a different selection for each row.
The selection can omit the required comparison. The other pairs can increase the charge.

The same argument [bounds the rank](RepairBalance.md#the-rank-of-the-signed-comparisons) of the signed tests at a joint optimum.
Keep the value of each test that has its cheaper value. A change in a different charged test then gives a strict improvement.
Such changes need independent dimensions after contraction of the repair and the free edges.
A constraint on one edge frequency can prevent these changes.
The rank bound alone permits many dependent tests.

**The parity of a specified comparison.** A [linear map](RepairBalance.md#a-parity-test-for-a-specified-comparison) gives a sufficient condition for each value with the same repair.
The count for a given bit can be even for zero solutions or for two solutions.
Also, the test counts only changes that give all boundaries on the selected space of flows.
Failure requires this parity to vanish on a [common span](RepairBalance.md#a-common-test-on-the-span-of-the-costly-rows), even for sums above the price limit.

The [subspace theorem](RepairBalance.md#a-change-beyond-a-specified-subspace) permits the exclusion of a specified proper subspace.
To apply it after the restriction to satisfied tests, the available flows must give all boundaries.
At the rank limit, failure of this condition gives a [nonzero cut equation](RepairBalance.md#a-cut-equation-at-the-rank-limit).
The equation can use more than one satisfied pair. The rank bound alone allows this possibility.

**Counts in the two directions.** Use the boundaries of the initial row on the components of the new row.
The [independent tests on components](RepairBalance.md#independent-tests-on-new-components) can give two positive counts at equal deficits.
The difference of the counts gives the change in deficit.

A sufficient condition for no increase is `|A(x,y)| ≤ |A(y,x)|` at each level.
The [two trees](RepairBalance.md#two-trees-on-the-same-parts) give limits on `|A(x,y)|` for each choice of initial spanning sets.
The existence of a change with this inequality and the required state charges remains open.

### A lower bound on the forest estimate

**Written proof.** Let each interior edge change with probability one third or more in each initial row.
The distribution can change with the row. Let `M` be the minimum tree price.

The [two forest prices](RepairBalance.md#costs-and-credits-in-each-row) sum to `2(M − w(H))` in a row. The root edges have price zero.
Thus `E_Y q(Y) ≥ 2(M − w(H))/3`.
The joint credit satisfies `B(Y) ≤ w(H ∖ Y)`. Thus `E_Y B(Y) ≤ 2w(H)/3`.
The mean of `q(Y) − B(Y)` for all rows is `2(M − 2ρ)/3` or more.

If `M ≥ 2ρ`, this estimate alone gives no strict repair saving.
The [bound on new minimum prices](RepairBalance.md#a-comparison-with-new-minimum-repairs) uses the actual repair price change.
It can detect a reversal of zero cost even when the two forests have positive price on the edges of the change.

### The cost in the opposite direction

The [two complementary changes](RepairBalance.md#joint-credit-with-all-ordinary-charges) can give a positive credit with nonpositive mean charges at all ordinary vertices.
The new repair can have the same cost.

For a row `x` let `r(x)` be its minimum repair price.
For a pair `x,y` let `J` be the sum of the four connection prices with one class from each row free.
The two credits are `r(x) − J` and `r(y) − J`, one for each direction.
If the two rows have the same minimum repair price, these credits are equal even when positive.

The [necessary bound on the cost of the opposite change](MarkedCredit.lean) includes the decrease of the mean vertex charges.
For a contradiction, bound this cost from above or select different rows.
The argument uses independence of the two samples and permits a change of root state.
The credit argument uses only one mark at each vertex.

The [four-set inequality](RepairBalance.md#half-the-joint-credit-reduces-the-repair-bound) bounds the cost in the opposite direction after payment for new connections.
Write `L` for the tree price less the repair price of the difference. Write `B` for the initial credit.
This cost is at most `L + B/2`. Subtract the second discount from this bound.
Equal positive credits satisfy this inequality if `L ≥ B/2` and the second discount is zero.

### The limit of the bound from two trees

A [direct bound on the two colors](RepairBalance.md#a-direct-bound-on-the-repair-cost) uses only the new rows.
For ordinary prices and an interior comparison it prevents failures with `5M ≤ 1 + 3w(d)`.
Here `M` is the minimum tree price after root deletion. The total price is one.

The proof puts a bound on each color. It uses only the edge frequencies after the choice of the two groups.
For larger `M`, the bound can be above one sixth. The local price conditions apply to the same distribution.

A [second mark](RepairBalance.md#the-repair-cost-after-a-contraction) needs one more specified high frequency at port three.
The proof for this mark adds a correction for at most two edges.
This result bounds the full mean cost. It does not give the same credit in each direction of a change.

### The limit of the bound from omissions

Use the [bound for arbitrary omissions](RepairBalance.md#a-choice-of-omissions-at-the-same-prices) with zero state prices, before the discount.
Give the root edges price zero and each interior edge price one.
On `n` vertices the total price is `2n − 4`. Each interior tree has price `n − 2`.

The term `2M` alone uses the full budget. Thus each of `D` and `Dᶜ` must connect the interior for the bound to suffice.
Each must be a tree by the edge count.
Two omissions in the same half would leave a cut of size one at the link.
Thus `D` has degree at most two. Its interior tree must be a Hamiltonian path with the two edges at each turn in different halves.

This restriction applies only to the estimate. The actual repair cost can be lower.
A negative charge at a turn can also decrease the total price.

**Why edge frequencies alone give no discount.** Write `U = Dᶜ`.
Give all edges of `D` color zero. Give all edges of `U` color one together with probability `2/3`.
Give them all color zero with probability `1/3`.
The mean connection cost is `2(F(D) + F(U))/3 + M/3`, which attains the bound.

This calculation ignores parity, root states and marks. This color choice need not satisfy them.
On a cut of size three in the split graph after deletion, a legal row uses two of the three edges.
The [discount from forced colors](RepairBalance.md#the-discount-from-cuts-of-size-three) uses this restriction.

For one choice of omissions, the cost can be above the budget at one level and below it at a different level.
The [mixture test](RepairBalance.md#a-common-level-for-a-mixture-of-omissions) adds the bounds at the same level before comparison with the budget.
One mixture must work at all levels. The credits for transfers can change with the level.

A [specified even row](RepairBalance.md#how-much-probability-can-one-row-have) can have mass one sixth or more if it meets each remaining cut of size three.
This statement applies to one row at a time. It does not give six rows of equal mass.
For example, two rows that miss the same cut of size five can have total mass at most one sixth.
The other rows contribute at most four edges each to a mean of `10/3`.

The [joint test](RepairBalance.md#which-rows-can-have-mass-together) is exact for specified positions of total mass at most one third.
Two positions of mass one sixth need four uses in total on each odd cut.
Even if the joint test holds, the two cost decreases can include the same gain.
The [bound for a family](RepairBalance.md#the-decrease-for-a-family-of-rows) uses one edge order for all its positions.

**A limit of the estimate without credits.** Keep the unit interior prices and put `M = n − 2`.
Write `d` for the number of interior edges of `D`. There are `2M − d` live interior edges.

Use a family of `a > 0` positions with total mass one third. Write `T` for the live interior edges.
Three times the bound on the mean deficit for this group is

```text
F(∅) + (1/a) Σᵢ (F(Uᵢ) + F(Zᵢ)).
```

The first term is `M − d` or more. Equality requires that `D` is a forest and `T` is connected.
For the other terms, `F(S) ≥ M − |T ∖ S|`.
Equality requires that `T ∖ S` is a forest and `D ∪ S` is connected.
These conditions refer to the interior.

The sum of `|Uᵢ| + |Zᵢ|` for all positions is `a |T|`.
Thus the mean of `F(Uᵢ) + F(Zᵢ)` is `d` or more.
The total is `M` or more. With zero charges, only equality meets the budget.

Thus the union of all `Zᵢ` must be a forest. This is the complement in `T` of the last nested set `Uₐ`.
The actual cost can be lower. The tests with credits can use the restrictions on sets that move together.

### What a cheap edge forces

Use the prices before removal. Let `δ = 6ρ − 1`.
If an interior edge in no triangle has price below `δ/5`, [two pairs at one end](RepairBalance.md#a-second-tight-pair-at-a-cheap-edge) must have opposite price signs.
The two pairs have separation probability two thirds.
The negative coefficient gives a necessary constraint here.

The bound uses the path through the two marked pairs.
If the two outer ends coincide, the shortcut has equal ends. The proof needs different ends.
The bound also gives no second pair when all interior prices are `δ/5` or more.

### A limit of the fifteen joins at one price

This calculation tests an implication between tables of prices.
It does not give a graph that fails the [rooted price criterion](Complementary.md#one-root-test-for-all-vertices).

Remove the root and a neighbor. Number the three other ends at each vertex from one to three.
Use the color of the edge between them as the reference.
On each side, state zero gives all three ends the reference color.
In state `i ≠ 0`, only end `i` has that color.

These two states give the colors on the six ends. An exchange of the two colors keeps the states.

This table gives abstract values of the interior cost less the total interior edge price.
The root state selects the row. The neighbor state selects the column.
Each entry includes all necessary interior repairs.

| State | 0 | 1 | 2 | 3 |
| --- | ---: | ---: | ---: | ---: |
| 0 | −4 | −4 | 0 | 0 |
| 1 | 0 | 0 | 0 | 0 |
| 2 | 0 | 0 | 2 | 2 |
| 3 | 0 | 0 | 2 | 2 |

Connect two of the six ends. Use equal colors there.
Use the four other ends at a new root.
Calculate the minimum entry for each new root state.

Write `a` for the minimum in state zero.
Write `b ≤ c ≤ d` for the three split minima.
The two tests are `b+c+d ≤ 0` and `a+2c ≤ 0`.

* Connect two ends on the neighbor side. The minima are `a = −4` and `(b,c,d) = (0,0,0)`.
* Connect two ends on the root side. The minima are `a = −4` and `(b,c,d) = (−4,0,0)`.
* Connect the two ends with number one. The minima are `a = −4` and `(b,c,d) = (−4,2,2)`.
* In each other join between sides, `a = −4`. Two split minima are zero. The third is zero or `−4`.

All fifteen joins pass. The repair does not use the new edge. A positive price on that edge increases the budget.

Use the initial root again. Give all arms price zero.
Add the admissible neighbor prices `(2,2,−1,−1)` to the columns.
The four row minima are `(−2,−1,1,1)`. The split sum is one.

Thus an arbitrary table can pass all fifteen tests at fixed interior prices and fail the initial test.

The new tests can use the low entries in row zero. The initial split sum cannot use them.
Existence of a graph with this table remains open.

## An edge cannot replace a triangle at zero cost

Use a triangle with two external edges at each vertex. Give all edges price zero.
At each vertex, charge `2a` for equal external colors and `−a` for different colors, with `a > 0`.
These [admissible prices](StarPrices.lean) give the split values `2a,−a,−a` and the monochromatic value `2a`.

Divide the six ends into two triples. In each triple, color one end blue and the other two red.
Write `f(i), g(j)` for the triangle vertices at the two blue ends.
If these vertices coincide, all three vertices pay `2a`.
For different vertices, two pay `−a` and one pays `2a`.
Thus the nine charges give a table with entries `6a` for equal labels and zero elsewhere.

Replace the triangle by two vertices with an edge of price `w ≥ 0` between them.
Give one triple to each vertex. Parity makes the edge blue.
The two vertices have admissible price vectors `α, β`.
The charge without repair, after subtraction of the edge budget, is `αᵢ + βⱼ − w`.

**Test.** Add a constant to this charge to bound the triangle table from above.
[Lean gives the minimum constant](BoundaryPrices/TrianglePort.lean) for all divisions into triples.

| Triangle vertices with an end in each triple | Minimum constant |
| --- | --- |
| One | `w + 2a` |
| Three | `w + 6a` |

For the lower bound, select one entry in each row and each column.
Include all entries with equal labels. The three split prices at each end have nonpositive sum.
For three equal-label entries, use zero price vectors for equality.
For one such entry, use `4a,−2a,−2a` on the rows with `4a` at its row. Use zero for all other prices.

The test compares the nine charges before a connectivity test. It does not exclude a change to the exterior colors.

## Six minority pairs do not fix the internal frequencies

On a six-edge shore the [pair law](SixPorts/PairLaw.lean) gives all marked comparisons.
The probability of the minority color is two thirds on each internal edge.
For full internal connectivity the other color then [lacks half an edge](SixPortRepairs.md#the-half-edge-shortfall) in the mean.
This calculation includes the full one-sixth repair allowance.

The [disjoint repair theorem](BoundaryPrices/SixRows.lean) starts with visible components.
Each must have an end of its own color.
The comparison law does not supply this hypothesis for free.
A common law can use other internal frequencies or keep a split for the exterior.

Even for visibility alone, those frequencies leave [at most half an edge](BoundaryPrices/README.md#the-missing-local-laws) of total interior capacity.
Thus an initial allowance of one twelfth on each edge cannot suffice at six or more vertices.
The [common budget](BoundaryPrices/Pool.lean) permits higher initial loads if the two sides can avoid enough conflicts.

## Equal probabilities on a six-edge cut can violate a vertex price

[Separate tests of the two split prices](BoundaryFlags.md#why-the-prices-must-vary-together) can also fail.
This second example uses abstract menus. It does not establish a lower bound on a graph.
A [two-action obstruction](CutRepairs.md#why-the-product-condition-matters) also limits the use of capacity inequalities on rectangles.
The [flow test](RepairRectangles.lean) holds for resources that serve a product of two action sets.
The [single-edge theorem](BoundaryPrices/ManyEdges.lean) needs no such condition.
The [joint test](BoundaryPrices/Flags.lean) allows the probability of each boundary assignment to vary.

Select a vertex other than the root. Specify two incident edges on a six-edge cut.
For example, use a two-vertex shore in the complete graph on five vertices.
Each vertex of this shore has three edges in the cut.

Set all repair prices and all other vertex prices to zero.
At the specified vertex use price `2` for equal colors on the two edges and `−1` for different colors.
This is an [admissible price](PriceEnvelope.lean).
The three split prices sum to zero. The monochromatic price plus two times the median is also zero.

Give the 32 even cut assignments equal probability. The specified colors agree in 16 assignments.
The mean price is `1/2`.
Even after removal of the two monochromatic assignments, 14 of 30 assignments have equal colors.
The mean price is then `2/5`.

The test with equal mass on the three root splits requires a nonpositive mean in this example.
No choice of interior repairs or exterior correlations changes the indicated mean.
The two laws fail this test.
This argument does not apply to all laws that select the cut colors from the prices.

## A fixed exterior can prevent equal split probabilities

Use the [four-block atom](Complementary.md#sharp-rooted-allowance-on-four-blocks). Remove block zero and prescribe the colors of its six links.
Select one red link in each direction. Use two different exterior blocks for these red links.

An exterior block has two prescribed links to block zero, one red and one blue.
Their endpoints in that exterior block are in opposite classes. An internal edge joins them.

Assign probability one third to each of the three splits at each endpoint.
At the endpoint of the red link, the internal edge must be red with probability one third.
At the other endpoint the same requirement gives probability two thirds.
Thus the two blue pairings are each insufficient. The contradiction holds without a connectivity condition.

The argument uses fixed link colors.
The [full rooted law](Complementary.md#sharp-rooted-allowance-on-four-blocks) varies the link colors with the split choices. Its allowance is `1/132`.

## Local split frequencies can miss a partition

**Written example.** The [cycle selection theorem](Complementary.md#split-selected-cycles-before-the-repairs) can split all cycles of a specified circuit partition.
The frequency at each selected visit can be `2/3`.
The three local pair patterns can have equal frequencies and still fail the repair bound.

Take three blocks, each a complete bipartite graph on vertices `u₀,u₁,u₂` and `w₀,w₁,w₂`.
Use indices modulo three. Connect each `wⱼ` to `uⱼ` in the next block.
Let `P` be these nine links. The result is a simple quartic bipartite graph on eighteen vertices.

**Cut size.** A cut that splits one block separates three or more of its internal edges.
The count is `3a + 3b − 2ab` for `a` vertices of the first class and `b` of the second.
If each side contains two or more vertices of the block, the count is four or more.

* A nontrivial cut between full blocks has size six. A cut that splits two or more blocks has size six or more.
* If one block splits and the other two lie on opposite sides, their three links give the other three edges.
* In the last case, one side lies in a single block. Each vertex on that side adds one link.
  For two to four vertices, this gives four or more internal edges and two or more links.
  For five, it gives three internal edges and five links.

Thus the graph is an atom.

**A list that fails.** For each `j`, concatenate the paths
`uⱼ, wⱼ₊₁, uⱼ₊₁, wⱼ` through the three blocks with the links at index `j`.
The three cycles have length twelve and partition the edges.

Choose one perfect matching in each block. Give these matching edges and all links one color.
Give the other edges the other color. The two colors are 2-factors.
Use all `6³` choices with equal frequency and include each exchange of colors.

Each selected cycle contains a link and two adjacent internal edges. At most one of those two edges belongs to the matching.
Thus each pair splits each selected cycle.
At each vertex, each internal edge has probability `1/3` to have the color of the link.
This gives separation frequency `2/3` for **each** pair of incident edges.

For the test on `P`, the color without links has three components even with all internal edges free.
The other color with the free edges is connected.
The rank sum is always two. The allowance is only `9/6`.
Thus the full list cannot meet the average repair bound.

For each simple cycle, some pair in the list splits it.
For a cycle with a link, omit an internal edge of that cycle from its block matching.
For an internal cycle, include one of its edges in the matching. The matching then omits an adjacent edge.

**A pair that succeeds.** Give the links at index zero and this path in each block the red color.

```text
u₀, w₁, u₁, w₂, u₂, w₀
```

The red edges give one Hamiltonian cycle.
The blue paths in each block are `u₁, w₀, u₀, w₂` and `u₂, w₁`.
Each block exchanges indices one and two.
Three exchanges and the blue links give one Hamiltonian cycle.
This pair also splits the three selected cycles. It needs no repairs.

## A split can cost almost one quarter

**Written proof.** Give all even edge sets equal probability. Let `f(G)` be the mean component count minus one.
Count isolated vertices as components.
A split at a vertex of degree four joins its four incident edge ends in pairs and removes the vertex.
A fixed positive improvement on the bound `f(G) − f(G′) ≤ 1/4` fails for general splits.

Use a cycle of length `L ≥ 4`. Give each of the two links at one vertex two parallel edges.
Give each other link four parallel edges.
Pair across the vertex to replace its two links with a single double link.
The minimum cut before the split has size four.
Each cut that separates two other vertices has size six or more before and after the split.

Each link has the same parity in an even set.
Each parity has probability one half. Odd parity connects all vertices.
Conditional on even parity, the link choices are independent.
The probability of an empty link is `1/2` for a double link and `1/8` for a link of size four.

If `Z` links are empty, the component count is `max(1,Z)`.
The conditional mean minus one is `E[Z] − 1 + Pr[Z = 0]`.
The split decreases the mean number of empty links by one half.
It increases the probability of zero empty links from `(7/8)^(L−2)/4` to `(7/8)^(L−2)/2`.
Thus

```text
f(G) − f(G′) = 1/4 − (7/8)^(L−2)/8.
```

Thus the cut conditions alone give no constant improvement at each split.
The example has parallel edges and vertices of degree above four.
A bound on the total cost of a sequence from a simple atom remains possible.

## Prices and repairs on a ring

**Question.** Do repairs at a single rail give the sharp bound on a [ring of unit paths](RingCosts.md)?

**Failure of sharpness.** Let `rᵢ` denote the reciprocal length of rail `i`.
Pricing each slot by the larger incident reciprocal gives the total `W`.
The [single-rail walks](RingCosts.md#a-single-inactive-rail) give a valid bound `1+1/(n+W)`.
These walks use all slots. Other walks can omit a slot.
On five rails of one step the bound is `11/10`, but the sharp ratio is `38/35`.

For lengths `2,2,10,10,10`, the cost increase can be below one.
Omit the slot between the first and last rails. Omit one step on the second rail.
The [walk without this slot](RingCosts.md#omit-one-slot) has zero rail excess.
The slot excess is `17/10−2(1/2)=7/10`.
The [price intervals](RingCosts.md#prices-for-the-lower-bound) include this test and give total slot price two.

**A restriction on the matching.** Use the prism with two cycles of odd length `n ≥ 5` and its fixed matching of rungs.
Contract the rungs to get a cycle with two copies of each edge.
Select a perfect matching of the prism. After contraction, delete its selected rim edges.
The deletions must preserve connectivity.

Each matching uses a rung since each rim has odd length.
Between successive chosen rungs each rim needs a perfect matching on a path.
This matching is unique and uses the same positions on the two rims.
Thus the deletions remove the two copies at each chosen position. Two such positions disconnect the cycle.

Each deletion set has at most two of the `2n` edges. Thus each distribution gives some edge deletion probability at most `1/n`.

A deletion probability of `1/2` on each edge is possible.
At each position, use a fair coin to select the copy to delete.
The deleted edges give an even set and the other copies give a spanning cycle.
The restriction to the fixed rungs causes the loss.

**Excess deletion cannot always be removed.** Give each labeled edge capacity one in each walk.
On [odd rings with long rails](RingCosts.md#one-copy-of-each-edge), each edge can have deletion probability `(n−1)/(2n)` or more.
With length `n²` the best common deletion probability tends to zero.
These examples also have [simple planar and simple bipartite versions](RingCosts.md#simple-graphs).
Without a limit on repetitions, two more copies preserve connectivity and parity.

**A price check without parity.** If all slot totals are even and positive, their excess is `P` or more.
This argument alone can fail. Five rails of length ten give `P=1/2`.
The [parity of the slot edges](RingCosts.md#even-slot-totals) forces an even rail in this example.
That rail pays `4/5` or more above its initial price.

**A mistake in the substitution.** A rail with no deleted steps can have a tip with two deleted rim edges.
With the full replacement graph at that end, the ports of these edges have odd degree.
The path rule must use the actual external pair at each vertex.

### Why greedy removal can lose a factor of n

**Attempt.** Remove a single lap with positive weight on all its arcs. Subtract the largest possible amount. Repeat until no lap remains.

**Sharp failure.** Take odd `n ≥ 3` and use [two states in each slot](RingCosts.md#a-circulation-with-two-states).
The entries below count transitions between departure states. Each slot has mass `n`.

| Arc | `00` | `01` | `10` | `11` |
| --- | --- | --- | --- | --- |
| Count | `1` | `(n−1)/2` | `(n−1)/2` | `0` |

Remove the all-zero lap. Only flips remain. An odd number of flips changes the initial bit.
The algorithm stops at one lap.

For a full packing, use one lap per slot. Use `00` at that slot and flip in all other slots.
The even number of flips closes each lap. In each slot the `n` tours use one copy of `00` and `(n−1)/2` copies of each flip.

**Limit of the loss.** The [Lean proof](RailRing/Greedy.lean) compares a maximal packing with all other packings.
If the residual is positive, its support is one two-lap pattern.
Each tour of a different packing needs an arc absent from this pattern.
The maximal packing used the full weight on these arcs. Each of its tours used at most `n` such arcs.
Thus its mass is a fraction `1/n` or more of the maximum.

The missing operation is an exchange of previous choices.
The [maximum packing proof](RingCosts.md#the-exact-packing-proof-in-lean) uses the fact that all maximum packings have the same residual weight at each state.
That fact does not hold for maximal packings.

## Three failures at a unit path

Use five cities `u,a,t,b,v`. Put weight one on `at,tb,uv` and weight one half on `ua,ub,av,bv`.
The point is the mean of two tours. The [path change](UnitPaths.md#the-change-at-one-city) gives the unit cycle `u,a,t,b,v,u`.

**Assign the two links independently of the outer edges.** Take two copies of that cycle.
All original counts must equal twice the original weights.
Suppose one copy puts its `v` contact at `a`. If its `u` link also goes to `a`, then `a` and `b` have odd degree.
There is no spare step to double. The link must go to `b`.
Thus the total link capacities alone do not permit an arbitrary assignment.

**Choose a fixed tip at a gap.** Omit `tb` from the unit cycle and double all remaining edges.
This connected even walk uses at most four times the new weights.
Restore both copies of the `v` contact at `a`. The original bound on `av` is two.
If both links from `u` still go to `a`, then `b` is isolated.
All degrees are even, including zero at `b`.
The [repair](UnitPaths.md#repair-one-row) doubles `ub` and pays for it with the two contacts at `a`.
It tests connectivity before the choice of link.

### Two paths can lose a parity constraint

**Replace the new city by another unit path.** Use the two triangles `acv,bdw` with half weights.
Give `ab,cd,vw` unit weight. This is the six-city prism.
The two unit paths `a,b` and `c,d` have one unit between them, split equally between `ac` and `bd`.

Replace these two contacts by a unit edge `ac`. Put all exterior contacts of the first path at `b` and of the second at `d`.
The new table is the mean of two tours.

```
b,a,c,d,v,w,b
b,a,c,d,w,v,b
```

The original table cannot be a tour mixture.
Each tour would contain the three unit edges. The cut between the triangles would have odd size three in that tour.
The [sharp metric](RailSharp.lean) has ratio `10/9` on the prism, whereas the new table has ratio one.

At a single new city the proof can charge each forced link to the opposite tip.
With two paths it must also respect the joint table between the two pairs of tips.
The change discards precisely the two missing pairs `ad,bc`. The separate totals cannot recover that constraint.

## Why the metric needs a correction

Take the mean of `u,b,a,v,w,u` and `u,a,b,w,v,u`.
Use `ab` as the unit path and put all links from `u` at `a`.
Half a unit on `av` moves to `bv`. The other external contact, at `bw`, stays in place.

**Retain the metric.** Give each positive edge of the initial mean cost one and all other pairs cost two.
The point is optimal at five, since each subtour point has total edge weight five.
The new point costs `11/2`. The new contact `bv` costs two.

**Use the cheaper link without the contact correction.**
On the same input, give each distinct pair cost two, or three if one city is `b`.
Every tour costs twelve.
Give the new link `ua` cost two and move `av` to `bv` at cost two.
Then `u,a,b,v,w,u` costs eleven, so no original tour is as cheap.
The [price rule](UnitPaths.md#a-direct-metric-proof) adds `c(ub)−c(ua)=1` to the moved contact.

A proof for the LP also needs a joint estimate.
Separate estimates `s ≤ m` and `h ≤ m` cannot allocate both reserves from `m`.
The [union of two minimum cuts](UnitPaths.md#the-change-preserves-an-lp-optimum) gives the missing sum bound.

### When the two links sum to less than one

The [single-city proof](UnitPaths.md) needs `x(au)+x(bu)=1`.
Two attempted replacements below concern smaller sums.

**Change only edges at the two tips.**
On twelve cities use these positive entries. Each name of two characters denotes an undirected edge.

| Weight | Edges |
| --- | --- |
| `1` | `ab, p1, q2, r3, t4` |
| `2/3` | `ap, br, zq, zt, zs, 12, 34` |
| `1/3` | `as, bs, pq, rt, s1, 23, 4s` |

The degrees are two. An exact check multiplied the weights by three.
Among the 2,047 cuts up to complements, the minimum count was six.
The 19 cuts of count six have rank 19 on the 19 positive edges.
Thus the point is extreme.

Fix all pairs away from `a,b`. Then the other degrees fix the sum of the two contacts at each outside city.
This gives `2/3` at each of `p,r,s` and zero elsewhere.
The two tip degrees then require `ab=1`.
No subset of three weights `2/3` sums to one. A common neighbor must remain.

**Charge only the moved contact.**
On six cities use `ab` of weight one, `au,bu,av,aw,vw` of weight `1/3` and `bk,uv,uw,vk,wk` of weight `2/3`.
Move `bu` to `au` and `aw` to `bw`.
Before and after this change the degrees are two and the minimum cut has weight two.

Give `a,v,w` the same location. Set its distances to `u,b,k` to `1,2,1`.
Set the distances on `ub,uk,bk` to `2,2,3`.
The initial tour minimum is seven.
Use the cheaper link `au` and charge the moved `bw` the amount `c(aw)+c(bu)−c(au)=1`.
The edge prices before shortest paths give the same fractional cost `23/3`.

But `u,a,v,k,w,b,w,u` costs six at these prices.
In the new shortest-path metric a tour costs at most six.
Thus the cost can increase in the lift.

One contact stays at `a`. The two at `b` move back to `a`.
This leaves `b` isolated.
The LP value is less than the cost of the initial point. The example tests this price formula only.

## Prescribed copies of a Hamiltonian cycle

Even on a simple bipartite quartic graph with a complement of squares, no fixed positive fraction of the walks can always equal the given cycle.
The [two-triangle construction](SquareComplement.md#a-limitation-on-the-prescribed-fraction) has maximum fraction `1/(L + 3)` for each integer `L ≥ 2`.
The upper bound uses one price table. A list that meets all edge budgets attains it.
For a general expansion, the [test at each walk count](PrescribedCycle.lean) gives the required budget on the original graph.

### Fixed walks on a quotient

The [cycle quotient theorem](ShortCycleQuotient.md) gives mean one on each cycle edge.
The [three squares](ShortCycleQuotient.md#why-the-exterior-walks-must-vary) can need this full allowance, even with minimum cut eight on the quotient.
Two opposite vertices have no exterior edges in each row. Thus no choice of square edges gives two thirds for this list.
The same graph admits a different list at two thirds.

The [hexagon obstruction](ShortCycleQuotient.md#why-pentagons-work) concerns a different restriction.
With odd degrees at all six vertices, internal connectivity costs seven edges or more in each row.
It remains possible to connect parts of the cycle through exterior edges.

## What the three walks must share

**Failure of an independent second assignment.**
Take three blocks with two ends each. Use the six-city prism with its three unit paths as blocks.
Name the two half-weight triangles top and bottom.

Select the two top edges from the first block.
Add the bottom edge between the other two blocks.
This is one possible [first assignment](Spine.md#the-first-assignment).
The last block has an arrival at each end.
Exchange top and bottom with probability one half to give the required means.

Take `P=Q` in each outcome.
This choice has the correct means but leaves the first block with no contact at one end in each outcome.
Each connected even spanning row with these contacts must use the first unit step twice or more.
Three rows require six copies, above the budget of four.
Independence also gives positive probability of this failure.
The [second choice](Spine.md#a-second-choice-at-each-source) depends on the arrival at the block.

**Failure of a fixed outer walk.**
Replace the three unit edges of the prism by unit paths `A,B,C`, each of length `L ≥ 7`.
Contract `A` and `B` together to one city.
The two contacts to each end of `C` combine to a unit edge. The result is a Hamiltonian cycle.

Require odd counts on `C` in each row.
On each path all counts have the same parity by even degree.
The sum of the degrees at the top triangle requires an even number of odd paths.
Thus exactly one of `A,B` is even.
An even path can omit at most one step, since two gaps isolate the cities between them.
Each row uses `3L−2` or more steps on `A,B` together, above the mean budget `8L/3`.
This excludes a lift of that outer cycle that keeps `C` odd.
The [three-path construction](RailHull.lean) can change which path is even.

**Limit of the order.**
Replace each city of the six-city prism by a pair of cities with a unit edge.
Put the initial unit contact on the first city and the two half contacts on the second.
The result has the required degree and cut bounds by the [block cut lemma](UnionCuts.lean).
It has a binary tree of tight cuts.
Use the six pairs as blocks and group each two blocks that share an initial unit edge.

A first assignment with the required means would give a tour mixture on the six contracted blocks.
The [prism parity test](#two-paths-can-lose-a-parity-constraint) excludes it.
No order of those blocks has all prefix cuts tight.
This rules out that assignment on the specified blocks. It gives no lower bound above four thirds.

### Exact counts can force a missing pair

Use two parallel edges at each step of the three unit paths of a prism.
Use paths `A,B,C` with two or more steps each.
The six edges on the top and bottom triangles remain single.
The top and bottom edges between the same two paths form a contact pair.

Consider three connected even spanning walks.
Use each individual edge one time in each of two walks. Omit it in the third.
The two parallel edges at a step are distinct.

**No walk uses all three contact pairs.**
This excludes a rule that lets only the third walk omit pairs.

A path is even in a walk if its step counts are even.
All its steps have the same parity by the degrees at the internal cities.
Each path is even in one or three walks because the three counts at each step sum to four.

Assume a path is even in all three.
At the top end, the three counts of incident triangle edges sum to four.
Each count is zero or two. One walk uses none. The same applies at the bottom.
These walks must be different.
A walk with no triangle edge at either end could not connect this path to the rest of the graph.

Each of these two walks needs the two edges of each step for a connection to the other end.
This leaves the third walk with no edge at an internal city.

Thus each path is even in one walk only.
The degree sum of the top triangle forces an even number of odd paths in each walk.
Thus each walk has one even path and two odd paths.

In each triangle, the walk uses the edge between the odd paths or the two edges through the even path.
That triangle has six uses in total. Each walk must use two edges.
Thus the walk omits the pair between the two odd paths.

These exact lists exist.
For each choice of the even path, use two copies at its steps and one at all other steps.
Use the two edges through the even path in each triangle.
Give the two odd walks on each path distinct copies at each step.

**Two ways to remove the obstruction.**

- Keep the limit of one use in each walk. Change the bottom triangle in each walk to the edge between the odd paths.
  Each walk uses all three pairs. Use each bottom edge only one time in the list.
- Keep the exact totals. Permit two copies of a single edge in a walk.
  In the table each string gives three counts in order `A,B,C`.
  For a triangle, use the edges across from `A,B,C` in that order.
  Use the path count at each step.

| Top | Bottom | Paths |
| --- | --- | --- |
| `110` | `001` | `112` |
| `012` | `210` | `121` |
| `100` | `011` | `211` |

Each row has even degrees, uses all three contact pairs and connects all cities.
At each step a count of two uses the two parallel edges.
Divide the two single uses between those edges.
The result has two uses of each individual edge.

A separate enumeration gives the same result for paths of length two.
There are `2⁶ · 3⁶ = 46,656` count vectors with zero or one for each triangle edge and zero to two for each step.
Of these, 36 are connected, even and spanning.
Only one unordered triple of these vectors gives all the required totals.
This count ignores the names of the parallel copies.

**Why these repairs do not justify a universal rule.**
A [replacement by two vertices](BinaryCuts.md#two-new-vertices-force-exact-use) forces the exact counts even if the input test permits doubles and slack.
At 45 vertices, no row of a valid triple can use all three central pairs.
With unrestricted distributions the [sharp maximum probability](BinaryCuts.md#how-often-must-a-central-pair-be-missing) is `3/(L+1)` on paths of length `L ≥ 2`.
This upper bound tends to zero.
The examples allow a triple when each row can omit a central pair.

[Two choices of labels](BinaryCuts.md#why-two-local-color-rules-fail) also fail.
A split can require a change to the inherited labels.
On eight vertices, different labels on the two incoming arcs at each stage force one walk to disconnect.
The table gives all four normalized choices and a solution without that restriction.

### A parity obstruction at ten branches

A different attempt chose two edges between the children at each branch.
At the central node with three branches it chose two edges between each pair of branches.
The proposed rule required **positive total use of each pair in each walk**.
This would connect each subtree internally. The next test disproves the rule, even with arbitrarily many walks.

Start with a triangle with one arc in each direction on each side.
Split a vertex into two children. Give each child one incoming arc.
Assign each outgoing arc to one child.
Add one arc in each direction between the children.
Use the following tree, with three branches at the center.

```
(0,8)    (1,7)    ((2,(4,(6,11))),((3,9),(5,10)))
```

The table gives the endpoints of the two arcs from each split.
For the center use the first three rows.
Treat the arcs as distinct undirected edges for the walks.

| Arc pair | Parity | Set for the parity check | Rows that omit the two arcs, respectively |
| --- | --- | --- | --- |
| `0→1, 1→0` | `01` | — | `1,2` |
| `0→5, 11→8` | `01` | `0,8` | `2,1` |
| `1→2, 9→7` | `01` | `1,7` | `1,2` |
| `10→6, 4→3` | `24` | `4,6,8,11` | `3,3` |
| `4→2, 2→4` | `02` | — | `2,3` |
| `10→9, 9→10` | `13` | `1,2,3,4,7,9` | `2,3` |
| `11→4, 4→11` | `03` | — | `1,3` |
| `7→1, 1→7` | `12` | `1,2` | `1,3` |
| `8→0, 0→8` | `04` | — | `3,2` |
| `9→3, 3→9` | `23` | `3,4` | `1,2` |
| `10→5, 5→10` | `14` | `0,5` | `1,3` |
| `11→6, 6→11` | `34` | `8,11` | `2,1` |

Let `b₀=0`. For the four rows with a dash set `bⱼ` to the parity of total use of that pair, with `j` the second digit.
An entry `ij` means parity `bᵢ+bⱼ` modulo two.
For a row with a set, add the degrees in the set modulo two.
The resulting cut cancels the two sides of the stated parity equation.

The ten different parity entries give the cut vector of a complete graph on five labels.
Each walk has six or fewer odd entries.
With mean at most `2/3` per arc, each pair has mean at most `4/3`.
If each count is positive, an even count is at least two.
Thus each entry must be odd with probability at least `2/3`.
This gives `20/3 > 6` as a lower bound on the expected number of odd entries.

The last column gives a repair on this graph.
Use each arc once in each of the two rows that do not omit it.
All three rows are connected, even and spanning, as direct degree and reachability checks show.
Row 3 omits the whole pair `10→6,4→3`.
Thus the requirement of internal connection at each branch caused the failure.
The graph here is an auxiliary graph. Half its arc counts need not give a subtour point.

### The cost of a separate law for each graph

The [assignment on a binary tree](BinaryCuts.md#from-a-real-point-to-a-graph) gives mean edge counts `2x`.
The proposed rule limited each arc of each possible graph to a mean of `2/3` uses.
This would give the bound `(4/3)x` before shortcuts.

The [ladder example](LadderPrices.md) excludes that step.
With exact use and no repetitions, each long chain limits the probability of a missing end pair.
On the ladder two chains limit two types of contact.
A third type requires a change of side in a cell, which consumes the allowance of a long bar.
Their total probability falls below the necessary value.
This excludes three exact subgraphs on 21 vertices and all exact distributions on 106 vertices.

A decrease in the mean counts could invalidate a test with negative prices.
The proof replaces 14 contacts by paths with positive prices.
Even with repetitions, the minimum walk cost is above the budget.

This graph has a three-edge cut. The initial point has minimum cut weight two.
A valid assignment for a point with all weights positive can include this graph.
A more selective assignment or a joint mean bound could avoid the obstruction.

### When two orders are necessary

Take three groups of four cities. Divide each group into two pairs.
Give a pair edge weight one. Between pairs in a group use `1/4`.
Between groups use `1/16`. Each city has degree two.

The only tight sets, up to complements, are singletons, pairs in the division and whole groups.
Here is a direct check. A split group with `k` cities on the selected side has internal cut weight `≥ k(4−k)/4`. A split pair adds `3/4` above that bound.
For `k=1,3` the contribution is `3/2`. For `k=2` the minimum is one.

Two split groups thus give more than two after edges between the groups.
With one split group, the other groups are whole or empty.
If one group is whole and the other empty, the edges between groups have cut weight two.

If they agree, take complements to make them empty.
The cut for `k=1,2,3` then has minimum `2,2,3` respectively.
At `k=2` equality requires a pair. With no split group a proper nonempty cut has weight two.

There is no tight set of size three. A block with tight suffixes therefore has at most two cities.
A tight prefix with four or fewer cities must increase to eight or more in one step.
This excludes **every** single order, even after a new choice of blocks.

[Two orders](Spine.md#two-orders-across-a-tight-cut) suffice.
Put one group on the red side and one pair in each of its arms.
Use each other group as an arm of two pairs on the blue side.
An integer check of all 4,094 nonempty proper sets gave the same list of tight cuts.

### Why a common pair can be impossible

Use the prism with three unit edges `A,B,C` and a half-weight triangle at each level, top and bottom.
Use its six cities as singleton blocks.
Put the two ends of `A` in separate red arms. Use `B` and `C` as the two blue arms.
The sides and all arm suffixes are tight.

Consider the [two first assignments](Spine.md#separate-choices) with the **same** pair of contacts across the cut.
Each assignment is a tour of its own blocks with the opposite side contracted.
Each contact must have its prescribed mean.

- On the red side each assignment contains the unit edge `A`. It selects one top and one bottom contact.
- Each blue assignment uses the two unit edges `B,C`.
  The edge between those arms uses the two top ends or the two bottom ends.
  Thus the two selected contacts at the cut lie on the **same** level.

No assignment from one list agrees with a member of the other.
This excludes all couplings of the lists.

The [three rows](Spine.md#three-rows-with-different-contacts) use the two pairs.
Red uses the first, blue the second and green the sum.
The second row on each side has two external contacts. The parity correction works for all contact locations.

### Why the inherited labels can block the next split

**The rule.** At a node of a [binary tree](BinaryCuts.md), the contacts between its two children have total weight one.
Use the three pairs of branches at the center in the same way.
Select two contacts for each group, with repetitions possible and mean counts `2x`.
Give each selection a label from `0,1,2,3`.

The sum of labels uses bitwise exclusive-or, written `⊕`.
Use distinct labels in each group and total label zero at each city.

For a nonzero label `i`, put that contact in the two rows other than `i`.
For a zero label, put two copies in the row omitted by the other contact of its group.
Each row meets each group, so it connects all cities.
Zero total label at each city gives even degree in each row.
The total over the rows has mean `4x`.

At a branch with children `A,B`, each child has one unit of inherited mass from the exterior of the branch.
Each of these lists is a packet. Its entries are the contact ends, with their masses.
Use label zero for an absent entry. Add labels on repeated entries.
Write `z(T)` for the sum of the labels in a subset and `μ(T)` for its mass.

The two packets have a common nonzero total label `h`.
The two new contacts between `A,B` must have label sum `h` to cancel this value.
The next split needs a common nonzero total in each new pair of packets.
Each entry `i` must also satisfy `Pr(z(i)≠0) ≤ 2μ(i)`.

**First attempt.** For each subset require `Pr(z(T)=h) ≤ μ(T)`.
By complementation this is equivalent to `Pr(z(T)≠0) ≥ μ(T)`.
The two packets can pass the test before a split. After the split all choices can fail.

Use three entries in each packet with masses `(4,8,4)/16` and `(7,5,4)/16`.
Put the first two entries of each packet in cell zero and the last in cell one.
The total label is `h=1`. The first three columns specify the old law.

| Labels in `A` | Labels in `B` | Probability | Possible `t` | Maximum score |
| --- | --- | ---: | --- | ---: |
| `010` | `230` | `2/8` | `0,2,3` | 1 |
| `023` | `302` | `2/8` | `0,1` | 0 |
| `320` | `001` | `1/8` | `2,3` | 0 |
| `320` | `111` | `1/8` | `2,3` | 0 |
| `331` | `320` | `2/8` | `2,3` | −1 |

All eight subsets in each packet pass the test. The six individual upper bounds hold.
Give the two new contact types `00,11` masses `1/4,3/4`.
Use a separate new entry at each end. Let `t` be the total label on `00`.
It cannot equal the sum on the first two entries of an old packet.
Also `Pr(t≠0) ≤ 1/2`.

Let `a` be the first old label in `A` and `b` the second in `B`.
The new tests on each of these entries together with its new `00` entry require

```
Pr(t≠a) ≥ 8/16,     Pr(t≠b) ≥ 9/16.
```

Thus the mean of `[t≠a] + [t≠b] − 2[t≠0]` is `1/16` or more.
The last two columns give the allowed values and the largest score for each outcome.
Their weighted upper bound is zero.
This example tests the local hypothesis. Reachability from a root is a separate question.

**Second attempt.** Use a joint test for each `S ⊆ A` and `T ⊆ B`.

```
Pr(z(S)=h or z(T)=h) ≤ 2 max(μ(S), μ(T)).
```

A failure occurs on an actual eight-city point.
Use cities `U,V,a,b,c,d,e,f`. Use the contact weights below.
The tree has three central branches `U,V,A ∪ B`, with `A={a,b,c,d}` and `B={e,f}`.
Split `A` into `ab` and `cd`.

| Group | Edges | Weights in fifths |
| --- | --- | --- |
| Center | `UV` | `5` |
| Center | `Ub,Ud` | `3,2` |
| Center | `Ve,Vf` | `3,2` |
| Between `A,B` | `af,de,cf` | `2,2,1` |
| Between `ab,cd` | `ac,bc,bd` | `3,1,1` |
| Final pairs | `ab,cd,ef` | `5,5,5` |

All other weights are zero.
Each degree is two. The minimum over the 254 nonempty proper cuts is two by direct integer enumeration.
Each tree cut has weight two.

Use five equally likely outcomes. In the first four select `Ub,Ud` with labels `0,1`.
Select `Ve,Vf` with the same labels. In the fifth use two copies of each of `Ub,Ve`, with labels `2,3`.
In all five use two copies of `UV` with labels `2,3`.

The means are correct. The two packets have labels `(0,1)` together or `(1,0)` together.
The only nonempty set of mass below one half on either side has mass `2/5`.
The two events occur together with probability `4/5`. Thus every joint test passes.

In the first four outcomes the old sum on `ab` is zero. The new contacts must include `af`.
The old sum at `e` is zero, so `de` is necessary too.
These outcomes use the full allowance for the two contacts. The fifth must use two copies of `cf`.

Now `b` has sum zero in the first four outcomes and needs a contact from `bc,bd`.
In the fifth outcome `d` has sum zero and needs `bd`.
Thus each outcome needs one or more contacts from `bc,bd`.
Their combined mean count is only `4/5`.
This excludes any continuation, even without the joint tests on the next packets.

**What repairs the example.** Keep the central contacts and change only the labels in the first four outcomes.
Give `Ub,Ud` labels `3,2` and `Ve,Vf` labels `2,3`.
The table gives the next choices. Subscripts denote labels.
The last column gives the sums at `a,b,c,d,e,f` before the final pairs.

| Outcome | Between `A,B` | Between `ab,cd` | Sums |
| --- | --- | --- | --- |
| 1 | `af₂,de₃` | `ac₂,ac₃` | `331111` |
| 2 and 3 | `af₂,de₃` | `ac₃,bc₂` | `111111` |
| 4 | `af₂,de₃` | `ac₃,bd₂` | `113311` |
| 5 | `cf₂,cf₃` | `ac₂,bd₃` | `223311` |

At each final pair use two copies of the edge.
Give it the two nonzero labels different from the common sum at its ends.
This cancels that sum. The 15 walks have total counts exactly `20x`.

The joint tests accept an inherited law with no extension.
The choice of labels above a split matters even when all contact frequencies are fixed.

## Projection and tour assembly

A point `x` satisfies the subtour constraints. The prescribed triple projection `y` satisfies the [metric price bound](SharpProjection.lean).
Membership of `y` in the convex hull of tours would suffice.
The [shortcut equations](MetricDetours.lean) also permit a different array of turns.

| Method | Why it stops | What survives |
| --- | --- | --- |
| Infer tour membership from known inequalities. | The [facet calculations](MetricBounds.md#tour-hull-tests-on-six-to-ten-cities) cover a fixed list at each size. At ten cities completeness of the cited list is conjectural. | Exact primal and dual checks for the listed rows. They give no conclusion at arbitrary order. |
| Set the use of each arm in proportion to `x`. | At [nine cities](MetricBounds.md#a-fixed-proportion-can-increase-the-factor), arm `7→0` has weight `1/3` in `x` and zero in each optimal array. | The factor increases from `12/11` to `23/21`. Each value is below four thirds. |
| Decompose all triple systems into unit systems. | [Triple parity](TripleParity.lean) would make an odd degree sum even. A [seven-city example](ProjectionGap.lean) also separates the projections. | The fractional minimizer has a decomposition into six tours. |
| Keep all triple marginals. | [Three deletions](#two-specified-deletions) can give a parity contradiction. | Two deletions always work. For a half-integral input, [a different choice of triples](HalfIntegralProjection.lean) satisfies all deletions. |
| Pack an integral triple projection into three tours. | [The Petersen expansion](TripleMultiplicity.lean) excludes all odd multipliers below the path length, with no restriction on how tours use a triangle. | The [same tensor](TriplePackings.md) admits all even multipliers. A tour mixture suffices for the metric bound. |
| Use one edge of each unit triangle in each of three tours. | [Permutation signs](BalancedParity.lean) rule this out at even order. | One tour can use two edges of a triangle. A second tour can use none. |
| Fix one cut at a time by exchanges between covers. | [Minimization for a cut](LayerMinimum.lean) can put all departures from that cut in one orbit. The next exchange can increase the first cut count. | A cover must have [one orbit](ConnectedLayers.lean) to be a tour. |
| Apply the integer theorem for one tour to each member of a fixed list of exterior tours. | The [three-tour example](EndpointParity.lean) has an assignment after duplication and none before duplication. The joint city budgets couple the choices. | A distribution can use more copies. Tour hull inclusion remains open. |

The [denominator distinction](MetricBounds.md#what-an-integer-decomposition-would-prove) matters in a search for counterexamples.
Failure to split `3qy` into `3q` tours leaves open a split of `3qty` into `3qt` tours for some positive integer `t`.
The latter suffices for membership.

### The cost of one successful orientation

**Lean reduction.** It suffices to select a single orientation of each half-integral input for the projection proof.
The [two-cycle theorem](OrientationTest.lean) gives a limit to the benefit of this choice.
Even on extreme points with one triangle, one other odd cycle and paths of length two, it requires the universal connected parity-cut theorem.

Each doubled step [forces both directions](ForcedArcs.lean).
The remaining choices can reverse the caps. They preserve the undirected edges.
The [single uses of each tour](TourOrientation.lean) give a connected even subset with the required edge bounds.
The [insertion](InsertionCuts.lean) projects these subsets onto the original graph.

The orientation conjecture remains open.
The [direct metric test](TwoOddCycles.md#why-the-metric-bound-is-equivalent) permits repeated edges after contraction.
No implication from the metric bound to the subset bound follows here.

### One law for all orders on a cubic line graph

The [law for simple cubic graphs](CubicLineGraphs.md) has a uniform odd pair at each label.
Thus all port orders have split probability `2/3`. The same assertion for multigraphs fails.

**Written obstruction.** Use an [odd ring of parallel pairs](ParallelLineGraphs.md#why-the-order-can-matter).
Simultaneous orders force one mark in each triangle.
When all links have marks, the two bits at each parallel pair must agree.
They must differ across each link. An odd ring precludes these choices.

The [construction for a specified port order](ParallelLineGraphs.md) allows zero or four odd incidences at some labels.
It protects one label and gives the strict metric bound.

### Three subsets at a single price table

**Written obstruction.** Replace each edge of the Petersen graph by a path of 18 doubled steps.
Use the [free bipartite blocks](PricedMatchings.md#paths-and-marks) and price each step edge at one.
The three subsets must contain each vertex two times.
The color bits then have constant sum modulo two along the Euler circuit.

Each path splits in zero or two rows. If all split in two, their first two bits give a proper three-edge-coloring.
The Petersen graph has no such coloring. Thus the three rows have 17 or more unsplit paths in total.
The [cost bound](PricedMatchings.md#why-mixtures-of-triples-can-fail) gives a total of 1082 or more. The allowance is 1080.

The same lower bound applies to mixtures of equal-weight triples with zero sum modulo two.
For length 153 with marks, even [five arbitrary weights](PricedMatchings.md#arbitrary-weights) fail. Six equal weights suffice.
The [positive theorem](PairedPrices.md) permits a separate connection in each row.
Its cut assumption excludes the obstruction.
The [subcubic result](SubcubicPrices.md) keeps the list length from the even link sets.
For these graphs it gives six rows.

### Signed comparisons on two binary bases

The [signed comparison theorem](SignedTurns.lean) permits a choice of equality or inequality on each edge of a graph of degeneracy two.
A partition into two independent sets of binary forms does not suffice for an extension to linear equations.

**Written obstruction.** Use bits `a,b,c,t`. Specify one for each form below except `t`, where the target is zero.

```text
a, b, c, a+b, b+c, c+a, t, a+b+c+t
```

The sets `{a,b,b+c,t}` and `{c,a+b,c+a,a+b+c+t}` are bases.
Each determines all four input bits.

For odd `a+b+c` the first six tests have three successes. The last two give at most two.
For even `a+b+c` the first six have zero or four successes. The last two give one.
Thus no assignment has more than five successes. A probability of two thirds on each test needs mean `16/3`.

The [fixed list proof](SubcubicPrices.md#how-to-keep-the-list-length) uses the graph of comparisons.
This example has a form with four terms. It does not give a counterexample to the price test.

### Independent changes on one Euler circuit

The [cheaper color test](CheaperColor.md) prescribes only the probability of a change at each vertex.
Independence of these changes can cost too much. This is a written counterexample at arbitrary order.

Use `m ≥ 6` blocks. Each block is `K₄,₄` on shores `a₀,…,a₃` and `b₀,…,b₃`, with edges `a₀b₀,a₁b₁` removed.
Join `b₀,b₁` to `a₀,a₁` of the next block in that order.
Interchange the two destinations at the last gap. Each of these `2m` external edges has price one. All other prices are zero.

The graph is simple, bipartite and quartic. A cut through a block contains three or more internal edges.
A singleton loses at most one edge of the complete bipartite graph. Each cut with two or more vertices on each side has size six or more before the deletions.

Each cut in the full graph is even. A nontrivial cut through no block crosses two or more gaps.
Thus the minimum cut is four.

In each block use the trail `a₀ b₂ a₂ b₀`.
The remaining edges are connected with only `a₁,b₁` of odd degree. Use an Euler trail from `a₁` to `b₁` on these edges.
The interchange at the last gap links the two laps into one Euler circuit.

Let `J` be the `4m` vertices on the first trails.
For each gap the arc between its two external edges contains one trail from each block.
Each vertex in `J` occurs one time on this arc. The other vertices occur zero or two times.
The colors at that gap thus differ if and only if `|D ∩ J|` is odd.

With independent inclusion of probability `2/3` the probability of odd parity is

```text
(1 − (−1/3)^(4m))/2 < 1/2.
```

With odd parity each color costs `m` after free connections.
With even parity each gap that a repaired color uses has a cost of two or more.
Connectivity requires a minimum of `m−1` gaps.
The expected minimum price thus exceeds `(3m−2)/2 ≥ 4m/3`.

The [three-subset construction](CheaperColor.md#three-subsets-for-paired-edges) meets the bound on this graph.
There is also a law of cost `m`. Mix the uniform distributions on subsets of `J` of sizes one and `4m−1` to give each vertex probability `2/3`.
Give each remaining vertex the same probability. The gap parity is odd in each row.
No obstruction to the general subset test follows.

### Single edges at every port

The [port test](OppositeTours.md#when-the-single-edges-meet-each-port) has a counterexample for each even `n ≥ 6`.
This written obstruction concerns a fixed rotation and a restriction on the rows.

Use a doubled cycle on `n` labels with one cap, the word `0,…,n−1,0,…,n−1`.
Edges at distance `n` are parallel copies.
The singles must meet each port. Thus the deleted cap edges give a matching on the ports.
The two occurrences of each label have the same deletion status.

If each port has a deletion, each perfect matching of the cap is invariant by a shift of `n`.
If some ports have no deletion, each run of ports with a deletion has even length and a unique matching.
The shift maps the set of runs to itself. Thus deletions remove full parallel pairs.

Removal of `h > 0` pairs leaves `h` components. Each doubled connector costs two at unit prices.
Net savings are at most `2h − 2(h−1) = 2`. With no deletion the savings are zero.

Replace one occurrence of `r = 0` by `u,v`. Add the triangle `r,u,v`.
The [insertion](InsertionCuts.lean) keeps the minimum cut at four. The cap lengths are `2n+1` and three.
Give each edge of the doubled cycle price one, each of `ru,rv` price `n−2` and the two copies of `uv` price zero.

* At most one of `ru,rv` has a deletion. If one does, the third triangle port has none.
  The unchanged visit of `r` has one deletion. The replacement visit loses one external edge.

  Contract `r,u,v` to `r`. The singles meet each port and the connectors give a connected extension.
  Net savings are at most `2 + (n−2) = n`.
* If `ru,rv` have no deletion, the two edges at the unchanged visit of `r` remain.
  After contraction each label loses at most two incidences. At most `n` edges of the doubled cycle have a deletion.
  There are no savings on the new edges.

The load bound requires mean savings of `(4n−4)/3 > n` or more. No such law exists.

**Rows that can omit a port succeed on the same rotation.**
On the doubled cycle select `r` and two other distinct labels.
For each, use two complementary Hamiltonian rows with that label as the only mark.
Keep one copy of each step. Change copies at labels `1,…,n−1` unless the label is the mark.
The cap crosses to the other copy on return to zero. Thus zero is marked if and only if all other choices alternate.

Use the six rows with equal weights. Each edge has frequency one half. Each selected label is unmarked in four rows.
Make two copies of each row. Keep its edges from the doubled cycle.
Let `a` denote the long edge `uv` and `b` the triangle edge `uv`.

* If `r` was marked, add `ru,rv`. Add `a` if and only if the replacement visit has no external edge.
* If `r` was unmarked, one of `u,v` has an external edge.
  Select `u` in one copy and `v` in the other. Add the edge from `r` to the selected label and add `b`.
  Add `a` if and only if the selected label has the external edge.

The new edges connect the three labels. Degrees are even and each row marks one of these labels.
Each of the three is unmarked in eight rows. Each triangle edge occurs eight times. Edge `a` occurs at most eight times.

These twelve rows satisfy the [subset test](SplitTours.md#a-test-on-the-contracted-graph) without a doubled connector.
The example gives no failure of tour membership.

### Odd multipliers for integral triples

Use a cubic graph with a path of length `L ≥ 2` for each edge and a triangle for each vertex.
The [projection](RailTriples.lean) uses the triples of successive path cities and one triple at each tip.
The [packing theorem](RailTripleCover.lean) identifies all possible multipliers below `L` with the perfect matching cover multiplicities of the graph.
On the Petersen graph, these multiplicities are even. At `L = 2`, the projection needs six equal tours on 45 cities.

The [switches](RailTripleSwitch.lean) use other rows to restore the direct and shortcut edge counts.
The fixed matching method can fail on [two odd cycles](#prices-and-repairs-on-a-ring).
That failure concerns a restriction on the matching. It gives no separation from the tour hull.

### Single uses on arbitrary cap cycles

The [walk test](SplitExpansion.lean) allows a repeated cap edge to connect two components.
The removal of double uses can disconnect a walk. For example, a doubled spanning tree loses every edge.
This example concerns one row. It does not rule out a different distribution.

In a [packing of the integral projection](SplitTours.md), each double use fills both incidences at the head tip.
The [cut argument](OddCapEdges.lean) therefore keeps the single uses connected.
The [converse](SimpleSplitTours.lean) requires only the row quotas and even totals on each arc.
At length two, both end exchanges need both end steps.
The [choice of duplicates](CapRowCounts.lean) protects at least half of the rows with just one outgoing single use at the tail.
This gives [disjoint choices](EndExchanges.lean) for both ends, including the reserve for mergers.

### Three retained rows and three walks

Three exact walks need not come from a retained list of length three.
For two pentagons in [Petersen order](KleinWalks.md#a-flow-can-exist-without-three-retained-rows), the list would give a three-edge-coloring.
The [flow test](KleinWalks.lean) still gives three walks. A zero side color permits a doubled side.
Conversely, [triangles can exclude the flow](KleinWalks.md#triangles-can-exclude-a-flow) regardless of port order.
With at least two steps per path this excludes three walks before shortcuts.
The four-thirds bound with more walks still holds.

### One whole alternating color in each row

**Written obstruction with a direct check.** In the complete bipartite graph with parts `0123` and `abcd`, use this Euler circuit.

```text
0 a 2 c 0 b 2 d 1 a 3 c 1 b 3 d 0
```

Color successive edges alternately. Each color gives two disjoint four-cycles.
If a connected even subset contains one whole color, the other selected edges must form an even subset of the other color.
It must contain at least one of those four-cycles for connectivity.
Thus each such row has at least twelve edges. The sum of the edge bounds gives a mean of at most `32/3`.

Without the restriction, delete one cycle in each row.

| Deleted cycle | Retained edges |
| --- | ---: |
| `1 b 2 c 3 d 1` | 10 |
| `0 b 3 a 2 d 0` | 10 |
| `0 a 1 c 0` | 12 |

The cycles partition the edges. Their complements are connected and even.
At each visit the two adjacent edges belong to different deleted cycles.
Thus two rows have odd incidence at that port and each edge occurs twice.
The [tree proof](SplitTours.md#three-tours-from-a-tree-of-cycles) needs a Hamiltonian color and permits two rows to change both colors.

### Equality in the connected parity-cut bound

**Written obstruction.** Use the [two odd rims](RingCosts.md#one-copy-of-each-edge) with `n ≥ 5` odd and path length `n²`.
The best common deletion probability is below one third. A separate lower bound of `(n−1)/(2n)` on each deletion probability is possible.
This difference persists for simple bipartite graphs of minimum cut four.

Take one Euler circuit as the cap cycle. A port law with exact use probability two thirds would give the excluded common deletion probability.
In the [universal equivalence](SplitTours.md#connected-parity-cuts), the projection keeps only an upper bound.
The [tour construction](CapRowCounts.lean) supplies missing uses in pairs. Thus exact tour means do not require exact edge means in the port test.

### Two specified deletions

**Written proof without Lean.** Start with [real triple weights](MetricBounds.md#the-construction) `λ` on `n ≥ 4` cities.
Select two different cities `a,b`.
There is a distribution on sets of `n` triples with inclusion probabilities `λ(T)`.
In each sample, the deletion of `a` or `b` gives `n − 3` surviving triples.
For each deletion, each set of `s ≥ 2` surviving cities contains at most `s − 2` of these triples.

At each of the two cities, select an order for its incident triples.
For these orders the distribution can also control all prefix counts.
For each prefix the count in each sample is the floor or ceiling of its mass.
With the shared triples first, the pair count is `floor(3y(a,b))` or `ceil(3y(a,b))`.

The deletion constraints correspond to [sparsity matroids](https://arxiv.org/pdf/math/0703921#page=30).
The argument below proves integrality directly, as in [Edmonds's intersection theorem](https://math.mit.edu/~goemans/18453S17/matroid-intersect-notes.pdf#page=7).

**The polytope.** Use one variable `z(T)` for each triple, with bounds zero and one and total sum `n`.
For each `r ∈ {a,b}`, let `Dᵣ` contain the triples that avoid `r`.
Set `z(Dᵣ) = n − 3`. Add the prefix bounds above on the other triples.

For each nonempty family `X ⊆ Dᵣ`, let `V(X)` be the union of its triples.
Write `z(X)` for the sum of its coordinates. Use this inequality for each such family.

```text
z(X) ≤ f(X) = |V(X)| − 2.
```

These inequalities are equivalent to the internal bounds after deletion.
The point `λ` satisfies them because `V(X)` excludes `r`.
The degree equations give total mass `n` and mass three at each chosen city.
The internal bound on a single triple gives `λ(T) ≤ 1`.

**Integral blocks.** At a vertex of this polytope, fix one of the two cities.
If two tight families intersect, their intersection is tight.
Indeed, `f(X ∩ Y) + f(X ∪ Y) ≤ f(X) + f(Y)` when the intersection contains a triple.
Additivity of the weights gives equality in this inequality and in the bounds for the union and intersection.

The full family `Dᵣ` is tight.
For each triple in it, select the smallest tight family that contains the triple.
Group triples with the same smallest family into a block.
Each tight family `X` is the disjoint union of the blocks for families `Y ⊆ X`.
In order of increasing family size, subtract the masses of the blocks for `Y ⊊ X` from `f(X)`.
Thus each block has integral mass.

At the incident triples, end a block at each tight prefix. The full prefix has mass three.
This gives two partitions of all triples, one for each chosen city.
Each block has integral mass. Each tight constraint other than a coordinate bound is a sum of block equations on one side.

**Integrality.** Use the two partitions as the sides of a bipartite multigraph.
For each fractional coordinate, connect its two blocks with one edge.
A block cannot have only one edge because its mass is integral.
If a fractional coordinate exists, discard isolated vertices.
The minimum degree of two or more gives a cycle, possibly two parallel edges.

Use signs `+, −, +, −, …` on the cycle.
Change the coordinates by a small amount with these signs or with all signs reversed.
Each change keeps all tight constraints at equality. The other inequalities have positive slack.
This gives two different points of the polytope with midpoint `z`, which contradicts extremality.
The convex combination of integral vertices that gives `λ` supplies the distribution.

**A forest option.** For `n ≥ 5`, a forest requirement can replace the prefix bounds at one or two cities.
For each incident triple, connect its other two cities.
Use the same inequalities `z(X) ≤ f(X)` on nonempty families of incident triples.
These are the forest inequalities because `V(X)` includes the chosen city.

For `V(X) = V`, use `λ(X) ≤ 3 ≤ n − 2`. For smaller vertex sets use the internal bounds.

Use the family of all incident triples as the top family of mass three.
Its intersection with each smaller tight family is that smaller family. Thus the same block argument applies.
At four cities the three edges give a triangle.

**Why three deletions can fail.** In the [eight-city system](TripleParity.lean), mark the first three cities.
Each positive triple contains one or three marks. A triple of zero weight has zero inclusion probability.
Thus each triple in a sample of positive probability survives two or zero of the three deletions.

The sum of survivor counts is even, regardless of the sample size.
The three deletion tests need `3 × 5 = 15` survivors in total.

### One deletion with specified centers

**Written proof without Lean.** Give each triple `T` three weights `w(T,i) ≥ 0`, one for each possible center `i ∈ T`.
Their sum is `λ(T)`. Each city has total center weight one.
The [balanced turns](BalancedTurns.lean) supply such weights for a real subtour point.

Keep the deletion constraints at `a` and the bounds of one on individual triples.
Replace the second deletion by a requirement of one triple at each center.
Use coordinates `(T,i)`. Each triple constraint uses the sum for its three centers.

The blocks on the first side contain all copies of each member triple.
Use a block for each incident triple at its bound of one. Group the other incident triples in one block.
Use the center classes as the second partition. Their masses are one.

The same cycle proof gives a distribution on sets of triples with all marginals `w(T,i)`.
Draw two arcs from each center to its other cities.
After deletion of each `v ≠ a`, all surviving cities have a directed path to `a`.
If the set `S` of cities without a path is nonempty, all its center triples lie in `S ∪ {v}`.
That set excludes `a`. Its internal bound of `|S| − 1` rules out those `|S|` triples.

The number of incoming arcs at a city other than `a` can vary.
For example, set `w(T,i) = λ(T)/3` in the eight-city system above.
Two incoming arcs at all cities in each sample would give degree three at all cities.
This contradicts [triple parity](TripleParity.lean).
Thus one deletion does not give the degree hypothesis of the [integer triple theorem](UnitClosure.lean).

### Which arm marginals admit integral triples?

**Written consequence of the orientation theorem.** Let `x` be a real subtour point on four or more cities.
Each integral system must satisfy all triple constraints and have one triple at each center.
Draw two arcs from each center to its other cities.
A distribution with arc probabilities `x(i,j)` exists if and only if `x` belongs to the convex hull of half-integral subtour points.

For a half-integral point, use the [orientation](QuarticOrientation.lean) and its reversal with equal probabilities.
Each direction gives integral triples. Each edge has `2x(i,j)` copies in total.
The reversal gives the required marginals. Convex combinations give the result on the hull.

In the other direction, each sample has two incoming and two outgoing arcs at each city.
The internal triple bound gives two or more exit tails on each proper shore of two or more cities.
A singleton has two outgoing arcs. Cut balance gives four or more arcs across each cut.
Half the undirected arc counts give a half-integral subtour point. Their mean is `x`.

The [endpoints of the 14-city segment](HalfFaces.md#two-cuts-prevent-the-changes-on-14-cities) are extreme and fail half-integrality.
Thus the requirement on arm probabilities excludes some real inputs.
This leaves the first closure question open for general fractional triple weights.

## Geometric certificates on road data

The [road experiments](experiments/README.md#decisions-on-the-input-costs) tested 15 tables.
The checker accepted 146 of 480 cut proposals, zero of 480 proposed potential signs and two of 1,369 proposed stars.
An exact negative quadratic value excluded positive semidefiniteness for each of the 15 fitted residual matrices.
The accepted cuts used the input costs directly.
The [time comparison](experiments/README.md#time-to-an-accepted-cut) measures a search for a certificate. It gives no proof of a repeatable decrease in tour solution time.
