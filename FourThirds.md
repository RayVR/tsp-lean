# The two open statements in Lean

[General statement](SymmetricLimits.lean) · [Half-integral statement](FourThirds.lean) · [Geometric reduction](BoxCovers.md)

## What counts as a proof

| Scope | Required theorem type |
| --- | --- |
| All symmetric metric instances | `SymmetricLimits.FourThirdsBound` |
| All half-integral instances | `SymmetricLimits.HalfIntegralBound` |

**The two types are open propositions.** A definition gives the goal.
To use an equivalence, first prove the statement on the other side.

The general goal requires a tour for each feasible subtour point `x` and each symmetric metric `c` on the same finite set.
The cost of the tour must be `≤ (4/3)c·x`.
Different metrics can give different tours.

The [feasibility conditions](FractionalCuts.lean) are symmetry, a zero diagonal, nonnegative entries, degree two and cut weight `≥ 2` on each nonempty proper set.
The objective takes half the sum on ordered pairs. Thus each unordered pair contributes one term.
The [tour](RealTourExchange.lean) consists of a start city and a list of all other cities without repeats.
The path cost includes the return to the start.

The metric can give distance zero to different cities.
The half-integral statement adds one condition. Each entry of `2x` must be a natural number.
For three or more cities the cut on two cities gives `x(i,j) ≤ 1`.
Thus the possible edge weights are `0, 1/2, 1`.

## Can a finite instance attain the conjectured worst ratio?

[Each instance with ratio above one](TourAmplification/README.md) gives an instance with a higher ratio.
The proof applies to real weights and can preserve half integrality.
At ratio `≥ 4/3`, [the new order](TourAmplification/Increase.lean) is at most `12n + 2`.
A finite maximum at that value is impossible. An increasing sequence could still have a limit above four thirds.

The [joint walk inequality](TourAmplification/Tours.lean) asks for one closed walk and two open walks.
The total cost must be at most four times the cost of one fractional path.
This test applies to arbitrary nonnegative edge costs and has no degree equations.
It gives the full conjecture in each domain. [Independent cost bounds](TourAmplification/README.md#why-the-two-constants-do-not-suffice) cannot give the required sum.

For [one closed walk and one open walk](TourAmplification/PairBound.lean) the sum is at most `2M + L ≤ 3L`.
Here `M` is the minimum cost of a spanning tree. The estimate is sharp on paths.
A [single vector of edge weights](TourAmplification/Minimum.lean) gives the exact mean cost to change parity for each law of one destination.
The open step includes two free terminal leaves at the same city.
Then the two walk costs equal the initial tour cost.

A single fractional vector on a [split graph](TourAmplification/README.md#a-cut-formula-for-connected-walks) gives the exact cost for specified visits.
The [cut criterion](TourAmplification/Force.lean) decides when parity alone forces connectivity after projection.
The choice of visits remains open. [Independent lists](TourAmplification/README.md#why-the-lists-can-cost-more-than-three-times-the-fractional-path) can cost too much.

[Two links of mass one half](TourAmplification/README.md#eliminate-the-prices-of-two-links) allow exact elimination of the two prices.
Four walk costs on each side suffice.
A [common convex combination](TourAmplification/Orders.lean) permits the two orders of the links.
The unresolved question concerns compatibility for arbitrary weighted graphs.

## What if three times the point is integral?

A [binary tree of tight cuts](ThirdCuts/README.md) suffices at arbitrary depth.
Each edge copy of `3x` occurs in four of nine connected even spanning subgraphs.
The [same nine tours](ThirdCuts/Tours.lean) have total cost at most `12 c·x` for each symmetric metric.
The proof preserves a choice for two children at each split.
It requires the tree and the denominator condition.

A different construction applies when each edge of a 3-edge-connected cubic bipartite graph has weight `2/3`.
Mark the four-edge cuts inside perfect matchings. If these cuts do not cross, [nine walks](CubicShores/README.md) use each edge at most eight times.
The [tour ratio](CubicShores/Tours.lean) is at most `4/3 − 2/n` for `n ≥ 6`.
The [square expansion](CubicShores/Squares.lean) permits independent light weights from one third to one half.

## What if one factor has few cycles?

On a loopless quartic atom, [three walks](FactorBridges/README.md) suffice if one factor has at most three cycles.
Each edge occurs twice. Each pair from opposite factors has odd total use twice.
An alternating choice on the cap circuits gives [three fixed tours](FactorBridges/Tours.lean) for all symmetric metrics.
The [two remaining walks](FactorBridges/Residual.lean) tolerate four exceptional vertices.

## What if the two cycle counts are unbounded?

For two square factors on a simple atom, the [half point belongs to the tour hull](SquareSwitch/Hull.md).
A [single list of Hamiltonian cycles](SquareSwitch/Hamilton.lean) gives the exact mean cost for all signed symmetric costs.
[Fix two square choices](SquareSwitch/Prescribe.lean) and all other switches can retain their exact half frequencies.
This statement concerns the graph before expansion of its vertices into paths.

For each fixed expansion bound, [three walks](StableTrees/README.md) suffice on quartic graphs of sufficiently large girth.
The proof selects [separated connectors](StableTrees/Select.lean) and partitions the residual copies between two walks.
The [three tours](StableTrees/Tours.lean) permit paths of arbitrary lengths in the expansion of the contracted graph.
At girth four the proof needs lower bounds on cuts that miss a factor.

[Three walks across sparse cuts](SparseCuts/README.md) permit unbounded ratios of shore size to cut size.
A cut with sixteen edges can have two arbitrarily large sides.
The theorem requires girth six, two cut bounds and a large width on cuts that miss the first factor.
The [same three tours](SparseCuts/Tours.lean) work for all symmetric metrics.

For [two even factors](SquareSwitch/README.md), one cut test assigns weight three to square edges and two to all others.
Each cut that misses a fixed factor or a mixed row must have weight 24 or more.
[Different weights](SquareSwitch/Weights.lean) for the two types of row can also work.
For square factors, width six on fixed rows and twelve on mixed rows suffices.
On atoms with square factors, width eight on fixed rows alone suffices.

The [same list](SquareSwitch/Walks.lean) meets the quota on each pair of incident edges and saves four specified edges.
The [tours](SquareSwitch/Tours.lean) permit arbitrary visits and path lengths.
The [written applications](SquareSwitch/Cuts.md) include a family without squares and a family that needs the six-edge allowance for the specified factors.

## Which estimates survive a join?

The cost of a join is a common issue for the two conjectures.
The [ratio approaches one](GirthTours/README.md) at large girth with a fixed expansion bound.
Without this bound, [logarithmic girth](GirthTours/Logarithmic.md) permits a ratio near four thirds at degree four.
Most of the cost can occur on the edges between pieces.

* **Inside a piece.** The [six factors](FactorSwaps/SixFactors.md) permit six-cycles with common edges.
  The proof counts the components in all six factors together. The theorem needs small shores at cuts of sizes four, six and eight.
* **At four edges.** The [four-state law](TurnJoins/README.md#four-states-at-a-cut) includes the constant state and the three splits.
  Agreement on this law permits repeated joins of the specified pieces.
  A [second estimate](TurnJoins/README.md#why-the-repair-budget-survives) pays for the joins with a repair allowance of `199/1200` for each edge.
* **At six edges.** With fixed prices and colors, [three interior choices](Complementary.md#three-interior-choices-at-a-six-edge-cut) suffice for a clean cut.
  For prescribed state probabilities, [the flag theorem](BoundaryFlags.md) gives the cost.
  [Two sums](BoundaryPrices/README.md#the-two-sums) suffice for a common repair budget on an atom with six distinct interior ports.
  They include the [initial cost of visibility](BoundaryPrices/Pool.lean). Each coloring can have a different cost.
  One choice of [three bits](BoundaryPrices/README.md#three-bits-for-the-last-repair) counts the last repairs for each coloring.
* **With a common budget.** In [two cubic blocks](CubicLinks/README.md#why-the-internal-budgets-fail) each internal budget fails for the specified rows.
  Six links suffice for the joint repair.
  For [a network of these blocks](CubicLinks/README.md#the-exact-test-on-a-network), each partition into `m` groups needs `6(m−1)` available links or more.

**A test of the limit.** The [four-block atom](Complementary.md#sharp-rooted-allowance-on-four-blocks) has twelve links.
With one color for all links, these six factors need eighteen. Thus the doubled repair test fails for these factors.
[Other color choices](BranchRows/SixPrices.lean) give the two rooted price inequalities on that graph.
With [one or two clean boundaries](Complementary.md#exact-cost-of-a-clean-boundary-on-four-blocks) the sharp allowances are $1/114$ and $1/102$.
These values use a written proof and exact certificates.

The [passing triple](BoundaryPrices/RootTest.lean) needs visible laws with the root probabilities and a nonpositive mean sum of signed vertex prices.
The open step is to construct these laws with the two bounds for each test.
The [fixed internal frequencies](BoundaryPrices/README.md#the-missing-local-laws) leave at most half an edge of total interior capacity after visibility.

## A common space for the two optima

The [binary matrix formulation](Hamming.md) uses the same target and the same step costs for each optimum.
All group seminorms give the tour optimum. Nonnegative sums of binary linear tests give the LP optimum.
The [general equivalence](HammingTargets.lean) asks for retention of three quarters of the target length.
The half-integral test keeps the specified point in the price bound.
A proof of either comparison still has to establish the bound for all inputs.

The [projection theorem](DemandBits.md) uses a logarithmic number of rows for fixed accuracy on the same cities.
For `h > 2` and each metric minimized at the specified point, the LP optimum remains exact.
The tour bound has an additive error relative to the cost of the specified point.
A proof at factor `4/3` must control this error.

If the labels can use the metric, [two data bits](LaminarBits.lean) and one parity bit suffice for the LP optimum.
The [comparison with three rows on the LP side](TwoBitComparison.lean) is equivalent to the full comparison.

The [two circle test](ResidueLabels.md) keeps the cities and uses an alphabet of size `h⁴` for each fixed accuracy.
For arbitrarily large `h` test the perimeters at each price level and the total rise for all real heights.
The [pointwise equivalence](ResidueTours.lean) permits a height budget of `(4/3 + 1/h)c·x`.
The joint choice of increments and initial labels remains open.

## A test without prices

The [unweighted test](CurrentPacking.md) assigns a vector of residues to each edge.
All edges use the same set of allowed vectors.
The signed sums equal the vector of twos at all but a small fraction of vertices.
The [equivalences](PackingNetworks.lean) use no metric. The open step is a common assignment on each graph.

## Expanders

An [asymptotic bound on expander families](ExpanderTours.md) gives the exact conjecture.
Fix an expansion rate and a positive error in the ratio.
The [equivalences](ExpanderTours.lean) require a bound only above a size threshold that can depend on both.
The statement at degree four gives the half-integral conjecture.
The statement at all sufficiently large even degrees gives general four thirds.

At [each even degree](GirthTours/README.md) the ratio is at most $1+2/L-2/n$ for sufficiently large girth $L$.
For a fixed expansion rate, [one threshold](GirthTours/Limits.lean) suffices for all degrees and each specified positive error.
At girth six the condition $12K\le d+3$ gives $4/3-2/n$.
The full test permits squares and arbitrarily large $K$ for each $d$.

A [sparse set of edges](GirthTours/ShortCycles.md) can cover the short cycles.
If it meets all cycles of length at most six, let $b$ bound its degree.
For $d\ge5$, $46b+1\le d$ and $16K\le(d-b)^2$, [one list of $6d$ tours](GirthTours/ShortCycles.lean) gives four thirds.

[Logarithmic girth alone](GirthTours/Logarithmic.md) permits all ratios between one and four thirds at degree four.
The [Lean proof](GirthTours/Logarithmic.lean) has one [external input](GirthTours/Logarithmic.md#the-graph-input) on the pieces.
The cost can occur mainly on the joins.
For general four thirds the [expander test at degrees one more than a prime](GirthTours/PrimeDegrees.lean) suffices at all sufficiently large such degrees.

At degree four an [exact theorem](TenCutTours.lean) gives twelve tours on a class of bipartite graphs.
The [cut hypotheses](TenCutTours.md#which-cuts-count) allow unbounded numbers of cyclic shores of width ten.
The [laminar theorem](NestedCutTours.md) also permits arbitrarily many disjoint shores with a matching boundary.
The [boundary theorem](TenCutBoundaries.md) permits crossings if all major cuts have distinct endpoints.
An expansion bound alone does not give those hypotheses.

A [proper four-coloring](ThreeLines.md) with suitable cuts in each triple gives a different result.
The [bound on six deficits](TripleLines/Budget.lean) survives [four-edge joins](TripleLines/Splice.lean).
It gives [`6n` tours with ratio `4/3 − 2/(3n)`](TripleLines/Tours.lean) and the [sum of the root split prices](TripleLines/Root.lean).
The median test and the general half-integral bound remain open.

[Three even shores of width six](ThreeLines.md#the-expander-test) can preclude every such coloring on simple bipartite expanders.
[Three complementary pairs](TripleLines/Passage.lean) can use different paths through a new block.
The [two insertions](TripleLines/Series.lean) that cause the conflict still preserve the strict tour bound.

[Eight odd blocks](OddRings/README.md) can force a conflict on the first cubic condition alone.
For each `m ≥ 2` there is a simple bipartite expander with `72m` cities and no nontrivial four-edge cut.
Each proper coloring repeats a left color on `m` disjoint balanced shores of width six.
[Eighteen fixed tours](OddRings/Family.lean) give `11/9` on the same graph.

A [six-edge join](TripleLines/JoinedTours.lean) can also keep twelve tours when all three path pairs disagree.
The [proof](ThreeLines.md#twelve-tours-across-a-six-edge-join) uses the cut hypotheses on the two inputs.
[Repeated joins](TripleLines/README.md) now preserve four spare edges with six Hamiltonian factors and the specified cut and edge conditions on each new piece.
For a seed with six connected rows, [eighteen tours](TripleLines/FactorRank.lean) give `11/9` at all depths.

[Blocks with unbounded port counts](PortStars/README.md) can use three disjoint reserves next to a separated core.
For each reserve, each nonempty part requires two exits plus two for each reserve city in the part.
The [matching proof](PortStars/Extension.lean) works for odd cycles and each even boundary prescription.
[One common repair bound](PortStars/Response.lean) suffices for all three prescriptions together.
[The twelve tours](PortStars/Tours.lean) save one sixth of the cost of all links and one selected edge in each block.
Two closed spanning trails that partition the links suffice on the quotient.
The [examples](PortStars/README.md#arbitrary-quotient-degrees) include arbitrarily many four-edge cuts.

The [substitution theorem](PortStars/Substitution.md) permits disconnected complementary pairs on the quotient.
Each link keeps its capacity. Contraction alone requires no internal cut test.
For blocks with the internal response, [the repair tests at one sixth agree](PortStars/Rates.lean).
The [four initial estimates](PortStars/Seeds.lean) give strict margins at each depth with a size bound on each new block.

For [blocks with six ports](SixBlocks/README.md), use the internal cut test and minimum cut six on the quotient.
[Twelve tours](SixBlocks/Network.lean) save on all links and one chosen edge per block.
At most `m` internal edges per block give a uniform margin of `1/(3m)` below four thirds with `12m` tours.
No bipartition is necessary. [The test on preferences](SixBlocks/README.md#exact-extension-criterion) supplies the local degrees.
[Two red links at one city](SixBlocks/README.md#why-two-boundary-colors-do-not-suffice) can prevent a local repair within the budget if the cut test fails.
The case of unrestricted six-edge cuts remains open.

[Distinct internal repairs](SixBlocks/README.md#one-repair-edge-in-each-complementary-pair) also suffice on networks of minimum cut six.
For copies of the blocks on six, eight and nine cities the respective ratios are `5/4`, `7/6` and `11/9`.
No link needs a repair.
[The three types together](SixBlocks/README.md#different-blocks-and-repeated-insertions) give `5/4` with sixteen fixed tours.
[Insertions on mixed triples](SixBlocks/Insertion.lean) supply new mixed triples at the same ratio.
[Three choices of boundary colors](SixBlocks/Differences.lean) permit one new city on two outgoing links at each selected vertex.
This gives [twelve tours](SixBlocks/JunctionTours.lean) with savings on unchanged links, also for [a repeated port](SixBlocks/README.md#the-block-on-seven-cities).
[Arbitrary disjoint pairs of links](SixBlocks/README.md#arbitrary-pairs-of-links) need no common orientation.
For eight or more choices at each block, [one list](SixBlocks/PairTours.lean) saves `1/96` on internal edges and `1/12` on unchanged links.
If the [external cities](SixBlocks/Independent.lean) form an independent set, the six-edge cut condition supplies the quotient.

[Long complementary factors](CycleMixtures/README.md) give `301/226` with cycle lengths of twelve or more.
Use smaller sides of at most one, four and seven cities at widths four, six and eight respectively.
[Factor exits](CycleMixtures/Exits.lean) decrease the charge on a free part.
The [mixture proof](CycleMixtures/Tours.lean) also permits a distribution of factors with bounds on the mean weight at each city.
The [two insertions](CycleMixtures/Series.lean) preserve the strict margin without an initial four-coloring.

[Color exchanges](FactorSwaps/README.md) give `4253/3190` at girth ten for a quartic graph with a proper four-coloring.
At widths four, six and eight use smaller sides of at most one, two and three cities.
The [bipartite result](FactorSwaps/Tours.lean) requires no choice of coloring and permits arbitrary cuts of size ten.
The [probability bound](FactorSwaps/Frequency.lean) concerns each vertex separately, at all girths of three or more.

[Six factors](FactorSwaps/SixFactors.md) give `149/112 − 13/(2800n)` with the same small sides.

The [exact turn theorem](TurnMix/README.md) uses the same small sides on the bipartite graph after path contraction.
The [common tours](TurnMix/Tours.lean) save the cost of all cap edges divided by 1200 below four thirds.
The paths can have zero steps. The graph before contraction can have unbounded numbers of proper four-edge cuts.

The [four-edge join theorem](TurnJoins/README.md) allows a tree of such pieces **after** path contraction.
The [same repair allowance](TurnJoins/Budget.lean) and the [turn quotas](TurnJoins/Walks.lean) hold at each depth.
One [tour multiplier](TurnJoins/Tours.lean) works for all path lengths. The saving on cap edges stays the same.

The initial graph can have one [balanced four-edge cut](BalancedTurns/README.md) with two distinct ends of each class on each shore.
This [join](BalancedTurns/Core.lean) uses two temporary edges on each shore.
The two bipartite completions of each shore must satisfy the cut bound and have girth eight or more.

An [unlimited number of balanced joins](LinkPairs/README.md) is possible under the internal cut test for separated blocks.
A proper coloring gives [twelve walks](LinkPairs/Triples.lean) with the exact quotas on all turns.
The [tour theorem](LinkPairs/Tours.lean) permits all path lengths and saves one sixth of the protected cap cost.

A [simple quotient](LinkCuts/README.md) permits the same twelve walks on separated blocks of unbounded degree.
The minimum number of available exits is eight, twelve or sixteen as the smaller side grows.
A [balanced orientation](LinkCuts/Balance.lean) also permits independent selections of links at all connected blocks of a loopless quartic graph.

A [join with six available links](LinkOrder/Walks.lean) preserves the internal budgets for all turn quotas.
A selection of two links with ends in one class at a block can reduce the price to two.
The [order theorem](LinkOrder/Network.lean) drops the degree limit for a network of triples. Only two links in each triple must be available.
A [simple quotient with nested cuts](LinkOrder/README.md#a-simple-quotient-with-nested-cuts) can start with the dense subgraph alone.

[Joint repairs on cubic blocks](CubicLinks/README.md) permit a deficit on each side of the same cut.
Each pair of internal colors must give a Hamiltonian cycle in each block.
For two such blocks of equal order six or more, an arbitrary perfect matching suffices for all turns.
The [root proof](CubicLinks/Root.lean) gives the split inequality if the partition test permits deletion of the link at the root.

The [three cycle partitions](CubicLinks/Partitions.md) can differ.
Each internal color pair can select a side with one Hamiltonian cycle.
In two cubic graphs of minimum cut three, length six on the opposite side gives the twelve walks.
Length ten gives the [full reserve](CubicLinks/Reserve.lean) for repeated joins.

The [tour theorem](FactorSwaps/SixTours.lean) needs no girth hypothesis for a bipartite quartic graph.
A proper edge coloring in four colors and girth six or more also suffice.
The [joint count](FactorSwaps/LargeRows.lean) uses [uncrossing](FactorSwaps/Uncross.lean) for components that meet large free parts.
The [exchange](FactorSwaps/SixWeights.lean) limits the joint frequency of six-cycles and eight-cycles.
The [price bound](FactorSwaps/SixPrice.lean) holds for each set of free edges.

The [eight-edge extension](FactorSwaps/EightCuts.md) uses [disjoint layers](FactorSwaps/Layers.lean).
Use a proper four-coloring and girth six or more.
Cuts with four or more cities on each side must have eight or more edges.
Of these cuts at most five shores with eight exits can be pairwise disjoint.
The [ratio](FactorSwaps/EightTours.lean) is then at most `1397/1048 − 13/(1048n)`.

[Common component labels](FactorContacts/README.md) remove the limit on the number of disjoint shores at girth ten.
Keep the lower bound of eight exits for cuts with four or more cities on each side.
For a proper four-coloring, the [tour ratio](FactorContacts/Tours.lean) is at most `607/456 − 151/(456n)`.
Girth four also suffices if all two-color cycles of one proper coloring have ten or more edges.
The [group count](FactorContacts/LabelRank.lean) charges one per large free part and saves one for the root.

[Girth eight](FactorContacts/GirthEight.md) also suffices under the same cut bound with a proper four-coloring.
A [color switch](FactorContacts/ExchangeWeights.lean) gives a return path with seven or more edges.
A [second extension](FactorContacts/AllCuts.lean) uses the rows that miss all large parts.
The [tour ratio](FactorContacts/EightTours.lean) is at most `5429/4072 − 1357/(4072n)`. The cuts of size eight can cross.

A [boundary sum](ShoreSums/README.md) also allows six-edge cuts.
Use girth six or more and a proper four-coloring.
For each family of `m` disjoint sets with four or more vertices, let `T` be the sum of their cut sizes.
Let `o` count the vertices in the complement of the union.
If `1999(m−1) ≤ 200T + o`, the [tour ratio](ShoreSums/TenTours.lean) is at most `1333/1000`.
A [local test](ShoreSums/Partitions.lean) suffices on a [tree with arbitrarily many six-edge cuts](ShoreSums/README.md#trees-with-six-exits-and-six-cycles).

At girth eight the [weaker sum](ShoreSums/NineExits.md) `9(m−1) ≤ T + o/12` gives [`3047/2286`](ShoreSums/NineTours.lean).
Three shores with six exits each can cover the graph.
The [quotient certificate](ShoreSums/Spanning.lean) uses nine connected spanning edge sets with at most two uses of each link and local cut tests.

A [change of rows](Rungs.md) handles all twisted lifts of simple bridgeless cubic graphs.
It uses [one parity join](Rungs/Switch.lean) and [one exceptional matched pair](Rungs/Connect.lean).
For minimum cut three on the base, [each edge has rate five eighths](Rungs/Lists.lean) before shortcuts.
The [tour ratio](Rungs/Tours.lean) is then `5/4`. With two-edge cuts the general bound depends on the order.

[Repeated four-pin joins](Rungs.md#a-tree-of-joins-with-arbitrary-pin-orders) permit any bijection of the pins for bases of minimum cut three.
The [common tour list](Rungs/Composition.lean) then saves one sixth of all original rung prices from the four-thirds bound.

## A positive partition function

The [local product test](NetworkCurrents.md) has one residue on each edge of a simple bipartite graph.
Each vertex equation can be incorrect at a price. Each term in the sum is positive.
The [Lean equivalences](NetworkTours.lean) give the half-integral statement at denominator two.
For the general statement use all integer denominators above a fixed cutoff.
The lower bound on the sum remains open.

## Why the starting city and the size agree

The two definitions apply to each finite linearly ordered set with two or more elements.
Most reductions use three or more cities, decidable equality and a specified start.
The [equivalences](FourThirds.lean) prove that the formulations agree.

* A finite set admits a linear order. The cut weights stay the same.
* [Rotation](TourArcs.lean) moves the start to the specified city and keeps the cost.
* On [two cities](PositiveMetrics.lean), the single edge has weight two. The tour uses it in each direction. The costs agree.

These equivalences connect the statements to [path partitions](EqualPaths.md) and [covers in integer boxes](BoxCovers.md).
An alternative [local test](NetCovers.md) permits cycles and omissions.
The [Lean equivalences](AssignmentTargets.lean) need a minimum cycle length and a bound on the total reward.
The [unit distance test](CyclicLabels.md) asks for one set of cyclic labels.
For fixed labels, a [fractional assignment](CyclicTargets.lean) suffices.
The [translation and plane tests](ShiftTours.md) use no additive allowance.
The [plane theorem](PlaneTargets.lean) measures distance by the number of Euclidean unit steps on the specified set.
The [parity join test](ClassJoins.md) uses prescribed classes. It permits a disconnected union and arbitrary nonnegative edge prices.
The [repair height test](RepairHeights.md) uses the same classes. Each chain of tests can have its own distribution and heights.
At denominator two the tests are equivalent to the half-integral statement.
The full statement follows from tests at all denominators above a specified cutoff.
A proof only at denominator two leaves the general statement open.

## How to check a claim

In a file that imports the candidate theorem, add the applicable line.
Replace `candidate` with its fully qualified name.

```lean
example : SymmetricLimits.FourThirdsBound := candidate
example : SymmetricLimits.HalfIntegralBound := candidate
```

Use no local hypotheses. Check the dependencies of the theorem with `#print axioms candidate`.
Check the [axioms](https://lean-lang.org/doc/reference/latest/Axioms/index.html) against the standard foundations.
For example, the two [geometric equivalences](GridTargets.lean) use only `propext`, `Classical.choice` and `Quot.sound`.
Reject placeholders, additional hypotheses and new axioms.

This file shows the statements and checks the axioms of the reductions.

```lean
import PlaneTargets
import HeightTests
import HammingTargets
import ResidueTours
import PackingNetworks
import ExpanderTours

#print SymmetricLimits.FourThirdsBound
#print SymmetricLimits.HalfIntegralBound
#print axioms SymmetricLimits.four_thirds_iff_box
#print axioms SymmetricLimits.half_integral_iff_box
#print axioms SymmetricLimits.four_thirds_iff_assignment
#print axioms SymmetricLimits.half_integral_iff_assignment
#print axioms SymmetricLimits.four_thirds_iff_labels
#print axioms SymmetricLimits.half_integral_iff_labels
#print axioms SymmetricLimits.four_thirds_iff_shifts
#print axioms SymmetricLimits.half_integral_iff_shifts
#print axioms SymmetricLimits.four_thirds_iff_plane
#print axioms SymmetricLimits.half_integral_iff_plane
#print axioms SymmetricLimits.four_thirds_iff_class_joins
#print axioms SymmetricLimits.half_integral_iff_class_joins
#print axioms SymmetricLimits.four_thirds_iff_repair_heights
#print axioms SymmetricLimits.half_integral_iff_repair_heights
#print axioms SymmetricLimits.four_thirds_iff_hamming
#print axioms SymmetricLimits.half_integral_iff_mean_length
#print axioms RailBridge.Residues.tour_iff_heights
#print axioms SymmetricLimits.half_integral_iff_networks
#print axioms SymmetricLimits.four_thirds_iff_networks
#print axioms SymmetricLimits.four_thirds_iff_packings
#print axioms SymmetricLimits.half_integral_iff_packings
#print axioms SymmetricLimits.half_integral_iff_expanders
#print axioms SymmetricLimits.four_thirds_iff_expanders
```

Use `lake --wfail build` for the full project.
The build checks the declarations in the project. A definition can give an open goal without a proof.
