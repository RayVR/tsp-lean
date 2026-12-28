# Metric TSP results by question

[Proof guide](README.md) · [Proof attempts and counterexamples](ProofAttempts.md) · [Lean modules by subject](TspLean.lean) · [Certificates and exact solvers](Certificates.md)

## Which bound is needed?

Let `x` satisfy the symmetric subtour constraints. Let `c` be a symmetric metric.
The four-thirds conjecture asks for a tour of cost at most `(4/3)c·x`.
The general and half-integral conjectures remain open.
See the [exact statements and proof checks](FourThirds.md).

| Question | Result | Limit |
| --- | --- | --- |
| Can one metric on integer points suffice? | [Open walks in a box](BoxCovers.md) give [equivalent tests](GridTargets.lean) for both statements. The walks can overlap. | The test needs an integral cover with a bound on the number of walks. The dimension can increase with the order. |
| Can the test omit cities and allow cycles? | [A partial assignment](NetCovers.md) with a lower bound on cycle lengths suffices. The [alternative test](NetTargets.lean) pays a fee for each walk that covers neighborhoods. | The scales must work for all sufficiently large inputs. [Arbitrary short cycles](NetCovers.md#why-short-cycles-matter) can consume too much of the allowance. |
| Can a projection to a cycle simplify the test? | With [one label for each city](CyclicLabels.md), the [assignment](CyclicTargets.lean) can be fractional. Its minimum price equals the maximum total drop in [integer heights](LabelDistances.lean). | The [same labels](LabelTargets.lean) must work for all height functions. A uniform fractional label gives a spurious zero drop. |
| Can all the cities lie on a line? | [Yes](PlaneTargets.lean), if an edge costs the minimum number of unit steps in a fixed plane set. The [group test](ShiftTours.md) permits arbitrarily slow growth of the number of shifts and the number of points for each mark. | The prices use shortest paths in the unit distance graph. The ordinary Euclidean metric on the marks has a different tour cost. |
| What is the gap on one binary space? | The [tour](TourTensor.lean) and [subtour](HammingCuts.lean) optima maximize the same target over different lengths. The [comparison](HammingTargets.lean) uses only mean prices on steps. | Preserve three quarters on [one matrix](Hamming.md). [Domination on all matrices](HammingRank.lean) can lose an unbounded factor. |
| Can the demand have fewer rows? | [One projection](DemandBits.md) with `⌈h log₂ n⌉` rows adds at most `(4/h)c·x`. If `h > 2`, it [retains the LP optimum](SilentPrices.lean) when `x` is optimal. | [Fixed labels](ProjectionLoss.lean) need `n−1` bits for exact recovery on all cut metrics. |
| How small is the LP target for a given metric? | [Two data bits and parity](LaminarBits.lean) suffice for all sizes. [One data bit](OneDemand.lean) fails at each odd size. | The [equivalent test](TwoBitComparison.lean) keeps the full tour target. |
| How small is the tour target for a given metric? | [One metric for each bit budget](TourBits.md) has LP price `n` and tour cost `≥ n+1`. All projections of that size have price `≤ n`. | [A common list of tours](PairedCover.lean) has factor `1+2/s` for two covers with `s` disjoint classes of connections. |
| Can the error stay small at all orders with a fixed alphabet? | [Two circles](ResidueLabels.md) of size `h²` give an error of at most `(4/h)c·x`. A [price filtration](ResidueLevels.lean) selects the increments. | The same increments need [initial labels](ResidueHeights.lean) with a bound on the total rise. |
| Can all prices disappear from the input? | [One unweighted assignment](CurrentPacking.md) suffices. The [proof](CurrentPacking.lean) bounds its dimension independently of graph size. | Assign the vectors on expander families with a small common set of exceptions. |
| Do sparse cuts cause the full difficulty? | [Two cyclic orders](ExpanderTours.md) preserve any strict gap with a [fixed expansion rate](LayerExpansion.lean) at arbitrarily large orders. | [Asymptotic four thirds](ExpanderTours.lean) remains open on expander families, even at degree four. |
| Can the test use only positive local weights? | [One sum of products](NetworkCurrents.md) tests a cyclic edge variable. The [equivalence](NetworkTours.lean) permits a penalty for incorrect equations. | The lower bound must hold for the joint sum, with the same alphabet at all sufficiently large orders. |
| Can the input prescribe all classes? | [Parity joins](ClassJoins.md) can have a disconnected union. [Both equivalences](JoinTests.lean) need only one even class size for each number of classes. | [Individual minima](ClassJoins.md#why-individual-minima-fail) can exceed the budget even if all are unique. |
| Does each chain need the same initial law? | [Different laws and heights](ClassHeights.lean) for each chain imply one system for all tests. [Both tour bounds](HeightTests.lean) have this form. | [Individual levels](RepairHeights.md#why-individual-levels-fail) miss a sharp lower bound on the mean initial size. |
| Can a projection keep the half-integral condition? | [Deletion to any subset](SubtourSubset.lean) of two or more cities keeps each denominator valid. [Insertion at zero cost](MetricEmbedding.md) has an exact test. | A unique half-integral optimum needs a common endpoint for one unit of weight through each new city. The [single price for restoration](MetricEmbedding.md#a-price-reduction-that-fails) fails. |
| Can the costs vary while the tour distribution stays fixed? | [Shortcut weights](#shortcut-weights-and-support) give an exact test at fixed `x`. | The test needs a feasible array. |
| Can all weights be equal on the support? | [Uniform bipartite points](#which-bipartite-result-applies) suffice at each denominator. | The denominator is unbounded in the general problem. |
| Can the half-integral test use two odd cycles? | [Yes](TwoOddCycles.md). One triangle and one other odd cycle suffice for any ratio. At length one this needs only `2n+4` cities. | The matching can join distant positions. |
| Can the support always be Hamiltonian? | [A Hamiltonian cycle and disjoint squares](SquareComplement.md) suffice at each metric ratio. Only one step in four on the cycle can cost anything. | The maximum fraction of copies of the specified cycle in a four-thirds walk list can tend to zero. |
| When do three walks realize all turns between factors? | On a quartic atom, [one factor with at most three cycles](FactorBridges/README.md) suffices. Every edge occurs twice. | For paths of arbitrary lengths, the factor must alternate on the cap circuits for this proof. |
| Can the two factor cycle counts grow without bound? | On quartic expanders [one girth threshold](StableTrees/README.md) gives three walks with exact turns. The [three tours](StableTrees/Tours.lean) permit paths of arbitrary lengths. | At girth four the first factor needs wide cuts. The other needs width eight. |
| Can a small cut have two arbitrarily large sides? | [Three tours](SparseCuts/README.md) permit width sixteen across large shores. | Require girth six, width ten from size four and very wide cuts that miss the first factor. |
| Can all turns have the exact quota in one list? | [Two even factors](SquareSwitch/README.md) give fixed tours with four spare edges under weighted cut tests. The visits can follow arbitrarily long circuits. | [Separate weights](SquareSwitch/Weights.lean) permit six exits from a fixed factor with twelve from each mixed row on square factors. |
| Can the half point itself be a mean of Hamiltonian cycles? | On a simple atom with two square factors, [each edge occurs in half the rows](SquareSwitch/Hamilton.lean). The [exact polytope](SquareSwitch/Hull.md) also permits two prescribed matching choices with fair marginals elsewhere. | Simultaneous turns after expansion involve joint probabilities. |
| When do three walks suffice with a specified cycle? | [Contract the other cycles](ShortCycleQuotient.md) if each has length at most five. Three disjoint spanning trees on the quotient suffice. | A fixed quotient list can need mean one on a square edge. |
| What if contraction leaves three disjoint spanning trees? | [Eighteen fixed tours](UnpairedPrices.md) save one eighteenth of the cap cost for free contractions on one circuit. | The [allowance for positive prices](UnpairedPrices.md#limits) can be too small at uniform prices. |
| Can the split pairs be specified in each row? | [Yes for subcubic links](SubcubicPrices.md) when all exterior edges occur in pairs. The proof keeps the list length. | For cubic links, six such rows are equivalent to a [perfect matching double cover](CycleCovers.md). |
| Can the changes on an Euler circuit have exact probabilities? | [Yes](CheaperColor.md). For the metric conjecture, it suffices to control the cheaper color with its doubled connectors. | [Independent changes](ProofAttempts.md#independent-changes-on-one-euler-circuit) can cost too much. |
| Do the small-cut bounds suffice with prescribed turns? | [Yes on bipartite quartic graphs](TurnMix/README.md). Each marked pair has odd total use in two thirds of the walks. | [One list for all prices](TurnMix/Changes.lean) gives a coefficient of `799/1200`. |
| Do the exact quotas survive repeated four-edge joins? | [Yes for a tree of these pieces](TurnJoins/README.md). The mean use of each edge stays at most `799/1200`. | [Walks](TurnJoins/Walks.lean) and [tours](TurnJoins/Tours.lean) with one multiplier for all path lengths. |
| Can a balanced four-edge cut preserve the exact turn quotas? | [Yes for one such cut](BalancedTurns/README.md) with four distinct ends on each shore and two suitable completions. Further vertex joins are possible. | [Deletion of two edges](BalancedTurns/Expose.lean) and [join](BalancedTurns/Core.lean). |
| Do twelve walks give the exact quota for all turns across many balanced joins? | [Yes on these networks](LinkPairs/README.md). Each pair has odd total use in eight walks. | [Network](LinkPairs/Triples.lean) and [twelve tours](LinkPairs/Tours.lean) for all path lengths. |
| Can a simple quotient have many eight-edge cuts and all turn quotas? | [Yes](LinkCuts/README.md). A written family also has girth six. | [End prices](LinkCuts/Shares.lean), [simultaneous orientation](LinkCuts/Balance.lean) and [twelve walks](LinkCuts/Walks.lean). |
| What is the exact cost to join two regions with internal budgets for one coloring? | [Two links for each absent row](LinkOrder/README.md#why-the-price-is-exact). This permits six links of one color. A selection at a new block can reduce the cost to two. | [Exact test](LinkOrder/Join.lean), [unbounded degrees](LinkOrder/Network.lean) and [six-link join](LinkOrder/Walks.lean). |
| Can twelve walks meet all turns when each side fails its own budget? | [Two cubic Kotzig graphs](CubicLinks/README.md) of equal order six or more permit an arbitrary perfect matching. A partition test applies to networks. | [Two blocks](CubicLinks/Two.lean), [joint repairs](CubicLinks/Budget.lean), [tours](CubicLinks/Tours.lean) and [split prices](CubicLinks/Root.lean). |
| Must all pairs of colors connect the same blocks? | [One side for each pair](CubicLinks/Partitions.md) suffices with length six on the other side. Length ten gives the full reserve. | [Cycle partitions](CubicLinks/Trees.lean), [two sides](CubicLinks/Sides.lean) and [four spare edges](CubicLinks/Reserve.lean). |
| Does the tour bound approach one at all even degrees? | [One girth threshold](GirthTours/README.md) suffices for each expansion rate and each positive error. At girth six use `12K ≤ d+3` for `4/3 − 2/n`. | [Tour theorem](GirthTours/Expanders.lean), [limit](GirthTours/Limits.lean) and [width obstruction](GirthTours/README.md#a-limit-at-girth-six). |
| Can the graph have squares at all cities? | [A sparse set of edges](GirthTours/ShortCycles.md) can cover the short cycles. Deletion can give more than one component. | [Four thirds with 6d tours](GirthTours/ShortCycles.lean) and a [limit of the method](GirthTours/ShortCycles.md#a-dense-obstruction-to-deletion). |
| Can the expansion rate vary? | [Logarithmic girth](GirthTours/Logarithmic.md) permits ratios near four thirds at degree four. | [Strict metrics](GirthTours/Prices.lean) · [Conditional theorem](GirthTours/Logarithmic.lean) · [Graph input](GirthTours/Logarithmic.md#the-graph-input) |
| Does one orientation per input avoid the connected parity-cut problem? | [No](OrientationTest.lean). Even the test on these extreme points at length two is equivalent to the full subset problem. | The converse from the metric bound remains open. |
| Can opposite orientations share the tour construction? | [Yes](OppositeTours.md). A law with doubled connectors gives the exact mean in `36k` tours at length four or more. | [Singles at every port](ProofAttempts.md#single-edges-at-every-port) can fail even on two odd cycles. |
| Which half-integral points have a construction? | [Triangles and squares](#squares-and-longer-cycles), [blocks](#tight-blocks) and [tight chains](#tight-chains) have direct results. | Each theorem has its own hypotheses. |
| Must a half-integral optimum have a half-integral optimal vertex? | [No, even on 13 cities](HalfFaces.md). The restriction persists at ratios near four thirds. | This excludes a fixed-order convexity argument. |
| Can a strict gap persist at a unique optimum? | [Yes, with one fractional cycle](HalfFaces.md#a-larger-graph-retains-the-denominator). At denominator two, [two odd cycles](TwoCycleGap.lean) need fewer cities. | The perturbation preserves a strict inequality. The exact ratio can change. |
| Can copies of cities always give a half-integral optimum? | [No, at each ratio strictly between one and four thirds](HalfFaces.md#exact-ratios-and-copies-of-cities). Each positive even denominator `d` can persist. | [Lean verifies](FixedLift/Exact.lean) a uniform excess cost on each `k`-grid where `d` does not divide `k`. |
| Do optima on all finer grids imply an optimal tour at the same cost? | [No, on 14 cities](HalfFaces.md#the-optimum-on-each-grid). Each grid of denominator two or more gives 21. Tours cost 22 or more. | [Lean verifies](HalfFace14.lean) the same test for existence on all finite sets of copies. |
| Can the number of half-edges decrease? | The [midpoint proof](CycleMidpoint.md) removes at least four half edges per split. | The [uniform mean](CycleMidpoint/Dyadic.lean) leaves a unit edge in each nonsingleton tight shore. A tour bound on those points remains open. |
| What must hold on a general quartic atom? | [Root prices](#price-tests-on-atoms) give a sufficient condition. | The two inequalities remain open. |
| What does a cut cost at specified local marginals? | [Weighted flags](BoundaryFlags.md) give the exact minimum with [joint choice of the boundary law](BoundaryPrices/Flags.lean). Two prices suffice for [six clean edges](BoundaryPrices/SixFlags.lean). | The sum of the adjusted local minima must meet the tour budget. |
| Can a clean six-edge cut need several new repairs? | [One edge suffices](BoundaryPrices/ManyEdges.lean) if a set of new internal edges works. [Four conflict types](CutRepairs.md) test the left capacities. | The test includes right repairs if each exterior accepts a split. The initial repairs have a separate cost. |
| When do the initial repairs and the last edge fit one sixth? | On an atom with six distinct interior ports, [two sums](BoundaryPrices/README.md#the-two-sums) bound the total load. [One code](BoundaryPrices/Coordinates.lean) counts the last repairs for each coloring. | The [price test](BoundaryPrices/RootTest.lean) needs visible laws with the root probabilities and a nonpositive mean vertex charge. |
| When do six rows admit disjoint new repairs? | For [two triples of ports](SixPortRepairs.md), use one visible row for each minority pair in a triple. [The probability law](BoundaryPrices/SixRows.lean) limits each new edge to one sixth. | The [comparison law](SixPorts/PairLaw.lean) has the same boundary probabilities. Its internal frequencies preclude full connectivity at that budget. |
| How many tours are necessary? | [Split covers and walk counts](#split-covers-and-walk-counts) include lower bounds for fixed counts. | Six walks can suffice when three do not. |
| Do stronger relaxations suffice? | [A common projection](#projections-and-relaxation-gaps) has sharp cost bounds for specified relaxations. | Membership in the tour hull needs its own proof. |

## Which bipartite result applies?

A quartic graph has degree four at each vertex.
An atom here is a simple quartic graph with six or more edges across each cut with two or more vertices on each side.

| Input | Conclusion | Reference |
| --- | --- | --- |
| All simple bipartite supports with weights `1/h` on the edges | Equivalent metric bound at denominator `h`. At `h = 2`, the graphs can have proper four-edge cuts. | [UniformBound](UniformBound.lean) |
| These supports on `p²` cities, with distances in `1,…,p+1` between distinct cities | The exact bound is equivalent to a [path partition with an additive allowance](EqualPaths.md#the-path-test). Test one positive multiple `p` of each integer `q ≥ 2`. | [EqualPaths](EqualPaths.lean) and [SparseMetric](SparseMetric.lean) |
| Each real subtour point on `4k` cities, `k ≥ 1` | One distribution on [disjoint paths of four cities](FourCityPaths.md) has cost `≤ Σₑ cₑ xₑ(1−xₑ/4)` in mean for all metrics. | [Selection](PathSelector.lean), [pairs](FourCityPaths.lean) and [cost](PathDiscount.lean) |
| A bipartite quotient with a small side of size below `d/2` for each cut of size `d < 12` | A construction of tours through these blocks at arbitrary depth. | [BipartiteRatio](BipartiteRatio.lean) and [BipartiteDepth](BipartiteDepth.lean) |
| A bipartite atom, with two marked edges at each vertex | A first factor can separate the marks. A second flow can give a connected overlap. | [BipartiteMarks](BipartiteMarks.lean) and [SpanningMarks](SpanningMarks.lean) |
| The same class of atoms with a fixed first factor | One choice of the second flow passes each two-part test before root deletion. | [ThreeSymbols](ThreeSymbols.lean) |
| A first factor, with a second color on each edge | [Two trails](Complementary.md#two-trails-along-the-first-cycles) give the connected overlap and label independence. A parity matrix also permits more trails. | [RainbowTrails](RainbowTrails.lean) |
| One Euler circuit on a quartic graph | [Binary equations](Complementary.md#a-binary-system-on-one-euler-circuit) give three independent rows when a solution exists. Neither bit needs a two-factor. | [EulerSwitches](EulerSwitches.lean) |
| Loopless quartic graph with minimum cut four | [Three samples with connected even colors](Complementary.md#three-common-vertices-and-the-obstruction-to-switches) give separation `2/3` at three arbitrary distinct vertices and at most `2/3` on each edge pair. | [TurnEscape](TurnEscape.lean), [TurnSamples](TurnSamples.lean) |
| Ordered vertices with one common edge in such a graph | The [switch equations](Complementary.md#three-common-vertices-and-the-obstruction-to-switches) have an exact obstruction test. For each fixed plane modulo constants, some choice of turns prevents all obstructions in that plane. | [EulerBasis](EulerBasis.lean), [TurnAlternative](TurnAlternative.lean), [TurnEscape](TurnEscape.lean) |
| Simple bipartite graphs with proper four-edge cuts | [Five even colorings](Complementary.md#five-colorings-can-fail-without-prescribed-pairs) can fail the repair test with no prescribed pairs. The lower bound on the allowance tends to `1/5`. | [PetersenAgreement](PetersenAgreement.lean) |
| One bipartite graph on 360 vertices | Three walks fail. Six suffice. | [BipartiteWalks](BipartiteWalks.md) |

The connected overlap and the two-part tests have different conclusions.
Even one choice that passes both can fail the [full rank bound](Complementary.md#limits-of-the-two-connectivity-tests).
The [price induction](PriceAtoms.lean) also needs a result on nonbipartite atoms.

## General metric bounds

### Uniform weights and walk budgets

- [Uniform bipartite points](MetricBounds.md#a-single-positive-edge-weight-on-a-bipartite-graph) suffice at each fixed denominator `h`.
  The positive weight is `1/h`. For `h = 2`, this reduces the half-integral problem to simple four-regular bipartite graphs.
  All sufficiently large denominators together cover the full metric problem.
- [Complete bipartite regions](MetricBounds.md#substitution-at-all-vertices) can replace all vertices of a connected multigraph.
  Use `k` ports and `k − 1` centers. The metric bounds on the two graphs are equivalent for `ρ ≥ k/(k − 1)`.
  The common edge weight is `2/k`.
- At each rational subtour point, [one finite list attains the sharp metric factor](MetricBounds.md#the-sharp-metric-factor-and-the-period-of-the-walk-budgets).
  The list length gives an eventual period for the minimum integer walk budgets.
  If the factor is below four thirds, each sufficiently large multiplier works.
- [A joint test for disconnected even subgraphs](MetricBounds.md#a-joint-test-for-disconnected-even-subgraphs) is equivalent to the metric tour bound at a fixed subtour point.
  A single distribution must meet the edge budgets and the connection bounds for each partition.
- [The cycle space price formula](Complementary.md#why-the-cycle-space-matters) uses the maximum saving from an even set and independent columns.
  Bipartite incidence matrices can satisfy the same rank bounds. Their [exact saving](GraphicCut.lean) can approach one quarter of the total.
  This limits a matrix extension of the formula. The half-integral TSP conjecture remains open.

### Shortcut weights and support

- [The metric tour bound](MetricBounds.md#a-tour-bound-equivalent-to-the-existence-of-shortcut-weights) for a fixed point is equivalent to the existence of one array of shortcut weights.
  [Support edges as arms](MetricBounds.md#support-edges-as-arms) give an equivalent test with local triangle inequalities.
  For all sizes, the metric conjecture is equivalent to free arrays on [cubic extreme points with two Hamiltonian cycles](MetricBounds.md#a-reduction-to-two-hamiltonian-cycles).
  At four thirds, set the total use of each edge to two thirds of its weight.
  Then [one parameter gives all turn arrays](MetricBounds.md#one-parameter-for-the-turn-weights) on this class.
- At each size from [six to eleven cities](MetricBounds.md#minimum-shortcut-factors-on-six-to-eleven-cities), balanced and unrestricted turns give the same maximum factor.
  This result uses the published vertex lists and exact external checks.
  On [one nine-city example](NineTurnSeparation.lean), the minimum factor is `12/11`. Fixed arm proportions increase it to `23/21`.
  A smallest violation of four thirds requires [a shortest path through two support edges](SupportGeodesics.lean) at each city.
  The general four-thirds bound remains open.
- [Integral repairs](MetricBounds.md#integral-repairs-on-a-fixed-list-of-states) need at most two copies of an admissible list of states with integral total budgets.
- [Disjoint pairs](MetricBounds.md#a-reduction-by-disjoint-pairs) reduce the number of cities in the four-thirds problem.
  The test permits single cities. For one pair, it compares the external weights of the two endpoints.
- [A limit for cycle covers](MetricBounds.md#an-exact-limit-for-cycle-covers) separates two bounds on the same odd prisms with `n` columns.
  A cycle cover without fixed points and a doubled repair need factor `2 − 2/n` at unit rung weight.
  The [metric tour bound](RingBound.lean) is `1 + 1/n` or less, even with unequal weights between adjacent columns.
- [A ring of unit paths](RingCosts.md) has a sharp metric bound for each order and list of lengths.
  The [factor at a fixed real point](RingCosts.md#the-exact-factor-for-one-point) also decides tour hull membership.
  Lean verifies the [hull test](RailRing/Contract.lean), [exact counts on the original grid](RailRing/Integral.lean) and a [sharp limit on greedy removal](RailRing/Greedy.lean).
  The written proof separates [equal and lower deletion probabilities](RingCosts.md#one-copy-of-each-edge) when each edge can occur only once.
- [Walks at a fixed subtour optimum](MetricBounds.md#walks-at-a-fixed-subtour-optimum) give an exact test for each real subtour point.
  One list on its support must have mean at most `8/3` on each tight cut.
  If each tight cut has a side of size one, only vertex degrees matter.
- If a random cycle visits each city with probability `a`, [a repair forest](MetricBounds.md#forests-for-cycles-that-omit-cities) can have mean edge counts `(1 − a)x`.
  These visit probabilities give the factor `2 − a` on atomic optima for cycles in the support.
  [Pairs on the same cycle](MetricBounds.md#pairs-on-the-same-cycle) give a second bound for many cycles.
  The [four-port rule](DegreeCuts.md#five-connections-in-six-samples) uses the same argument at a tight cut.

### Projections and relaxation gaps

- The [metric analysis](MetricBounds.md) gives sharp ratios for stronger subtour relaxations with the degree equations.
  One construction satisfies the Chvátal–Gomory cuts with multiplier denominators two through seven.
  Its cost is at most four thirds of the subtour cost for each symmetric metric.
  For [integral triple weights](MetricBounds.md#all-first-round-cuts-for-integral-triple-weights), the projection belongs to the full first closure.
  [Each half-integral input](MetricBounds.md#integral-triples-for-half-integral-inputs) admits such a projection at the sharp factor of four thirds.
  [Tour hull inclusion for integral triples](HalfIntegralProjection.lean) would prove the half-integral conjecture.
  [The facet tests](MetricBounds.md#tour-hull-tests-on-six-to-ten-cities) establish tour hull inclusion for six to nine cities with the published facet descriptions.
  [The reduction to integer triples](AllDenominators.lean) isolates the open question of a mixture of tours.
  [Sums of consecutive triples](WindowPacking.lean) have an exact tour decomposition at each positive denominator.
- [Three tours can be insufficient](TriplePackings.md) for an integral triple projection in the tour hull.
  On a triangular expansion with paths of length `L ≥ 2`, let `k < L`.
  A packing of `k` copies into `3k` tours is equivalent to a [perfect matching cover](TripleMultiplicity.lean) of multiplicity `k` on the base graph.
  The Petersen graph excludes all odd `k < L`. Six tours give the specified mean for each `L`.
- For [arbitrary cap cycles](SplitTours.md), a packing at `k < L` is equivalent to a [split cover without repeated edges](SimpleSplitTours.lean) with even edge totals.
  For a fixed rotation, tour mixtures at arbitrarily large lengths imply [one common multiplier](UniformTripleTours.lean) at all lengths `L ≥ 2`.
- A [Hamiltonian cycle and a tree of cycles](SplitTours.md#three-tours-from-a-tree-of-cycles) give [three tours with the exact triple mean](FactorPorts.lean) for each such length.
  The Hamiltonian cycle must use one edge at each port. The other factor can have any number of cycles.
- [Connected parity cuts at one third](SplitTours.md#connected-parity-cuts) on all loopless quartic graphs of minimum cut four have an [equivalent tour test](ParityCutTours.lean).
- On the same graphs, a [fractional cover by removable cycles](RemovableCycles/README.md) gives each edge weight one.
  The [joint bound](RemovableCycles/Cover.lean) is one third for each pair of distinct edges.
  The [total weight](RemovableCycles/README.md#a-written-obstruction) can increase without bound.
  One cap on each simple bipartite core suffices. Either universal assertion would imply the half-integral bound.
- [Exact tours and relaxation gaps](HierarchyResults.md) gives the limit of two for the balanced directed family in Watson's question.
  It also compares an exact algorithm with Sherali–Adams and Sum-of-Squares on the same symmetric metrics.
- [Fractional Hamiltonian cycles](FractionalHamiltonian.lean) exist in graphs of three or more vertices that meet a vertex deletion condition.
  Each deletion of `s` vertices must leave at most `1 + floor(s/2)` components.
  [Fractional paths with fixed ends](MetricBounds.md#fractional-paths-with-fixed-ends) exist in two-tough graphs with three or more vertices.
  The removal of edges of total projected weight below one third preserves all choices of ends.

## Half-integral points

- The [half-integral conjecture](PetersenSplit.md#the-half-integral-conjecture-and-variable-multiplicity) is equivalent to split covers with variable multiplicity.
  A second equivalent test uses one cyclic word on a simple bipartite graph, with no odd incidence quota.
  The [walk criterion for rational points](MetricBounds.md#integral-walk-counts-and-a-common-denominator) gives exact edge counts before shortcuts.

### Split covers and walk counts

- [The Petersen line graph](PetersenSplit.md) has a split with no uniform cover by three Eulerian multigraphs.
  This answers the half-integral core question in [Conjecture 13(i)](https://zenodo.org/records/24971816/files/tsp43_bounded_excess_v3.pdf#page=13).
  Even degrees and the required odd incidence counts alone are incompatible. Six members suffice.
  The [general split criterion](PetersenSplit.md#the-split-criterion-for-arbitrary-cap-cycles) permits cap cycles of length two or more.
  For `3q` walks it applies if each path has more than `q` steps.
  The [port test](PetersenSplit.md#an-exact-test-for-every-path-length) characterizes the same walk budget for all positive path lengths.
- [A simple bipartite graph on 360 vertices](BipartiteWalks.md) has degree and edge connectivity four.
  Two copies of each edge cannot give three connected spanning even multigraphs.
  Four copies give a partition into six.
  For each finite range of walk counts, [one graph realizes the exact load formula](BipartiteWalks.md#counts-other-than-multiples-of-three) on the full range.
- [One distribution on the cubic graph](TriangleArms.md) gives the exact metric test for each triangle expansion with positive path lengths.
  The [equivalence](TriangleArmTours.lean) holds for each rational factor. It gives a finite list of tours for all metrics.
  [Mandatory visits to the centers](TriangleArms.md#the-cost-of-mandatory-visits) can increase the optimum.
- [A region of triangles with two terminals](TriangleTerminals.md) has an exact replacement by two triangles at `4/3`.
  Two inequalities characterize the exterior distributions that admit an extension.
  This written proof uses Lean lemmas on [edge probabilities](ParityInterval.lean) and [deletions on two-edge cuts](TerminalCuts.lean).
- [Chains of separated squares](SquareTerminals.md) have an exact replacement by at most two triangles and one square.
  The [local price inequality](SquareTerminalBound.lean) allows unequal lengths. The construction is a written proof.
  At length four the maximum probability of single passage can be `26/27` with adjacent ports and one with alternating ports.
- [Consecutive squares with shared paths](SquareRuns.md) need an inequality for each interval.
  At length four a pair of squares can lower the sharp probability to `20/21`.
  No fixed number of squares suffices for an exact replacement by a chain.
  The proof uses [rank](SquareRunRank.lean), [allocation](SquareRunAllocation.lean) and [arithmetic](SquareRunThreshold.lean) lemmas in Lean.
- [Six fixed tours and perfect matchings](MetricBounds.md#six-tours-and-perfect-matchings) give equivalent conditions on long triangle expansions.
  Six tours with arbitrary weights suffice for all metrics if and only if six perfect matchings cover each edge two times.
  Five tours imply a three-edge-coloring. The general cover problem remains open.
  The equivalence applies to all finite connected bridgeless simple cubic graphs.
- [Two cycle double covers](CycleCovers.md) with total distance four on each edge are equivalent to a perfect matching double cover.
  The [proof](PairedCycleCovers.lean) uses three-bit names for the eight classes of each cover.
  [One cover](CycleCovers.md#the-limit-of-one-cover) with arbitrary random symmetric differences requires a three-edge-coloring for edge probabilities `≥ 2/3`.
- [Two prescribed perfect matchings](MatchingExtensions.md) give an exact count for a family of cubic graphs.
  The [four remaining rows](MatchingExtensionCount.lean) have `2^(n/2 + 1)` choices per Tait coloring of the input of order `n`.
  In a [different family with one common edge](MatchingExtensions.md#one-common-edge), each matching extends by itself. The pair cannot extend.
- [Four bits detect nonplanarity](FourBitFlows.md) in connected bridgeless loopless cubic multigraphs.
  The [Lean proof on a theta](FourBitTheta.lean) uses the [tour repair theorem](RepairLaw.lean) to complete the flow off a connected subgraph.
  The existence of the theta after reduction at small cuts has a written proof.
  For bipartite graphs [nine specified perfect matchings](CommonClasses.md) give an elementary planarity test.
- [Six perfect matchings](MatchingPlanarity.md) suffice for the sharp test on connected cubic bipartite multigraphs.
  Each edge occurs two times. Generation of each list by one cycle double cover is equivalent to planarity.
  [Positive sign for each list](MatchingSigns.md) is equivalent to the Pfaffian property.
  Lean proves that [generation implies positive sign](MatchingSigns.lean). The two characterizations have written proofs.
- [Fixed transitions](TransitionTables.md) can give many outcomes per table.
  A Petersen expansion with 133 or more doubled steps on each rail needs four tables under lower bounds on deletions.
  It needs six tables under equality. The [failed arguments](ProofAttempts.md#fixed-transitions-and-excess-deletions) explain why detours matter.
- A [Petersen expansion](MetricBounds.md#a-test-on-the-petersen-graph) needs six fixed tours even with arbitrary weights.
  The same lower bound holds for [extreme points with squares](MetricBounds.md#extreme-points-from-intervals-of-squares) instead of triangles.
- [A walk budget of 4q x](PetersenSplit.md#a-sharp-threshold-for-three-walks) permits 3q walks if and only if q is even or the shortest path has at most q steps.
  On the same 45 cities, two Petersen expansions with 60 positive edges give opposite answers for three walks.
  On 75 cities, the same family gives a half-integral extreme point without three connected even complements.

### First walks

- [Three fixed tours](Complementary.md#three-tours-with-a-prescribed-first-tour) give the four-thirds bound with a specified first tour on a half-integral support.
  Mark at most three vertices. Each shore of each tight cut that the tour crosses four times must contain a mark.
  If all tight cuts isolate single vertices, each support tour qualifies.
- In a quartic graph, use a connected even spanning edge set.
  Its vertices of degree four must induce [a forest](Complementary.md#a-test-on-unions-of-cycles).
  Contract the cycles of omitted edges on the other vertices.
  Minimum cut five on the contracted graph suffices. One cycle needs no cut test.
- For a [minimal first walk](Complementary.md#a-local-bipartition-for-a-minimal-first-walk), use the vertices with one visit as the core.
  Test bipartiteness only on edges at vertices with two visits and no neighbor in the core.
  Each color then connects the vertices with two visits to the core.
  The [vertices with two visits](Complementary.md#an-unbounded-number-of-triangles-on-the-vertices-with-two-visits) can induce an unbounded number of triangles.
  A cut test on the core suffices for three tours.
- At [core cut size four](Complementary.md#choose-the-visits-at-core-cut-size-four), the initial graph must have minimum cut four.
  Each four-edge cut must isolate a vertex.
  If the vertices with two visits are independent, the proof chooses the visits and gives three fixed tours.
  The number of these vertices has no fixed limit.
  The [choice of visits](Complementary.md#why-the-choice-of-visits-matters) can change the result.
  The existence of the required first walk remains open in general.
- For [atomic optima](Complementary.md#first-walks-at-atomic-optima), the vertices with two visits can be adjacent.
  A price bound on these vertices gives a common list of tours.
- [Three-edge stars](Complementary.md#a-choice-at-each-three-edge-star) give an arbitrary number of three-to-one splits at independent vertices.
  Order the stars. Connect each triple on free edges.
  Two of its outer vertices need a path that uses no edge of a subsequent connection.
- The [cut test](ForcedBorder.lean) characterizes when all even completions of a color are connected.
  [Four initial walks](FourComplements.lean) give six fixed tours if the remaining edges together have minimum cut six.
  A [length test](Complementary.md#a-test-with-lengths-from-a-laminar-family) permits a different walk for each laminar family of cuts.
- [A connection on a subset of the vertices](Complementary.md#connections-and-parity-on-different-vertex-sets) can use the parity correction to connect other vertices.
  In a quartic graph, use a distribution on connected even sets that span the graph.
  All omitted edges must stay in the subset. The other vertices must be independent.
  For each partition of the subset into `p` parts, the mean number of omitted edges between parts must be `≥ p − 1`.
  This gives four thirds [with no limit on the number of omitted cycles](Complementary.md#example-with-unbounded-numbers-of-cycles).
  The [two-cycle test](Complementary.md#two-links-between-two-cycles) uses two direct links and one initial walk at minimum cut four.

### Complementary even subgraphs

- [Complementary even subgraphs](Complementary.md) give a common connector test for the half-integral four-thirds bound.
  [Twelve tours of equal weight](QuarticWide.lean) suffice for a quartic graph with minimum cut four and width twelve between cycles.
  The [bipartite theorem](TenCutTours.lean) permits width ten with at most six disjoint balanced shores with ten independent cut edges.
  The [laminar theorem](NestedCutTours.lean) removes this limit if large ten-edge cuts do not cross.
  It [extends each mixed choice](TenCutTree.lean) of five incoming ports to all the smaller constrained shores.
  [Crossing cuts with distinct endpoints](TenCutBoundaries.md) also permit arbitrary numbers of disjoint shores.
  On each chosen cut, [246 or more of the 252 choices](MatchingCuts/Tours.lean) give factors that meet all major cuts.
  [Rings of blocks](TenCutTours.md#arbitrarily-many-disjoint-cyclic-shores) can have unbounded numbers of other disjoint cyclic shores of width ten.
- A [proper four-coloring](ThreeLines.md) with the stated cut properties on each triple gives [four spare edges](TripleLines/Budget.lean).
  The saving survives [recursive joins](TripleLines/Splice.lean) at four-edge cuts.
  The [tour theorem](TripleLines/Tours.lean) gives twelve tours that save one sixth of the cost of four specified edges.
  A list of `6n` tours gives `4/3 − 2/(3n)` for all symmetric metrics.
  The [family with six-edge cuts](ThreeLines.md#a-family-with-six-edge-cuts) is a written proof.
- [Three complementary pairs](TripleLines/Rows.lean) suffice without a common coloring.
  [Insertion along selected edges](TripleLines/Passage.lean) preserves the four spare edges.
  Two [complete bipartite blocks](TripleLines/Series.lean) give the strict ratio on graphs where no coloring meets both cubic cut conditions.
  [Expansion and the six-edge condition](TripleLines/Expanders.lean) persist. The [unbounded family](ThreeLines.md#initial-graphs-of-unbounded-order) has a written proof.
- [A different family](OddRings/README.md) forces a repeated left color on a linear number of disjoint balanced cuts of size six.
  For each `m ≥ 2`, the [Lean theorem](OddRings/Family.lean) gives a simple bipartite expander on `72m` cities.
  Each proper coloring has `m` such failures. Eighteen tours give `11/9` on the same graph.
- [Twelve tours on a six-edge join](TripleLines/JoinedTours.lean) work for every bijection between the two triples of edges and all endpoint orders.
  Each input meets the cubic cut conditions. No four-edge cut can have two cities or more on each side.
  Each triple uses distinct colors and has no common endpoint.
  The [fifth spare edge](TripleLines/Pins.lean) pays for the last possible loss of a connection.
  The [stronger reserve](TripleLines/Join.lean) persists when the active pairs reconnect.
- [Repeated joins on six links](TripleLines/README.md) preserve the [reserve](TripleLines/Repeated.lean) with no condition on the paths of the host.
  Each new piece has six Hamiltonian factors. Each cubic graph has four or more exits on each nonsingleton cut with two or more cities on each side.
  The three marked edges of the new piece have distinct colors and six distinct ends.
  The [seven binary sums](TripleLines/SevenCuts.lean) pay for [all three splits](TripleLines/FactorPrice.lean).
  With six connected initial rows, [eighteen tours](TripleLines/FactorRank.lean) give `11/9` for all symmetric metrics.
* [Blocks with six ports](SixBlocks/README.md) can have cycles away from the ports.
  The internal cut bounds rise from three to twelve. The quotient has minimum cut six.
  [Twelve tours](SixBlocks/Network.lean) save one sixth of the cost of all links and one selected edge per block.
  With at most `m` internal edges per block, `12m` tours give `4/3 − 1/(3m)` for every symmetric metric.
* [Substitution with disconnected rows](PortStars/Substitution.md) preserves the capacities on the links.
  At one sixth on each edge the [two repair tests](PortStars/Rates.lean) agree for blocks with the internal response.
  For [four classes of initial graphs](PortStars/Seeds.lean) the ratio stays below four thirds at all depths with a bound on each block size.
* [Unequal blocks with unbounded port counts](PortStars/README.md) give the same savings with [twelve tours](PortStars/Tours.lean).
  Use three disjoint reserves and the cut test on a core. Each remaining city has three or more edges to the core.
  The quotient needs only two complementary closed spanning trails. This permits arbitrarily many four-edge cuts.
  For four ports [each specified city](PortStars/Four.lean) can absorb the degree discrepancy without the internal cut test.
* [Distinct repairs](SixBlocks/README.md#one-repair-edge-in-each-complementary-pair) give `2k` tours with mean cost at most `(1+2/k)c·x − c(links)/k`.
  On a six-regular quotient with minimum cut six, the blocks on six, eight and nine cities give `k = 8, 12, 9`.
  The [nine-city block](OddRings/Network.lean) also preserves the six-edge cut condition.
  [Mixed networks](SixBlocks/Lists.lean) of the three types give `5/4` with sixteen tours.
  [Repeated insertion](SixBlocks/README.md#why-the-rule-can-repeat) on mixed triples retains the number of pairs and the ratio.
* [Two outgoing links](SixBlocks/JunctionTours.lean) at each selected vertex can pass through a common new city.
  Use a balanced orientation on the six-regular quotient. Each block must supply six or more choices.
  The twelve tours save one sixth of the cost of each unchanged link.
  The [example on seven cities](SixBlocks/README.md#the-block-on-seven-cities) fails the fixed local prescription.
* [Arbitrary disjoint pairs of links](SixBlocks/PairTours.lean) can have one new city for each pair.
  Eight choices in each block suffice. No two links in a pair need a common endpoint.
  For `N` binary cycles of the quotient, the list of `48N` tours saves `1/96` of the internal cost and `1/12` of the unchanged link cost.
  With [independent external cities](SixBlocks/README.md#independent-external-cities), the six-edge cut condition gives the required quotient.
* [Adjacent new cities](LinkPaths/README.md) can occur on the same link. Give the links three connected spanning classes.
  Each new city uses two classes. Adjacent cities must omit different classes.
  Six choices in each block give [twelve tours](LinkPaths/Network.lean) with a saving of one sixth on each unchanged link.
  At minimum cut six, [three repeated marks](LinkPaths/Prescribed.lean) after one mark for each class are possible.
  For all graph orders and numbers of colors, [one constant assignment](LinkPaths/Universal.lean) tests if all prescriptions on a fixed edge set extend.
* [Three disjoint triples or six pairs](LinkPaths/Groups.md) of links need no prescribed colors at minimum cut six.
  The [twelve tours](LinkPaths/GroupTours.lean) allow adjacent meetings of different pairs from a common triple.
  The [exchange count](LinkPaths/PairCounts.lean) also works on connected spanning partitions without a cut bound.
* [Three orders](LinkPaths/Orders.md) permit different connected even rows with the same marked links.
  Each [replacement](LinkPaths/Replace.lean) can retain all marks and add others at degree six.
  [Two triples per vertex](LinkPaths/SpokeTours.lean) with doubled spokes give twelve tours even where the connected partition fails.
* [Match two arbitrary triples](LinkPaths/TwoTriples.md) on three disjoint spanning trees.
  Select two matched pairs. The [partition](LinkPaths/TwoTriples.lean) can give one pair to each of two specified classes.
  A proof by [tight sets](LinkPaths/Transfer.lean) balances the counts of marks.
  [Two new triples](LinkPaths/Nested.lean) in each six-edge shore preserve the twelve tours at arbitrary depth.
  The [second triple](LinkPaths/Crossings.md) in each piece can contribute its links to arbitrary triples across the cuts.
  A [bipartite edge coloring](LinkPaths/Double.lean) coordinates all [exposed sets](LinkPaths/Regroup.lean).
* [One more mark than colors](LinkPaths/Crossings.md#one-more-mark-than-colors) works in each of arbitrarily many graphs with `k` disjoint spanning trees.
  Each graph can supply `k+1` marks to disjoint groups of size at most `k` across the graphs.
  One [common choice of connected partitions](LinkPaths/Coordination.lean) gives distinct colors to the members of each group.
* With three colors the [sharp bound is five marks](FiveMarks/README.md) per graph.
  [Sixteen binary coefficients](FiveMarks/Projection.lean) suffice at any graph size. [Six marks can fail](FiveMarks/Sharp.lean) for one partition.
* With [six marks](SixMarks/README.md) the labels stay fixed. Each omitted label permits a partition with at most one change of that label.
  The [binary proof](SixMarks/Cover.lean) selects the local parts before the groups across graphs.
  The [twelve tours](LinkPaths/GroupTours.lean) permit [nine initial links and six links in each piece](LinkPaths/Expose.lean) in groups across cuts.
* [Two colors on a six-edge shore](SixBlocks/README.md#exact-extension-criterion) need no bipartition.
  An even prescription gives degree two in each color unless a city preference has one conflict.
  The [possible exceptions](SixBlocks/PortParity.lean) are all cities away from that edge.
  This result only requires six exits from each set of two or more cities in the shore.
* [Two complementary factors](CycleMixtures/README.md) of minimum cycle length twelve suffice with small sides at widths four, six and eight.
  The [exit counts](CycleMixtures/Exits.lean) give a charge of at most `19/12` for each free part away from the root.
  One distribution gives [`301/226`](CycleMixtures/Lengths.lean) for each symmetric metric.
  The [test with vertex weights](CycleMixtures/Profile.lean) gives `1593/1195` with a harmonic mean of 25.
  A [path substitution](CycleMixtures/Insertion.lean) preserves the ratio for a single marked pair.
* [A uniform proper edge coloring](FactorSwaps/README.md) gives probability at most two thirds for a shortest cycle at one city in two specified colors.
  With girth ten or more and small sides at widths four through eight, the [tour bound](FactorSwaps/Tours.lean) is `4253/3190`.
  A [parity count](FactorSwaps/Outside.lean) gives six external cities in the two factors and a combined charge of at most `3/2`.
* [Six factors](FactorSwaps/SixFactors.md) give [one distribution of tours](FactorSwaps/SixTours.lean) with ratio `149/112 − 13/(2800n)`.
  On bipartite quartic graphs only cuts of size below ten have a restriction.
  A cut with smaller side of size `s > 0` must have `2 min(s,4) + 2` edges or more.
  [Uncrossing](FactorSwaps/Uncross.lean) gives a [joint bound](FactorSwaps/LargeRows.lean) on components that meet large free parts.
  A [single exchange](FactorSwaps/SixWeights.lean) bounds the frequency of six-cycles and eight-cycles at each city.
* [Five disjoint shores](FactorSwaps/EightCuts.md) permit a [tour ratio](FactorSwaps/EightTours.lean) of `1397/1048 − 13/(1048n)`.
  Use a proper four-coloring and girth six or more. Require eight or more exits when each side has four or more cities.
  Among those cuts, at most five pairwise disjoint shores can have eight exits.
  [Six layers](FactorSwaps/Layers.lean) allow a [total deficit of ten](FactorSwaps/Packing.lean) in each layer.
* [Common component labels](FactorContacts/README.md) give [`607/456 − 151/(456n)`](FactorContacts/Tours.lean) with no limit on disjoint shores of width eight.
  Each cut with four or more cities on each side needs eight or more edges.
  Girth ten suffices for bipartite quartic graphs.
  At girth four, one proper coloring in four colors with minimum two-color cycle length ten suffices.
  [Four thresholds](FactorContacts/LabelRank.lean) bound the components that meet large free parts.
  [Two boundary estimates](FactorContacts/Boundary.lean) give a [local charge](FactorContacts/VertexFee.lean) for all other components.
* [Girth eight](FactorContacts/GirthEight.md) suffices with the same cut bound and a proper four-coloring.
  The [tour ratio](FactorContacts/EightTours.lean) is at most `5429/4072 − 1357/(4072n)`.
  A switch on one of two shortest cycles with a common color forces [length fourteen or more](FactorContacts/ExchangeWeights.lean) on the other.
  A [second extension](FactorContacts/AllCuts.lean) of the groups gives a [mean charge](FactorContacts/EightPrice.lean) of at most `83/360` per vertex of a small part.
* [Disjoint shores and omitted vertices](ShoreSums/README.md) give [`1333/1000`](ShoreSums/TenTours.lean) at girth six with a proper four-coloring under a boundary sum.
  [Two return paths](FactorSwaps/ReturnConflict.lean) force a [joint bound](FactorSwaps/JointCount.lean) for six-cycles and ten-cycles.
  A [quotient test](ShoreSums/Partitions.lean) uses strict majorities and internal cuts.
  [Trees with no limit on six-edge shores](ShoreSums/README.md#trees-with-six-exits-and-six-cycles) satisfy this test by a written construction.
* [Nine exits for each additional shore](ShoreSums/NineExits.md) give [`3047/2286`](ShoreSums/NineTours.lean) at girth eight with a proper four-coloring.
  A [quotient certificate](ShoreSums/Spanning.lean) applies to a [network of triangles](ShoreSums/NineExits.md#a-network-of-triangles) with local cut bounds.
- A [twisted lift](Rungs.md) of a simple bridgeless cubic base on `n` vertices gives [one tour list](Rungs/Tours.lean) for all metrics.
  Set `m = max{32,n}`. The ratio is `4/3 − 8/(3m)` or less.
  Minimum cut three on the base gives `5/4`. A [cover of the two-edge cuts](Rungs/Cover.lean) also suffices.
  The [walk counts](Rungs/Lists.lean) are exact. A [written lower bound](Rungs.md#why-a-fixed-improvement-needs-a-hypothesis) tends to four thirds with two-edge cuts.
- [Join two pieces](Rungs/Piece.lean) at four pins in any order. With base minimum cut three, the same rule permits later joins.
  The [edge sets](Rungs/Exact.lean) give [a tour list](Rungs/Composition.lean) with a saving of one sixth of each rung price.
  [A crossed join](Rungs.md#a-join-that-is-not-a-twisted-lift) can exclude a global layer exchange.
- The [connector bound](CubicInflation.lean) holds for all connected bridgeless cubic cores without loops.
  Replace vertices with triangles and edges with doubled paths of different lengths.
  At a specified core edge, the [two endpoint triangles](Complementary.md#two-edge-cuts-and-a-specified-core-edge) have zero connector budget.
  [One sixth is sharp](InflationSharp.lean) for this family. The bound remains open for arbitrary quartic graphs.
- A [four-edge cut](Complementary.md#a-cut-with-four-edges) needs zero repair budget if each shore meets the common price bound.
  For [two parallel pairs](PairedReserve.lean), a cut of one color with probability `t ≤ 1/3` can use exactly `t/4` on each cut edge.
  [Induction on two-edge cuts](Complementary.md#induction-on-two-edge-cuts) reduces two price inequalities to shores with four distinct port endpoints.
  If these inequalities hold there, the [half-integral bound](StarHalf.lean) is `4/3 − 2/(3n)`. The inequalities remain open.

### Partition bounds

- A [rank bound for each partition](Complementary.md#a-rank-bound-without-an-order) gives a conditional tour bound for real subtour points.
  A [matrix test](Complementary.md#a-matrix-test-for-the-rank-bound) includes all uniform ordered tests.
  On [two finite planes](Complementary.md#six-colors-on-two-finite-planes), one matrix row works where all orders fail for the same three partitions.
- [Three even divisions](Complementary.md#three-even-divisions-from-one-euler-circuit) give `4/3 − 1/(3n)` if a connected Euler interlacement graph has maximum degree four or less.
  [Two linear systems on the components](Complementary.md#two-tests-on-the-components-of-one-division) give this bound with unequal numbers of cycles in the two colors.
  [Circuits with marked visits](Complementary.md#edge-partitions-into-circuits-with-marked-visits) give the same bound with no limit on circuit length.
  [Successive choices of offsets](Complementary.md#successive-choices-of-circuit-offsets) can use up to eight affected marks in one direction with equal nonzero changes.
- A [vertex price test](Complementary.md#prices-on-vertices) uses one component of each color. The components can change with the prices.
  For [a real subtour point](MetricBounds.md#a-component-with-a-price-for-each-omitted-city) `x`, a random even subgraph can have mean edge counts at most `x`.
  Four thirds follows if one selected component omits each city with probability at most one sixth.
- The [dual test](Complementary.md#the-dual-test-with-prices-on-partitions) needs one even division for each set of prices on partitions.
  A [bound from cuts to a root](Complementary.md#expected-components-from-cuts-to-a-root) gives at most `1 + (n − 1)/2ᵏ` components on average at minimum cut `2k` in an even graph.
  In the [quartic partition test](Complementary.md#consequence-for-the-quartic-partition-test), this gives `7|P|/12` when free edges cover all vertices and nontrivial cuts have size six or more.
- The [uniform law on even edge sets](Complementary.md#a-test-that-permits-singleton-parts) passes at `2|P|/3` if no edge joins singleton parts or if `2s ≤ 3(b + 1)`.
  Here `s` counts singleton parts and `b` counts larger parts. The uniform law fails on [squares of cycles](Complementary.md#the-square-of-a-cycle) of order 24 or more.
  At a [maximum price violation](Complementary.md#dense-free-components-at-a-maximum), each larger free part has three or more internal edges for each two vertices.
  Each [group of `t ≥ 2` parts](Complementary.md#a-density-bound-for-each-group-of-free-parts) has at most `3t − 4` edges between parts.
- A [test on small components](Complementary.md#a-test-on-small-components) counts at most seven large parts in each term.
  A [triangle switch](Complementary.md#a-triangle-switch-for-all-price-sets) saves one sixteenth in the mean total excess for each selected singleton.
  This law passes [all price tests on the squares of cycles](Complementary.md#all-price-sets-on-the-square-of-a-cycle) of order seven or more.
- For [independent choices of an endpoint](Complementary.md#independent-choices-of-an-endpoint), cut sizes control the mean number of components.
  An [edge cover](Complementary.md#a-factor-of-eight-from-an-edge-cover) and six edges on each nontrivial cut give a factor of eight in this estimate.
  A [vertex separator](Complementary.md#rank-bounds-across-a-vertex-separator) gives a rank test on smaller graphs.
- For [three common vertices](Complementary.md#three-common-vertices), the test uses parity and two limits on the probability of a missed connection.
  With [triangles on the common vertices](Complementary.md#complete-each-piece-with-a-triangle), one piece can supply the necessary connections.
  On a [cut with four edges](Complementary.md#rank-bounds-across-a-cut-with-four-edges), the probability of an isolated root can pay for its removal.

### Local laws and their limits

- [Splits with two parallel edges](Complementary.md#a-vertex-split-with-two-parallel-edges) reduce a sufficient condition for half-integral points to simple four-regular graphs.
  [Four root distributions](Complementary.md#four-root-distributions-suffice) extend the marked condition across all four-edge cuts.
  The open statement concerns only simple graphs with six or more edges in each proper cut.
- A [marked law gives a split cover](Complementary.md#a-marked-law-gives-a-split-cover-on-the-same-graph) with complementary odd edges and mean load at most `2/3 − 1/(6n)`.
  The [Petersen line graph](Complementary.md#three-even-colorings-can-fail-on-a-simple-graph) requires six or more marked samples even with unequal weights.
  The same lower bound holds on a [triangle-free graph with 95 vertices](Complementary.md#six-samples-without-triangles).
  The 95-vertex graph has no Hamiltonian cycle.
- In the full family, [a Hamiltonian core gives two complementary tours](Complementary.md#hamiltonian-cycles-in-the-cubic-networks).
  The [exact core price test](Complementary.md#exact-price-test-on-cubic-networks) gives `7/6` on the family and a sharp `16/15` on the 95-vertex graph.
- The [local probabilities](Complementary.md#the-local-probabilities-and-the-cost-of-isolation) hold for each choice of marks.
- [Three equal samples](Complementary.md#where-three-local-samples-suffice) give all local tests on triangle-free atoms with vertex connectivity four.
  The first two root states can be arbitrary.
  The rank bound for all partitions remains open. Two copies of `K₃,₃` show why this bound needs more than the local probabilities.
  [Two copies of the complete graph on five vertices](Complementary.md#why-the-rank-test-deletes-the-root) show why a rank test on the two graphs before root deletion can fail.

### Price tests on atoms

- [Four prices at a root](Complementary.md#four-prices-at-a-root) suffice for induction across each four-edge cut.
  The repair can [omit all edges at one vertex](Complementary.md#reserve-the-edges-at-a-specified-vertex).
  Two open price inequalities on simple graphs would give the tour factor `4/3 − 2/(3n)`.
- The [maximum repair allowance](Complementary.md#exact-allowance-on-small-atoms) for the 11,375 atoms through thirteen vertices is `1/12`. The target is `1/6`.
- On each full atom, [equal probability for all even edge sets](Complementary.md#a-repair-allowance-below-one-quarter-on-each-atom) gives a repair allowance of `1/4 − 1/524,288`.
- After [root deletion](Complementary.md#a-strict-tree-bound-after-root-deletion), the bound on each unit of rank is `1/2 − 1/786,432`.
  The proof includes the mean vertex price. The target at zero vertex prices is `1/3`.
- [Two spanning trees](Complementary.md#two-trees-after-root-deletion) suffice for repair. The cost of a fixed pair can exceed the budget.
  On each [square of a cycle](Complementary.md#one-twelfth-on-the-square-of-a-cycle) with eight or more vertices, twelve samples give an allowance of `1/12`.
  A [lower bound](Complementary.md#a-lower-bound-on-the-square-of-a-cycle) tends to this value. A law [independent of the marks](Complementary.md#why-one-law-for-all-marks-can-fail) fails on `K₄,₄`.
- A [parity bound](Complementary.md#a-parity-bound-for-the-three-split-prices) gives the split sum for four perfect matchings if each triple connects the graph and the price levels pass.
  On an atom, failure requires an even part with a cut of size six.
  The [choice of colors](Complementary.md#why-the-choice-of-four-colors-matters) can change the result on the same graph with the same prices.
- [Paths to two vertices](Complementary.md#paths-to-two-vertices) suffice for the rank bound. One vertex can fail on the complete graph of order five.
- An [exact rank test](Complementary.md#the-exact-rank-test-on-terminals) removes vertices that use their full isolation allowance.
  With [one terminal](Complementary.md#the-minimum-allowance-at-a-split-root), the singleton partition suffices. On the octahedron, only a nonadjacent terminal can work for some marks.
  On the [prism line graph](Complementary.md#a-free-choice-of-one-terminal-can-fail), no such terminal works for some marks.

### Connected colors and independent labels

- [Two connected colors before deletion](Complementary.md#two-connected-colors-before-deletion) with local pair conditions suffice for the two price inequalities.
- [Independence of six binary labels](Complementary.md#independent-component-labels-before-deletion) also suffices. A class can contain two disjoint cycles.
- [Each bipartite atom](Complementary.md#connected-overlap-on-every-bipartite-atom) has local rows with a connected overlap. The open step is to select an overlap and a phase that pass the label test.
- [Two parity matrices](Complementary.md#parity-matrices-for-the-two-mixed-rows) prove independence even when each class has two components on the marks.
  [A sixteen-vertex example](Complementary.md#paths-through-unmarked-vertices) needs connections at unmarked vertices for all four mixed classes to connect.
- [The tree test](Complementary.md#a-tree-and-a-parity-correction) reduces the comparisons to the edges of the parity correction.
  [Three boundary paths](Complementary.md#three-boundary-paths) can force a larger overlap than two trees and one edge permit.
- [Five disjoint edge sets](Complementary.md#four-connections-and-a-parity-correction) give rows that pass all two-part tests before root deletion.
  [A 64-vertex example](Complementary.md#limits-of-the-two-connectivity-tests) shows that the two connectivity conditions together can miss the full bound.
- [Cubic cores with subdivided K₄,₄ pieces](Complementary.md#connected-colors-on-cubic-networks) satisfy the connected color condition for all marks. The 95-vertex example belongs to this family.
- [Two even sets and their symmetric difference](Complementary.md#three-samples-from-two-even-sets) suffice on all 11,375 atoms through order thirteen in the finite search.
- The split sum holds on the [line graph](Complementary.md#prices-on-cubic-line-graphs) of each simple cubic graph with edge connectivity three.
  The two price inequalities hold if the root edge lies on no triangle or square of the cubic graph.

### Root prices and smaller cases

- [One comparison](Complementary.md#one-comparison-after-removal) on a smaller simple atom suffices for the induction.
  The [count test](ForkQuota.lean) permits independent split choices in two positions.
  [Circuit exchanges](Complementary.md#exchange-on-a-circuit) bound the coefficient in any failed comparison.
- [Ordinary price replies](OrdinaryLaw.lean) are equivalent to a distribution that meets the edge budget for each test and choice of marks.
  In a failure, [each such distribution for the marks from the prices](RepairBalance.md#the-loss-for-each-choice-of-mark) has a deficit on the comparison or the second pair.
  At the contracted vertex, the monochrome probability limits the loss for each choice of mark.
- For a failure with ordinary prices, use a distribution that meets the ordinary marks and the repair budget.
  On [more than one third of the mass](RepairBalance.md#rows-that-require-a-price-increase), each change to different comparison colors increases the cost.
  The [same set of colorings](RepairBalance.md#a-common-set-of-costly-colorings) satisfies this mass bound for all these distributions.
  Keep each root state. Give the comparison different colors in each of two replacements.
  The sum of the state charges or the sum of the deficits at some level must increase.
  [Only vertices with four differences](ExchangePrice.lean) can change the sum of the state charges in an even exchange.
  [One level](PaidExchange.lean) gives a bound on graphic rank and a forest of paid edges.
  Each forest edge has a cut in one row and a path across it in the other.
- The [change in repair rank](TurnLabels.lean) is the loss of dimension of a space of [common boundaries](TurnBoundary.lean) on the turns.
  Each vertex order gives the [minimum repair price](TurnPrice.lean) as a sum of individual thresholds.
  A [necessary loss at one turn](TurnMargin.lean) applies to each replacement of a costly coloring that meets the state price limit.
  [Paths between turns in one color](TurnPaths.lean) also give the exact change in price.
  The [independent tests on components](TurnCuts.lean) give [two disjoint trees](TurnForests.lean) on the same parts.
  Each initial color supplies [more edges than the allowance](TurnLoss.lean) at one level.
- [Binary flows](TurnFlows.lean) give linear equations for all colors that meet a specified set of boundary tests.
  The [cut criterion](TurnCircuit.lean) includes the [new repair budget](TurnTargets.lean).
  A [costly row](CostlySeparation.lean) can use the other permitted root split.
  With [signed changes](SplitCost.lean), each permitted selection needs a [cut with a nonzero right side](TurnBlock.lean).
- A [parity count](OddPrescriptions.lean) gives [independent assignments](RepairFreedom.lean) with a fixed repair and root colors.
  For a repair of rank `k` one can select [one of two pairs](FreeStarPairs.lean) at each of `k` different vertices.
  Select the pairs before the assignment.
- Each [space of strict improvements](ImprovementRank.lean) has dimension at most the component count after contraction of the repair and the free edges, less one.
  The [rank of the charged pairs](SignedRank.lean) is at most this dimension bound plus the rank of the satisfied pairs.
  A [bound on the signs](ComparisonRank.lean) includes the specified comparison.
- For an [alternating map](AlternatingTests.lean) the sum of the changes that give injectivity is linear in the initial map.
  The [parity test](RepairParity.lean) gives a sufficient condition for a specified comparison with a fixed repair.
  A failure requires [zero parity on one space](ComparisonParity.lean) from the costly rows.
- Each proper subspace of sufficient codimension [omits a change](SubspacePartner.lean) that keeps the repair.
  For a disconnected repair the [span of the changes](RootPartners.lean) has dimension above the rank of the repair.
  The [cut relation](RepairRelation.lean) at this limit uses [only satisfied comparisons](SignedRelation.lean) at a joint optimum.
- [Path bounds](RepairBalance.md#paths-and-the-signs-of-the-state-prices) apply after a split at each positive pair.
  After contraction, [two independent changes](TwoSwitches.lean) give two path tests. The paths can overlap.
- [One price vector before removal](RepairBalance.md#one-price-vector-before-each-removal) gives a lower bound for each pairing, with a refund for each row.
  [Two inequalities](FreeTurn.lean) apply at each turn of an even set.
  A [second omission](SwitchBarrier.lean) gives a bound for [two successive turns](PaidTurns.lean).
  Above the other prices, the two outer edges have equal prices if the rest of the change has small total price.
  [Agreement links](RepairBalance.md#a-forest-of-agreement-links) give a forest after each permitted contraction.
  The number of links cannot be more than three times the rank.
- Before removal, [each path on four vertices](RepairBalance.md#a-bound-on-each-path-of-three-edges) with the middle vertices away from the root gives a price bound.
  The [monochrome price](StarFloor.lean) at each end of a free interior edge is `6ρ − 1` or more.
  If no triangle contains this edge, [one end](StarSpread.lean) needs two pairs with opposite signs and exact separation probability two thirds.
  Each interior circuit of four or more edges that preserves the positive marks has [mean price above `(6ρ − 1)/15`](BypassCircuit.lean).
  In the split graph without links, each interior circuit below [the total price limit](MarkCircuit.lean) is a triangle.
  Each interior triangle is isolated. [Its edges have equal price](MarkTriangle.lean). Each pair differs in color with probability two thirds.
- [Joint optimization](RepairBalance.md) covers all test triples, with no fixed matching or omissions.
  In a failure, [one price vector](ForkSimple.lean) must give positive excess to each alternative triple.
  [Each positive price level](LevelBalance.lean) has the same ratio of mean component deficit to paid edge count.
  The [chain theorem](RepairChain.lean) reduces the repair budget to a test on nested sets without prices or repairs.
  A smallest chain that fails must satisfy a [count for each order of contraction](LevelOrder.lean).
  The mean fraction of paid edges in [monochrome cuts of paid edges](RepairBalance.md#monochrome-cuts-at-the-same-prices) is above one third at each nonempty level.
  For a [second distribution](CriticalComparison.lean) it must be above five twelfths at some level.
  [Fixed frequencies on a simple atom](ProofAttempts.md#fixed-frequencies-on-a-simple-atom) can satisfy the component conditions when a different mixture meets the budget.
- A [cheapest repair and its completion](RecolorPrice.lean) have the same cost as a minimum spanning tree.
  In a failure, the [mean fraction of paid edges that can change together](RecolorMean.lean) is above one third.
  A [credit](RecolorGain.lean) applies if a change meets a monochrome cut but changes no repair edge in the cut.
  At each nonempty price level, the mean number of [alternative edges](RepairChoices.lean) is above the mean number of repairs.
  The [mean total of their individual credits](RecolorLevels.lean) is above the repair rate.
  Each [minimum tree](TreeChoices.lean) contains a cheapest repair for each coloring.
  One [distribution of even changes](CommonCredit.lean) gives a mean joint credit of `ρ/6` or more, where `ρ` is the optimal repair rate.
  The same distribution gives a mean credit of `ρm/6` repairs or more at each level with `m` paid edges.
  [Two distributions](ComparisonCredit.lean) give separation probability `2/3` on a root edge and an interior edge for each initial row of positive mass.
  The [tree and that edge](TreeOutside.lean) use at most two thirds of the total price.
  The mean credit is `ρ/9` or more before payment for the new connections.
  With [ordinary vertex prices](MarkedCredit.lean), one new distribution gives the comparison and nonpositive mean charges at each vertex.
  Its two complementary changes give a mean total credit of `ρ/72` or more, with the same fraction at each level.
  In a failure, the [credit in the opposite direction](RepairBalance.md#joint-credit-with-all-ordinary-charges) must also cover the decrease in mean vertex charge divided by six.
  For an interior comparison and ordinary prices, [two connected sets](TreeRates.lean) give a direct bound on the mean repair price.
  It is at most `5M/6 − w(d)/2` for minimum tree price `M` and omitted edge `d` at balanced prices.
  Before removal, a [nonzero root test](TreeObstruction.lean) can omit an edge of maximum price. Failure then implies `5M > 1 + 3 maxₑ w(e)`.
  The [second mark after a contraction](WeakRates.lean) uses parity and one more fixed frequency.
  With `f` at port one, the [bound](WeakTrees.lean) is `6 E r ≤ 5M − 3w(f) + F(R)`.
  At most two edges suffice to connect `R`. One choice works at all levels.
- The [cut test for omissions](OmissionRates.lean) is necessary and sufficient at frequency two thirds on all other edges.
  The [signed charge](OmissionLaw.lean) at a vertex with two omissions is the coefficient of that pair times two.
  The [triple bound](OmissionBill.lean) adds the minimum tree price times two and the connection costs of the complementary sets times four.
  The [discount for forced colors](ForcedFee.lean) includes cuts of size three that share edges.
  A [single price level](RepairBalance.md#the-discount-from-cuts-of-size-three) must satisfy the lower bound for all orders of the edges.
- A [mixture of omission sets](MixedLevels.lean) has one level for all permitted credits.

  The [transfer bound](CoverLoss.lean) also applies to different matchings and arbitrary reference colors.
- The [two counts on each cut](CutCapacity.lean) give the probability available for one [specified row](RowCapacity.lean).
  For the omission law, the row can have mass one sixth or more if it meets each cut of size three.
  The [deficits for two color assignments](RepairBalance.md#the-decrease-from-a-specified-row) can decrease the repair bound.
- A [family of rows](PreferredRows.lean) can have total mass one third if and only if it averages two or more uses on each odd cut.
  The [repair bound](RepairBalance.md#the-decrease-for-a-family-of-rows) uses the actual costs and nested sets from the edge counts.
- The [total bound](RecolorSigns.lean) on a fractional packing of even changes includes the credits for the changes and the signed state charges.
- The [triangle inequality](RepairTriangle.lean) bounds the change in the minimum repair price after a reversal.
  For an ordinary comparison, the [new minimum prices](SwitchDistance.lean) give a second test at the same marks.
  [Two discounts](CellExchange.lean) decrease the bound on the new repair price. One is half the joint credit or more.
  The other measures the overlap of connections in the two parts of an initial color.
  The [test with these discounts](SwitchExchange.lean) can use a different change for each initial row.
  Omit the comparison edge. Split at the positive marks.
  An [odd cut at the root](RootOddCut.lean) prevents the other free interior edges from pairing the four root contacts.
- [Even colorings](Complementary.md#one-sixth-at-each-nonroot-vertex) attain the local pair bounds and one comparison on every atom.
  The probability of a monochrome star is at most one sixth at each nonroot vertex.
  A [bound on circuits and shores](Complementary.md#a-repair-bound-from-circuits) also gives the repair budget.
  A [second condition](Complementary.md#the-boundaries-of-the-color-components) tests disjoint pairs of connected sets with circuits after root addition.
  A boundary sum of 26 or more for each pair suffices.
  Each condition gives [a comparison](LiveRoot.lean) with the same split for a nonzero test. The difference count is two.
  Even with a different choice at each root, [these conditions](Complementary.md#scope-of-the-two-circuit-conditions) cover a strict subclass of the twelve-tour class.

- A [local price test](Complementary.md#remove-a-neighbor-of-the-root) permits vertex removal even without a proper four-edge cut.
  It suffices to test [sparse price levels](Complementary.md#sparse-price-levels) with at most `n−2` different positive edge prices.
- [A weaker partition test](Complementary.md#a-weaker-partition-test) permits one sixth for each edge between parts after root deletion.
  Only two pair constraints remain at each other vertex.
  [Two parallel edges](Complementary.md#each-sign-of-the-pair-price-is-necessary) give the full range of local price bounds.
  On [seven vertices](Complementary.md#a-pair-bound-that-needs-degree-zero-or-four), the pair bounds fail for complementary 2-factors alone.
- On each atom, one law passes the [two-part test](Complementary.md#two-parts-after-root-deletion) for all cuts after root deletion.
  The two root price inequalities hold if [distinct minimal cuts](Complementary.md#repairs-on-minimal-cuts) with only positive prices share no edge.
- With [three disjoint trees after contraction](Complementary.md#three-spanning-trees-after-contraction), the mean repair cost for each color is at most one quarter of the tree minimum.
  All even choices of the root colors give the same bound. The cuts can overlap.
- [One inequality on a larger shore](Complementary.md#one-inequality-on-a-larger-shore) suffices for the bound `4/3 − 1/(6n)`.
  [Recursive substitution](TrianglePorts.lean) permits a different two-terminal piece at each remaining edge of a cubic core.
- On a [bipartite ring with 48 cities](Complementary.md#a-bipartite-ring-with-48-cities), complementary 2-factors need a connector budget of `2/11`.
  General even subgraphs need only `35/244`. A [positive metric](GateObstruction.lean) separates the two methods before shortcuts.

### Tight blocks

- [Binary and complete blocks](DegreeCuts.md) give a ratio of `4/3 − 2/(3n)` for half-integral points on `n` cities.
  The [theorem](FourBlockRatio.lean) requires a maximum of four children in each tight quotient.
  [The boundary law for a degree cut on five vertices](DegreeCuts.md#parity-at-a-boundary) gives an exact test for the parent distribution.
  One [connected construction](KFiveGlue.lean) gives the same law at all four children and mean use at most `7/12` on each internal edge.
  [Repeated substitution](DegreeCuts.md#recursive-construction-and-metric-bound) preserves degree four and minimum cut four.
  The [metric bound](ShoreTour.lean) saves one sixth of the total root cost relative to four thirds.
  For half-integral points, [the reduction to degree cuts](DegreeCuts.md#reduction-from-a-half-integral-point) includes binary blocks and all choices of child port orders.
- [Four thirds on cubic line graphs with arbitrary certified shores](DegreeCuts.md#a-graph-of-triangles-with-arbitrary-four-port-subgraphs) permits a block of unbounded size.
  The [Lean theorem](TriangleSubstitution.lean) assumes a three-edge-connected cubic graph with more than three edges.
  The [repair proof](TriangleRepair.lean) preserves the six uniform odd pairs at each child.
- For paths as children, the [strict bound for arbitrary ports](CubicLineGraphs.md) is `4/3 − 2/(3n)` for one list and all symmetric metrics.
  This written proof permits parallel edges and cuts of size two in the cubic graph.
  The [four disjoint repairs](FourTriangleRepairs.lean) for minimum cut three can omit two specified triangles.
- The proof covers [open cubic line graphs](DegreeCuts.md#open-cubic-line-graphs) at each depth of a tight cut decomposition.
  [In a block below the root](CubicConnector.lean), three-edge connectivity suffices if the root edge lies in no triangle or square.
  [At the top](TerminalRatio.lean), the same cut bound suffices without a restriction on short cycles.
  The [written extension](CubicRoots.md) covers every root of every connected loopless bridgeless cubic multigraph at arbitrary depth.
  The [sign test](RootChildLaw.lean) permits cancellation between distinct matchings.
  One valid decomposition at one root gives four thirds.
  [Two edges can replace the root](DegreeCuts.md#two-edges-in-place-of-the-root). The bound then decreases by one sixth of their total cost.
  If [each tight quotient passes the block test](CubicRatio.lean), the bound is `4/3 − 2/(3n)`.
- [Bipartite blocks at the top](DegreeCuts.md#bipartite-blocks-at-the-top) give a second construction with no fixed size limit.
  The [graph theorem](BipartiteRatio.lean) covers simple bipartite graphs of degree four with a cut condition.
  Each cut of size `d < 12` must have a side of size below `d/2`.
  The [recursive theorem](DegreeCuts.md#bipartite-blocks-at-any-depth) combines these blocks with cubic line graphs at each depth.
- [One Hamiltonian decomposition](RootDivisions.md) gives the uniform law at the top.
  Two different divisions at the root give all three laws at arbitrary depth.
  The [proof](PathLaws.lean) permits all child orders. Four mixed samples share the repair budget.
  A single [realization of the quotient cuts](PathQuotient.lean) suffices.
- On [cycle-cut points](SixTreeTours.md), [six trees](SixTreeLaw.lean) use each edge copy three times and each root pair once.
  Their joins partition the edges. Each repaired triple uses every copy twice.
  [Three fixed tours](SixTreeCycles.lean) save twice the cost of any one prescribed positive edge in total.
  For the three walks, [one decomposition at an internal split](TripleQuotient.lean) suffices with an odd number of children or a singleton child.
  Each child must accept triangles. The general [turn equation](TripleJoin.lean) also admits other splits.
- [One path](OnePath.md) can occur in one third of the initial trees with half marginals under an [exact cut test](PathFrequency.lean).
  Its complement after closure must meet each cut of size four or six.
  The same test gives [uniform root pairs and repair marginals of one sixth](ReserveTrees.lean).
  The four-edge test alone gives [three tours](ReserveOmission.lean) that can omit one of the two other root edges before shortcuts.
  The [substitution](ReserveJoin.lean) also gives [three boundary laws](TripleCorners.lean) from separate paths on two divisions.
- [One repeated vertex](OneRepeat.md) is possible on a simple quartic block with no nontrivial four-edge cut.
  The [first trail](ShortVisit.lean) has at most as many edges as there are internal vertices.
  It works for all eight even boundary requests.
  The [six-pair property](VisitBlocks.lean) passes to a parent with one such trail per pair.
- [A cut test for real weights](DegreeCuts.md#a-cut-test-for-real-weights) gives four thirds for a class of subtour points with entries at most `2/3`.
  The [proof](ResidualBound.lean) chooses a two-factor with adjusted costs and connects its cycles.
- On [simple quartic graphs](LongGraphTour.lean) with `n ≥ 6`, a cut condition gives `4/3 − 2/n` for the half-weight point.
  Each cut with `d < 12` edges must have a side with fewer than `d/2` vertices.
- [Parity on arbitrary degree blocks](DegreeCuts.md#parity-on-arbitrary-degree-blocks) gives all three root laws for each order of the child ports.
  Each internal edge has odd multiplicity with probability one half.
  The [proof](DegreeParity.lean) does not bound the cost of connectivity.
- The [T-join theorem](TreeJoins.md#parity-correction-on-odd-cuts) gives exact mean edge multiplicities from the odd cut inequalities.
  Each connected spanning multigraph and feasible correction give one tour distribution for all symmetric metrics.
- The [affine price estimate](AdaptivePrices.md) gives `51/80` on each tight cut at denominator two.
  Larger cut prices can depend on the full sample. The [proof](CutReflection.lean) assumes the projection law and basis exchange.
  The construction of the law is a written proof. A [quadratic price](QuadraticCut.lean) gives a ratio of `7/9` or more on each nonconstant tight cut.
  A [written packing on a chain](AdaptivePrices.md#shared-capacities-on-a-chain) exceeds the full budget even with shared edge capacities.
- [Uniform trees with minimum parity correction](TreeJoins.md) need more than two thirds on average from 192 cities onward.
  This result applies to rings with an even number of vertex pairs.
  The limit before shortcuts is `27/40`. A square-free example needs more than `8/3` at one vertex.

### Tight chains

- [Nine fixed tours](ThirdCuts/README.md) give four thirds on a tree of tight cuts for weights in thirds.
  Each copy of `3x` occurs four times before shortcuts. [Lean checks](ThirdCuts/Tours.lean) the result at arbitrary depth.

- [Binary trees of tight cuts](BinaryCuts.md) give a distribution of auxiliary graphs.
  The [price test on 134 vertices](LadderPrices.md) excludes a separate guarantee for every graph.
  The [sharp probability of contact](BinaryCuts.md#how-often-must-a-central-pair-be-missing) tends to zero on a family with three paths.
  A walk can connect the graph without a contact in each pair.
- [A sequence of tight chains](Spine.md) gives four thirds for real weights when each proper prefix of blocks is tight.
  Each nonempty suffix within a block must be tight. Edges can skip blocks.
  [Lean checks](Spine/Theorem.lean) a list of `3q` walks at denominator `q`.
  For real weights, the total undirected slack in the common law is at least `2/3`.
- [Two orders across a tight cut](Spine.md#two-orders-across-a-tight-cut) give four thirds for real weights.
  [Lean proves](Graft/Theorem.lean) the same list length on each grid. The proof uses the full budget.
  The two sides can select different contacts at the cut.
  A [12-city point](ProofAttempts.md#when-two-orders-are-necessary) excludes every single order.
- [Three walks on a binary tree](BinaryCuts.md#three-walks-on-the-half-integral-point-itself) use exactly four times the half-integral point.
  This written proof uses two-bit labels.
  [Tests on the inherited labels](ProofAttempts.md#why-the-inherited-labels-can-block-the-next-split) can fail for real weights.
- [A unit path can absorb a city](UnitPaths.md) with total contact weight one.
  [Lean checks](RailFold/Chain.lean) the change on any tight chain with real weights and the integer list bound.
  It [preserves LP optimality and value](UnitPaths.md#the-change-preserves-an-lp-optimum) under a change of metric.
  The [sharp factor on a ring](UnitPaths.md#sharp-bounds-for-chains-on-a-ring) depends on block sizes and the port table.
  The [prism](ProofAttempts.md#two-paths-can-lose-a-parity-constraint) excludes the same change for two paths.
- [Exact tour mixtures on a chain](MetricBounds.md#exact-tour-mixtures-on-a-chain) preserve all edge weights when each proper prefix cut is tight.
  For a metric optimum, [one laminar family of prices](MetricBounds.md#a-laminar-family-of-prices-at-a-metric-optimum) suffices to test the cost of a supported repair.
- [Three ordered blocks](MetricBounds.md#four-thirds-on-three-tight-chains) suffice for four thirds with one cut condition.
  Each nonempty suffix of each block must have cut weight two.
  The theorem permits real subtour weights. It charges the fractional cost between blocks only once.
- [Two contractions in the tour hull](MetricBounds.md#two-contractions-in-the-tour-hull) give four thirds for the full instance.
  One [distribution](HullBudget.lean) preserves each cross weight.
  Each graph in its support has two edges across the cut before shortcuts.
  The factor of four thirds applies only to internal edges.
- [Four ordered blocks](MetricBounds.md#four-thirds-on-four-tight-chains) give four thirds when the cut weight of each nonempty suffix is two.
  The bound decreases by two thirds of the least distance between distinct cities.
  The result permits all block sizes and real subtour weights.
- [Five tight chains](MetricBounds.md#four-thirds-for-five-half-integral-chains) give four thirds for all half-integral points with these chains.
  Each block can have one or more cities.
  [At an extreme point without a tight pair](MetricBounds.md#five-chains-with-no-tight-pair-at-an-extreme-point), the tour costs at most the LP objective plus one third of the internal cost.
- [Four or more tight chains](MetricBounds.md#tight-unions-or-a-four-regular-quotient) give two cases at an extreme point.
  A tight cut can separate two groups of two or more blocks each.
  Otherwise the point is half-integral with a simple four-regular quotient.
  Each cut between two such groups has six or more quotient edges.
  In a [20-city example](MetricBounds.md#a-tight-suffix-can-have-one-external-edge), a tight suffix has only one edge to a different block.
  The [port cycles have odd length](MetricBounds.md#odd-cycles-at-a-strict-extreme-point) in the strict alternative.
- A [split cover lifts through half-integral chains](MetricBounds.md#lift-a-split-cover-through-all-blocks) with the same number of walks.
  Each block needs two or more cities. The lift keeps the edge budgets before shortcuts.
  A [matching on the ports](MetricBounds.md#matchings-on-the-port-cycles) gives the cover in the strict alternative if the cycle lengths satisfy `Σ floor(L/4) ≤ 2`.
  An example at sum three needs a choice of matchings.
  A [repair by cycle changes](MetricBounds.md#repair-a-matching-by-cycle-changes) uses a cut test with a total charge of eight.
  The number and length of the cycles can increase without limit.
- [Port compression](MetricBounds.md#port-compression-preserves-denominators) preserves the common denominators at extreme points on tight chains.
  On five chains, a failure would persist with at most eleven external edges and a common denominator of four or six.
- [Three blocks](MetricBounds.md#three-blocks-with-one-prescribed-endpoint-law) give a tour bound with a fixed order of the ends in only one block. This gives four thirds for five tight chains with two disjoint tight pairs.

### Gluing at a cut

- [Gluing across a cut](MetricBounds.md#gluing-across-two-or-four-cut-crossings) preserves the two distributions on the shores.
  For four fixed crossings, three inequalities are necessary and sufficient. The integral theorem preserves the number of copies.
- [Two rails with four contacts](MetricBounds.md#the-exact-boundary-test-for-two-rails) have an exact test before metric shortcuts.
  With contact probabilities `2/3`, one pair mass plus one exterior partition mass must be at most `1/3`.
  This condition suffices. Each exterior state gives two fixed tours.
- Two shores with the [same rail partition](MetricBounds.md#the-exact-rung-budgets-for-two-shores) have a minimum common rung budget of `1/2 + q`.
  Here `q` is the mass of one specified pair on the same rail.

## Squares and longer cycles

- [Four thirds for all square points](SquarePoints.md) holds if the fractional edges of a feasible subtour point are disjoint half-weight four-cycles.
  The [Lean proof](SquareFourThirds.lean) gives one finite list of tours with mean cost at most `(4/3)c·x` for each symmetric metric `c`.
  For some positive integer `k`, the `3k` walks before shortcuts use each edge `e` exactly `4k·x(e)` times in total.
  The [extension to triangles and squares](SquarePoints.md#triangles-and-squares) permits all mixtures of these disjoint cycles at weight one half.
  [Insertion of unit chords](SquarePoints.md#longer-cycles-from-unit-chords) gives longer cycles with no increase in the number of tours.
  Each insertion adds two cities on consecutive sides and joins the new cities by a unit edge.
  A unit edge can also receive [two pentagons](SquarePoints.md#substitution-of-two-pentagons) with four unit edges between them.
  All 24 matchings work. Each substitution preserves the number of walks.
  The [Lean theorem](MixedFourThirds.lean) gives the same edge counts. The general four-thirds conjecture remains open.
- The [test for half-square choices](SquarePoints.md#two-edge-connectivity-and-half-square-choices) is exact in terms of two-edge-connected multigraphs on the quotient.
  [Four thirds](BridgeSquareTour.lean) holds for independent light weights in `[0,1/2]` with cut sums of at least `3/2 − 1/n` on `n ≥ 3` circles.
- [Unequal squares with one common light weight](MetricBounds.md#a-common-light-weight-on-all-squares) suffice for the full metric conjecture.
  The light and unit edges give a Hamiltonian cycle. The heavy and unit edges give cycles of equal length.
- [Cycles on a subset of the circles](SquarePoints.md#cycles-on-a-subset-of-the-circles) give a sufficient condition at the reciprocal degree.
  A forest can connect different cycles. The proof establishes connectivity after the parity correction.
- [Long cycles on the quotient](SquarePoints.md#long-cycles-and-the-full-interval-of-light-weights) suffice for the full interval from `1/k` to `1/2` under vertex and edge probability bounds.
  [Pairs of colors](SquarePoints.md#a-pair-of-colors-at-the-reciprocal-degree) give the same interval for certain quotients with many short cycles.
- [Two independent perfect matchings](SquarePoints.md#two-independent-perfect-matchings) give this interval for even order when each cut between cycles has size `6k + 12/(k − 3)` or more.
  The [50-city obstruction](SquarePoints.md#a-limit-of-the-two-matching-construction) rules out a general cost bound for two perfect matchings and a double connector before shortcuts.
- [Four thirds for unequal squares](SquarePoints.md#unequal-squares) holds for three disjoint perfect matchings with alternating square weights in `[4/9,5/9]`.
  Each light edge must join two different cycles of the unit and heavy matchings. The weights can vary by square.
  The [Lean proof](UnequalSquares.lean) gives an exact convex decomposition into feasible half-weight square points.
- [Bounds by connectivity](SquarePoints.md#bounds-by-connectivity) hold for arbitrarily small light weights on squares.
  Contract the cycles of the heavy and unit edges to `n` vertices. Let `k` be the minimum cut size of this quotient.
  The [Lean proof](SquareConnectivity.lean) permits independent weights from `2(k−1)/k²` to `1/2` for `k ≥ 3`.
  For `k ≥ 4`, the common interval includes `[(5 − 4/n)/(4k), 1/2]`. The full reduction needs `1/k`.
  [Parity correction](SquarePoints.md#switches-and-parity-correction) covers independent weights in `[0,3/8]` with a minimum cut sum of `(5 − 4/n)/4`.
  The [minimum can be one](SquareNarrow.lean) for two families of cuts below five quarters.
  In each family the common edges must have total light weight `1/16` or more.
  At `(2 − 2/n)/k`, a regular quotient gives [exact tour hull membership](SquareTreeHull.lean).
  A Hamiltonian decomposition of the regular quotient suffices for [four thirds throughout the common interval](SquarePoints.md#connections-with-even-degrees) `[1/k,1/2]`.
  For even regular quotients, [cuts between cycles](SquarePoints.md#cuts-between-cycles-of-a-two-factor) can lower the threshold without a Hamiltonian decomposition.

### Triangles and paths

- [Three paths with endpoint triangles](MetricBounds.md#a-sharp-tour-mixture-on-three-paths) give an exact tour mixture for arbitrary positive path lengths.
  Equal steps on each path give a metric that attains the bound.
  The ratio tends to four thirds as all three lengths increase.
  An [eight-city example](MetricBounds.md#two-choices-at-eight-cities) separates two rules for the turns.
- [Two cycles in arbitrary orders](MetricBounds.md#four-thirds-for-two-cycles-in-arbitrary-orders) have one tour mixture for all symmetric metrics.
  Each cycle has length `k ≥ 3` and edge weight one half.
  The `k` disjoint paths between the cycles have unit weights and arbitrary positive lengths.
  The factor is at most `1 + max{1/k, k/(3k + 2)}`, strictly below four thirds for `k > 3`.
- [The switch theorem](MetricBounds.md#two-hamiltonian-cycles-after-contraction) gives four thirds when the two cycles exist after contraction of the paths.
  [Three fixed tours](MetricBounds.md#three-fixed-tours-from-disjoint-repairs) give four thirds for one Hamiltonian cycle and one or two reserve cycles with explicit switch conditions.
  [The cut theorem](MetricBounds.md#four-thirds-from-cuts-between-cycles) uses no Hamiltonian cycle hypothesis on the labels.

### Triangle expansions

- [The triangle rule](MetricBounds.md#triangles-in-a-system-of-cap-cycles) removes the extra cut condition when all caps are triangles.
  Each [finite triangle expansion](MetricBounds.md#a-strict-bound-for-each-finite-triangle-expansion) of a bridgeless connected cubic graph has a strict bound.
  For edge connectivity three and paths of at most `M` steps, the factor is `4/3 − 1/(3(M + 2))`.
  This gives `11/9` for single edges, independent of the number of triangles.
- For equal lengths, a [matching cover with Hamiltonian complements](MetricBounds.md#the-sharp-factor-for-equal-rail-lengths) characterizes equality in the lower bound.
  For the [one-step Petersen expansion](MetricBounds.md#the-exact-load-on-uniform-petersen-expansions), the sharp walk factor is `17/15`.
  The minimum positive list size at that factor is 30.
- The [metric formula](MetricBounds.md#an-exact-metric-formula-on-a-cubic-base) gives the exact tour cost as a minimum on the cubic base.
  On [uniform Petersen expansions](PetersenOptimal.lean) it gives the sharp ratio with an optimal half-integral subtour point.
- [The partition bound](MetricBounds.md#two-partitions-with-different-repair-costs) includes one square or pentagon among the triangles.
  [Successive connections](MetricBounds.md#successive-connections-of-cap-cycles) allow an arbitrary number of cycles between triangle components.

### Square expansions

- A [construction on a connected graph](MetricBounds.md#one-square-for-each-edge-of-a-connected-graph) gives one square and four triangles for each edge.
  [Square caps from a cubic graph](MetricBounds.md#square-caps-from-a-cubic-graph) give a common tour mixture with eight tours for each matching.
  [Chains of squares](MetricBounds.md#chains-of-squares-between-triangles) can have subdivisions of arbitrary lengths and independent port orders.
- With two or more squares on each chain, [one tour for each matching](MetricBounds.md#one-tour-for-each-perfect-matching) suffices.
  For long chains, [the equivalences](MetricBounds.md#when-the-number-of-tours-determines-a-cover) give the same bounds on the number of tours and perfect matchings.
  Three fixed tours suffice for a cycle of pairs.
- [Examples on five and eleven paths](MetricBounds.md#other-cycles-at-the-ends-of-the-paths) give sharp factors for two specified orders.
- [Bipartite systems of squares](MetricBounds.md#three-tours-for-a-bipartite-system-of-squares) give three fixed tours at four thirds.
  Each vertex has two incoming arcs and two outgoing arcs. Each nonempty proper set has two or more exits.
  The bound also holds for [two odd cycles at one square](MetricBounds.md#two-odd-cycles-at-one-square).
- [Cyclic orders on a graph](MetricBounds.md#three-tours-from-cyclic-orders-on-a-graph) give three fixed tours at four thirds.
  A proper vertex coloring with three colors and a minimum cut of three suffice.
  The result includes two directed Hamiltonian cycles in arbitrary orders on the same squares.
  [Independent choices of the cross pair](MetricBounds.md#independent-choices-of-the-cross-pair) also give three fixed tours.
  For three spanning trees with edge multiplicity at most two, only edges in none of the trees require distinct colors.
  With minimum cut three, [degree bounds](MetricBounds.md#degree-bounds-for-three-tours) suffice without a proper coloring hypothesis.
  The maximum degree can be 17 on simple graphs. A vertex order with at most eleven edges to lower vertices also suffices.
  For square caps on a simple base of minimum degree three, the [cycle-cut test](CycleCuts.md) fails for all twists.
- [Chains of three or more squares](MetricBounds.md#square-chains-with-no-degree-bound) can have base vertices of unbounded degree.
  The chains have a common length. Their port orders and unit-path lengths can differ.
  One number of equally weighted tours works for each base rotation at four thirds.
  The points are extreme. If all base degrees are three or more, they fail the cycle-cut test.

### Pentagons and other expansions

- [Pentagon expansions](SquarePoints.md#pentagons-with-three-or-more-rails-across-each-cut) satisfy four thirds on simple five-regular, three-vertex-connected graphs with edge connectivity four or five.
  One list of tours gives mean cost at most `(6/5)R + (2/3)P` for rail cost `R` and side cost `P`.
  With three-edge cuts, four thirds follows if one perfect matching contains all their edges.
  In each result the same tours suffice for all symmetric metrics.
  The [selection theorem](GroupedRepair.lean) keeps two links from each triple.
- [Four active ports](SquarePoints.md#four-active-ports-on-each-cycle) give four thirds for mixtures of squares, pentagons and hexagons with a condition on marked rails.
  The [family of hexagons](SixRing.lean) permits four-cycles in the graph of sites and unit paths of arbitrary length.
- [Four thirds for families of pentagons](SquarePoints.md#a-circuit-through-many-pentagons) holds with arbitrary cyclic orders and rail lengths.
  One sufficient condition is a simple graph with three disjoint perfect matchings. Removal of each matching must keep vertex connectivity three or more.
  The [examples with four-cycles](FiveCirculant.lean) start with the complete bipartite graph with five vertices on each side.
- [Four thirds for one pentagon with triangles and squares](SquarePoints.md#one-pentagon-with-triangles-and-squares) holds for disjoint fractional cycles of weight one half.
  The [proof](PentFourThirds.lean) permits arbitrary unit paths and requires no other cut condition.
- [Two pentagons with triangles](TwoPentagons.lean) permit arbitrary unit paths. One list of tours serves all symmetric metrics.
  The [Lean proof](PentagonRanks.md#the-lean-proof) gives `12k` walks from `3k` retained rows, with exact counts for all path lengths.
  The [circuit test](PentagonRanks.md#two-visits-at-one-city) permits two visits at the same city and paths of zero steps.
- [Three walks from a two-bit flow](KleinWalks.md) have total counts `4x` for triangles and two squares or pentagons.
  The [Lean criterion](KleinWalks.lean) is necessary for long paths. Two pentagons alone always admit [three tours](TwoPentagons.lean).
  A [family of extreme points](PentagonRanks.md#an-extreme-point-with-a-shared-city) with a shared city has tour gap `(n+1)/n`.
- [Three pentagons with triangles](ThreeCaps.md) use the same `12k` walks. Any of the three pentagons can be a square.
  The written proof and [exact certificate](experiments/three_caps.py) also permit arbitrarily many caps with a [block condition](ThreeCaps.md#arbitrarily-many-caps).
  Each pair of bits is independent. The parity of all three controls the repair cost.
  [Four links](ThreeCaps.md#a-sharp-obstruction-on-four-or-more-links) can require different path parities.
- [A choice of path parities](CapContractions.md#five-labels-in-a-block) extends the short cycle test to five labels in a block.
  The written proof also gives [contractions on arbitrarily long cycles](CapContractions.md#the-operations).
  The [representative side theorem](CapRepresentatives.lean) characterizes the six selections for one operation.
- [Path bundles in unrelated orders](BundleTours.md) give four thirds on a simple three-edge-connected cubic graph.
  One [multiplier](BundleTours.lean) works for all positive widths, both permutations and all nonnegative path lengths.
  The [binary exchange](BinaryPairExchange.lean) and [four choices](BundleRepair.lean) give a [substitution at uniform pairs](BundleCover.lean).
  An [infinite family](BundleTours.md#what-the-result-adds) consists of extreme points with a positive gap where the contraction rules cannot start.
- [Twelve walks on a ring of ordered bundles](PentagonRanks.md#ordered-bundles-of-paths) permit arbitrary sizes, path lengths and reversals of bundle order.
  In the written proof the choices at the cycles are dependent.
  [Independent choices](PentagonRanks.md#why-the-cap-choices-must-communicate) can fail for all matching distributions, even on a ring of squares.
- [Three tours for cycles of arbitrary length](SquarePoints.md#omit-one-arc-in-each-cycle) follow from a connected set of unit edges and three side colors.
  The [complete bipartite construction](BipartiteLabels.lean) gives `2p` cycles of length `p` for each `p ≥ 3`, with a specified port order.
  [Three-edge cuts](TightLabels.lean) can replace the colors if more tours are available.
- [Four thirds for mixtures of triangles, squares and longer cycles](SquarePoints.md#expansions-by-longer-cycles) permits arbitrary cyclic orders and unit path lengths.
  The quotient must be simple, have girth six or more, and satisfy a separator condition.
  The [Lean proof](MixedExpansion.lean) gives one list of tours for all metrics.
  For pentagons, [eleven edges across each cut](CycleRegularCut.lean) with four or more vertices on each side suffice for the two connectivity conditions.
- [Four thirds on six-cycle expansions](SquarePoints.md#independent-weights-on-six-cycle-expansions) holds for all 3-edge-connected cubic multigraphs.
  Each square can have its own light weight in `[3/8,1/2]`. The orientations are arbitrary.
  The [Lean proof](HexagonVariable.lean) reaches `1/3` if the small cuts meet a charge condition.
  At light weight `1/3`, the [four-thirds walk budget](HexagonEquivalence.lean) is equivalent to a mean load bound of `8/9` on the cubic graph.
  A cover of the cubic graph gives the metric tour bound for each common light weight in `[1/3,1/2]`.

## Other optimization results

- [Equality constraints](EqualityOrbit.lean) give cost changes that preserve feasible gaps and certificates that fix or exclude variables.
- [Exact decomposition](BoundedDP.lean) gives an optimal tour with the [cut hypotheses](Certificates.md#exact-solver-and-table-size).
  The theorem bounds the number of table entries and trials for a binary hierarchy.
