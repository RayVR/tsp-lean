# TSP proofs

Lean 4.19.0 and Mathlib 4.19.0

**The metric four-thirds conjecture remains open.** The library proves bounds for specified families and gives exact reformulations for arbitrary subtour points.
The half-integral conjecture also remains open.
The [two statements in Lean](FourThirds.md) give the exact type to check for a proof of either conjecture.

[Results by question](Results.md) · [Proof attempts and counterexamples](ProofAttempts.md) · [Proof modules by subject](TspLean.lean) · [Compile the proofs](#compile-the-proofs)

**Start a research assignment** with `uv run research/brief.py "triple projections"`.
Use a question, a declaration or a file path. One example is `FreeStarPairs.lean`.
The [research guide](research/README.md) explains the briefs, the Lean index and the search for related counterexamples.

## Main results

For a symmetric metric `c`, the conjecture asks for a tour of cost at most `(4/3)c·x` for each feasible subtour point `x`.
A half-integral point has edge weights in `{0, 1/2, 1}`.

| Question | What the proof gives | Where to start |
| --- | --- | --- |
| What would prove four thirds for real weights? | An exact test with shortcut weights, and a reduction to unequal squares. | [Metric bounds](MetricBounds.md) · [Shortcut theorem](MetricDetours.lean) |
| Can a geometric test suffice? | Yes. Cover integer points in the maximum norm with open walks. The dimension and the ratio of sites to cities can grow arbitrarily slowly. | [Box covers](BoxCovers.md) · [Lean](GridTargets.lean) |
| Can a local assignment replace the tour? | Yes. Select arcs with distinct starts and ends. Only short cycles are forbidden. A reward bound remains open. | [Assignments](NetCovers.md) · [Lean](AssignmentTargets.lean) |
| Can the cities lie on one line? | Yes, with prices from paths of Euclidean unit steps. A [cyclic group](DigitTargets.lean) supplies the same shifts at each position. | [Cyclic translations](ShiftTours.md) · [Plane theorem](PlaneTargets.lean) |
| Can one space give the tour and LP optima? | Yes. Maximize [one binary length](Hamming.md) under fixed step constraints. Weighted linear bits give the LP optimum. All group seminorms give the tour optimum. | [Lean comparison](HammingTargets.lean) · [Matrix rank](HammingRank.lean) |
| How many bits does a projection need? | [Logarithmically many](DemandBits.md) for fixed small error relative to a subtour point. One projection works for all prices. | [Upper bound](SilentPrices.lean) · [Lower bound](ProjectionLoss.lean) |
| Can the metric select its own projection? | [Two data bits per city](DemandBits.md#two-bits-after-the-metric-is-known) suffice for the full LP value. One bit fails at odd order. | [Lean proof](LaminarBits.lean) · [Comparison](TwoBitComparison.lean) |
| Does a fixed number of bits give the exact tour cost? | [No. One metric](TourBits.md) excludes all projections of the specified size. The same half-integral points satisfy four thirds. | [Lean proof](TourBits.lean) · [Common tours](PairedCover.lean) |
| Can a fixed alphabet give a small error? | [Two residues](ResidueLabels.md) modulo `h²` give tour loss at most `(4/h)c·x`. The increments can follow the metric. | [Perimeters](ResidueChain.lean) · [Heights](ResidueTours.lean) |
| Can the local test omit prices? | [One vector on each edge](CurrentPacking.md) must obey a common capacity. The same equation applies at all but a small fraction of vertices. | [Construction](CurrentPacking.lean) · [Equivalences](PackingNetworks.lean) |
| Can the support be an expander? | [An asymptotic bound on expanders](ExpanderTours.md) gives the exact bound. The order threshold may depend on the expansion rate and the error. | [Two cycles](CyclicBoundaries.lean) · [Graphs](LayerExpansion.lean) · [Equivalences](ExpanderTours.lean) |
| Can local equations have errors? | [One positive partition function](NetworkCurrents.md) suffices for each conjecture. A single incorrect vertex costs at most one projected tour. | [Projection](CurrentProjection.lean) · [Equivalences](NetworkTours.lean) |
| Can the input prescribe the classes? | Yes. Use one parity join for each class and one for all vertices. The [projection](JoinProjection.lean) permits a disconnected union. | [Common edges](ClassJoins.md) · [Lean](JoinTests.lean) |
| Must one choice pay for all repair tests? | [One chain at a time](RepairHeights.md) suffices. The law of even sets and the heights can change with each chain. | [Graph result](ClassHeights.lean) · [Equivalences](HeightTests.lean) |
| Can a fractional matrix suffice? | Yes, with one cyclic label for each city. An equivalent inequality tests integer heights on pairs at unit distance in the maximum norm. | [Labels](CyclicLabels.md) · [Lean](LabelTargets.lean) |
| Can a metric extension cost nothing? | One new city needs one unit of weight on shortest paths through it at a single optimum. Deletion keeps all denominators valid. | [Metric extensions](MetricEmbedding.md) · [Lean](GeodesicMass.lean) |
| Can the test omit all connections between paths? | Yes. At selected orders `p²`, partition the cities into `p` paths of `p` cities each. Allow one extra unit for each city with integer distances up to `p+1`. | [Exact statement](EqualPaths.md) · [Lean](EqualPaths.lean) |
| How much do disjoint paths on four cities cost? | One distribution works for all metrics. Its factor is `≤ 7/8` for half-integral points. Each city is an endpoint with probability `1/2`. | [Proof](FourCityPaths.md) · [Lean](PathDiscount.lean) · [Fractional obstruction](RailWindows.md) |
| How small a family suffices for the half-integral bound? | A triangle, one other odd cycle and a matching of cost zero suffice. The point is extreme. | [Proof](TwoOddCycles.md) · [Lean](TwoCycleReduction.lean) |
| Can one price test on subsets replace the half-integral conjecture? | Yes. Change color at each visit to a selected vertex. Use the cheaper color with doubled connectors. Each vertex must have probability two thirds. | [Proof](CheaperColor.md) · [Lean](EulerChangeBound.lean) |
| Can all prices use the same changes? | [Yes under the small-cut bounds](TurnMix/README.md). On a bipartite quartic graph the mean price is at most `799/1200` of the sum. The tours permit paths of zero or more steps. | [Changes](TurnMix/Changes.lean) · [Walks](TurnMix/Bipartite.lean) · [Tours](TurnMix/Tours.lean) |
| Does the turn bound survive a tree of four-edge joins? | [Yes for these bipartite pieces](TurnJoins/README.md). The saving on each cap edge stays the same at all depths. | [Reserve](TurnJoins/Reserve.lean) · [Join](TurnJoins/Splice.lean) · [Tours](TurnJoins/Tours.lean) |
| Can each class have two ends at a four-edge cut? | [Yes at one balanced join](BalancedTurns/README.md) with the stated conditions on the two completions of each shore. The exact quotas persist. | [Color separation](BalancedTurns/Color.lean) · [Deletion](BalancedTurns/Expose.lean) · [Join](BalancedTurns/Join.lean) |
| Can one list cover all turns at many balanced cuts? | [Twelve walks on a network of blocks](LinkPairs/README.md) give eight odd uses for each turn. Six edges in each block can omit repairs. | [Coloring](LinkPairs/Cover.lean) · [Quotas](LinkPairs/Triples.lean) · [Tours](LinkPairs/Tours.lean) |
| Do twelve walks with all turn quotas require parallel links? | [Simple quotients](LinkCuts/README.md) need eight, twelve and sixteen available links at the three cut sizes. Block degrees have no upper bound. | [Orientation](LinkCuts/Balance.lean) · [Prices](LinkCuts/OtherRows.lean) · [Walks](LinkCuts/Walks.lean) |
| Can two regions with repair budgets keep all turn quotas after a join? | [Six available links suffice](LinkOrder/README.md). Two suffice with one choice of distinct colors. A block can use links to different predecessors. | [Exact price](LinkOrder/Join.lean) · [Order](LinkOrder/Network.lean) · [Twelve walks](LinkOrder/Walks.lean) |
| Can a joint repair succeed if each shore fails its own budget? | [Cubic blocks](CubicLinks/README.md) permit exterior paths. Six links suffice between two blocks. Each pair of internal colors must give a cycle through the block. | [Exact price](CubicLinks/Budget.lean) · [Internal deficit](CubicLinks/Separate.lean) · [Root prices](CubicLinks/Root.lean) |
| Can the three color pairs use different cycle partitions? | [One matching pays all three](CubicLinks/Partitions.md). Each pair can select a different side for its Hamiltonian cycle. Length six suffices on the other side. | [Exact packing](CubicLinks/Sharing.lean) · [Two sides](CubicLinks/Sides.lean) · [Repeated joins](CubicLinks/Reserve.lean) |
| Can one girth threshold give a ratio near one at all even degrees? | [Yes](GirthTours/README.md) for each fixed expansion rate. At girth six the ratio is at most `4/3 − 2/n` if `12K ≤ d+3` at degree `2d`. | [Tour lists](GirthTours/Expanders.lean) · [Uniform limit](GirthTours/Limits.lean) · [Joint cost](GirthTours/Rows.lean) |
| Can each edge lie on a square? | [A sparse set of edges](GirthTours/ShortCycles.md) can meet the short cycles. The proof uses all edges for tours. | [Tour bounds](GirthTours/ShortCycles.lean) · [Two costs](GirthTours/Charges.lean) · [Joint count](GirthTours/Cover.lean) |
| A large gap at logarithmic girth? | [At degree four](GirthTours/Logarithmic.md), each ratio between one and four thirds. | [Lean proof](GirthTours/Logarithmic.lean) · [Graph input](GirthTours/Logarithmic.md#the-graph-input) |
| How hard is the choice of one orientation? | On the same two cycles with paths of length two, the test is equivalent to the full connected parity-cut condition. | [Proof](TwoOddCycles.md#why-the-orientation-still-requires-connected-parity-cuts) · [Lean](OrientationTest.lean) |
| Can a tour construction use doubled connectors? | The mean of two opposite projections permits them under a port balance and a count of available rows. | [Proof](OppositeTours.md) · [Lean](OppositeProjections.lean) |
| Which triple systems suffice for half-integral inputs? | Integral triple weights suffice. One projection satisfies the full first Chvátal–Gomory closure and the four-thirds cost bound for all metrics. Tour hull inclusion remains open. | [Proof](MetricBounds.md#integral-triples-for-half-integral-inputs) · [Lean](HalfIntegralProjection.lean) |
| Do three tours suffice for integral triples? | No. Some projections are the mean of six tours and cannot be the mean of three. A single system can exclude all odd multipliers below a specified threshold. | [Proof](TriplePackings.md) · [Lean](TripleMultiplicity.lean) |
| How do cycle double covers relate to six perfect matchings? | Two covers with a joint distance bound give an equivalent test. The joint choice remains open. | [Proof and limit of one cover](CycleCovers.md) · [Lean](PairedCycleCovers.lean) |
| Can a cycle double cover realize each four-bit flow without zero edges? | On a connected bridgeless cubic graph this property is equivalent to planarity. Three bits always work. | [Written proof](FourBitFlows.md) · [Lean proof on three paths](FourBitTheta.lean) · [Nine matchings](CommonClasses.md) |
| Which cubic bipartite graphs pass the test for all balanced lists of six perfect matchings? | Positive sign for each list characterizes Pfaffian graphs. Generation of each list by one cycle double cover characterizes planar graphs. | [Signs](MatchingSigns.md) · [Planarity](MatchingPlanarity.md) · [Lean sign obstruction](MatchingSigns.lean) |
| Can the six matchings come from two Tait colorings? | The planarity test holds for Pfaffian graphs. For a peripheral flip, a cover for each pair gives one cover for all extensions. | [Block test](TaitPairs.md) · [Flips](TaitFlips.md) · [Parity test](PeripheralCovers.md) |
| What controls tours for arbitrary cap cycles? | A finite test on connected even subsets. For each rotation, success at arbitrarily large lengths gives one multiplier for every length of at least two. | [Proof](SplitTours.md) · [Lean](UniformTripleTours.lean) |
| When do three tours give the exact mean? | Alternate edges form a Hamiltonian cycle. Contraction of the other cycles gives a tree after removal of loops and parallel copies. | [Proof](SplitTours.md#three-tours-from-a-tree-of-cycles) · [Lean](FactorPorts.lean) |
| How does this test relate to connected parity cuts? | The universal condition at one third is equivalent to tour membership at arbitrarily large lengths for a single cap on each simple bipartite core. | [Proof](SplitTours.md#connected-parity-cuts) · [Lean](ParityCutTours.lean) |
| Which half-integral points suffice on the same cities? | Each nonsingleton tight shore must contain a unit edge. A uniform mean gives the reduction. | [Midpoint proof](CycleMidpoint.md) · [Lean theorem](CycleMidpoint/Dyadic.lean) |
| Which fractional cycles have a direct construction? | Triangles and squares with one pentagon, or triangles with at most three squares or pentagons in total. | [Cycle families](SquarePoints.md) · [One pentagon](PentFourThirds.lean) · [Three caps, exact check](ThreeCaps.md) |
| Can the fractional cycles be arbitrarily long? | Yes for path bundles on simple three-edge-connected cubic graphs. One multiplier works for all widths, orders and lengths. | [Proof](BundleTours.md) · [Lean](BundleTours.lean) |
| When do Hamiltonian decompositions give four thirds at nested cuts? | One division at the top and two at each lower path block suffice. The child orders are arbitrary. | [Proof](RootDivisions.md) · [Lean](PathQuotient.lean) |
| When do three fixed tours save twice a chosen edge cost in total? | On cycle-cut points, choose any positive edge. At internal splits with odd child count or a singleton child, one decomposition suffices if each child accepts triangles. | [Proof](SixTreeTours.md) · [Lean](SixTreeCycles.lean) · [Substitution](TripleQuotient.lean) |
| Can one prescribed path occur in a third of the initial trees with half marginals? | Yes if and only if the complement of its cycle meets all four-edge and six-edge cuts. The same test pays for the joins. | [Proof](OnePath.md) · [Exact test](PathFrequency.lean) · [Tree law](ReserveTrees.lean) |
| Can the first walk visit one child twice? | Yes on a simple quartic block with no nontrivial four-edge cut. The child can exchange the first two rows. | [Proof](OneRepeat.md) · [Length test](ShortVisit.lean) · [Substitution](VisitBlocks.lean) |
| Which roots of cubic line graphs allow substitution? | All roots for connected bridgeless cubic multigraphs without loops, in a written proof. | [Proof](CubicRoots.md) · [Lean rule for balanced signs](RootConnector.lean) |
| How do tight cuts combine? | A tour bound for specified blocks at arbitrary depth. | [Block hypotheses](DegreeCuts.md) · [Four children](FourBlockRatio.lean) |
| Which real points have a bound at unequal prices? | For `n ≥ 3` and at most four positive entries in each row, use a base price `b ≥ 0`. Unit edges can have higher prices. Edges of positive weight at most `1/4` can have lower prices. The tour saves `2b/3` from the four-thirds bound. | [Price conditions](Complementary.md#real-points-with-at-most-four-neighbors-at-each-city) · [Lean theorem](ManyPairs/RealTours.lean) |
| What if the vertex sums exceed two? | Use maximum degree four and minimum cut weight two or more. A lower bound of one quarter at degree-four vertices suffices for a walk of length at most four thirds of the total weight. A weaker local condition also suffices. | [Graph cut bound](Complementary.md#graph-cuts-with-vertex-sums-above-two) · [Lean proof](ManyPairs/Surplus.lean) |
| Which vertex sets have a degree bound? | Select `S` in a loopless, 4-regular, 4-edge-connected multigraph. One walk has total degree at most `8|S|/3` on `S` if its complement has at most two components. A second condition removes the component limit. | [Vertex prices](Complementary.md#vertex-prices-and-zero-cost-classes) · [Lean proof](ManyPairs/VertexWalk.lean) |
| Can twelve tours handle many ten-edge cuts? | Yes, for bipartite quartic graphs with the size bounds and at most six disjoint balanced shores with ten independent cut edges. | [Cut test](TenCutTours.md) · [Lean proof](TenCutTours.lean) |
| What if the large ten-edge cuts do not cross? | Under the same size bounds, the [laminar theorem](NestedCutTours.md) permits arbitrary depth and arbitrarily many disjoint shores. | [Extension](TenCutTree.lean) · [Twelve tours](NestedCutTours.lean) |
| Can ten-edge cuts cross without a limit on their number? | [Twelve tours](TenCutBoundaries.md) suffice under the size bounds if each ten-edge cut with five or more vertices on each side has distinct endpoints. | [Boundary choices and tours](MatchingCuts/Tours.lean) |
| Can one list save cost on four prescribed edges? | With a suitable [proper four-coloring](ThreeLines.md), twelve tours save one sixth of their cost. A list of `6n` tours gives `4/3 − 2/(3n)` for all metrics. | [Rank](TripleLines/Budget.lean) · [Joins](TripleLines/Splice.lean) · [Tours](TripleLines/Tours.lean) |
| Can a choice of colors always meet both cubic cut conditions on bipartite expanders? | [Three even shores](ThreeLines.md#the-expander-test) can prevent every choice. [Three independent assignments](TripleLines/Passage.lean) still save the same amount after two insertions. | [Strict bound](TripleLines/Series.lean) · [Expansion](TripleLines/Expanders.lean) |
| Can the three left exits have distinct colors on each balanced six-edge cut? | [No](OddRings/README.md). A linear number of disjoint cuts can violate this condition for each coloring of a simple bipartite expander. The same graphs admit eighteen tours at `11/9`. | [Parity](OddRings/Bundles.lean) · [Family](OddRings/Family.lean) |
| Can three edges on each side join in any order? | [Yes](ThreeLines.md#twelve-tours-across-a-six-edge-join), for three distinct colors without a common endpoint on each of two graphs with the stated cut bounds. Twelve tours suffice for all metrics. | [Repair proof](TripleLines/Price.lean) · [Tours](TripleLines/JoinedTours.lean) |
| Can six-edge joins repeat if the paths disagree? | [Yes](TripleLines/README.md) for new pieces with six connected factors, the cubic cut bounds and three disjoint edges of distinct colors. A seed with six connected factors gives `11/9`. | [Reserve](TripleLines/Repeated.lean) · [Eighteen tours](TripleLines/FactorRank.lean) |
| Can a block have six different neighbors and cycles away from the ports? | [Yes](SixBlocks/README.md) under the internal cut bounds, also for blocks with odd cycles. Minimum cut six on the quotient gives twelve tours. Bounded block orders give a uniform margin below four thirds. | [Internal cost](SixBlocks/InternalPrice.lean) · [Tours](SixBlocks/Network.lean) · [Expansion](SixBlocks/CutProjection.lean) |
| Can a different repair edge in each pair save on all links? | [Yes](SixBlocks/README.md#one-repair-edge-in-each-complementary-pair). On six-regular networks of minimum cut six, the three blocks give `5/4`, `7/6` and `11/9`. | [Repair counts](SixBlocks/Choices.lean) · [Lists](SixBlocks/Lists.lean) · [Nine cities](OddRings/Network.lean) |
| Can different blocks and repeated insertions use the same list length? | [Yes](SixBlocks/README.md#different-blocks-and-repeated-insertions). The three block types together give `5/4` with sixteen tours. Each mixed triple gives new mixed triples. | [Networks](SixBlocks/Varied.lean) · [Insertions](SixBlocks/Insertion.lean) |
| Can two outgoing links have one new city in common? | [Yes](SixBlocks/README.md#two-outgoing-links-through-one-new-city). Three parity choices give twelve tours with savings on the unchanged links. The result includes a block on seven cities with two ports at one city. | [Choices](SixBlocks/Differences.lean) · [Repairs](SixBlocks/HalfEdges.lean) · [Tours](SixBlocks/JunctionTours.lean) |
| Can two distant links have one new city in common? | [Yes](SixBlocks/README.md#arbitrary-pairs-of-links). Eight choices in each block suffice for all disjoint pairs. The longer list saves on all internal edges and all unchanged links. |
| Can the blocks omit some cities? | [Yes](SixBlocks/README.md#independent-external-cities). An independent set suffices with the six-edge cut and local choice conditions. The proof selects the quotient. |
| Can each edge use its own witness? | [Yes](BlockCovers/README.md). One endpoint in a small template suffices under the six-edge cut and size bounds. The copies give a common partition. | [Local theorem](BlockCovers/Local.lean) · [Three templates](BlockCovers/Templates.lean) |
| Can two new cities on a link be adjacent? | [Yes](LinkPaths/README.md). Each must use two of three connected classes. Adjacent cities must omit different classes. Six choices in each block give twelve tours. | [Paths](LinkPaths/Network.lean) · [Prescribed classes](LinkPaths/Prescribed.lean) · [One color tests all prescriptions](LinkPaths/Universal.lean) |
| Can the classes vary in each group of links? | [Three disjoint triples or six pairs](LinkPaths/Groups.md) suffice at minimum cut six. Eight triples can prevent the connected partition. | [Multiple exchange](LinkPaths/PairCounts.lean) · [Group bound](LinkPaths/Groups.lean) · [Tours](LinkPaths/GroupTours.lean) |
| Can the rows vary between orders? | [Two connected colors per order](LinkPaths/Orders.md) permit two marked triples at every copy with doubled spokes. | [Replacements](LinkPaths/Replace.lean) · [Twelve tours](LinkPaths/SpokeTours.lean) |
| Can new triples enter at successive cuts? | [Two arbitrary triples in each piece](LinkPaths/TwoTriples.md#new-triples-at-successive-cuts) give twelve tours through all layers. | [Common matching](LinkPaths/TwoTriples.lean) · [Replacement](LinkPaths/Nested.lean) · [Tours](LinkPaths/GroupTours.lean) |
| Can a triple cross several cuts? | [Regroup nine initial links and six links from each piece](SixMarks/README.md) at arbitrary depth. | [Sharp bound for one partition](FiveMarks/README.md) · [Labels](LinkPaths/Expose.lean) · [Regroup](LinkPaths/Regroup.lean) |
| Which prescriptions of two colors on six ports give degree two at each city? | [All even prescriptions with three or more conflicts for each preference](SixBlocks/README.md#exact-extension-criterion), under the six-edge shore condition. A single conflict rules out only its ends as the exceptional city. | [Two-factor criterion](SixBlocks/TwoFactor.lean) · [Exact exceptions](SixBlocks/PortParity.lean) |
| Can blocks have unbounded numbers of ports? | [Three reserves and a separated core](PortStars/README.md) suffice for twelve tours with two complementary closed spanning trails on the quotient. | [All even prescriptions](PortStars/Extension.lean) · [Shared repair budget](PortStars/Response.lean) · [Tours](PortStars/Tours.lean) |
| Can each quotient row be disconnected? | [Repeated substitution](PortStars/Substitution.md) preserves each link capacity. At one sixth the repair tests agree in the two graphs under the local tests. | [Contraction](PortStars/Contraction.lean) · [Expansion](PortStars/Substitution.lean) · [Strict bounds](PortStars/Seeds.lean) |
| Can two long factors pay for short repairs? | [A uniform even subgraph and one pair](CycleMixtures/README.md) give `301/226` from cycle length 12 with the small cut bounds. Ten-edge cuts have no restriction. | [Tour bound](CycleMixtures/Lengths.lean) · [Expanders](CycleMixtures/Expansion.lean) · [Substitution](CycleMixtures/Insertion.lean) |
| Do ten-cycles prevent a strict bound? | [Color exchanges and parity](FactorSwaps/README.md) give `4253/3190` on bipartite quartic graphs of girth ten or more with small shores below width ten. | [Tour cost](FactorSwaps/Tours.lean) · [Shortest cycle probability](FactorSwaps/Frequency.lean) |
| Can six-cycles overlap and ten-edge cuts cross? | [Six factors](FactorSwaps/SixFactors.md) give `149/112 − 13/(2800n)` on bipartite quartic graphs with small sides of at most one, two and three cities at widths four, six and eight. | [Tour cost](FactorSwaps/SixTours.lean) · [Uncrossing](FactorSwaps/Uncross.lean) · [Joint frequency](FactorSwaps/SixWeights.lean) |
| Can an eight-edge cut have two large sides? | [Five disjoint shores](FactorSwaps/EightCuts.md) give a strict bound at girth six with cyclic cut size eight or more and a proper four-coloring. | [Tour cost](FactorSwaps/EightTours.lean) · [Disjoint layers](FactorSwaps/Layers.lean) |
| Can arbitrarily many disjoint shores have eight exits? | [Common labels](FactorContacts/README.md) give `607/456 − 151/(456n)` at girth ten for a bipartite quartic graph with cyclic cut size eight or more. | [Tour cost](FactorContacts/Tours.lean) · [Four thresholds](FactorContacts/LabelRank.lean) |
| Can the same graph have two-color cycles of length eight? | [A second extension](FactorContacts/GirthEight.md) gives `5429/4072 − 1357/(4072n)` at girth eight with the same cut bound and a proper four-coloring. | [Tour theorem](FactorContacts/EightTours.lean) · [Return path](FactorContacts/ExchangeWeights.lean) |
| Can many six-edge cuts occur with six-cycles? | A [boundary sum for disjoint shores](ShoreSums/README.md) gives `1333/1000` at girth six with a proper four-coloring. A local test transfers a partition bound from the quotient. | [Tour theorem](ShoreSums/TenTours.lean) · [Block test](ShoreSums/Partitions.lean) · [Two returns](FactorSwaps/ReturnConflict.lean) |
| Can three shores with six exits cover the graph? | At girth eight a [weaker sum](ShoreSums/NineExits.md) allows equality on that partition and gives `3047/2286` with a proper four-coloring. | [Tour theorem](ShoreSums/NineTours.lean) · [Quotient certificate](ShoreSums/Spanning.lean) |
| Can the rows change when a fixed coloring fails? | [Twisted lifts](Rungs.md) of simple bridgeless cubic graphs have a strict bound. Minimum cut three on the base gives `5/4`. | [Parity](Rungs/Switch.lean) · [Exact counts](Rungs/Lists.lean) · [Tours](Rungs/Tours.lean) |
| Can four pins join two twisted lifts in any order? | Yes, for [a tree of joins](Rungs.md#a-tree-of-joins-with-arbitrary-pin-orders) with base minimum cut three. Each rung saves one sixth of its price. | [Composition](Rungs/Piece.lean) · [Tours](Rungs/Composition.lean) |
| Which prices work for half-integral points? | Let `b ≥ 0`. Use support prices in `{0,b} ∪ [2b,∞)`. The unit edges can also have prices above `b`. Four thirds holds if the unit edges and the edges of price zero or `b` connect all cities. | [Price conditions](Complementary.md#a-search-on-a-connected-subset-of-edges) · [Lean theorem](ManyPairs/Tours.lean) |
| Can the cheapest edges be disconnected? | Yes, on a quartic atom. At a threshold of `3b` on other edges, at most three vertices can have no cheap edge. At `2b`, two cheap edges at each vertex suffice. A [matching](Complementary.md#lower-prices-on-a-matching) can have lower prices. | [Price conditions](Complementary.md#disconnected-sets-of-cheapest-edges-on-an-atom) · [Lean theorem](ManyPairs/RateTours.lean) |
| Can many vertex prices vary independently? | Yes. Each city can send at most half a unit of subtour weight to the selected set. One tour list gives four thirds for all the permitted prices. | [Search rule](Complementary.md#a-search-that-delays-entry-to-selected-cities) · [Lean theorem](ManyPairs/StarTours.lean) |
| Can selected cities share neighbors? | Yes, if classes of zero diameter satisfy a Hall inequality. Each unit of cut weight above two pays for one specified half-edge removal. | [Proof](Complementary.md#shared-neighbors-of-classes-with-zero-distances) · [Lean theorem](ManyPairs/ClassHall.lean) |
| Can the cheapest edges miss many cities? | Yes. At each price level, the active edges must connect the cities at or below that level. One tour list works for all prices that satisfy the total cost test. | [Connected price levels](Complementary.md#connected-price-levels) · [Lean theorem](TerminalSearch/TierTours.lean) |
| When do vertex tests suffice? | On quartic atoms use edge frequencies in `[1/6,5/6]` and pair separation in `[1/3,2/3]`. These intervals are sharp. Test connectivity independently. | [Local parity](Complementary.md#local-parity-tests-on-atoms) · [Lean theorem](ManyPairs/SixRates.lean) |
| Can all rows cover a vertex of mean degree two? | Yes. The list length and edge counts suffice on all loopless graphs. For maximum degree four the same list gives the minimum charge at each vertex. | [Degree balance](Complementary.md#balance-degrees-by-cycle-exchanges) · [Lean theorem](ManyPairs/PortMinimum.lean) |
| Which narrow cuts permit four thirds? | Twelve tours suffice on atoms with no three disjoint connected cyclic shores of boundary size below twelve. A price bound permits arbitrary four-edge cuts. | [Cut deficits](Complementary.md#fixed-tours-with-a-repair-allowance) · [Lean theorems](GirthPrice/Packing.lean) |
| Which cycles can a new factor pair split? | All edge-disjoint cycles selected on an atom. Each cycle visit changes color in `2/3` or more of the rows. | [Cut test](Complementary.md#split-selected-cycles-before-the-repairs) · [Lean](CircuitFactors/Tours.lean) |
| Which cuts can the pair meet? | Each part boundary in a connected partition of a bipartite quartic graph with minimum cut size four. Select three cut edges at each part. Each factor meets each triple. | [Selection](Complementary.md#two-colors-on-prescribed-cuts) · [Lean](CircuitFactors/Regions.lean) |
| Can one pair control overlapping cuts? | Take six-edge cuts with four or more vertices on each side. On bipartite atoms, one factor pair splits all such cuts where two edges share an endpoint. On general atoms, the split probability is `2/3` or more. | [Cuts and repairs](Complementary.md#six-edge-cuts-with-a-common-endpoint) · [Lean](CircuitFactors/Weights.lean) |
| Can one pair of factors cover all selected six-edge cuts? | Yes. On each atom, select disjoint shores with six cut edges each. One pair of complementary factors puts each color on each cut. The remaining partition test gives twelve fixed tours. | [Proof](Complementary.md#disjoint-six-edge-shores-on-all-atoms) · [Lean](CircuitFactors/DisjointSix.lean) |
| What does compatibility cost across a cut? | A [flag](FlagPrices.lean) gives the exact joint price for specified local state laws. A clean six-edge cut needs two prices and a split. | [Proof guide](BoundaryFlags.md) · [All assignments](BoundaryPrices/Flags.lean) · [Six edges](BoundaryPrices/SixFlags.lean) |
| How many new edges can a clean six-edge cut need? | If a set of internal edges works, at most one of those edges suffices. [Capacity tests](CutRepairs.md) keep the two local laws. | [Extraction](BoundaryPrices/ManyEdges.lean) · [Edge budgets](BoundaryPrices/OneEdge.lean) |
| What can one sixth pay for at six distinct ports? | For [six choices of the minority pair](SixPortRepairs.md), the last connection in each color costs at most one sixth per edge in the mean. Each initial component must have a port of its color. | [Lean](BoundaryPrices/SixRows.lean) · [Cost of visibility](SixPortRepairs.md#the-half-edge-shortfall) |
| Can visibility and the last repair share one sixth? | [Two sums across all boundary colors](BoundaryPrices/README.md) suffice on a clean six-edge cut of an atom with distinct interior ports. The visible laws must satisfy the signed price test. | [Budget](BoundaryPrices/Pool.lean) · [Three rows](BoundaryPrices/RootTest.lean) |
| Do the two root price tests permit branches? | Yes. Replace each vertex of a three-edge-connected loopless cubic multigraph by `K₃,₃`. Use two links for each base edge. The full price law holds at each root. | [Proof](Complementary.md#root-prices-on-cubic-networks-with-paired-links) · [Lean](BranchRows/Network.lean) |
| Must the six ports occur in pairs? | No. Expand a loopless six-regular, six-edge-connected multigraph by copies of `K₃,₃`. Each port assignment gives the full price law at each root. | [Proof](Complementary.md#root-prices-with-six-ports-at-each-block) · [Lean](BranchRows/SixPrices.lean) |
| Can the boundary law be uniform? | Yes for six distinct ports and internal cuts of size three or more. The repair bound remains open. | [Proof](Complementary.md#uniform-boundary-words-on-a-six-edge-shore) · [Lean](SixPorts/Law.lean) |
| How many interiors suffice at six cut edges? | Use a cut without root edges or repair edges. Three interiors suffice for each color assignment. Two suffice if the root has two colors. | [Proof](Complementary.md#three-interior-choices-at-a-six-edge-cut) · [Lean](BoundaryPrices/Six.lean) |
| Can the interiors change together for a full tree of cuts? | Yes. One table for each shore keeps the minimum price for all root states. The cuts can have different sizes. | [Proof](Complementary.md#one-price-test-for-a-laminar-family) · [Lean](BoundaryPrices/Laminar.lean) |
| Can the paid graph have small cuts? | Yes. For `1 ≤ s < n` paid vertices, one walk has degree sum `D` there with `3D + 8 ≤ 4s + 2A`. The cut charge `A ≤ 2s + 4` suffices for four thirds. | [Terminal groups](Complementary.md#a-search-with-groups-of-terminals) · [Lean theorems](TerminalSearch/Prices.lean) |
| When does one cheap neighbor suffice? | Use an independent set on an atom. Give its edges price `b` and the others prices of `2b` or more. At most three other vertices can have no neighbor in that set. | [Count of edge ends](Complementary.md#an-independent-set-of-free-vertices) · [Lean theorem](ManyPairs/Domination.lean) |
| Can a perfect matching have arbitrary prices? | Yes. Give the other edges one price on a quartic atom. Each cubic component must have edge connectivity three. The saving remains after substitution at a tight cut. | [Proof](Complementary.md#arbitrary-prices-on-a-perfect-matching) · [Lean theorem](ManyPairs/MatchingPrices.lean) |
| Can one total price suffice on an atom? | Yes. A connected even spanning walk costs at most half the total edge price plus the price of an edge cover. A cover at one sixth of the total gives four thirds. | [Edge cover bound](Complementary.md#one-bound-from-the-total-price-of-an-edge-cover) · [Lean theorem](ManyPairs/CoverJoin.lean) |
| Which prices work on each quartic atom? | A tour list for all metrics. The cost bound gives four thirds if the interior price range is small enough. | [Search and prices](Complementary.md#tours-from-one-search-on-each-atom) · [Lean theorem](SearchLaw/Tours.lean) |
| Can two atoms agree on the cut edges? | Three walks use the same pairs on each side. The cut prices can offset a difference in internal prices. | [Joint construction](Complementary.md#two-atoms-with-the-same-cut-contacts) · [Lean theorem](SearchLaw/Join.lean) |
| Can an atom accept a prescribed pair of contacts? | Yes. After root deletion, a walk between the two contacts spans the other vertices with at most `⌊(4n−9)/3⌋` edges. Here `n` includes the root. | [Prescribed ends](Complementary.md#two-prescribed-ends-in-an-atom) · [Lean theorem](Prescribed/Law.lean) |
| Which patterns can an atom accept? | All eight even subsets of the four root edges. Each list bounds the mean interior length and the mean charge at each other vertex. | [All patterns](Complementary.md#all-eight-even-patterns-at-a-root) · [Lean theorem](Prescribed/Patterns.lean) |
| Which prices work on a tree of atoms? | Each inner atom can have its own internal price. The exterior can have different prices if local conditions hold. The bound holds at arbitrary depth. The proof does not include doubled triangles as inner atoms. | [Internal prices](Complementary.md#one-price-for-each-atom-in-a-tree) · [Exterior prices](Complementary.md#different-outer-prices-at-a-tight-cut) · [Lean theorem](ManyPairs/RateTours.lean) |
| Where does the half-integral proof stop? | Two price inequalities on the remaining graphs suffice. | [Open step](#the-open-step-on-quartic-graphs) · [Conditional theorem](PriceAtoms.lean) |
| Why do bipartite graphs occur in different proofs? | The denominator reduction, the block theorem and the tests on atoms have different hypotheses. | [Comparison](Results.md#which-bipartite-result-applies) |
| Can three walks always suffice? | On one simple bipartite graph, two copies of each edge cannot give three walks. Four copies give six. | [Walk counts](BipartiteWalks.md) · [Variable multiplicity](PetersenSplit.md) |
| How strong are the LP and semidefinite relaxations? | Exact algorithms and relaxation gaps on the same inputs. | [Symmetric and directed results](HierarchyResults.md) |

### The open step on quartic graphs

An **atom** is a simple graph of degree four with six or more edges across each cut between sides of size two or more.

1. [The price theorem](PriceAtoms.lean) combines solutions across four-edge cuts. It needs [two inequalities on atoms](Complementary.md#the-two-price-inequalities).
   A smallest failure requires [one comparison on a smaller simple atom](Complementary.md#one-comparison-after-removal).
   The [local probabilities](Complementary.md#one-sixth-at-each-nonroot-vertex) hold on every atom.
   On the smaller atom, [each ordinary choice of marks](RepairBalance.md#ordinary-tests-and-the-edge-budget) has a distribution that meets the repair budget.
   In a failure, the [comparison and the contracted vertex](RepairBalance.md#the-loss-for-each-choice-of-mark) must give a mean charge equal to the gap or more.
   [One set of costly colorings](RepairBalance.md#a-common-set-of-costly-colorings) has more than one third of the mass for each such distribution with ordinary prices.
   In each vertex order, the [minimum repair price](RepairBalance.md#the-price-at-the-last-vertex) is a sum of connection thresholds.
   Consider a costly row and a replacement that preserves parity and the root state.
   If the replacement separates the comparison without extra state cost, [one threshold must increase](RepairBalance.md#a-necessary-loss-at-one-turn) above its allowance.
   At one price level the change requires [two disjoint trees on the same parts](RepairBalance.md#two-trees-on-the-same-parts), one of each initial color.
   [Binary equations](RepairBalance.md#binary-equations-for-a-repair-budget) test an even color change and its new repair together.
   The [cut obstruction](RepairBalance.md#the-signed-cost-of-the-split) permits a transfer of budget between vertices and an exchange of permitted root splits.
   With a repair of rank `k`, [all assignments](RepairBalance.md#independent-comparisons-with-the-same-repair) on selected pairs at `k` different vertices are possible.
   The root colors and repair stay the same. The proof selects one of two permitted pairs at each of those vertices.
   The [rank of the charged pairs](RepairBalance.md#the-rank-of-the-signed-comparisons) also limits the possible signs of the optimal prices.
   A [parity test](RepairBalance.md#a-parity-test-for-a-specified-comparison) applies directly to the specified pair.
   If this test gives one, the same repair permits each value of the comparison.
   With a disconnected repair, the [changes that keep it](RepairBalance.md#a-change-beyond-a-specified-subspace) span `k + 1` dimensions or more.
   [An exchange of colors](RepairBalance.md#what-a-single-exchange-must-cost) between two such rows needs a price increase or a forest of paid edges.
   [Paths in a graph with split vertices](RepairBalance.md#paths-and-the-signs-of-the-state-prices) give lower bounds on these same prices.
   With ordinary prices, omit the compared edge and split at the positive marks.
   Some [cut with one or three root edges](RepairBalance.md#an-odd-cut-at-the-root) has no other free interior edge.
   Before removal, [agreement links give a forest](RepairBalance.md#a-forest-of-agreement-links) after each permitted contraction.
   Each [free interior edge in no triangle](RepairBalance.md#a-second-tight-pair-at-a-cheap-edge) needs two pairs with separation probability two thirds at one end.
   [Two successive turns](RepairBalance.md#two-successive-turns) constrain the prices at each level if the rest of the change has small total price.
   In the split graph without links, [each interior triangle](RepairBalance.md#isolated-triangles-in-the-split-graph) is isolated, without a price limit.
   [Joint optimization](RepairBalance.md) gives one distribution and one price vector for all positive price levels of a test that fails.
   The [same budget](RepairBalance.md#a-test-on-nested-sets-without-prices) reduces to a test on nested sets. Each proper subchain can use a different distribution.
   The [mean fraction of paid edges in monochrome cuts](RepairBalance.md#monochrome-cuts-at-the-same-prices) must be above one third at each nonempty level.
   On average, [more than a third](RepairBalance.md#one-budget-for-all-color-changes) of paid edges can change together without higher repair cost.
   [Individual repair credits](RepairBalance.md#how-many-edges-can-replace-a-repair) have mean total above the repair rate.
   [One distribution of even changes](RepairBalance.md#joint-credit-for-even-changes) gives joint credit at each price level.
   [Two distributions](RepairBalance.md#joint-credit-with-an-exact-comparison) give separation probability `2/3` on the comparison with an interior edge and give a mean credit of `ρ/9` or more.
   [One new distribution](RepairBalance.md#joint-credit-with-all-ordinary-charges) also gives nonpositive mean charges at all ordinary vertices.
   Its two orientations give a total mean credit of `ρ/72` or more.
   [Half the joint credit](RepairBalance.md#half-the-joint-credit-reduces-the-repair-bound) reduces the bound on the repair increase after payment for new connections.
   A [direct repair bound](RepairBalance.md#a-direct-bound-on-the-repair-cost) prevents failure here if the minimum tree costs at most one fifth of the total price.
   With [two marks after a contraction](RepairBalance.md#the-repair-cost-after-a-contraction), the bound adds the price to connect a forest.
   At most two more edges suffice. A nonzero test needs at most one.
   [A cut test for larger omission sets](RepairBalance.md#a-choice-of-omissions-at-the-same-prices) permits a choice for each set of prices.
   The repair bound includes the signed coefficient of each omitted pair times two.
   [Cuts of size three](RepairBalance.md#the-discount-from-cuts-of-size-three) give a discount. One price level must satisfy the bound for all edge orders.
   A [mixture of omissions](RepairBalance.md#a-common-level-for-a-mixture-of-omissions) has one level for all choices of transfer credits.
   Each [possible row of the omission law](RepairBalance.md#how-much-probability-can-one-row-have) can have mass one sixth or more. Missed odd cuts give the maximum below the limit of one third.
   A [family of even rows](RepairBalance.md#which-rows-can-have-mass-together) can have mass one third if and only if each odd cut has mean use two or more.
   [One budget](RepairBalance.md#a-fractional-packing-of-changes) bounds even changes without root edges.
   [Fixed edge frequencies](ProofAttempts.md#fixed-frequencies-on-a-simple-atom) can prevent a solution.
   Each of two bounds suffices for the repair cost. One uses [short circuits and cuts](Complementary.md#a-repair-bound-from-circuits).
   A [second bound](Complementary.md#the-boundaries-of-the-color-components) tests pairs of disjoint connected sets with circuits after root addition.
   The [stronger ratio](Complementary.md#scope-of-the-two-circuit-conditions) from these bounds applies to a strict subclass of the twelve-tour class.
   The [trace bound](Complementary.md#a-trace-bound-with-two-spanning-trees) applies if the budget covers three times the minimum tree price plus the mean vertex term.
   Delete the root before the tree calculation.
   [A count of cycle pairs](Complementary.md#one-repair-from-a-count-of-cycle-pairs) gives one repair if the count is two modulo four.
   This covers arbitrary edge prices with zero vertex prices on those graphs. The general price test remains open.
   The same count gives [a connected join for each exterior walk](Complementary.md#a-connected-join-for-each-exterior-walk).
   A [smallest half-integral counterexample](ShoreInsert.lean) cannot have such a tight shore with four or more cities.
2. [Two sufficient conditions](ChargePrices.lean) let each atom use [connected colors](TwoLive.lean) or [independent component labels](IndependentTriple.lean).
3. On bipartite atoms, [a connected overlap](SpanningMarks.lean) and [all two-part tests](ThreeSymbols.lean) each have a construction.
   Even when the same colors pass the two tests, [a larger partition can fail](Complementary.md#limits-of-the-two-connectivity-tests).
   [Two trails along the first cycles](Complementary.md#two-trails-along-the-first-cycles) suffice for independence. Their existence on all bipartite atoms remains open.
4. [A binary system on an Euler circuit](Complementary.md#a-binary-system-on-one-euler-circuit) works without a fixed first factor.
   Fix two adjacent vertices of the atom and two arbitrary edge sets.
   [One choice of turns](Complementary.md#three-common-vertices-and-the-obstruction-to-switches) has no obstruction in their span modulo constants.
5. [Three samples with connected colors](TurnSamples.lean) give the required separation probabilities at three arbitrary distinct vertices.
   At some other vertices the marked edges can have the same color in all three samples.

The conditional conclusion is a single tour distribution for all symmetric metrics.
Its mean cost is at most `(4/3 − 2/(3n))c·x` on `n` cities.
The missing step is a construction on arbitrary atoms.

An alternative uses a tree off one root and a pair of root edges.
On every cycle-cut point, [six trees](SixTreeLaw.lean) use each pair once and each edge three times.
Their six joins partition the edges. The rule for general quartic graphs remains open.
The [affine bound](AdaptivePrices.md) is a separate price estimate.
A [joint packing](AdaptivePrices.md#shared-capacities-on-a-chain) exceeds the repair budget for the fixed maximum entropy law.

### Limits of the constructions

The [record of proof attempts](ProofAttempts.md) gives the failed step, its evidence and the remaining scope of each method.

| Method | What fails |
| --- | --- |
| Rank and size bounds on a binary matrix | [Bipartite incidence matrices](Complementary.md#why-the-cycle-space-matters) can give a factor close to `3/2` in the cycle space price formula. |
| Two perfect matchings and doubled repairs | The [50-city example](SquarePoints.md#a-limit-of-the-two-matching-construction) exceeds the budget before shortcuts. |
| Two complementary 2-factors | The [48-city bipartite ring](Complementary.md#a-bipartite-ring-with-48-cities) requires a larger repair budget than general even subgraphs. |
| A uniform spanning tree with a minimum parity correction | The [exact cost calculation](TreeJoins.md) exceeds the target on an infinite family. |
| A minimal overlap for a fixed first factor | [Three boundary paths](Complementary.md#three-boundary-paths) force a larger overlap. Ten marks suffice on the 30-vertex example. |
| Three samples for all choices of marks | The [Petersen line graph](Complementary.md#three-even-colorings-can-fail-on-a-simple-graph) needs six or more samples. |
| Five even colorings with arbitrary probabilities | [Simple bipartite graphs](Complementary.md#five-colorings-can-fail-without-prescribed-pairs) can require six or more for the repair bound, even without marks. |

## Compile the proofs

Use these commands from the repository root. The first checks the current atom results. The second checks the full project and its examples.

```sh
lake --wfail build ChargePrices SpanningMarks ThreeSymbols
lake --wfail build
```

## Try a new proof

Open [Research.lean](Research.lean) for examples that use the full library.
For a focused proof, import the module that contains the result. These lines show the open hypothesis and the axioms of the conditional theorem.

```lean
import ChargePrices

#check RailBridge.Paired.half_tours_of_live_or_independent
#print axioms RailBridge.Paired.half_tours_of_live_or_independent
```

## Add a file

1. Give the new file a name that describes its theorem. Import its direct prerequisites.
2. Add the module name to `roots` in [lakefile.toml](lakefile.toml).
3. Add the module to [TspLean.lean](TspLean.lean) if no other library module imports it.
   Remove direct imports there if the new module imports them.
4. Use `lake --wfail build` to check the project.

## Mathlib cache on macOS

If the cache program reports `__DATA_CONST segment missing SG_READ_ONLY flag`, use these commands.

```sh
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get
lake build
```

## Certificates from a neural network

The [checker](Certificates.md#certificates-from-a-neural-network) preserves each optimal tour for each accepted proposal.
The [road experiments](experiments/README.md) give the time for each stage of the computation.

## Cut bounds with dirty vertices

With [strict exchange inequalities](Certificates.md#cut-bounds-with-dirty-vertices), each optimum crosses the cut at most `2m + 2` times for `m` dirty vertices.

### Compatible cuts with ties

With [weak inequalities](Certificates.md#compatible-cuts-with-ties), one optimum meets the bounds on all compatible cuts.

### Strict ultrametric margins

[Three local bounds](Certificates.md#strict-ultrametric-margins) imply the strict exchange inequality on the clean pairs.

## Fractional optima and tours

The [same crossing bound](Certificates.md#fractional-optima-and-tours) holds for optimal fractional solutions of the subtour LP.

### Six cities with a gap

[The prism](Certificates.md#six-cities-with-a-gap) has fractional cost 12 and tour cost 13.

### A certified cyclic order

[Two states for each pair](Certificates.md#a-certified-cyclic-order) suffice after certification of the order.

### A gap of one for each prism

On a [binary tree of prisms](Certificates.md#a-gap-of-one-for-each-prism), the additive gap equals the number of prisms.

## Consequence for bad edges

[A vertex cover](Certificates.md#consequence-for-bad-edges) of the exceptional edges gives a set of dirty vertices.

## Exact solver and table size

The [binary hierarchy solver](Certificates.md#exact-solver-and-table-size) uses at most `4 · 6^k · (n+1)²` states in each table for one common set of `k` dirty cities.

## Why the bound is sharp

[An explicit family](Certificates.md#why-the-bound-is-sharp) attains `2m + 2` crossings for each `m ≥ 0`.
