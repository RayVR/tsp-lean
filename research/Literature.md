# Scope checks before publication

Compare the hypotheses and the outputs before a claim of priority.
These notes compare statements in the cited versions. Priority and the correctness of the external proofs remain open for review.
Each section links to the applicable local proofs.

## Uniform covers and large girth

The [two even factors](../SquareSwitch/README.md) occur after contraction of the paths.
The [separate weights](../SquareSwitch/Weights.lean) apply to fixed and mixed rows.
The [examples](../SquareSwitch/Cuts.md) include unbounded even cycle lengths and a fixed row with six exits.
Compare the [square points](../SquarePoints.md), where the fractional cycles themselves are squares.
The [mean over independent switches](../SquareSwitch/CostCurve.lean) uses the derivative of a product probability from [PivotalEdges](../PivotalEdges.lean).
The [component comparison](../SquareSwitch/Average.lean) gives the same four spare edges as the [six-row argument](../ThreeLines.md) with a different distribution.

For square factors make one vertex per square and one edge per common city of two squares.
A connected mixed row gives an Euler circuit of this incidence graph with one forbidden transition at each vertex.
Compare [Moffatt, Definition 6.1 and Theorem 6.2](https://pure.royalholloway.ac.uk/ws/portalfiles/portal/34389673/bcc_v3.pdf#page=28) on Eulerian delta-matroids.
The graph on the cycles of an initial row is a [touch-graph in Traldi, Section 5](https://arxiv.org/pdf/1307.8097#page=21).
The [partition proof](../SquareSwitch/Hull.md) gives a direct cost test on this graph.
It uses the same connection argument as the [tree of switches](../SquarePoints.md#a-tour-from-a-tree-of-switches).
The [application to atoms](../SquareSwitch/Bias.lean) permits a total bias of one and gives the [tour hull result](../SquareSwitch/Hamilton.lean).

[Aharoni and Berger, Theorems 4.2 and 4.5](https://doi.org/10.1090/S0002-9947-06-03833-5) give a topological Hall criterion and an intersection bound for a matroid and a simplicial complex.
The [Lean argument](../StableTrees/Intersect.lean) uses binary chains and a nondecreasing supermodular deficit.
The [degree sum](../StableTrees/Bound.lean) controls the loss at a pair of adjacent vertices in a conflict graph.
Compare the [application](../StableTrees/README.md) to separated connectors and two simultaneous cut bounds for the residual walks.
The [proof for conflicts of arbitrary size](../SparseCuts/Pivot.lean) uses deletion of a face and its link.
The [application](../SparseCuts/README.md) preserves the core cuts after each subset of the connectors.
The [infinite family](../StableTrees/README.md#two-unbounded-cycle-counts) uses the Cayley graph in [Morgenstern, Theorem 4.13(b)](https://www.cs.ubc.ca/sites/default/files/tr/1991/TR-91-11.pdf#page=16).
The selection and tour theorems need no graph existence hypothesis.

[Haddadan, Newman and Ravi](https://arxiv.org/pdf/1707.05387#page=1) study uniform edge bounds on convex combinations of tours.
The [nine cubic walks](../CubicShores/Walks.lean) give their [Conjecture 2](https://arxiv.org/pdf/1707.05387#page=3) on bipartite graphs with compatible four-edge cuts inside perfect matchings.
[Boyd, Iwata and Takazawa](https://www.kurims.kyoto-u.ac.jp/preprint/file/RIMS1731.pdf#page=3) discuss one 2-factor that meets all three-edge and four-edge cuts.
[Takazawa, Section 4](https://www.kurims.kyoto-u.ac.jp/preprint/file/RIMS1826.pdf#page=7) uses that property for graph TSP.
The [coloring theorem](../CubicShores/Coloring.lean) gives three factors together for a specified compatible family. Each edge occurs in two of them.
The [ladder obstruction](../CubicShores/README.md#crossing-ladders) rules out these marginals for arbitrary four-edge cuts.


[Alon, Hoory and Linial](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf#page=1) give the Moore bound for average degree.
The [growth lemma](../GirthPrice/Growth.lean) uses the elementary tree count for minimum degree.

The [minimum shore](../GirthTours/Density.lean) has internal degree at least $d+1$.
The width deduction uses expansion. The [joint estimate](../GirthTours/Rows.lean) counts each edge in $d-1$ factor complements.
The result gives [two lists](../GirthTours/Expanders.lean) for all symmetric metrics and [one girth threshold](../GirthTours/Limits.lean) for all even degrees from four.
The comparison is with the specified point of weight $1/d$.
A gap on a support of large girth with unequal weights or variable expansion does not contradict this result.

The [short cycle theorem](../GirthTours/ShortCycles.lean) tests girth after deletion of a sparse set of edges.
The [endpoint sum](../GirthTours/Endpoints.lean) uses all factors of the full graph.
The [Cartesian product example](../GirthTours/ShortCycles.md#squares-at-all-cities) uses [Morgenstern, Theorem 4.13(b)](https://www.cs.ubc.ca/sites/default/files/tr/1991/TR-91-11.pdf#page=16).
The Lean theorem requires no spectral bound.

[Wang, Theorem 7.5](https://zenodo.org/records/24630526/files/Wang-Fixed-Terminal-Metric-TSP.pdf#page=17) retains the gap on cubic bipartite supports of arbitrarily large girth.
The [uniform lift](../GirthTours/Lift.lean) keeps degree and minimum cut $2d$ and edge weight $1/d$.
The [sharp ratios](../GirthTours/Logarithmic.lean) require even $d$ and specified pieces.
The [written proof](../GirthTours/Logarithmic.md#the-graph-input) uses the girth and eigenvalue estimates in Morgenstern's theorem above for $2d-1$ an odd prime power.
The [degree restriction](../GirthTours/PrimeDegrees.lean) in the expander test uses Dirichlet's theorem in Lean.

## Joint distributions at a cut

*L1 Embeddings of Graphs of Bounded Treewidth* (23 September 2026), Lemma 2.2, joins compatible measures on adjacent bags.
It preserves the joint law on the intersection. Its distance estimate concerns separation by cuts.
A bound on distortion gives no specific price for the repair of a disconnected color.

In [the four-edge construction](../TurnJoins/README.md#four-states-at-a-cut), the common law uses four states up to exchange of colors.
The [reserve estimate](../TurnJoins/Reserve.lean) controls a separate cost.
For a [six-edge cut](../SixPortRepairs.md), the repair estimate assumes visibility.
The [three representatives](../BoundaryPrices/Six.lean) preserve minima for fixed prices.
[Compatibility with fixed probabilities](../BoundaryFlags.md) requires a different test.

At a clean six-edge cut, the two sides can have different laws of components.
They agree on the boundary colors. The [coupling](../BoundaryPrices/Assistance.lean) keeps the two laws and pays for conflicts.
Only one split can need exterior repairs. Thus [one code](../BoundaryPrices/Coordinates.lean) counts each new edge by a change of one bit.

The weighted estimate for the [full five-state metric](../BoundaryPrices/README.md#three-bits-for-the-last-repair) is a written proof.
The [two sums](../BoundaryPrices/Pool.lean) include initial repairs and the cost of the last connection.
The open step for the [signed price test](../BoundaryPrices/RootTest.lean) is a construction of the local laws.

## Metric extensions and deletion

[Goemans and Bertsimas, Theorem 5](https://www.mit.edu/~dbertsim/papers/ApproximationAlgorithms/Survivable%20networks%2C%20LP%20relaxations%20and%20the%20parsimonious%20property.pdf#page=8) give monotonicity of the Held–Karp value under deletion.
The [subset theorem](../SubtourSubset.lean) starts from one point and gives one projection for all metrics.
The [finite construction](../SplitMaximum.lean) keeps the denominators of the point valid.
[Tight sets](../SplitPair.lean) force full degrees.
[Subdivision](../FractionalSubdivision.lean) and its [converse](../SplitPoint.lean) give an exact cost difference.

The [one-city test](../GeodesicMass.lean) uses one unit of weight on shortest paths at a single optimum.
The [exchange](../FullExchange.lean) on two pairs uses [cut inequalities](../FractionalCuts.lean) and [even scaled cuts](../FixedLift/Contract.lean).
It gives a [star test](../StarInsertion.lean) at a unique half-integral optimum.
The [necessary conditions for larger extensions](../MetricEmbedding.lean) use the same optimum for each new city.
See [the proof and the Petersen obstruction](../MetricEmbedding.md) for the scope of the transfer.

## Distance coordinates and lattice projections

[Metric embeddings, Lecture 2, Theorem 2.1](https://web.stanford.edu/class/cs369m/cs369mlecture2.pdf#page=1) gives the isometric map by distances to all points.
The [coordinates in one copy](../GridDistance.lean) use this map.
[Sawin, pages 1 and 2](https://arxiv.org/pdf/2605.20579#page=1) studies plane projections of lattice points with many pairs at unit distance.
The common idea is to repeat local differences by translations.

The [box reduction](../BoxCovers.md) keeps the maximum norm in the full coordinate space.
A [cycle of translations](../GridCycle.lean) limits the cost of the [modified support edges](../GridLift.lean).
The [sum of the metric projections](../GridCover.lean) pays for a tour through all the walks.
The [base tour](../GridPaths.lean) then meets the path test.
This argument requires neither a plane projection nor an estimate for the number of unit distances.
The [box test](../BoxCovers.lean) and [equivalences](../GridTargets.lean) refer to the [general](../SymmetricLimits.lean) and [half-integral](../FourThirds.lean) statements.

The [neighborhood test](../NetCover.lean) adds a gap in the distances.
The [support copies](../SupportCopies.lean) give the [external partners](../TurnPorts.lean) at each group.
[Offsets](../PortOffsets.lean) on [separate axes](../DistanceAxes.lean) give [shortest paths](../ShortestTurns.lean) of two or three steps.
The [projection](../NetProjection.lean) and [cost allowance](../NetMargin.lean) give a [base tour](../NetSites.lean) and [two equivalences](../NetTargets.lean).
[One deletion from each cycle](../OpenAssignment.lean) gives paths from a [partial assignment](../LocalAssignment.lean).
The [assignment equivalences](../AssignmentTargets.lean) need no estimate from the unit distance problem.
See the [quantifiers and the limitation on short cycles](../NetCovers.md).

## Cyclic labels and integer heights

A [label on each vertex](../PathLabels.lean) permits a [fractional assignment](../CyclicAssignment.lean).
For fixed labels the [permutation price bound](../PermutationCost.lean) applies [Birkhoff's theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Convex/Birkhoff.html).
The [two conjectures](../CyclicTargets.lean) require existence of a suitable labeling.
The [integral dual proof](../IntegralAssignment.lean) increases prices on deficient sets and applies [Hall's theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/Hall/Basic.html).
[Unit steps](../UnitSteps.lean) and [cones at the dual prices](../LabelDistances.lean) give the exact maximum of the height drop.
The [unit distance test](../LabelTargets.lean) uses the maximum norm.
The [guide](../CyclicLabels.md) distinguishes this test from counts of pairs at unit distance in the plane.

## Cyclic translations and Euclidean unit pairs

[Sawin, page 1](https://arxiv.org/pdf/2605.20579#page=1) explains how a projection repeats a short list of lattice differences at many positions.
The [cyclic test](../DigitTargets.lean) uses [signed digits](../BalancedDigits.lean) and a [distance in one cyclic group](../DigitDistance.lean).
The [same shifts](../DigitSteps.lean) act on each residue.
A bound for [integer heights](../DigitHeights.lean) gives a permutation with equal label classes and no exceptional step.

[Gervacio and Maehara](https://animorepository.dlsu.edu.ph/faculty_research/14113/) study the minimum number of subdivisions for a unit distance representation.
Here each edge receives one new vertex.
The [circle intersections](../LineTips.lean) give precisely the intended incidences in the [plane graph](../PlaneSteps.lean).
The [graph metric](../PlaneDistance.lean) on the collinear marks preserves the shift distances up to a common factor of two.
The [plane theorem](../PlaneTargets.lean) applies to tours of marks.
The [proof guide](../ShiftTours.md) gives the scope of the projection and the limitation of linear labels.
No bound on the number of unit pairs or claim of priority for the geometric construction is necessary.

## Prescribed classes and common edges

[Theorem 2.19 of the TSP book](https://www.dm.uni-bonn.de/tspbook/book.pdf#page=45) gives the Edmonds–Johnson cut test for the minimum price of one parity join.
The [joint test](../ClassJoins.md) prices a list of joins after cancellation of pairs of uses down to one or two.
[Individual optima](../ClassJoins.md#why-individual-minima-fail) can exceed the budget.

The [Steiner Multicycle problem](https://lirias.kuleuven.be/retrieve/d0528521-4f35-451b-8f4b-6ef95956e49d#page=1) puts each terminal set on one cycle.
For a class of two, the [component test](../ClassJoins.lean) puts the two vertices in one component of an even multigraph.
Larger classes can split into even groups. The [projection](../JoinProjection.lean) needs only this weaker condition.
The [equivalences](../JoinTests.lean) use the price of a subtour point as the benchmark.

## Binary transport and cut prices

[Petrache and Züst, Definition 1.1](https://arxiv.org/pdf/1707.03485#page=2) give transport with coefficients in a normed abelian group.
In the [binary construction](../BinaryTransport.lean), the group on one edge has one parity bit and a vector of data bits.
Give an odd parity coefficient norm one and a nonzero even coefficient norm two.
An even coefficient is the sum of two odd coefficients. Thus this norm gives the cost in copies.
The [tour target](../TourTensor.lean) prescribes the boundary for each bit. The [affine bound](../AffineTours.lean) applies to arbitrary balanced demands.

[Goemans and Bertsimas, Theorem 1](https://www.mit.edu/~dbertsim/papers/ApproximationAlgorithms/Survivable%20networks%2C%20LP%20relaxations%20and%20the%20parsimonious%20property.pdf#page=5) give the parsimonious property for metric costs.
The [cut packing](../CutPacking.lean) uses a metric split theorem.
[Two linear bits for each cut](../HammingCuts.lean) give the full subtour value on the same matrix as the tour optimum.
The [comparison](../HammingTargets.lean) needs only bounds on steps. [Matrix rank](../HammingRank.lean) excludes domination on the full space.
The equalities do not establish priority or the conjectured ratio.

[The laminar dual for asymmetric TSP](https://theory.epfl.ch/osven/ExtendedAbstractATSP.pdf#page=4) is a related use of nested cuts.
Here the [packing](../LaminarPacking.lean) gives bounds on all city pairs for symmetric costs.
The [old support theorem](../LaminarPrices.lean) gives equality on positive entries of a specified optimum.
The [labels on the laminar family](../ClusterBits.lean) give the [two-bit LP formula](../LaminarBits.lean).


## Cut counts and projected demands

[Karger, Lemma 3.2](https://cgi.di.uoa.gr/~vassilis/co/co-papers/karger00.pdf#page=8) counts cuts by their boundaries on a spanning tree.
The [finite count](../LightCuts.lean) uses one tree of low cost for the selected family of cuts.
The price of an edge is the number of selected cuts between its ends.
A binomial sum gives the strict bound `< nʰ` at integer threshold `h` on a subtour point.

The [labels](../CutSignals.lean) detect all those cuts at once.
The [forest cost](../SilentCuts.lean) and [LP price loss](../SilentPrices.lean) apply to the same projection.
The [dimension bound](../ProjectionLoss.lean) uses two distinct sets with equal sums of labels.

## Direction and the sign of a permutation

[Spielman, directed to undirected Hamiltonian cycles](https://www.cs.yale.edu/homes/spielman/366/NP3.pdf#page=38) replaces a vertex by a path of three vertices.
The [direction argument](../OddRotations.lean) uses this subdivision to retain a constraint on the sign of a permutation.
The [price separation](../TourBits.lean) also uses two covers with an odd order for the first and for their relative permutation.
The [balanced cycles](../LaneChoices.lean) depend on the labels. The metric and the two covers are fixed.
The [common tours](../PairedCover.lean) use a separate construction from disjoint classes of arcs.


## Residue sums and the price of a connection

[Goemans and Williamson](https://math.mit.edu/~goemans/PAPERS/GoemansWilliamson-1995-AGeneralApproximationTechniqueForConstrainedForestProblems.pdf#page=13) use a forest with component sizes divisible by a fixed integer.
[Manthey](https://arxiv.org/pdf/cs/0609103#page=5) uses such forests for cycle covers with a prescribed set of lengths.
A constant unit increment modulo `q` in a [permutation](../PathLabels.lean) forces each cycle length to be a multiple of `q`.

The [finite transport dual](https://arxiv.org/pdf/1905.07547#page=6) uses functions of Lipschitz constant one.
For [prescribed increments](../ResidueHeights.lean), the initial labels give a separate transport problem for each label.
The [proof](../AssignmentPrices.lean) uses row and column prices and the finite alternative.

The [perimeter bound](../ResidueChain.lean) selects different increments for the cities.
The [price filtration](../ResidueLevels.lean) controls the extra forest cost on the same cities.
The [tour bound](../ResidueTours.lean) has an additive error relative to the value of a feasible point.

## A common set of exceptions for vector currents

[Blackwell](https://msp.org/pjm/1956/6-1/pjm-v6-n1-p01-s.pdf#page=4) uses distance to a convex set and a separating hyperplane in a repeated game with vector payoffs.
For the negative orthant the displacement from the nearest point is the positive part of each entry.
The [square estimate](../CurrentPacking.lean) uses this elementary argument with an edge for each entry.

The [single current theorem](../CyclicCurrent.lean) supplies a deterministic reply for each price table.
Set all coordinates to zero on the edges above the margin. Mark their ends.
The [unweighted test](../PackingNetworks.lean) then has the same set of exceptions in all coordinates.

## Expansion from two full cycles

[Friedman, Theorem 1.2](https://arxiv.org/pdf/cs/0405020#page=3) gives spectral bounds for the model of independent full cycles.
At degree four it uses two cycles. Expansion from two cycles has this precedent.
The [finite count](../CyclicBoundaries.lean) gives a direct bound at each order, with no spectral estimate.

The [change of root edges](../RewiredLayers.lean) keeps the cost of every edge under projection.
The [expansion factor](../LayerExpansion.lean) depends on the order of the original graph.
The [equivalences](../ExpanderTours.lean) use asymptotic bounds on simple bipartite graphs of degree and minimum cut `2d`.

## Local products and prescribed boundaries

[Jaeger, Linial, Payan and Tarsi](https://www.sciencedirect.com/science/article/pii/009589569290016Q) use the difference of outgoing and incoming group sums as the boundary.
Their group connectivity condition asks for nonzero edge values for all balanced requests.
The [cyclic current](../CyclicCurrent.lean) permits zero. It charges one copy for odd values and two for even nonzero values.
Each vertex requests two modulo `2s`.

[Forney and Vontobel](https://arxiv.org/abs/1102.0316) describe sums of products on graphs with variables on edges.
The [positive sum](../CurrentNetwork.lean) uses a vertex factor for a wrong boundary.
The [projection](../CurrentProjection.lean) bounds the loss from each error.
The [test](../NetworkWeights.lean) and [tour equivalences](../NetworkTours.lean) have no requirement that the order be a multiple of `s`.

[Ruozzi](https://arxiv.org/abs/1202.6035) gives a lower bound for binary log-supermodular models.
Here even a two-edge restriction can violate that condition.
Orient both edges out. Fix all other values at zero. Give each variable the ordered values zero and two.
The two mixed entries have weight one. The two diagonal entries have weight `bˢ < 1` for `s ≥ 2`.

## Filtrations and the price of compatibility

The [Gaussian model](https://github.com/lsernau/abc-lean/blob/main/src/New/Model/Gaussian/Model/Basic.lean) uses filtrations for joint information.
The [seed theorem](https://github.com/lsernau/abc-lean/blob/main/src/New/Seed/Main.lean) concerns a functional with distances that violate the tree condition.
The [finite geometry at four ends](../BoundaryFlags.md#the-space-at-four-ends) needs only subspaces of a binary plane.
The [price theorem](../FlagPrices.lean) uses linear spans and [finite duality](../CostCoupling.lean).
It invokes no arithmetic height theorem.

The [global height test](../ClassHeights.lean) uses upper families of binary labels and [minimum cover levels](../RepairFiltration.lean).
The [integral of each drop](../RepairArea.lean) bounds the total price, even if the heights have no additivity.
[Individual levels](../SingleHeight.lean) at the full state recover the fractional cover inequalities.
The [two equivalences](../HeightTests.lean) let the initial law change with the chain.

[Bodlaender, Cygan, Kratsch and Nederlof](https://arxiv.org/abs/1211.1505) use rank to reduce families of partial solutions.
The [matching connectivity matrix](https://arxiv.org/abs/1709.02311) tests whether two perfect matchings give one cycle.
The [trace product](../BoundaryPrices/Product.lean) tests two colors with a common repair.
The [flag test](../BoundaryPrices/Flags.lean) has prescribed state marginals and variable boundary assignments.
For [six clean cut edges](../BoundaryPrices/SixFlags.lean) one split and two prices suffice.

[Wainwright and Jordan, Proposition 4](https://people.eecs.berkeley.edu/~jordan/sail/readings/wainwright-jordan-fnt.pdf#page=84) give the equality of local and global marginal polytopes on a tree.
The [written tree argument](../BoundaryFlags.md#a-tree-of-pieces) uses all incident prices in one local minimum.
The [Lean theorem for one interface](../BoundaryTolls.lean) allows an exterior that bans all splits.

The [minimum cut theorem of Ford and Fulkerson](https://www.cs.yale.edu/homes/lans/readings/routing/ford-max_flow-1956.pdf#page=1) explains the flow test for product resources.
The [rectangle proof](../RepairRectangles.lean) uses the dual prices and a finite sum on their levels.
The [subspace test](../SubspaceRepairs.lean) uses bilinear compatibility to reduce the family of rectangles.
For a clean cut of size six, [visibility and parity](../BoundaryPrices/ManyEdges.lean) reduce a set of new edges to at most one.
[Four conflict types](../BoundaryPrices/OneEdge.lean) suffice for capacity tests on the shore without the root.

[Hall's theorem](https://doi.org/10.1112/jlms/s1-10.37.26) supplies distinct representatives.
The [choice of triples](../BoundaryPrices/Internal.lean) excludes three-edge cuts that split the majority ends equally.
[The count of four choices](../BoundaryPrices/Triples.lean) and the [symmetric difference argument](../BoundaryPrices/Conflicts.lean) verify Hall's condition.
[The real law](../BoundaryPrices/SixRows.lean) permits several visible actions with the same minority pair.
The [vertex law](../SixPorts/PairLaw.lean) uses the [earlier split graph](../SixPorts/Law.lean) but has no visibility premise or conclusion.

## Projection laws and odd cut prices

[Lyons, Section 2](https://arxiv.org/pdf/math/0204325#page=8) describes determinantal laws on bases.
[Borcea, Brändén and Liggett, Theorem 4.9](https://arxiv.org/pdf/0707.2340#page=24) give conditional negative association for strongly Rayleigh measures.
[Karlin, Klein and Oveis Gharan, Fact 3.19](https://arxiv.org/pdf/1908.00227#page=13) use independent trials for the distribution of a count.
Compare the [fixed and single observation estimates](../AdaptivePrices.lean).

The [affine estimate](../CutReflection.lean) uses changes of two determinants in the same eigenbasis.
The second determinant gives the probability that the sample contains all four edges.
The [quadratic obstruction](../QuadraticCut.lean) concerns individual cuts.
The [maximum entropy lower bound](https://arxiv.org/pdf/2311.01950#page=2) concerns the complete algorithm with an optimal correction.
The choice of the tree law and the allowed dependence of the prices on the sample matter in this comparison.
The [joint packing](../AdaptivePrices.md#shared-capacities-on-a-chain) uses the same graph with the root pair independent of the tree.
Only the tight cut prices have an information restriction.

## Ten-edge cuts and the choice of factors

[König's theorem, Theorem 1](https://www.csa.iisc.ac.in/~arpita/DS14/KonigEC.pdf#page=1) supplies the edge colors of a regular bipartite graph.
The [pair lemma](../TenCutPairs.lean) specifies which edges must have different colors after vertex splits.
The [resulting factors](../TenCutColors.lean) and [minimal shores](../TenCutMarks.lean) give the [twelve tours](../TenCutTours.lean).
The disjoint [region theorem](../CircuitFactors/Regions.lean) also permits prescribed lists but needs a separate test on unions.

[Morgenstern, Theorem 4.13(b)](https://www.cs.ubc.ca/sites/default/files/tr/1991/TR-91-11.pdf) gives bipartite quartic graphs of large girth with the Ramanujan eigenvalue bound.
The [two ring constructions](../TenCutTours.md#arbitrarily-many-disjoint-cyclic-shores) use them only to distinguish the sufficient tests.
The Lean proof needs no spectral or girth theorem.

[Grimmett and Janson](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v16i1r46) study random even subgraphs and their sampling.
The [mixture proof](../CycleMixtures/README.md) uses the uniform law and the [root estimate](../RootCycleBound.lean).
It combines that estimate with [weights on the components of complementary rows](../CycleMixtures/Charges.lean) at every price level.
The [result](../CycleMixtures/Lengths.lean) permits arbitrary ten-edge cuts with a length condition on two factors.
The [exit count](../CycleMixtures/Exits.lean) uses the two ends available at each city beyond a free part.
It gives a strict margin from cycle length twelve with small sides at widths four, six and eight.
The [distinct ends theorem](../TenCutBoundaries.md) gives twelve tours with no such length condition.

## Exchanges of two colors

[Lazarovich and Levit](https://arxiv.org/abs/1803.08423) study edge Kempe switches and equivalence on finite covers.
A switch exchanges two colors on a cycle in those colors.
The [overlap bound](../FactorSwaps/Overlap.lean) and [one switch](../FactorSwaps/Exchange.lean) compare shortest cycles in the given graph.
Under the uniform law on proper colorings, the [probability](../FactorSwaps/Frequency.lean) at a specified vertex is at most two thirds for a given pair.
Together with a [parity count](../FactorSwaps/Outside.lean) this gives the [tour bound](../FactorSwaps/Tours.lean) at girth ten with the small cut bounds.

The [joint frequency estimate](../FactorSwaps/SixWeights.lean) uses one switch to compare two different length limits.
The probabilities of lengths six and eight at a specified vertex satisfy $3p_6+p_8\le2$ at girth six or more.
The [six-factor argument](../FactorSwaps/SixFactors.md) uses the cut inequality for two set differences.
The [uncrossing proof](../FactorSwaps/Uncross.lean) keeps the indices of the components and the parity of each vertex count.
This permits a [local charge](../FactorSwaps/Incidences.lean) for three edges to large parts in three distinct colors.
The [tour bound](../FactorSwaps/SixTours.lean) for bipartite quartic graphs uses the cut condition alone.

The [layer lemma](../FactorSwaps/Layers.lean) applies the idea of [disjoint shore deficits](../GirthPrice/Packing.lean) after uncrossing.
The [sum of the deficits](../FactorSwaps/Packing.lean) permits [five disjoint shores of width eight](../FactorSwaps/EightTours.lean).
The [tree of blocks](../FactorSwaps/EightCuts.md#arbitrary-depth-and-five-leaves) uses the graph family in [Morgenstern, Theorem 4.13(b)](https://www.cs.ubc.ca/sites/default/files/tr/1991/TR-91-11.pdf#page=14).
The construction distinguishes the hypotheses. The Lean tour proof uses no spectral estimate.

The [label count](../FactorContacts/LabelRank.lean) uses a fixed coloring.
It [merges groups](../FactorContacts/Merge.lean) when their common labels save enough of the component count.
At each price the [extended groups](../FactorContacts/Regions.lean) have no edges between them.
The [tour theorem](../FactorContacts/Tours.lean) permits arbitrary cyclic cuts of size eight at girth ten for bipartite quartic graphs.
The same tree construction gives arbitrarily many disjoint shores with eight exits in the [cut test](../FactorContacts/README.md#the-result).

The [return path lemma](../FactorSwaps/Overlap.lean) gives a lower bound of $2g-2$ for the new cycle length after one lost edge at girth $g$.
The [exchange estimate](../FactorContacts/ExchangeWeights.lean) also holds with a specified fourth color on a fixed edge.
This [conditional mean](../FactorContacts/MeanWeights.lean) and a [second extension](../FactorContacts/AllCuts.lean) permit [girth eight](../FactorContacts/EightTours.lean) with the same cut bound.
A [written example](../FactorContacts/GirthEight.md#arbitrarily-many-cycles-of-length-eight) uses the same blocks with additional eight-cycles.

The [conflict between two return paths](../FactorSwaps/ReturnConflict.lean) gives a [joint frequency bound](../FactorSwaps/JointCount.lean) at girth six.
The [boundary sum](../ShoreSums/TenTours.lean) uses the vertices in the complement of a disjoint family.
A [strict majority in each block](../ShoreSums/Transfer.lean) transfers a partition bound on the quotient to this sum.
The [tree construction](../ShoreSums/README.md#trees-with-six-exits-and-six-cycles) uses the same theorem of Morgenstern.
The examples with three blocks also satisfy the [six-port condition](../SixBlocks/Separation.lean).

At girth eight [four thresholds](../FactorContacts/LabelRank.lean) give a [sum at scale nine](../ShoreSums/NineTours.lean).
Nine connected spanning sets with two uses of each link suffice in the [quotient test](../ShoreSums/Spanning.lean).
A [network of triangles](../ShoreSums/NineExits.md#a-network-of-triangles) realizes equality for arbitrarily many blocks.

## Nested ten-edge cuts and prescribed heads

[Hall's theorem](https://doi.org/10.1112/jlms/s1-10.37.26) gives distinct representatives from a family of finite sets.
The [assignment](../TenCutAssign.lean) uses slots for edge heads, with one reserved slot for each of two port classes.
A failure of the [Hall inequalities](../TenCutHall.lean) would give [crossing cuts](../TenCutBranch.lean) of the same size.
This gives the [extension theorem](../TenCutTree.lean) for an arbitrary laminar family of large ten-edge cuts.
The [four blocks](../NestedCutTours.md#a-legal-choice-that-cannot-extend) use the same graph family from Morgenstern as the examples above.

## Crossing cuts and choices of direction

[Dinitz, Karzanov and Lomonosov, Theorem on cycle](https://www.alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf) describe the cycles that represent crossing global minimum cuts.
Here the minimum cut has size four. The cuts of interest have size ten.
The [corner bound](../MatchingCuts/Corners.lean) permits [uncrossing](../MatchingCuts/Crossing.lean) at size ten under the distinct endpoint hypothesis.
The [five links](../MatchingCuts/Five.lean) reflect the same half-size count.

The [reservation rule](../MatchingCuts/Reservations.lean) and [Hall bound](../MatchingCuts/Slack.lean) impose the extra direction and color requirements.
The [extension](../MatchingCuts/Join.lean) gives [246 or more choices and twelve tours](../MatchingCuts/Tours.lean).
The number counts sufficient boundary choices. Sharpness remains open.

## Two layers on a cubic base

[Rosenfeld and Xiang](https://dmtcs.episciences.org/articles/2079/download#page=1) study a decomposition of an ordinary prism into two Hamiltonian cycles.
Such a decomposition gives ratio one for the half-weight point on that prism.
Their examples include prisms on cubic Halin graphs.
The [twisted lift theorem](../Rungs.md) permits a separate twist on each edge.
It gives a [finite list of walks](../Rungs/Lists.lean) with repeated edges.
It does not give a Hamiltonian decomposition.

[Kurz, page 17](https://hexagonmath.org/pdf/2612.07400v1#page=17) starts with a prism on a cycle and pairs selected rungs.
Here the base is cubic before the lift.
The [local rows](../Rungs/Rows.lean) use a matching on that base.
The [switch proof](../Rungs/Switch.lean) uses the [parity join bound](../ManyPairs/ParityRates.lean) with capacity one half.

[Four-pin joins](../Rungs.md#a-tree-of-joins-with-arbitrary-pin-orders) can exclude any global layer exchange.
They use a [common split](../Rungs/Align.lean) of the active pins.
For two path systems at a cut, [a single cycle](../BoundaryFlags.md#the-space-at-four-ends) instead requires different splits.
Here one side stays connected without the two rails.

Compare the [classical lower example, Figure 2.2](https://www.dm.uni-bonn.de/tspbook/book.pdf#page=49) with the [three paths](../Rungs.md#why-a-fixed-improvement-needs-a-hypothesis).
The diamond replacement puts the three paths in a simple cubic base. Projection gives the same parity obstruction.
No priority claim follows from these comparisons.

## Three lines and the six factor deficits

The [binary plane](../TripleLines/Plane.lean) here records differences of three functions of a relation.
The [filtration argument](../BoundaryFlags.md) uses spans to select a compatible action.
The [dimension argument](../TripleLines/Detection.lean) instead restricts functions to the kernel of one coordinate.
It does not need a theorem about Gaussian filtrations.

[König's theorem](https://www.csa.iisc.ac.in/~arpita/DS14/KonigEC.pdf#page=1) supplies a proper four-coloring in the regular bipartite setting.
The [triple hypotheses](../TripleLines/Count.lean) are additional.
[Three even shores](../TripleLines/Series.lean) can exclude every coloring with both hypotheses.
The [substitution proof](../TripleLines/Passage.lean) retains the reserve through the use of all six labels at each city.
It needs no proper coloring inside the new piece.
The [rank gain](../TripleLines/Six.lean) pays for even parts of width six.
The [reserve](../TripleLines/Budget.lean) supplies the hypotheses of [integral repair](../RepairLaw.lean).
The [tours](../TripleLines/Tours.lean), [split prices](../TripleLines/Root.lean) and [composition](../TripleLines/Splice.lean) use this same inequality.

The [join for prescribed turns](../TurnJoins/Pieces.lean) uses a three-part mixture with four state frequencies at each vertex.
[Degree balance](../TurnJoins/Balance.lean) gives the reference split in each piece from a single factor of the joined graph.

**Six exposed ends.** Traverso Gianini gives a [bound on the possible orders, Theorem 1.1](https://zenodo.org/records/25645081/files/stars-en.pdf#page=2).
That theorem concerns proper colorings of a bipartite piece with three ends in each class.
For a connected interior at least four of six orders extend.
If there is no bridge, at least five extend.
The [consequence for one balanced cut](../ThreeLines.md#one-prescribed-cut) does not give simultaneous choices.
The [eight gaps](../OddRings/Bundles.lean) force a repeated color on some balanced cut in each group.
The [expander theorem](../OddRings/Family.lean) includes the existence of a proper coloring and the disjointness of the conflicting cuts.
This leaves the order count for any one prescribed cut intact.

The [tour proof for six links](../TripleLines/JoinedTours.lean) has different input data.
It starts with two graphs with specified rows on three selected edges in each.
It can use all orders of the three edges and of their ends.
The [cost bound](../TripleLines/Price.lean) includes the corrections for components away from the six links.
Compare the [one-shore repair theorem](../SixPortRepairs.md), which starts after each component has access to a pin.

**Repeated joins.** [Three copies of the six rows](../TripleLines/FactorRank.lean) give `11/9` under a rank bound on the host.
The [proof for each new piece](../TripleLines/Repeated.lean) uses the [widths of three cuts and their sums](../TripleLines/SplitCuts.lean).
The [seven-sum count](../TripleLines/SevenCuts.lean) is elementary binary linear algebra.
The application pays for changes in connectivity at successive joins.
The [prime examples](../TripleLines/README.md#a-family-with-three-losses-at-each-join) use four cyclic matchings.
Each pair forms a Hamiltonian cycle before the join.

**Networks with six ports.** For copies of `K₃,₃`, the [root price theorem](../BranchRows/SixPrices.lean) uses a law on the port colors.
The [internal rank estimate](../SixBlocks/InternalPrice.lean) allows any three even color choices under stronger internal cut bounds.
The estimate [preserves a quotient budget](../SixBlocks/Tours.lean) even for disconnected rows.

The [reserve extension](../PortStars/Extension.lean) uses the same odd sets for an unbounded number of prescribed links.
It makes the local matching graph complete at selected cities. It requires no bipartition.
The [common internal price](../PortStars/Response.lean) uses three disjoint sets of these cities.
[Two closed spanning trails](../PortStars/Tours.lean) that partition the links suffice on the quotient.
The [written examples](../PortStars/README.md#arbitrary-quotient-degrees) use the quartic graphs of Morgenstern above.
The [sum of cut sizes](../ShoreSums/NineExits.md) can fail on the block partition.

The [constant boundary example](../SixBlocks/README.md#limits) shows why the same estimate cannot cover `K₃,₃` directly.
The [distinct repairs](../SixBlocks/README.md#one-repair-edge-in-each-complementary-pair) instead use one connected pair on the quotient.
The internal colors can vary with the repair edge.
The new lists give `5/4` on copies of `K₃,₃` and save on all links.
The [test](../SixBlocks/TestPairs.lean) checks the parity and connectivity together for all fifteen minority pairs.
For [different port requests](../SixBlocks/Choices.lean), the size of each list alone gives Hall's condition.
The [insertion proof](../SixBlocks/Insertion.lean) uses connected internal colors after repair.
It permits arbitrary orders of the six ends. The [path substitution](../TripleLines/Passage.lean) uses specified pairs of ends.

**Two links at one new city.** [Edmonds, Theorem 53.1 in Schrijver](https://www.lamsade.dauphine.fr/~cornaz/Enseignement/M2_MODO/DATA/B5.PDF#page=52) gives the disjoint branchings.
The [cut proof](../SixBlocks/Exits.lean) uses the argument of Lovász with reversed arcs and a common root.
The [earlier proof for two choices](../TwoSelections.lean) uses the same minimum set.
The [three choices](../SixBlocks/Differences.lean) use a different connected set for parity in each cyclic order.
This gives a simultaneous bound on color agreements at each tail.
The [tour construction](../SixBlocks/JunctionTours.lean) uses that bound to assign different incident edges to the missed rows.

**Arbitrary pairs.** The [cycle estimate](../CycleMixtures/Levels.lean) and [integral repair theorem](../RepairLaw.lean) give a different list.
At minimum cut six the [repair frequency](../SixBlocks/LinkRepairs.lean) on each link is at most `1/24`.
All six ports agree in [at most one cycle in sixteen](../SixBlocks/LinkCounts.lean).
The [block choices](../SixBlocks/ConstantPorts.lean) then give internal repairs with a strict margin.
The [rank argument](../SixBlocks/PinchRank.lean) counts a new label only if all four incident edges have prices.
The [result](../SixBlocks/PairTours.lean) needs no common endpoint or orientation for the two links.

**Independent external cities.** [Boyd and coauthors, Lemmas 7 and 8](https://drops.dagstuhl.de/storage/00lipics/lipics-vol176-approx-random2020/LIPIcs.APPROX-RANDOM.2020.61/LIPIcs.APPROX-RANDOM.2020.61.pdf#page=5) give the admissible partner bound and the degree-four split.
The source is [Bang-Jensen, Gabow, Jordán and Szigeti, Theorem 2.12](https://doi.org/10.1137/S0895480197324700).
The lemma uses the connectivity bound between all vertices except the specified vertex.

Here the six-edge bound applies between terminals. Other vertices can have degree four.
The [direct cut argument](../SixBlocks/TurnCuts.lean) minimizes the contribution of each remaining independent city.
One of two [pairings](../SixBlocks/TurnChoice.lean) preserves the terminal bound at each step.
The [tour estimate](../SixBlocks/Independent.lean) uses the repair counts after restoration.

**A local subgraph test.** The [minimal shore lemma](../BlockCovers/Minimal.lean) uses cut submodularity and its complement form.
Each small template attains the maximum internal edge count from the cut bound.
The [copy theorem](../BlockCovers/Copies.lean) recovers the ports by degree counts and transports the repair choices.
The [tour theorem](../BlockCovers/Templates.lean) needs one endpoint of each edge in such a copy.
It removes the need to specify the partition. The independent set condition still holds for the recovered partition.

**Connected classes with prescribed edges.** [Nash-Williams](https://londmathsoc.onlinelibrary.wiley.com/doi/abs/10.1112/jlms/s1-36.1.445) gives the spanning tree packing theorem.
For the disjoint bases of different matroids, see [Bérczi-Kovács and coauthors, Theorem 2.3](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.70668).
Contract each color's marks separately. The unmarked edges must supply disjoint bases in the resulting graphic matroids.
The [cut estimate](../LinkPaths/CutCounts.lean) counts distinct prescribed colors and vertex charges.
The [single color test](../LinkPaths/Universal.lean) uses supermodularity to compare all prescriptions on one marked set.
The [path theorem](../LinkPaths/Network.lean) assigns repairs on adjacent segments without a second charge.
The [sharp bounds](../LinkPaths/README.md#sharpness-of-the-two-thresholds) apply to the extension problem. Priority for these observations is unconfirmed.

## Groups of marked edges

**Disjoint pairs and triples.** [Greene](https://doi.org/10.2307/2038987) gives the multiple symmetric exchange theorem for bases.
[Hörsch, Kaiser and Kriesell, Conjecture 4](https://arxiv.org/pdf/2206.10322#page=4) ask for a partition into rainbow bases for conditions on pairs.
Their conjecture allows an arbitrary number of disjoint pairs for three or more bases.
The [exchange count](../LinkPaths/PairCounts.lean) applies to a bounded number of pairs on connected classes in a graph.
The [written proof](../LinkPaths/Groups.md#separation-by-exchange) applies to bases of one matroid.

[Section 2.4](https://arxiv.org/pdf/2206.10322#page=8) of the same paper gives the four-vertex graph with repeated spokes.
The [eight triples](../LinkPaths/Groups.md#eight-triples-can-prevent-a-connected-partition) use four copies in a regular graph of minimum cut six.
The [tour theorem](../LinkPaths/Orders.md#two-triples-at-every-vertex) for this construction uses two connected colors in each order.
The comparison concerns a sufficient condition on the links. Priority remains open.

**Balance and two triples.** [Akrami, Liu, Raj and Végh, Theorems 1.1 and 1.4](https://arxiv.org/pdf/2507.12100#page=2) give equitable balance and a transfer for disjoint bases.
The [Lean proof of balance](../LinkPaths/Balance.lean) uses connected classes that can contain more edges than a tree.
It derives the [transfer by tight sets](../LinkPaths/TwoTriples.md#a-proof-of-balance-by-the-tight-sets) from the integer deficit test.
The balance of one set of marks is a known result.

The [two-triple theorem](../LinkPaths/TwoTriples.md) chooses a bijection between the triples before the selection of two matched pairs.
The partition into three connected classes can depend on this selection.
This quantifier differs from the simultaneous rainbow partition in the four-vertex example.
The [Lean proof](../LinkPaths/TwoTriples.lean) applies to graphs. The consequence for matroids is a written proof. Priority remains open.

**Groups across graphs.** The [bound of one more mark than colors](../LinkPaths/Crossings.md#one-more-mark-than-colors) uses [multiple exchange](https://doi.org/10.2307/2038987) and [bipartite edge coloring](https://www.csa.iisc.ac.in/~arpita/DS14/KonigEC.pdf#page=1).
The bound concerns marks per graph. A group can meet several graphs.
The [classical example on four vertices](https://arxiv.org/pdf/2206.10322#page=2) has three pairs of opposite edges.
Already two pairs exclude an extension for two colors. This gives sharpness at two colors.
Priority for the [general bound](../LinkPaths/Coordination.lean) remains open.

**Three colors and five marks.** The [sharp bound](../FiveMarks/README.md) uses the balance theorem above.
The [binary test](../FiveMarks/Projection.lean) reduces the problem for arbitrary graphs to sixteen coefficients.
It gives local choices of parts before the global choice of groups.
The [six-mark limit](../FiveMarks/Sharp.lean) uses two triples of the example in [Proposition 14(b)](https://arxiv.org/pdf/2206.10322#page=8).
This result permits triples and bounds the number of marks per graph.
It leaves the conjecture for arbitrary disjoint pairs open. Priority for the positive result remains open.

**One exception at six marks.** The [six-mark theorem](../SixMarks/Omissions.lean) permits groups across graphs.
The choice of an omitted label follows the choice of all labels.
The partition retains the labels except on at most one mark with the omitted label.
The [four-vertex example](../FiveMarks/Sharp.lean) needs one exception for each omission.
This differs from the [two-triple theorem](../LinkPaths/TwoTriples.md), which treats two groups in one graph and permits two exceptions.
The [reserve argument](../SixMarks/Extra.lean) also permits nine marks at minimum cut six.
Priority for these bounds remains open.

**Prescribed colors.** [Tutte, factor theorem, page 348](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/3785657C35F370E32E5AEAFC3D1B84CE/S0008414X00023774a.pdf/short_proof_of_the_factor_theorem_for_finite_graphs.pdf#page=2) gives the reduction from prescribed degrees to a perfect matching.
The [Lean proof](../SixBlocks/Tutte.lean) uses disjoint odd sets without edges between different sets.
The [auxiliary graph](../SixBlocks/Chips.lean) has two seats at each city.
The specific [cut count](../SixBlocks/EdgeCharge.lean) reduces a failure to one edge in conflict on a six-edge shore.
The [exception theorem](../SixBlocks/PortParity.lean) identifies where one color can have degree four while all other cities have degree two.
This concerns two colors with prescribed degrees. The two-star question above concerns four perfect matchings.

## Six trees and three tours on cycle cuts

[Jin, Klein and Williamson, Theorem 1](https://arxiv.org/pdf/2211.04639#page=4) give four thirds on half-integral cycle-cut instances.
Compare the [six trees and joins](../SixTreeLaw.lean) and [three fixed tours with a prescribed saving](../SixTreeCycles.lean).
The [internal rule](../TripleQuotient.lean) also permits larger quotients.
The assumption at each child concerns three connected rows with specified boundary parities.

The [nine-tour result](../ThirdCuts/README.md) uses integral `3x` and one tree of tight cuts.
The [two divisions](../ThirdCuts/Joint.lean) have one common triple of new contacts.
Each contact copy occurs four times. The proof requires no decomposition into half-integral points.

[Woodall's exchange theorem](https://doi.org/10.1016/0095-8956(74)90067-7) gives a simultaneous exchange for two bases.
For two trees this supplies the [connected extension](../SixTreeExchange.lean).
Compare the choice of six parities, the [permutation of the rows](../SixTreePorts.lean) and the [substitution](../SixTreeBlocks.lean).
Those steps must also preserve the two triples and the repair counts.

The [single path argument](../OnePath.md) uses a different hypothesis on the quotient.
Compare the [fractional shares](../PathReserve.lean) with the [prescribed first tour](../FirstTour.lean).
The [exact frequency test](../PathFrequency.lean) also enforces [uniform initial pairs and repair rates](../ReserveTrees.lean).
The [three boundary laws](../TripleCorners.lean) require only separate paths. Two paths can use common internal edges.

The [first trail with one repeated vertex](../OneRepeat.md) uses the [integral repair theorem](../RepairLaw.lean).
Compare the [length test](../ShortVisit.lean) and the [cut test](../OneRepeat.lean).
The [division of the incident edges](../VisitSplit.lean) precedes the [rank bound](../VisitRank.lean).
The [exchange of two rows](../VisitChildren.lean) gives the [recursive step](../VisitBlocks.lean).

## Berg and Jordán on orientations

[Berg and Jordán](https://doi.org/10.1002/jgt.20158) prove that a weakly four-connected Eulerian graph has a two-connected Eulerian orientation.
Weak four-connectivity requires minimum cut four and minimum cut two after each vertex deletion.
In a quartic graph, partition the vertices other than the deleted vertex into two nonempty shores.
Each shore has four or more boundary edges before deletion.
The deleted vertex accounts for four incidences in total. Thus two or more edges join the shores after deletion.

The [orientation](../QuarticOrientation.lean) has this precedent.
Compare the [integral triples and one bound for all metrics](../HalfIntegralProjection.lean) and the [conversion to walks at the same multiplier](../TripleWalks.lean).

## James Kurz on connected even subsets

The [removable cycle cover](../RemovableCycles/README.md) uses connectivity after edge deletion.
Compare the definition in [Cycle double covers and non-separating cycles](https://www.sciencedirect.com/science/article/pii/S0195669819300691).
Here each member must be a single circuit.
[Fleischner, Genest and Jackson](https://doi.org/10.1002/jgt.20262) study circuit partitions that avoid specified transitions.
The [fractional theorem](../RemovableCycles/Cover.lean) gives all six transitions at each vertex equal weight.
It also gives a joint bound for edges without a common end.

[Kurz, Definition 1.1](https://hexagonmath.org/pdf/2612.07400v1#page=3) asks for a law on connected spanning even subsets of a quartic graph with minimum cut four.
For `CPC(1/3)` each edge has probability at most two thirds.
The [structured law in Section 5.1](https://hexagonmath.org/pdf/2612.07400v1#page=12) restricts omissions at a split in each row.

The [tour test for cap cycles](../SplitTours.md) requires a quota at each split across the rows.
Each port has odd incidence with probability at least two thirds.
The proof also gives an [exact multiplier test](../SimpleSplitTours.lean) with a parity condition on whole edge totals.
The [universal equivalence](../ParityCutTours.lean) uses the ordinary condition in Definition 1.1.
It recovers the quotas from [arbitrarily long doubled paths](../DoubledProjection.lean).
The converse uses one cap on a [simple bipartite expansion](../SimpleCoverLift.lean).
This does not give a structured law on the original graph.

For the universal problem, [triangle insertions](../ExactPortQuotas.lean) give equality of all port probabilities at two thirds.
The [edge probabilities](../RingCosts.md#one-copy-of-each-edge) still have upper bounds.
With repeated edges the [cheaper color test](../CheaperColor.md) is equivalent to the half-integral metric bound.
The converse from this metric test to the subset law is open.

The [prescribed turn theorem](../TurnMix/README.md) gives the exact quotas on a bipartite quartic graph with small sides at cuts below ten.
It permits multiplicity two in one walk and gives mean use at most `799/1200` on each edge.
This leaves the subset condition open on that class.
For one circuit the [same list of changes](../TurnMix/Changes.lean) works for all price tables.

The [twelve walks for all turns](../LinkPairs/README.md) permit an edge to occur two times in a walk.
The same list attains the odd quota at each of the six pairs of incident edges.
A [choice of orientation](../LinkPairs/Orientation.lean) controls the colors of the links across many cuts.
The [quotient estimate](../LinkPairs/Parallel.lean) uses two disjoint spanning sets of links with different colors on parallel links.
The proof gives no subset law.

The [simple quotient theorem](../LinkCuts/README.md) uses a different coloring argument.
A [parity correction](../LinkCuts/Parity.lean) permits a choice of an even set of links at each connected block.
One [orientation](../LinkCuts/Balance.lean) balances all these sets, with no condition on the number of links.
The repairs use [prices on the ends](../LinkCuts/Shares.lean) and the same doubled edges as in the parallel case.
The choice of ends gives no guarantee of a connected even subset.

The [region theorem](../CircuitFactors/Regions.lean) splits a choice of three or more exits in each of several disjoint connected sets.
It also splits even sets at vertices in the complement.
The [orientation theorem](../LinkCuts/Balance.lean) balances selected even sets of exits without a bipartition.
For a bipartite graph [one proper coloring](../LinkCuts/Selections.lean) puts at most half a selection in one color if the ends belong to one class.

For two regions with internal budgets, [the exact join test](../LinkOrder/Join.lean) counts the absent rows.
[Six available links](../LinkOrder/Walks.lean) suffice for a join with no new selection.
The test permits doubled connectors. The [six visible rows](../BoundaryPrices/SixRows.lean) use prescribed port laws and internal repairs.
Neither result gives the general connected subset requirement of Definition 1.1.

[Cycle double covers and spanning minors I](https://www.sciencedirect.com/science/article/pii/S0095895605000997) uses the Kotzig condition.
Each pair of colors in a proper coloring of a regular graph gives a Hamiltonian cycle.
[Cycle Double Covers via Kotzig Graphs](https://arxiv.org/abs/1701.05844) uses a spanning subgraph of a cubic graph with conditions on the links between components.
The [joint repair proof](../CubicLinks/README.md) uses cubic Kotzig graphs in a quartic graph.
A perfect matching between blocks supplies the fourth color.
The partition test counts links for disjoint repairs of six factors. The walks meet all turn quotas before metric shortcuts.

The [three partitions](../CubicLinks/Partitions.md) can differ. Each factor without links has its own cycle quotient.
[Integral repair packing](../RepairLaw.lean) counts each available link in the union of the three boundaries only one time.
The [joint proof](../CubicLinks/Sharing.lean) allows the Hamiltonian side of a cubic pair to depend on the two colors.
Neither side has to meet the Kotzig condition in the specified coloring.

The [mean of opposite projections](../OppositeTours.md) allows doubled connectors in its sufficient law.
The subset condition does not allow them. No converse from this mean to the subset condition is known here.

The [two-cycle theorem](../OrientationTest.lean) tests one admissible orientation at a single length of two or more.
The test already implies the unrestricted condition of Definition 1.1.
The [metric reduction](../TwoCycleReduction.lean) permits repeated edges in the projected walk.

## James Kurz on substitution at four edges

[Kurz, Theorem 5.2(iii)](https://hexagonmath.org/pdf/2612.07400v1#page=13) starts with a structured law that omits each edge with probability one third.
The inserted graph needs a rooted three-color certificate for each of the two cross pairings.
After root deletion, the complement of each color must connect the remaining vertices.

The [exact turn proof](../TurnJoins/README.md) uses a different hypothesis and conclusion.
The two complementary colors can have several components.
A [four-edge reserve](../TurnJoins/Reserve.lean) pays for the [interior test](../TurnJoins/Law.lean) after deletion.
The [four states](../TurnJoins/Match.lean) match by a permutation and color exchange.
The [walks](../TurnJoins/Walks.lean) have the exact quotas and can use doubled connectors.
The proof gives no distribution on connected subsets.

For a [balanced cut](../BalancedTurns/README.md), a one-vertex contraction can destroy the bipartition.
Instead, pair the four ends across classes on each shore.
The [deletion estimate](../BalancedTurns/Expose.lean) handles two specified edges and retains a single comparison of their colors.
The two possible completions must satisfy the cut and girth bounds. No connected subset law for either completion is necessary.

In the [repair budget test](../PortStars/Substitution.md), each sample consists of two complementary even rows.
Each row can be disconnected. Doubled connectors pay for the components.
[Contraction](../PortStars/Contraction.lean) keeps the individual capacities of the links.
[Expansion](../PortStars/Substitution.lean) needs an internal response to the prescribed colors.
At one sixth the tests agree under this hypothesis. The proof gives no connected subset law.
The [finite geometry example](../PortStars/Substitution.md#a-family-with-nested-four-edge-cuts) uses [Lee, Example 2.11](https://www.math.wm.edu/~eswartz/Lee_HonoursThesis.pdf#page=25).

For a simple three-edge-connected cubic graph, [Theorem 5.4](https://hexagonmath.org/pdf/2612.07400v1#page=14) supplies all three pairings at each root of its line graph.
[Theorem 5.6](https://hexagonmath.org/pdf/2612.07400v1#page=16) uses a perfect matching with specified intersections at the three-edge cuts and the selected pairs.

Compare the [open cubic connector](../CubicConnector.lean) at a root edge in no triangle or square.
It accepts three parent laws in one port order. The [price proof](../PriceSplice.lean) uses two colors with the same repair.
Examine the output law at each child before substitution.
The question for [six boundary edges](../BoundaryPrices/Six.lean) remains open.

For the [strict bound on cubic line graphs](../CubicLineGraphs.md), specify the four ports at each label before selection of the row law.
This written proof permits a cut of size two in the cubic graph and doubles on caps away from the protected label.
The [odd ring](../ParallelLineGraphs.md#why-the-order-can-matter) excludes simultaneous port orders on some multigraphs.
These statements do not give the three parent laws for an arbitrary inserted graph.

## Two trees and prescribed degrees

[Cameron and Edmonds, Theorem 5](https://www.numdam.org/article/AIF_1999__49_3_815_0.pdf#page=9) give Berman's even count of ordered partitions into two spanning trees with prescribed degrees.
[Corollary 5.2](https://www.numdam.org/article/AIF_1999__49_3_815_0.pdf#page=10) treats Hamiltonian decompositions with a specified division of the four edges at one vertex.
These results already supply the path exchange in the [bundle construction](../BundleTours.md#a-binary-exchange).

The [binary identity](../BinaryPairExchange.lean) counts partitions into two independent sets with a prescribed binary sum.
It also applies to dependent binary column families whose size is less than twice their rank.
For graphs the [exchange](../GraphicPairExchange.lean) preserves degree parities. Theorem 5 preserves the degrees themselves.
The tour application uses the nonempty boundary of the exchanged edges, the [four-choice bound](../BundleRepair.lean) and the [integral repair theorem](../RepairPack.lean).

## Hamiltonian decompositions of line graphs

[Bryant, Herke, Maenhaut and Smith](https://arxiv.org/pdf/2012.00988#page=1) state Kotzig's criterion.
A cubic graph has a Hamiltonian cycle if and only if its line graph has a Hamiltonian decomposition.
The [division at a label](../RootDivisions.md#why-the-root-condition-matters) also depends on which edges can occur in the cycle.

Compare the [connector for two root divisions](../PathLaws.lean).
The [forced division](../RootDivisions.md#a-forced-division) prevents a second decomposition with a different division at that vertex.
It does not exclude a second boundary law.

## Peiwei Wu and Qian Peng on mixed hierarchies

[Wu and Peng, Theorem 2](https://zenodo.org/records/25060020/files/half_integral_tsp_claw_free_and_mixed_hierarchies.pdf#page=2) gives four thirds for a hierarchy of arbitrary depth.
The allowed quotients are doubled cycles, degree quotients of order at most seven and the complete bipartite graph `K₄,₄`.
The order includes the exterior vertex. The result permits arbitrary nonnegative costs on edge copies.

Compare the [mixed block bound](../BipartiteDepth.lean) of `4/3 − 2/(3n)` for symmetric metrics with its own quotient hypotheses.
[Parity on arbitrary degree blocks](../DegreeParity.lean) leaves the cost of connectivity open.
Give the exterior root, the admissible quotients and the joint law at the children.
The number of children alone does not prove inclusion of one class in the other.

## Degree-cut algorithms and the root test

[Kurz, Theorem 2.1](https://hexagonmath.org/pdf/2612.07400v1#page=3) gives the factor `187/128` for degree-cut graphs of order `n ≥ 5`.
[Wu and Peng, Theorems 1.3 and 1.4](https://zenodo.org/records/25062180/files/half-integral-metric-tsp.pdf#page=2) concern quartic supports with no nontrivial cut below six.
They give an expected factor of `5841/4000` and a deterministic factor of `13/9` for bipartite supports.
These factors come from the [degree-cut paper](https://doi.org/10.5281/zenodo.25062180). The [hierarchy paper](https://doi.org/10.5281/zenodo.25060020) has different hypotheses.

Compare the [reduction to atoms](../PriceAtoms.lean) and the [comparison after removal](../ForkSimple.lean).
The root test also asks for a [reply to signed state prices](../PriceEnvelope.lean).
Examine the root state, the two specified edges and the repair in the same sample.

## ChiaoWei Wang on finite certificates and the repair budget

[Wang, Theorem 4.2](https://zenodo.org/records/24630526/files/Wang-Fixed-Terminal-Metric-TSP.pdf#page=6) tests marked cores on at most `2K` vertices for path support excess at most `K`.
[Theorem 5.1](https://zenodo.org/records/24630526/files/Wang-Fixed-Terminal-Metric-TSP.pdf#page=9) fixes the law of the odd edges.
For each partition, the residual capacity must cover the mean component deficit after contraction.
Nonnegative residuals and these inequalities suffice for that law.

The [integral partition test](../RepairLaw.lean) assigns connectors to fixed finite lists.
The [three-cap argument](../ThreeCaps.md) selects the law before the partition test.
Its [certificate](../experiments/three_caps.py) uses integer inequalities for all three-word patterns.

Compare the [one-color repair test](../ParityRepairs.lean) with the [joint optimum](../TestBalance.lean).
The [comparison problem](../CompareBalance.lean) requires two colors to connect after root deletion with the same repair.
Identify which distribution is fixed before the prices and which choices can change together.

## ChiaoWei Wang on walks and fixed tours

[Wang, Proposition 7.3](https://zenodo.org/records/24630526/files/Wang-Fixed-Terminal-Metric-TSP.pdf#page=15) uses a triangle expansion of a connected bridgeless simple cubic graph.
For `s` support walks and rail length `D > s`, the matching distribution has at most `s` samples and edge marginals `1/3`.
The construction from a matching distribution works at each positive length.

For a cubic graph the two-bit flow condition is a three-edge-coloring.
The [three-walk criterion](../KleinWalks.md) also permits two cycles of degree four or five among the triangles.
[Necessity](../KleinWalks.lean) uses the long-path quota for any cycle lengths and at least two steps per path.
[Sufficiency](../CapFlowCover.lean) for the two short cycles permits paths of zero steps.
For [three short cycles](../ThreeColorWords.md) a written proof uses an exact check.
With four squares and eight triangles [a flow can exist without three walks](../KleinNecklace.lean).
The specified number of equal-weight walks and the order of the quantifiers matter in this comparison.

The [fixed tour theorem](../CubicTours.lean) permits all shortcuts.
The [six-tour equivalence](../SixTours.lean) uses rail length `L ≥ 40m + 13` for `m` base edges.
This length gives an edge probability strictly below [two fifths](../RailRigidity.lean).
Select the tours and weights before the metric. The metric conjecture permits the choice of a tour after the metric.

The [integral triple construction](../TriplePackings.md) specifies the mean of the tours on the complete graph.
For `3k` equal weights and `L > k`, this mean is possible if and only if the base graph has a matching cover of multiplicity `k`.
The [reverse construction](../RailTripleCover.lean) uses `L ≥ 2`.
It keeps separate counts for the path steps, the pairs at distance two, the direct cap edges and the shortcuts.

## Cycle double covers and matching covers

*A proof of the cycle double cover conjecture*, Lemma 2.2, gives the translation equations for a nonzero three-bit flow.
[Kintali, *Three-Bit Flows and Cycle Covers. Part I*](https://arxiv.org/abs/2607.14140) gives a scalar proof of the same step.
The input is a fixed nowhere-zero three-bit flow on a loopless cubic multigraph.

| Step in the paper | Corresponding result in this library |
| --- | --- |
| [Proposition 6.2](https://arxiv.org/pdf/2607.14140#page=10) | The [edge equation](../CycleClassShift.lean) permits a reversal of each pair. |
| [Lemma 7.3](https://arxiv.org/pdf/2607.14140#page=12) | A tester vector gives an [edge linear form](../CycleClassShift.lean) by the binary dot product. |
| [Lemma 8.1](https://arxiv.org/pdf/2607.14140#page=14) | The [local parity identity](../CycleClassParity.lean) evaluates the contribution of the three edge testers at a vertex. |
| [Theorem 9.1](https://arxiv.org/pdf/2607.14140#page=15) | [`shifts`](../CycleClassShift.lean) gives compatible translations for the specified flow. |
| [Lemma 10.1](https://arxiv.org/pdf/2607.14140#page=16) and [Theorem 10.2](https://arxiv.org/pdf/2607.14140#page=17) | [`realize` and `DoubleCover.even`](../EightClasses.lean) give eight even classes with the specified edge differences. |

The [change of coordinates](../CycleCovers.md#the-translation-of-a-specified-flow) identifies the two local label conventions.
The translation step is a formal proof of a known result.
[Proposition 3.1](https://arxiv.org/pdf/2607.14140#page=5) and [Theorem 11.1](https://arxiv.org/pdf/2607.14140#page=18) also treat arbitrary bridgeless multigraphs.
The Lean results above take the cubic rotation and the flow as inputs.

[Hušek and Šámal](https://arxiv.org/abs/2607.24724) study the number of covers and describe the flow construction.
The [four-bit characterization](../FourBitFlows.md) concerns a different quantifier. It tests all flows of dimension four on one graph.

The [distance criterion](../PairedCycleCovers.lean) concerns two covers with a joint constraint.
The existence of such a pair is equivalent to the existence of six perfect matchings that cover each edge two times.
The [one-cover obstruction](../CycleCovers.md#the-limit-of-one-cover) concerns symmetric differences of the same eight classes.
The theorem for one flow leaves the choice of the two flows open.

[Mohar](https://www.sfu.ca/~mohar/Problems/P9BergeFulkersonConjecture.html) describes cycle double covers as dual to the Berge–Fulkerson problem.
The [classical line graph criterion](https://dspace.library.uvic.ca/bitstreams/aa26b7ee-b785-4bc7-9e49-3f7eee5fcb49/download#page=30) relates three and four edge colors when the cubic input has even size.
Lemma 2.2 credits Jaeger, Seymour and Kotzig.
The [corner count](../CornerBijection.lean) treats each even set of signs and counts the colorings.
The [row equations](../MatchingExtensionCount.lean) give the same count for completions.

The [prescribed pair reduction](https://itsdavis.com/solved-conjectures/results/berge-fulkerson/prescribed-pair/) gives NP-completeness with one difference circuit, large girth and high cyclic edge connectivity.
It uses a center at each label.
The [one-edge construction](../MatchingExtensions.md#one-common-edge) limits the intersection to a single edge and proves that each individual row extends.
It makes no claim about the complexity for that restriction.

The [subcubic price proof](../SubcubicPrices.md) preserves the length of a specified list of even link sets.
For cubic links the complements are perfect matchings. The [signed comparisons](../SignedTurns.lean) give a rational law.
The [fixed counts](../TurnLists.lean) keep the multiplier for all even offsets.
The [distance selection](../TurnCenters.lean) uses two sets of [marked positions](../TurnPositions.lean).
The proof with no length limit uses a [conditional mean](../SignExtension.lean).

## Planarity and the number of bits

[Hušek and Šámal, Theorem 1.6](https://arxiv.org/pdf/2607.24724#page=2) give a planarity test with five bits for bridgeless cubic graphs.
They give four bits for three-edge-colorable graphs.
[Section 3.3](https://arxiv.org/pdf/2607.24724#page=10) reports evidence for four bits in general.
Their Observation 3.12 uses two cycles on a subdivision of `K₃,₃`.
The [nine-matching proof](../CommonClasses.md) realizes these two cycles by three groups of matching complements.

The [four-bit proof](../FourBitFlows.md) uses two initial coordinates on three paths and two more coordinates off a connected subgraph.
It does not require a three-edge-coloring.
The [Lean proof](../FourBitTheta.lean) starts with the three paths in the form of edge sets with two odd ends.
It uses [binary completion](../CoreFlow.lean) from the [repair theorem](../RepairLaw.lean).

The written argument for the paths uses [Tutte's theorem on peripheral cycles](https://www.math.uni-hamburg.de/home/diestel/papers/others/BruhnTutte.pdf#page=1) and Mac Lane's planarity criterion.
The written completion argument uses the [matroid partition theorem](https://csclub.uwaterloo.ca/~krmatthe/CO/446/1.pdf#page=44).
This comparison does not establish priority.

## Signs and Pfaffian braces

[Norine and Thomas, Corollary 2.2 and Theorems 2.3 and 2.6](https://thomas.math.gatech.edu/PAP/signs.pdf#page=4) relate the signs of edge colorings to Pfaffian labels.
Their partial converse can change edge multiplicities and the degree.
The [test for cubic bipartite graphs](../MatchingSigns.md) uses only six matchings on two copies of each edge.
The [Lean sign obstruction](../MatchingSigns.lean) uses the [order within each pair](../PairPermutation.lean) and the [local sign formula](../ClassSigns.lean).

The [star argument](../MatchingSigns.md#a-star-in-a-conformal-subdivision) starts with [Little's theorem](https://arxiv.org/pdf/2202.11641#page=13).
The method for a tight cut around three paths occurs in [Giannopoulou and Wiederrecht, Lemmas 5.7 and 5.8](https://arxiv.org/pdf/2110.02013#page=34).
Their Proposition 1.13 preserves a specified square.
The star argument here minimizes the sum of the three lengths at one fixed row branch. It needs no square.

The [planarity theorem for lists of six](../MatchingPlanarity.md) uses the [structure of Pfaffian braces](https://thomas.math.gatech.edu/PAP/pfafsurv.pdf#page=8).
The proof uses the same construction from one perfect matching in all three types of brace.
It uses [two incompatible cycles](../CommonClasses.md) from the obstruction of Hušek and Šámal.

## Tait colorings and peripheral flips

[belcastro and Haas, Figure 6 and Theorem 4.5](https://arxiv.org/pdf/1209.1730#page=13) give nonplanar cubic bipartite graphs with one Kempe class.
The [twelve-vertex argument](../TaitFlips.md#a-limit-of-the-kempe-test) compares three tests on one graph.
It uses connectivity of the graph of disjoint matchings, a negative list and a peripheral flip with an even exterior path.
The distinction concerns generation by a cycle double cover. Existence of nonplanar graphs with one Kempe class has a precedent.

The [reduction to braces](../TaitPairs.md#reduction-of-the-planarity-question) uses [Giannopoulou and Wiederrecht, Proposition 1.13](https://arxiv.org/pdf/2110.02013#page=6).
The proposition supplies a conformal subdivision through a specified square.
The [flip argument](../TaitFlips.md#flips-on-peripheral-cycles) keeps a specified exterior component unchanged.
The [test for all extensions](../PeripheralCovers.md) uses [arc balance](../AlternatingArc.lean) and [parity at the pieces](../PeripheralPieces.lean).

## ChiaoWei Wang on two Hamiltonian cycles

[Wang, Theorem 7.5](https://zenodo.org/records/24630526/files/Wang-Fixed-Terminal-Metric-TSP.pdf#page=17) retains the general gap on cubic bipartite supports of arbitrarily large girth.
Two specified unions of matchings are Hamiltonian cycles.
Give a reference to this result for the [two-cycle reduction](../FundamentalReduction.lean).

The [fixed denominator equivalence](../UniformBound.lean) keeps each positive denominator.
It suffices to test bipartite supports with one positive weight.
The [reduction to uniform squares](../UniformSquares.lean) has different hypotheses from the [bounds for unequal squares](../SquarePoints.md#unequal-squares).

In the [two-odd-cycle reduction](../TwoCycleReduction.lean) the two cycles consist of the half edges.
One is a triangle. The [unique optimum result](../TwoCycleGap.lean) uses `2n+4` cities at denominator two.
These results make no claim about two prescribed Hamiltonian cycles.

## Jingyang Zhao and Mingyu Xiao on path partitions

[Zhao and Xiao](https://arxiv.org/abs/2311.11332) study maximum weight packings of disjoint paths of a fixed order in complete graphs.
Their metric path objective compares a packing with an optimum packing.
The [equal path test](../EqualPaths.lean) minimizes cost relative to a subtour point.
The path order grows with the number of cities.
The [periodic reduction](../SparseMetric.lean) allows an additive error and preserves the denominator.
Subtracting the distances from a constant can violate the triangle inequality and changes the ratio.
The [four-city theorem](../PathDiscount.lean) compares one law for all symmetric metrics with the given subtour point.
It also specifies endpoint probabilities.

## Fractional paths and tours through one root

[The odd cut theorem of Edmonds and Johnson](https://www.sfu.ca/~mdevos/notes/pack-cover/Cornuejols.pdf#page=22) gives the minimum cost of a join for one even set.
The [destination theorem](../TourAmplification/Minimum.lean) uses one more vertex and a price for each possible end.
The right side of each cut inequality is the probability of a parity change there.
Only one end can vary. Arbitrary random odd sets can [fail the equality](../ProofAttempts.md#why-cut-bounds-can-fail-to-pay-for-a-join).

The [split graph formula](../TourAmplification/Spanning.lean) uses the same odd cut theorem with one initial pair per new copy.
The [additional test](../TourAmplification/Force.lean) characterizes connectivity for every solution after identification of the copies.
The resulting minimum for connected walks depends on the specified visits.

[Li, Theorem 1.1](https://arxiv.org/pdf/2612.22861#page=1) bounds one open path by three halves of the path relaxation.
The [pair theorem](../TourAmplification/PairBound.lean) bounds the sum of an open walk and a closed walk on the same graph.
It applies to general cut capacities without degree equations.
The [two conjectures](../TourAmplification/Tours.lean) need the stronger sum with two copies of the open cost.

[Traub and Vygen, Figure 2.2 and Proposition 2.24](https://www.or.uni-bonn.de/tspbook/book.pdf#page=49) give the envelope example for the subtour bound.
The [path example](../RailWindows.md) uses these sites with the end triangles at zero distance.
It has a simple bipartite support with three long cycles.
The calculation gives the two path costs and a fractional witness with specified edge and endpoint frequencies.

[Faigle, Fekete, Hochstättler and Kern](https://www.ibr.cs.tu-bs.de/users/fekete/hp/publications/PDF/1998-On_Approximately_Fair_Cost_Allocation_in_Euclidean_TSP_Games.pdf#page=1) study cost allocations in traveling salesman games.
For each subset of customers, the cost bound is the minimum tour cost from the depot through that subset.
The [limit on repeated layers](../RailWindows.md#why-the-two-costs-can-differ-in-the-limit) uses the dual fractional cover with the depot as root.
The [layer metric](../LayerMetric.lean) gives the integral lower bound before any path deletion.

## Nico Pelleriti and Sebastian Pokutta on formulation size

[Pelleriti and Pokutta, equation (C.1) and Theorem C.1](https://arxiv.org/pdf/2612.35578#page=42) use one feasible region and a fixed point for each cyclic order.
Each metric has an affine objective that gives the exact cost at each such point.
For some `c > 0`, linear and semidefinite formulations have size ≥ `exp(cN)` at the factors below.
This bound applies to all sufficiently large orders `N` in each class. It needs no symmetry of the lift.

| Metric class | Approximation factor |
| --- | --- |
| Symmetric `(1,2)` with at most four neighbors at distance one | 1.0088 |
| Shortest paths in connected graphs of maximum degree three | 1.00588 |
| Shortest paths in connected cubic graphs, even order | 1.00353 |

The [symmetric lift proof](../SymmetricLift.lean) fixes a metric before the lift.
The hypothesis is a group action by congruences that realizes all even relabelings.
The [hierarchy results](../RoundRates.lean) apply to two relaxations at specified orders.
Give the quantifiers on metrics, lifts and first moments before a comparison with the [gap equivalence](../SymmetricLimits.lean).
