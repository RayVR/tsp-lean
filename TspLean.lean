-- The proof library by subject. Each import includes its prerequisites.
-- The full list of build targets is in lakefile.toml.

-- Uniform means of half-integral points with a unit edge in each nonsingleton tight shore.
import CycleMidpoint.Dyadic

-- A unique optimum at a strict metric on the same denominator grid.
import FixedLift.Exact

-- One 14-city metric has minimum tour cost 22 and minimum cost 21 on each finer grid.
import HalfFace14

-- Tour hull membership and exact integral decompositions for a ring of paths.
import RailRing.Integral
import RailRing.Optimum
import RailRing.Greedy

-- Four thirds for an ordered sequence of tight chains, with a common saving on real points.
import Graft.Theorem

-- Four thirds on quartic graphs. Start with the two price inequalities in PriceAtoms.
import ChargePrices
import SpanningMarks
import EulerSwitches
import TurnSamples
import EulerCube
import GraphicCut
import PetersenEight
import PetersenAgreement
import ThreeSymbols
import IndependentExample
import CoreGap
import BlockLaw
import PrismTerminal
import MixedLocal
import ThreePrices
import LinePrices
import BandPrices
import ForkPrices
import ShoreInsert
import SearchLaw.Join
import Prescribed.Law
import Prescribed.Charge
import Prescribed.Empty
import Prescribed.Extra
import Prescribed.Four
import Prescribed.Patterns
import Prescribed.Atom
import Prescribed.Splice
import Prescribed.Compose
import Prescribed.Tree
import Prescribed.SpliceCost
import Prescribed.PaidWalks
import ManyPairs.Split
import ManyPairs.Frequencies
import ManyPairs.Marks
import ManyPairs.Count
import ManyPairs.Length
import ManyPairs.Spanning
import ManyPairs.Contraction
import ManyPairs.Weights
import ManyPairs.Tours
import ManyPairs.Subquartic
import ManyPairs.Support
import ManyPairs.RealTours
import ManyPairs.CutWeight
import ManyPairs.CutLinks
import ManyPairs.LocalCost
import ManyPairs.ChargeSum
import ManyPairs.Requests
import ManyPairs.Surplus
import ManyPairs.Quotient
import ManyPairs.VertexTours
import ManyPairs.VertexWalk
import ManyPairs.ParityRates
import ManyPairs.RateMarks
import ManyPairs.RateCuts
import ManyPairs.RatePrice
import ManyPairs.RateSearch
import ManyPairs.SearchJoin
import ManyPairs.RateTours
import ManyPairs.CoverJoin
import ManyPairs.LowSplit
import ManyPairs.PortMean
import ManyPairs.MatchingSplit
import ManyPairs.MatchingCuts
import ManyPairs.MatchingPrices
import ManyPairs.MatchingRates
import ManyPairs.Domination
import ManyPairs.ThirdContact
import ManyPairs.StarGroups
import ManyPairs.StarLaw
import ManyPairs.StarPrices
import ManyPairs.StarWalks
import ManyPairs.StarTours
import ManyPairs.ClassTours
import ManyPairs.ClassHall
import TerminalSearch.Budget
import TerminalSearch.Links
import TerminalSearch.Contacts
import TerminalSearch.CutCost
import TerminalSearch.CutRates
import TerminalSearch.Transport
import ManyPairs.LocalStars
import ManyPairs.LocalParity
import ManyPairs.LocalCuts
import ManyPairs.LocalLaw
import ManyPairs.LocalBounds
import ManyPairs.SixRates
import ManyPairs.SixRows
import ManyPairs.SeparationSharp
import ManyPairs.EdgeSharp
import ManyPairs.SixRound
import TerminalSearch.Charges
import TerminalSearch.Recursion
import TerminalSearch.Sample
import TerminalSearch.Walk
import TerminalSearch.Groups
import TerminalSearch.Expansion
import TerminalSearch.Prices
import TerminalSearch.Tier
import TerminalSearch.TierCount
import TerminalSearch.TierStep
import TerminalSearch.Tiers
import TerminalSearch.TierPrices
import TerminalSearch.RowLaw
import TerminalSearch.RowPrice
import TerminalSearch.TierRows
import TerminalSearch.TierTours
import ManyPairs.SixPrice
import ManyPairs.LiftEven
import ManyPairs.ExchangeCycle
import ManyPairs.ExchangeStar
import ManyPairs.RowMinimum
import ManyPairs.ExchangeRows
import ManyPairs.CoverMarks
import ManyPairs.PortMinimum
import ManyPairs.LocalCover
import GirthPrice.Capacity
import GirthPrice.Growth
import GirthPrice.Factors
import GirthPrice.Bound
import GirthPrice.Packing
import CircuitFactors.Contacts
import CircuitFactors.Lift
import CircuitFactors.Switches
import CircuitFactors.Tours
import CircuitFactors.TwoPorts
import CircuitFactors.Regions
import CircuitFactors.Average
import CircuitFactors.Incidences
import CircuitFactors.Unique
import CircuitFactors.Six
import CircuitFactors.Weights
import TerminalSearch.TwoPrices
import TreeParity
import UniformRank.Root
import UniformRank.TwoMarkPrice
import PriceEnvelope
import SevenPair
import RootRankLoss

-- First walks, omitted cycles and vertex prices.
import FirstWalkPrices
import TripleOddWalk
import ClawWalks
import CyclePairTour
import OmissionCuts
import DensePriceTours
import BipartiteFirstWalk
import LaminarOmission
import PrizeTours
import CoverDensity
import AtomicCycles
import CycleForest

-- Circuits, partitions and repairs across cuts.
import CircuitElimination
import MarkedCircuits
import EulerTours
import RemoveCaps
import FourSplice
import SlopeLaw
import OrderedBlock
import CapHalf
import PairedReserve
import FourDistribution
import PortSeries
import TrianglePorts
import GateObstruction
import QuarticWide
import CubicInflation
import RepairTwice
import ParityQuotient

-- Equivalent forms of the metric bound and tests at fixed optima.
import UniformBound
import UniformSquares
import FundamentalReduction
import PairTotals
import BalancedExtreme
import TightWalkEquivalence
import TightWalkLoads
import LaminarRepair
import HullBudget
import SupportTours
import NineTurnSeparation
import SupportGeodesics
import PositiveMetrics
import PairPartial
import SubtourSubset

-- Tight chains, blocks and boundary laws.
import OddSuffixWalks
import ChainGap
import FiveChainHalf
import FourFree
import LegBound
import LegBudget
import PrefixHull
import RingBound
import BipartiteDepth
import PlaneWeights
import SmoothTour
import TruncatedTetrahedron
import ShortCycles
import TriangleSubstitution
import OctahedronTurns
import SevenTurnObstruction
import KFiveShore
import CycleParityRegion
import KFiveGlue
import TypedJoinPacking
import RailPatchLaw

-- Unit paths, pairs of matchings and cycle expansions.
import ElevenSharp
import FiveRailMix
import RailLaw
import LadderSuccess
import CrossBound
import CrossTour
import MatchingInterval
import FiveRegular
import PairFactors
import PairShore
import CycleResidual
import LongCycleInterval
import SixRing
import CyclicInterval
import PentFourThirds
import TightLabels
import BipartiteLabels
import PentagonFeasible
import SquareEvenReserve
import SquareNarrow
import BridgeSquareHull
import BridgeSquareTour
import MixedExpansion
import SquareTreeMix
import CycleRegularCut
import HexagonVariable
import CubicUniform
import HexagonBound

-- Triangle and square points, split covers and tour counts.
import CapChoice
import TriangleCoverCuts
import TriangleGapSequence
import PetersenOptimal
import TriangleSharp
import TriangleExactCount
import WalkSaturation
import WalkThreshold
import SquareChainBound
import BipartitePetersen
import HamiltonianComplement
import SimpleCaps
import TreeClique
import DegreeSquares
import OrderSquares
import BipartiteSquares
import RailSquareTours
import PetersenCounts
import CubicTours
import ThreeTours

-- Triple projections, the tour hull and tight shores.
import ShoreTie
import FacetRelabel
import SingleExit
import ShorePath
import EndpointParity
import BalancedParity
import EndpointPacking
import FullRankTriple
import InsertionPacking
import TriangleLift
import PermutationCenters
import TerminalThreshold
import PackingDenominator
import MinimumTripleFailure
import ToughExample
import TripleNeighbors
import SpanningFace
import ParityCertificate
import PetersenCertificate
import InducedTriple
import SharpProjection
import SharpGraphs
import SharpCrowns
import ValidCliqueTree

-- First closure, integer prices and separation tests.
import CeilingParity
import SupportedTurn
import ObstructionPrices
import FractionalEndpoints
import NeutralExistence
import LayerMinimum
import OddArmErrors
import ProjectionGap
import PrismExactPrice
import IntegerFarkas
import FractionalHamiltonian
import NinePrism
import SubdivisionPrice
import SingleParity
import BoundedClosure
import StableDenominators
import PrismClosure
import TwistFamily

-- Directed and symmetric relaxation gaps.
import SymmetricLift
import EuclideanParity
import ParityMachine
import DirectedParity
import WatsonLimit
import SymmetricLimits
import DirectedSequence
import CoverBound
import StripGap
import RingGap
import CappedGap
import HierarchyLimits
import LowPrice
import BlossomSquares
import PrismSquareRank
import PrismMarginLimit
import PrismRatio

-- Edge and cut certificates, potentials and perturbations.
import BranchingDemidenkoCuts
import KalmansonSeparation
import PathCutTest
import StarCeiling
import CutSearch
import PackingDual
import HyperbolicFractional
import GaugeSwitch
import BinaryPrice
import BinaryOne
import SignedStability
import CutSupport
import SwitchUpper
import HyperbolicBottleneck
import BottleneckSharp
import DiagonalWidth

-- Exact solvers, outliers and size bounds.
import GroupDefect
import EdgeWeights
import TourCostSize
import DictionarySolver
import QuartetExtension
import QuartetAdaptive
import QuartetAdaptivity
import HyperbolicSolver
import AutoSolve
import SharpDirty

-- Checks for proposed cuts and edges.
import CutBits
import NeuralCut
import CutHierarchy
import CutEdges
