# One triangle and one other odd cycle

[Metric bounds](MetricBounds.md#integral-triples-for-half-integral-inputs) · [Tour mixtures](SplitTours.md#connected-parity-cuts) · [Limits](ProofAttempts.md#the-cost-of-one-successful-orientation)

**The two questions below use the same family of extreme points.**
Their conclusions differ. The two questions remain open.

| Required result on this family | Equivalent general problem |
| --- | --- |
| For each metric, find a tour of cost at most `ρ c·x`. All path steps can have cost zero. | [The metric bound at ratio ρ](TwoCycleReduction.lean) on all half-integral subtour points. One path length `L ≥ 1` suffices. |
| For each input, find one admissible orientation with its projection in the tour hull. | [Connected parity cuts at one third](OrientationTest.lean) on all loopless quartic multigraphs of minimum cut four. One length `L ≥ 2` suffices. |

For the first question set `ρ = 4/3` and `L = 1`.
Each city has two incident edges of weight one half and one edge of weight one.
The unit edges give a perfect matching of cost zero.
For the second question set `L = 2`. The two path steps at a label share an interior city.

A third test uses the [mean of opposite projections](OppositeTours.md) at length four.
The two shortcuts across a cap edge can join different components.
Tour membership of this mean suffices for the metric bound at four thirds. The reverse implication remains open.

## What changes in a proof

The metric question uses one cyclic order of the other cities and a matching.
Each price table can have a different tour. After contraction the walk can use an edge more than one time.
The matching can join distant positions on the cycle. Thus contraction can give the full quartic problem.

At four thirds the [cheaper color test](CheaperColor.md) gives an equivalent objective on one Euler circuit.
Choose the vertices where the color changes at each visit. Their inclusion probabilities must equal two thirds.
Joint choices can depend on the prices. The cheaper of the two colors can use doubled connectors.

The orientation question selects one system of triples before the prices.
Even on this family, that choice implies the [subset condition](ConnectedParityCut.lean) on all loopless quartic graphs of minimum cut four.
There is no known converse from the metric bound to this subset problem.

The [single-cycle reduction](FixedLift/Strict.lean) has one fractional cycle on `4n` cities at denominator two.
It also prescribes two Hamiltonian cycles in the support.
The new reduction uses **`2n+4` cities** at length one. It does not prescribe those Hamiltonian cycles.
Each construction changes the city set.

## The two cycles

Let `x` be a half-integral point on `n ≥ 3` cities.
Give each pair of cities `2xᵢⱼ` edge copies. The graph has degree four and minimum cut four.
An [Euler circuit](SingleRotation.lean) gives a cyclic word of length `2n` with two occurrences of each label.

Select a label `r`. Replace one visit to `r` by two new adjacent labels `u,v`.
Add the triangle `r,u,v`. Each label again has two visits, called ports.
The [permutation proof](TriangleInsertion.lean) gives two cycles of lengths `2n+1` and three.

| Part | Before | After |
| --- | --- | --- |
| One visit on the circuit | `a → r → b` | `a → u → v → b` |
| The other visit to `r` | Unchanged | Unchanged |
| New cycle | None | `r → u → v → r` |

The two edges between `u` and `v` are different copies. Each uses a different port at each end.

**[Minimum cut](InsertionCuts.lean).** First examine the cut on the initial labels.
If this cut is nonconstant, it had four or more crossings.
The change at the first end can remove a crossing only if `r` and `u` have different colors.
The triangle edge `ru` then supplies a crossing. The same argument applies at `v`.

If the initial labels have one color, at least one new vertex must have the other color.
For each pair in `r,u,v` with different colors, the two cycles give two crossings in total.
There are two such pairs. Thus this cut has size four.

## Why the metric bound is equivalent

Replace each label by a path of `L` unit edges. Put a port at each tip.
Give the cycle edges weight one half. The [minimum cut](SubdivisionPoint.lean) gives the subtour inequalities.
The [odd cycles](RailOdd.lean) give an extreme point. A change on the half edges must have alternating signs.
On an odd cycle this forces zero change.

Send each path to its label. Then send `u,v` to `r`.
Give two cities the distance between their images.
All path steps and the four new cycle edges have zero cost.
The [objective identity](TwoCycleReduction.lean) holds for each symmetric table with zero diagonal.

Each new tour projects to a walk through all initial cities.
[Metric shortcuts](DirectedProjection.lean) give a tour on those cities with the same or lower cost.
In the other direction the two-cycle instance is itself half-integral.
Thus a bound on this family at **one** fixed positive length suffices.

At an LP optimum the lifted point also minimizes the lifted cost.
Assume that each tour costs more than `ρ c·x`.
A [perturbation](TwoCycleGap.lean) gives a positive strict metric with a unique LP optimum.
The strict inequality persists. The exact ratio and the zero costs can change.

## Why the orientation still requires connected parity cuts

For each label, the path edges have two copies in the doubled graph.
Two distinct heads at a tail [force one arc in each direction](ForcedArcs.lean) on each step.
Each tip has one other outgoing arc. Its head must be a tip.
The [head counts](CapOrientation.lean) give a permutation with the same undirected cycle edges.
Thus the only choices are the directions of the two cycles.

Assume that the projection is in the tour hull.
At each length of two or more, [one exact packing](ScaledPacking.lean) supplies a list of tours.
For each tour, count direct uses and shortcuts together. Keep the cycle edges with count one.
These [single uses](OddCapEdges.lean) connect the labels. Each degree is even.
Each edge occurs with probability at most two thirds.

The [orientation proof](TourOrientation.lean) recovers a cover of the same undirected graph.
This step uses no odd quota at the ports.
Contract `r,u,v` to `r` and discard the four internal edges.
The [remaining rows](InsertionCuts.lean) give connected parity cuts on the initial graph at the same multiplier.

For the other direction, the universal connected parity-cut condition gives the [port quotas](ParityCutTours.lean) on each rotation.
The [tour construction](UniformTripleTours.lean) gives the required mean at each length of two or more.
This direction uses the given orientation of the caps.
The implication from tour membership works for each choice of cycle directions.

The [equivalence](OrientationTest.lean) is for all inputs.
It gives no conclusion that opposite directions have the same tour hull status on a fixed graph.
