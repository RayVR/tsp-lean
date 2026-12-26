# One cyclic label for each city

[Open statements](FourThirds.md) · [Fractional assignments](CyclicTargets.lean) · [Unit distances](LabelTargets.lean) · [Input and scales](NetCovers.md#scales-and-input)

## The question

Can one projection of the cities to a cycle make transport between consecutive classes sufficiently cheap?

**Theorems in Lean.** The two tests below are equivalent to the half-integral four-thirds conjecture at denominator `d = 2`.
For the general conjecture, use all positive integers `d` above a fixed cutoff.
The tests are open. The equivalences do not give the labels.
The [cyclic group test](ShiftTours.md) removes the additive error and the cap on heights.

With [prescribed increments](ResidueLabels.md) the height test applies to real distances on the same cities.
The increments can vary by city. Two residues modulo `h²` suffice for an error of `(4/h)c·x`.

Use the [box input](NetCovers.md#scales-and-input) with `N` cities at positions `uᵢ` and subtour point `y`.
The distance `c(i,j)` is the maximum coordinate difference. Set

```text
R = rs,           B = (4/3)c·y + Nr.
```

For each requested lower bound on the two scales, select `r,s` and the size threshold before the input.
The number `s` of labels can stay fixed for arbitrarily large `N`. Only multiples of `s` are necessary.
For each input select a map `h` from the cities to the residues modulo `s`.

## A fractional assignment

For a fixed map `h` give the ordered pair `i,j` this price.

```text
C(i,j) = min(c(i,j),R)    if h(j) = h(i) + 1 modulo s,
         R                otherwise.
```

Find a nonnegative real matrix `M` with each row and column sum equal to one and

```text
∑ᵢⱼ M(i,j) C(i,j) ≤ B.
```

The [fractional test](CyclicAssignment.lean) has no cut inequalities, cycle restrictions or connectivity condition on the matrix.
Select the labels and the matrix together.

**Sufficiency.** For fixed labels, [Birkhoff's theorem](PermutationCost.lean) gives a permutation without a cost increase.
Remove all arcs of price `R`. Each remaining step advances by one.
On each cycle the sum of all label changes is zero modulo `s`.
Thus its [length is a multiple of `s`](PathLabels.lean). The remaining reward is `NR` minus the permutation cost.
This gives the [local assignment](NetCovers.md#the-assignment-test).

**Necessity.** A tour has `N` cities. Discard all steps of length `≥ R`.
If the cycle remains, discard one step.
The loss of reward is at most `R ≤ Nr`.

Assign consecutive labels along each path. Complete the partial assignment to a permutation.
Each missing step costs at most `R`.
The [bound](CyclicTargets.lean) follows. The paths can start at different residues.

## A test on unit distances

Put one copy of the nonnegative integer lattice at each label `k`.
Use an integer height `F(k,x)` at each lattice point `x`.

* Each height is between zero and `R`.
* At maximum distance one the heights in the same layer differ by at most one.
* A positive height needs a city of that label at distance less than `R`.

Only a finite set of points can have positive height.
The same labels must give this bound for **all** such functions.

```text
∑ᵢ (F(h(i),uᵢ) − F(h(i)+1,uᵢ)) ≤ B.
```

In each term the position stays fixed. The label advances by one.
There is no matrix to select in this [test](LabelTargets.lean).

### Equality for fixed labels

The [largest total drop](LabelDistances.lean) equals the minimum permutation cost at the prices `C`.
This equality holds for arbitrary finite nonempty sets of integer points and positive parameters.
It holds without a subtour point.

For the upper bound, a [path of unit steps](UnitSteps.lean) between lattice points has minimum length equal to the maximum coordinate difference.
On a step from `i` to `j` the difference `F(h(j),uⱼ) − F(h(i)+1,uᵢ)` is thus at most `C(i,j)`.
If `h(j) ≠ h(i)+1`, use the bound `R`.
Sum for all steps of a permutation. Each city supplies one positive term.

For equality, take [integer row and column prices](IntegralAssignment.lean) with `pᵢ ≤ C(i,j) + qⱼ` and equality on a permutation.
For existence, maximize `∑p − ∑q`.
Zero prices are feasible. Each permutation cost is an upper bound.

Suppose a set of rows has fewer tight neighbors than rows.
Increase the prices of those rows and those neighbors by one.
Each strict inequality has integer slack of one or more. The increase contradicts maximality. Hall's theorem gives the permutation.

Set `q₀ = minⱼ qⱼ`. For each city `j` put a cone of height `R + q₀ − qⱼ` at `uⱼ` in layer `h(j)`.
The height decreases by one for each unit of distance.
Use the maximum of zero and all cones in the layer.

At its own label city `i` has height `≥ R + q₀ − qᵢ`.
At its next label the height is `≤ R + q₀ − pᵢ` by the dual inequalities.
The total drop is thus `≥ ∑p − ∑q`, the cost of the tight permutation.

## Why the order of choice matters

**Written obstruction.** Give each city a uniform fractional label.
Fix the heights before the labels. Even without the condition on positive heights, cyclic cancellation gives mean drop zero at each position.
There is no information about distances in this bound.

For a direct separation, use `s ≥ 3` cities at mutual distance `R > 0`.
For example, use the vectors `R eᵢ` in the maximum norm.
For each integral choice of labels, put a cone of height `R` at each city in its own layer.
The total drop is `NR`. Each permutation has that same price.

The separation also occurs in each box input. Use cones of height one instead.
Distinct cities are at distance one or more. For each integral map the total drop is `N`.
This gap between the two orders of choice does not refute the target `B`.

The [fractional path obstruction](RailWindows.md) concerns a different problem.
Here the assignment rounds without loss after one common map fixes the price of each arc.

## Relation to unit distance constructions

The [distance coordinates](BoxCovers.md) repeat local differences in translated copies.
The second projection sends each city to a cyclic label.
Unit distances control the variation of the height functions in the maximum norm.
No estimate for the number of pairs in the Euclidean plane enters the proof.
