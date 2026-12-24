# Joint optimization of the repair costs

The [induction](ForkSimple.lean) for the half-integral four-thirds bound has a necessary condition for failure.
One set of prices must give positive excess to **each** test triple on a smaller simple atom.
The same prices must attain equality on an optimal distribution of triples.
Can these two properties hold together at a repair rate above one sixth? This question remains open.

## The test on the smaller graph

Let `G` be a simple graph of degree four.
Each cut with two or more vertices on each side has six or more edges.
Select a root `u`. A row has an edge coloring `x` with two colors and a repair set `H`.
Each color has even degree at each vertex.
After deletion of the root, each color together with the same `H` must connect all remaining vertices.

Number the four edges at a vertex from zero through three.
State zero means one color on all four edges.
In split state `j`, port `j` has the color of port zero, and the other two ports have the other color.
Use one of these [root tests](ForkTests.lean).

* Test zero uses one row for each split.
* Test `s ≠ 0` uses one row in state zero and two rows in the same split other than `s`.

Each position has mass one third. A distribution can mix triples for the same test.
At a fixed price, repeat the cheaper permitted split row.

The comparison uses a root edge `e` and a second edge `f`.
A specified nonroot endpoint `t` of `f` does not meet `e`.
All [ordinary tests](PriceSplice.lean) on the smaller atom have replies at each root.

For a pair of edges give `d` value one for different colors and zero for equal colors.
Write `R = 2 − 3d`. At a vertex write `Rⱼ` for the pair of ports `0,j`.

## Which distributions enter the optimum?

At each ordinary nonroot vertex select one marked pair `0,m`.
Require separation probability `2/3` on this pair and at most `2/3` on the others.
These restrictions apply to the distribution as a whole.
The initial price at each vertex gives a permitted mark.

For the comparison, the separation probability on `e,f` must be `2/3` or more.
After an interior contraction, use a different rule at `t`.
Number its edges with `f` at port one.
Require separation probability `2/3` on `0,1` and `0,2`. Use a maximum of `2/3` on `0,3`.

Minimize the maximum probability `ρ` that an edge belongs to the repair set.
The frequency of one color on one edge can change.
A mixture can use a combination of matchings and omissions.
[Fixed frequencies](ProofAttempts.md#fixed-frequencies-on-a-simple-atom) can give a larger optimum.

The [unpriced comparison](CompareBalance.lean) gives feasibility before a bound on repairs.
For each nonnegative combination of the constraints, a triple has nonpositive total charge.
The [finite alternative](RankBalance.lean) gives a feasible mixture.
Compactness gives the minimum. A second application of the alternative gives the prices below.

## Ordinary tests and the edge budget

Select a root and its order in a graph of degree four.
The [ordinary price criterion](OrdinaryLaw.lean) is equivalent to this distribution theorem.

For each test and each choice of one mark at each nonroot vertex, there is a distribution of rows with these properties.

* The distribution has the specified [root masses](RootMass.lean).
* It satisfies all ordinary separation requirements for the chosen marks.
* Each row uses the same repair set for the two colors. Each edge has repair probability at most one sixth.

The test and the marks determine the requirements. They do not include the comparison. One distribution suffices for all edge prices.

For the forward implication, give a price to each edge budget and to each separation inequality.
Use the two signs at a mark. The resulting star charges are ordinary.
The [finite alternative](AffordableTest.lean) gives one distribution for all the inequalities.

For the reverse implication, select a mark at each star from its price.
Each mean charge is nonpositive. A triple with at most the mean cost gives the price reply.

Thus induction supplies the repair budget on the smaller atom for each ordinary choice of marks.
The open question concerns the cost of the comparison and, after a contraction, a second specified pair.

## One price vector for all alternatives

A failure gives `ρ > 1/6` and nonnegative edge prices `w` with sum one.
Root edges have price zero. The repair probability of each positive edge is `ρ`.
Each other edge has repair probability at most `ρ`.

Let `Cᵥ` be the local state charge and `γ ≥ 0` the comparison coefficient.
The root charge is zero. The [row cost](TestBalance.lean) is

```text
B(x,H) = 6 w(H) + Σᵥ Cᵥ(x) + γ R(e,f).
```

The total cost of each triple is `18ρ` or more. The excess above three is `3(6ρ−1)` or more.
The optimal mixture has mean row cost `6ρ`.
Each row of positive mass has minimum cost for its position.
The alternative can change the colors, the permitted split and the repair set together.

Each vertex has mean charge zero. The comparison has mean charge zero too.
For each alternative mixture with nonpositive mean charge, the mean repair price must be `ρ` or more.
This lower bound holds even for a mixture that uses no row of the optimal distribution.

## Restrictions from the vertex prices

Write `Zⱼ` for the price of state `j` at a nonroot vertex.
An ordinary price has nonpositive split sum.
At most one of the three quantities `Z₀ + 2Zⱼ` can be positive.

The [ordinary generators](StarBalance.lean) are `Rₘ` and the three charges `−Rⱼ`.
A nonnegative combination dominates the initial ordinary charge for a permitted mark.
The combination is admissible. Its split sum is zero.
At the optimum the coefficient of `Rⱼ`, with its sign, is `(Z₀ + 2Zⱼ)/6`.
Complementary slackness gives [exact separation](RootBalance.lean) on each pair with a nonzero coefficient.

Let `δ = 6ρ − 1 > 0`.
With ordinary prices at all vertices, [the comparison](CompareBalance.lean) satisfies `2γ ≥ δ`.
Indeed, an ordinary triple has cost at most three before the comparison. The comparison can add at most `2γ` per row.
Thus `γ > 0` and the separation probability is `2/3`.

At a [contracted vertex](WeakBalance.lean) the first two coefficients can be positive or negative.
The third is nonpositive. Each of the first two pairs has two signs. This forces equality for each pair.
The comparison coefficient can vanish.

Here the sum of the edge prices is one. The [initial contraction](ForkPairPrices.lean) uses a different scale.

The [remaining price bound](WeakGap.lean) is

```text
δ ≤ 2γ + max(0, min(Z₀ + 2Z₁, Z₀ + 2Z₂)) / 3.
```

## The loss for each choice of mark

Write `S` for the comparison separation probability of an alternative distribution with the edge budget.
With ordinary prices, each such distribution that gives nonpositive mean to each star must satisfy

```text
δ ≤ γ (2 − 3S).
```

Thus `S ≤ 2/3 − δ/(3γ)`.
This holds for each distribution with the specified root masses, the edge budget and the ordinary marks from the prices.

After a contraction, keep the ordinary marks at all nonroot vertices other than `t`. At `t` put `Aⱼ = Z₀ + 2 Zⱼ`.
Let `Sⱼ` be the separation probability of ports `0,j`. Put `dⱼ = 2/3 − Sⱼ`.
Let `Q` be the monochrome probability at `t`.
The [signed bound](WeakTransfer.lean) for each such distribution is

```text
2(δ − γ(2 − 3S)) ≤ A₁ d₁ + A₂ d₂ + A₃ d₃,
d₁ + d₂ + d₃ = 2Q.
```

Select one of the first two pairs as an ordinary mark. Write `j` for the other pair.
The marked deficit vanishes. All deficits are nonnegative and `A₃ ≤ 0`. Thus

```text
δ ≤ γ(2 − 3S) + max(0, Aⱼ) Q,    Q ≤ 1/3.
```

[Each mark gives a distribution](OrdinaryLaw.lean). Use `Q ≤ 1/3` and `S ≥ 0` for each mark to obtain the scalar inequality above.
If `δ > 2γ`, each such distribution must give positive probability to a monochrome star at `t`.
If `γ = 0`, then `A₁ ≥ 3δ` and `A₂ ≥ 3δ`.
The prices stay the same for the two marks. The distributions can differ.

## All price levels

Delete the root. For a set `P` of paid edges, add all other edges to each color.
Let `D(P)` be the sum of their component counts less two.
A [minimum repair](RepairLevels.lean) uses `D(P)` edges of `P` when `P = {e : w(e) > l}` and `l ≥ 0`.
Each paid repair joins components of the opposite color. A cheaper replacement would contradict minimality.

For the same optimal distribution the [rank inequalities](LevelBalance.lean) give

```text
E[D(Q)] ≤ ρ |Q|                                     for every edge set Q,
E[D(P)] = ρ |P|                                     at every threshold,
E[D(P) − D(P ∖ K)] ≥ ρ |K| > |K|/6                 for every nonempty K ⊆ P.
```

Contract the free edges at each threshold.
Let `k` paid edges connect the same two components.
A row can use at most one of these repairs. If it does, all `k` edges have the same color.
Thus the probability of [agreement on all of them](LevelSupport.lean) is `kρ` or more.
A pair with separation `2/3` or more cannot become parallel while the two edges remain paid.

The [ordinary induction](ForkAgreement.lean) also gives these conditions before vertex removal.
Its single failed root test forces the agreement and connectivity restrictions at each nonroot vertex.
The [smaller comparison](ForkSimple.lean) uses its own optimal prices and distribution.
No assertion identifies the two distributions across removal.

## Alternative distributions at all levels

Keep the prices and the root test. Use an arbitrary finite distribution `q` of even colorings.
For test zero each split must have mass one third.
For a nonzero test `s`, state zero must have mass one third and state `s` must have mass zero.
These [root masses](RootMass.lean) suffice to compare costs.
For a nonzero test a cheapest permitted split row can fill the two split positions.

Let `c` be the sum of all vertex charges and the comparison charge. Write `β = ρ − E_q[c]/6`.
The mean price of minimum repairs for `q` is `β` or more.
The [level comparison](LevelTrade.lean) gives a stronger statement.

* Some nonempty price level `P` has `E_q[D(P)] ≥ β |P|`.
* If `E_q[D(P)] ≤ β |P|` at each level, equality holds at **each** level.

Select a minimum repair for each coloring. Its paid count is the deficit at each level.
Multiply each mean count by the gap between adjacent prices, with zero as the first endpoint.

The products sum to the mean repair price. The same sum for `β |P|` gives `β`.
Each gap is positive. Thus a strict decrease at one level needs a strict increase at a different level.

## Monochrome cuts at the same prices

Delete the root. In each row a paid edge is **critical** if a monochrome cut in `P` contains the edge.
This occurs exactly when the opposite color and the free edges do not connect the ends.
The selected repair can omit a critical edge.

Write `m = |P| > 0`. Let `K` count the critical edges and `D = D(P)`.
Contract only the free edges. Let `Z` count singleton parts with a monochrome star before root deletion.
The [row count](CriticalCuts.lean) and its [mean inequality](CriticalMean.lean) give

```text
D = 0   or   3D + 1 ≤ K + Z,
3m E[D] ≤ (m−1) E[K] + m E[Z].
```

**Proof.** Fix one color. If its deficit is positive, it has two or more components.
Each part with two or more vertices has six or more edges on its boundary before root deletion.

A singleton has boundary four. At most one of those edges goes to the root.
Parity forces all four edges to have the other color. The singleton also survives contraction of the free edges.

For deficit `d > 0`, let `z` count these singletons. Let `k` count paid edges between the parts.
The sum of the boundaries is between `6(d+1) − 2z` and `2k + 4` inclusive.
Thus `3d + 1 ≤ k + z`. The two colors count disjoint critical edges and disjoint singletons.

Add the bounds. Since `K ≤ m`, the indicator of `D > 0` is `K/m` or more. Take the mean.

**Two consequences for a failure.** Let `b` count the parts after contraction of the free edges.
Their boundaries give `4b ≤ 2m + 4`. The two consequences use the same price vector.

| Distribution | Bound on the mean number of critical edges |
|---|---|
| Optimal distribution | `E[K] > m/3` at **each** nonempty level |
| Each alternative below | `E[K] > (5m+1)/12` at **some** nonempty level |

At the optimum, each nonroot vertex has a pair with separation probability two thirds.
Thus `E[Z] ≤ b/3 ≤ m/6 + 1/3`. Use `E[D] = ρm > m/6` in the mean inequality.

For the second bound use an alternative with the specified root masses and nonpositive mean charge.
Select one vertex in each free part. Assume the sum of their monochrome probabilities is at most `(b+1)/6`.
The representatives can change with the partition. This gives `E[Z] ≤ m/12 + 1/3`.
At a level with `E[D] ≥ βm > m/6`, the mean inequality gives `(m−1) E[K] > 5m²/12 − m/3`.

[Such alternatives exist](CriticalComparison.lean) for each type of comparison.
The comparison has separation probability two thirds. The mean vertex charge is nonpositive.
The specified vertex has zero monochrome probability. Select it in its part.

At most two other vertices have a probability above one sixth. Each has probability at most one third.

The [induction](ForkSimple.lean) needs [the two cut bounds](CriticalRoot.lean).
The argument leaves open how to select an alternative that avoids the second bound at all levels.

## Rows that require a price increase

Use ordinary star prices and a positive comparison coefficient `γ`.
Use a distribution with the edge budget, the root masses and nonpositive mean total star charge.
Such a distribution exists by the ordinary tests and the marks from the prices.

The cost before the comparison is `A(x,H) = 6w(H) + Σᵥ Cᵥ(x)`.
Select a nonnegative allowance `ε`.
Let `S` contain the rows with equal colors on the comparison that satisfy this condition.

> Each replacement with the same root state and different colors on the comparison has cost above `A(x,H) + ε`.

The replacement may change all colors and all repairs. It must keep parity and connectivity.
The [lower bound on the mass of S](PriceWitness.lean) is

```text
δ + γ − ε ≤ (3γ − ε) Pr(S).
```

On `S`, keep the row. On each other row, select a version with different colors at the permitted cost.
The comparison adds `2γ` on `S` and `−γ` elsewhere.
The initial mean of `A` is at most one. The mean with the comparison is `1 + δ` or more.

At zero allowance, `Pr(S) ≥ 1/3 + δ/(3γ)`. Thus the cost must increase on more than one third of the mass.
The increase can occur in the repair price, the state price or the sum of the two.

## Paths and the signs of the state prices

Write `aᵥⱼ = (Z₀ + 2 Zⱼ)/6`. A [normalized star charge](PairCharges.lean) equals `Σⱼ aᵥⱼ Rⱼ`.
At an ordinary vertex, select the pair with positive coefficient as the mark if there is one.
Each other pair has a nonpositive coefficient.

Delete the root. Split a vertex into two halves, one for the marked pair and one for the other two ports.
Keep each vertex of a set `B` unsplit. Its price is `p(B) = Σᵥ∈B max(0,aᵥₘ)`, where `m` is the mark at that vertex.
Each vertex with no positive coefficient can stay unsplit at zero cost.

Remove a set `D` of interior edges.
Let `T` consist of other interior edges that connect the ends of each removed edge in the split graph.
The paths can overlap. Count each edge of `T` one time.
The [induction](ForkSimple.lean) gives the [path bound](PathBound.lean) for each permitted choice.

| Prices | Required splits | Removed edges | Necessary inequality |
| --- | --- | --- | --- |
| Ordinary | No compulsory split | `f` | `δ + 2w(f)/3 ≤ 10w(T)/3 + p(B)` |
| Contracted | Split `t` into `01,23` | `f = q₁` and `q₂` | `δ + w(f) + w(q₂) ≤ 5w(T) + p(B)` |
| Contracted | Split `t` into `02,13` | `f = q₁` and `q₀` | `δ + w(f) + w(q₀) ≤ 5w(T) + p(B)` |

Here `qⱼ` denotes edge `j` at the contracted vertex. The two contracted tests use the same prices.
They apply even if `γ = 0`. All removed edges must be interior.
If one of those edges meets the root, that test gives no restriction.

At zero price, keep all vertices with no positive mark unsplit. Keep the specified split at `t` after contraction.
Delete the removed edges and all other edges of positive price.
The ends of some removed edge must be on opposite sides of a [cut](PathBound.lean).
With ordinary prices a free `f` must be a bridge in the split graph of free edges.

### One even change

A path for `f`, together with `f`, gives an even edge set `Y` through `f` that avoids the root.
At a split vertex `Y` uses zero or two edges of the mark.
An exchange of colors on `Y` reverses the comparison and preserves the root state.

Use the [ordinary tests](OrdinaryLaw.lean) to meet the edge budget.
For pairs that keep the same agreement, select the mark at the positive coefficient if necessary.
The mean of all these retained charges is nonpositive.

Count the initial row, its reversal and one of these two versions again.
For the third copy select different colors on the comparison.
The mean comparison charge is zero.
If the agreement of a pair changes, the first two values of `R` sum to one.
Its [mean charge](PairSwitch.lean) is its coefficient for equal colors in the third copy and zero for different colors.
Thus only a positive coefficient at a vertex of `B` can increase the mean.

Keep the initial repair in the first copy.
For each other copy, replace the repairs on `K = D ∪ T` by `T`. It connects the ends of all edges of `K`.
The [edge budget](SwitchBarrier.lean) on the complement of `K` gives mean cost at most

```text
1 + (2/3)(6w(T) − w(K)) + p(B).
```

Comparison with `1 + δ` gives the ordinary path bound.
The cost identity also permits different repairs on `K` for each row and each copy.

### Two independent changes

At the contracted vertex keep one of the two specified pairs. The other pair is the second target.
Each [path](PairPaths.lean) gives an even change through its removed edge that avoids the other removed edge.
The first change reverses the comparison.
The second preserves the comparison and reverses the second target.

Select an initial distribution as above for all pairs that keep the same agreement in each change.
At each vertex at most one such pair has a positive coefficient.
For each row, select a combination of the two changes with equal colors on each target.
Use the [other three combinations](TwoSwitches.lean) with equal mass.

For each changed pair, two combinations give equal colors and two give different colors.
Its separation probability on the three selected combinations is one third or two thirds.
Each target has probability two thirds. All other changed pairs with positive coefficients are at vertices in `B`.

Replace the repairs in `K` by `T` in all three copies.
The mean cost is at most `1 + 6w(T) − w(K) + p(B)`.
Comparison with `1 + δ` gives the two contracted bounds.

The locations of the positive prices must satisfy these inequalities.
It remains open whether the same prices can also satisfy all component and cut bounds.
