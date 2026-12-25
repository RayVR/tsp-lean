# Joint optimization of the repair costs

The [induction](ForkSimple.lean) for the half-integral four-thirds bound has a necessary condition for failure.
One set of prices must give positive excess to **each** test triple on a smaller simple atom.
The same prices must attain equality on an optimal distribution of triples.
Can these two properties hold together at a repair rate above one sixth? This question remains open.
Compare [Wang’s partition test for a fixed law](research/Literature.md#chiaowei-wang-on-finite-certificates-and-the-repair-budget) with the joint choice of colors and repairs.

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

## A test on nested sets without prices

Use the root masses and parity. Add a finite list of inequalities on the means of functions of the coloring.
These can include all the marks and the comparison. A **legal** distribution satisfies these requirements.
There is no repair or price in this definition.

A family of edge sets **passes** if one legal distribution has `E[D(P)] ≤ |P|/6` for each member `P`.
Two families can use different distributions.
A chain is a family of nonempty sets ordered by inclusion.

The [chain theorem](RepairChain.lean) gives an exact test for one legal distribution with repairs of frequency at most one sixth.
This test applies to a nonempty edge set and a graph that stays connected after root deletion.

* The empty family must pass.
* Select a nonempty chain `L` with the restrictions below.
  If each family `L ∖ {P}` passes, `L` must pass.

One legal distribution `p` and one number `ρ > 1/6` must satisfy

```text
E_p[D(Q)] ≤ ρ |Q|           for each edge set Q,
E_p[D(P)] = ρ |P|           for each P in L.
```

The same distribution must also satisfy the count below for each member of the chain.
The new distribution for `L` can change all the edge frequencies.

**Proof.** A distribution that meets the repair budget passes each family.
For the converse, start with a failure. The empty family gives feasibility for the charges.
Joint optimization gives `p`, `ρ` and prices. The nonempty price levels give a chain.

If that chain passes, the alternative distribution has nonpositive mean charge.
Some level must have mean deficit `ρ |P|` or more. This contradicts its budget.

Select a smallest subchain that fails. Each deletion gives a family that passes.
The equalities and the count for `p` apply at each retained level.
Thus the extension statement excludes this failure.

### A count for each order of contraction

At a level `P` contract the free edges. Select a nonempty set `K ⊆ P` in an arbitrary order.
Let `r(K)` be the decrease in the component count when all edges of `K` become free.
Process the edges in order. Count an edge `e` in `B` if it satisfies two conditions.

* It connects two different current components.
* Some edge `f` between them has separation probability `2/3` or more from `e`.

The edge `f` can be in `P ∖ K`. Contract `e` before the next test.

The [order bound](LevelOrder.lean) gives

```text
ρ |K| + Σ_{e∈B} Pr_p[x(e) ≠ x(f)] ≤ r(K),
|K| + 4 |B| < 6 r(K).
```

To see this, make the edges of `K` free one at a time.
An edge can decrease the deficit only for its opposite color. It must connect different components.
If `f` has the opposite color, it connects the two components for that color.

Thus each difference of colors at a counted pair costs one possible decrease.
The total mean decrease is `ρ |K|` or more. The strict inequality uses `ρ > 1/6`.

For example, select all the edges between three components. If eight or more edges connect them, their rank is at most two.
Even one counted pair would give `|K| + 4 |B| ≥ 12`. This also excludes such a pair after the first contraction.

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
| Optimal distribution | `E[K] > (3ρ − 1/6)m > m/3` at **each** nonempty level |
| Each alternative below | `E[K] > (3β − 1/12)m + 1/12 > (5m+1)/12` at **some** nonempty level |

At the optimum, each nonroot vertex has a pair with separation probability two thirds.
Thus `E[Z] ≤ b/3 ≤ m/6 + 1/3`. Use `E[D] = ρm > m/6` in the mean inequality.

For the second bound use an alternative with the specified root masses and nonpositive mean charge.
Select one vertex in each free part. Assume the sum of their monochrome probabilities is at most `(b+1)/6`.
The representatives can change with the partition. This gives `E[Z] ≤ m/12 + 1/3`.
Use the level with `E[D] ≥ βm`, where `β = ρ − E_q[c]/6 > 1/6`.
The mean inequality gives `(m−1) E[K] ≥ (3β − 1/12)m² − m/3`.
This is above `(m−1)((3β − 1/12)m + 1/12)`.

[Such alternatives exist](CriticalComparison.lean) for each type of comparison.
The comparison has separation probability two thirds. The mean vertex charge is nonpositive.
The specified vertex has zero monochrome probability. Select it in its part.

At most two other vertices have a probability above one sixth. Each has probability at most one third.

The [induction](ForkSimple.lean) needs [the two cut bounds](CriticalRoot.lean).
The argument leaves open how to select an alternative that avoids the second bound at all levels.

## One budget for all color changes

Use the optimal distribution for one test that fails. The result applies before removal and to the two types of comparison.
Delete the root for all connectivity tests.
Let `F(A)` be the minimum cost to connect the graph when the edges of `A` are free.
Write `M = F(∅)` for the minimum cost of a spanning tree.

### How many edges can change together?

Let `P` be the set of edges of positive price. Contract the other edges.
Write `r + 1` for the component count of the zero price edges.
The [partition bound](ColorBoundaries.lean) gives `2r ≤ |P|`.
Its weighted version gives `2M ≤ 1`.

Consider one row of positive mass with color classes `X₀,X₁` and repair `H`.
The [minimum cost identity](RecolorPrice.lean) is

```text
w(H) = F(X₀) + F(X₁),       w(H) + F(H) = M.
```

Each repair edge helps only the opposite color.
The union of the two completions repairs the two colors.

For the second identity, put `K = H ∩ X₀`. Two applications of [supermodularity](BridgeExchange.lean) give

```text
F(K) + F(X₁) ≤ M,          F(H) + F(X₀) ≤ F(K).
```

A completion of `H` gives `M ≤ w(H) + F(H)`.
The zero price edges in `H` can include circuits.

After contraction of `H`, keep a forest of each color that retains all connections.
The two forests together need at most `2(r − D)` edges, where `D` is the sum of the component deficits at `P`.
Indeed, a forest that preserves the connections of `H` also repairs the two colors. Thus its edge count is `D` or more.
Remove the two forests from `P` to get `U`. It contains all paid repairs.

[All colors on U](RecolorMean.lean) can change together. The repair and the zero price edges connect the two colors.
The law has mean deficit `ρ|P|`. Each paid edge has repair frequency `ρ`.
Consequently,

```text
E |U| ≥ |P| − 2r + 2ρ|P| ≥ 2ρ|P| > |P|/3,
E |U ∖ H| ≥ ρ|P| > |P|/6.
```

Each row has its own `U`.
An admissible replacement must also satisfy parity and the root test.

### Costs and credits in each row

Select a sequence of edges for each forest. Start with `H` and the zero price edges.
Charge each forest edge its decrease in `F` when it enters.
Let `q` be the resulting prices, with zero elsewhere. Then

```text
0 ≤ q(e) ≤ w(e),       q(U ∪ H) = 0,       q(X₀) = q(X₁) = M − w(H).
```

The [marginal bound](RecolorPrice.lean) holds for each subset of a forest.
Its total charge bounds the cost decrease from below.
Thus `q(Y)` bounds the cost to restore connections when a set `Y` changes color.

There is also a [credit for new connections](RecolorGain.lean).
Make `Y` free in the two initial colors. The repair `H ∖ Y` suffices.
The difference from the minimum gives the credit

```text
B(Y) = w(H ∖ Y) − F(X₀ ∪ Y) − F(X₁ ∪ Y) ≥ 0.
```

Write `X'ᵦ` for the new color class. For the proof, put

```text
A = (Xᵦ ∩ X'ᵦ) ∪ (H ∩ X'ᵦ),       L = Xᵦ ∪ (H ∩ Y).
```

Since `A ⊆ L`, supermodularity gives

```text
F(X'ᵦ) + F(L) ≤ F(A) + F(Xᵦ ∪ Y).
F(A) ≤ w(H ∖ X'ᵦ) + F(H ∪ (Xᵦ ∖ Y)).
```

The sum of the two costs `F(L)` is `w(H ∖ Y)` or more.
The two completions with `H ∩ Y` repair the initial row.
The two terms `F(H ∪ (Xᵦ ∖ Y))` total at most `q(Y)`.
Thus the new repair costs at most `w(H) + q(Y) − B(Y)`.

Let `c` include all state charges and the comparison term.

For each even replacement `y` with the same root state as `x`, optimality gives

```text
c(x) − c(y) + 6B(Y) ≤ 6q(Y).
```

Let `Y` meet a monochrome cut of edges above level `t ≥ 0`.
Let the cut be disjoint from `H ∩ Y`.
Then `B(Y) > t`. A changed edge gives a new connection for the opposite color.
A path in that color with the initial repair must use a repair edge in the cut.
The new connection permits omission of one such edge.

Let the paid changes be in `U`.
For each such cut, the change must include a repair in the cut or increase the state charge by more than `6t`.
This test works even if all interior prices are positive.

### How many edges can replace a repair?

Select a row of positive mass. For an edge `d`, write `B_d = B({d})`.
This credit is zero on `H` and at most `w(d)` elsewhere.
At each level `t ≥ 0` let `P = {e : w(e) > t}`.
The following [three tests](RepairChoices.lean) are equivalent.

1. `B_d > t`.
2. `d ∉ H` and a monochrome cut in `P` contains `d`.
3. `d ∉ H` and there is an edge `a ∈ H ∩ P` that `d` can replace in the repair.

**Proof.** The previous cut argument replaces one repair in the cut.
A replacement of `a` gives credit `w(a)` or more.

Next, take `d ∉ H`.
If the cut test fails, the opposite color and edges of price at most `t` connect the ends of `d`.
The graph with `d` free can save at most `t`.
If a completion uses `d`, one edge of that connection can replace it.
The cost for the color that contains `d` stays the same.

The credit thus equals the maximum price of a repair edge that `d` can replace.
Use zero for an empty choice. If `P` contains only edges of maximum price, each replacement keeps the repair cost unchanged.

Write `N(t)` for the number of edges that satisfy the three tests.
Each repair in `P` belongs to a [monochrome cut](LevelSupport.lean) in `P`.
Thus `N(t) = K − |H ∩ P|`.
The [bounds at all levels](RecolorLevels.lean) give, for `m = |P| > 0`,

```text
E N(t) > (2ρ − 1/6)m > ρm = E |H ∩ P|.
```

Sum the counts with the lengths of the price intervals.
Include the credit values in the list of endpoints. The sum of all edge prices is one. Thus

```text
E Σ_d B_d > 2ρ − 1/6 > ρ.
```

These are individual alternatives. Two can replace the same repair edge.
An individual change of color can also violate parity.
The count alone gives no family of legal changes with the sum of the individual credits.

### Joint credit for even changes

One distribution of changes gives a positive [mean credit](CommonCredit.lean) for all rows together.
The distribution is independent of the initial row and the price level.
For each change `Y`, parity and the root colors stay the same.

Select a minimum spanning tree `F` of the interior graph.
Each edge in `F` changes with probability `2/3`. Each other interior edge changes with probability `1/3`.
Deletion of the root leaves three or more edges on each cut between nonempty sets.
The [parity theorem](InteriorChanges.lean) gives these probabilities for all edges at the same time.

**The choice of a repair.** The same `F` contains a cheapest repair `R` for each coloring.
For the proof, let `T` be a connected edge set and let `H` be a repair.
For each set `P` of paid edges, write `r(P)` for the deficit of the free edges.
Write `r_H(P)` for the deficit after the addition of `H`.
The sum `D(P)` of the two color deficits satisfies

```text
D(P) + r_H(P) ≤ r(P) ≤ |T ∩ P|.
```

For the first inequality, add a forest of `H` after contraction of the free edges.
The forest repairs the two colors.
The [packing theorem](RepairPack.lean) [divides T](TreeRepairs.lean) into a repair `R` and a set that connects `H`.
For a cheapest `H` this gives

```text
w(R) − w(H) ≤ w(T) − M,
|R ∩ P| − |H ∩ P| ≤ |T ∩ P| − r(P).
```

Set `T = F`. The first bound gives the required minimum.

**Equal prices.** Let `P` contain exactly the edges with price above `t`.
Select a subset `K` of the edges of price `t`.
The minimum use of `K` by a cheapest repair is `D(P ∪ K) − D(P)`.
A small [price increase](RepairTies.lean) on the specified edges keeps all strict cost comparisons between subsets.
The new level at `t` is `P ∪ K`. One increase suffices for one subset at each price.

For `K` disjoint from `T`, the repair in `T` gives `D(P ∪ K) ≤ |R ∩ P|`.
Thus one [cheapest repair](TreeChoices.lean) uses at most `|T ∩ P| − r(P)` edges in `Tᶜ` at each price `t`.
All its edges of maximum price are in `T`.
The [two disjoint connections](TraceFee.lean) give two cheapest repairs that share no edge of maximum price.

**Credit calculation.** For a row of positive mass, use its initial repair `H` and a cheapest repair `R ⊆ F`.
After `Y` becomes free, `R ∖ Y` repairs the two initial colors.
Calculate the mean for the changes. The [remainder formula](ChangeMean.lean) gives

```text
3 E_Y B(Y) ≥ 3 E_Y [w(H ∖ Y) − w(R ∖ Y)]
           = w(H) + w(H ∖ F) − w(R) = w(H ∖ F).
```

At each threshold, `H` and `R` each have `D(P)` edges in `P`.
The same calculation bounds the decrease in the repair count.
Let `m = |P|`. Calculate the mean for the initial rows too.

```text
3 E B(Y) ≥ ρ(1 − M) ≥ ρ/2,
3 E [|H ∩ (P ∖ Y)| − D(P ∖ Y)] ≥ ρ(m − r(P)) ≥ ρm/2.
```

The last inequalities use `2M ≤ 1` and `2r(P) ≤ m`.
The estimates give joint credits for the initial colors with `Y` free.
A change of colors can increase the cost of connections and state charges.

### A fractional packing of changes

Let `Q = E q` and `b(Y) = E B(Y)`. The [same vector](RecolorMean.lean) works for each change.

```text
0 ≤ Q(e) ≤ (1 − ρ) w(e),      Σₑ Q(e) = 2(M − ρ) ≤ 1 − 2ρ < 2/3.
```

Use a fixed even set `Y` with no root edge. Use its indicator as a coloring.
For each active pair, the colors are different with probability two thirds.
The [mean decrease](RecolorSigns.lean) in state charge is `(c(Y) − c(0))/3`.
The comparison adds `−3γ` to `c(Y) − c(0)` if `Y` separates its two edges.

Give each such set a nonnegative weight `a(Y)`.
If the total weight on each edge is at most one, then

```text
c(Y) − c(0) + 18 b(Y) ≤ 18 Q(Y),
Σ_Y a(Y) [c(Y) − c(0) + 18 b(Y)] ≤ 18(1 − 2ρ) < 12.
```

Multiply the probabilities in the tree construction by `3/2` to obtain such a packing.
Its total credit is `ρ(1 − M)/2 ≥ ρ/4` or more.
This lower bound alone is too small to contradict the budget.
Also, a change independent of the row can decrease the comparison probability.

### Joint credit with an exact comparison

Let `e` be a root edge and let `f` be an interior edge.
An independent change that includes `f` with probability `a` decreases a tight separation probability from `2/3` to `2/3 − a/3`.
Use [two distributions](ComparisonCredit.lean), one for each initial comparison result.
The distribution for each row of positive mass gives new separation probability `2/3`.

**Tree selection.** Select a minimum tree `F` that omits `f` if possible.
For each row, divide `F` into a cheapest repair `R` and a completion `F ∖ R` of the initial repair `H`.
Then `H ∪ (F ∖ R)` is connected and costs at most `w(H) + w(F) − w(R) = M`.

If `R` uses `f` and `H` omits it, this gives a minimum connection without `f`.
That contradicts the [choice of the tree](TreeComparison.lean). Thus `f ∈ R` implies `f ∈ H`.

Set `B = F ∪ {f}`. In each distribution change the edges of `A` with probability `2/3`.
Use `1/3` for the other interior edges. Each change is even and leaves the root edges unchanged.

| Initial colors on `e,f` | Set `A` | Probability of a change on `f` |
|---|---|---|
| Equal | `B` | `2/3` |
| Different | `F ∖ {f}` | `1/3` |

For each distribution `A ⊆ B` and `R ∖ A ⊆ H ∩ B`. Thus the [credit calculation](ChangeMean.lean) gives

```text
3 E_Y Bᵢ(Y) ≥ w(H ∖ A) − w(R ∖ A) ≥ w(H ∖ B).
```

Here `Bᵢ(Y)` is the credit in row `i`. The set `B` is the same for all rows.
Replace the prices by counts above a threshold to get the same bound on the number of repairs.

**The price available for credit.** Select a nonempty level `P` with `m` edges.
A [paid cut](LevelRepair.lean) above this threshold separates two free parts.
Each of the `r(P) + 1` free parts has a boundary of three or more interior edges.
Thus [the tree and the specified edge](TreeOutside.lean) satisfy

```text
3 |B ∩ P| ≤ 3(r(P) + 1) ≤ 2m,       w(B) ≤ 2/3.
```

The price bound follows by summation on the same levels.
Each positive edge has repair probability `ρ`. The mean bounds become

```text
E Bᵢ(Y) ≥ ρ/9,
E [|H ∩ (P ∖ Y)| − D(P ∖ Y)] ≥ ρm/9.
```

These bounds keep the comparison for an interior edge. The proof gives no bound of zero on the mean charge at the other pairs.
It also leaves the cost of new connections open.

### Joint credit with all ordinary charges

Assume ordinary prices at all nonroot vertices and an interior comparison edge `f`.
One [distribution of new colorings](MarkedCredit.lean) gives all three properties below.

* The distribution has the required root masses and separation probability `2/3` on `e,f`.
* Each vertex charge has nonpositive mean.
* The sum of the credits for the two orientations has mean `ρ/72` or more.
  At each level with `m` paid edges the same distribution gives a mean count of `ρm/72` or more.

The new coloring is independent of the initial row. The two root states can be different.
These are [gross credits](ProofAttempts.md#the-cost-in-the-opposite-direction). The price of the new connections remains open.

**Choice of frequencies.** For test zero omit `e`. For a nonzero test omit `f`. Write `d` for the omission.

At each nonroot end of `d`, put its mate in `K`. Use the marked split to find this mate.
For a nonzero test, mark the prohibited split at the root. For test zero use the first split.
If `d` meets the root, include `f` in `K`. Thus `|K| ≤ 2`.

Select an arbitrary interior matching disjoint from `K`.
[Assign frequency](SelectiveRates.lean) zero to `d`, one third to the other matching edges and two thirds elsewhere.
Each marked half that contains `d` has a mate of frequency two thirds.
The frequency sum on each other half is two thirds or more.
The cut inequalities for the split graph give even rows with marked separation probability two thirds.

In units of thirds, the sum at a star is odd or all its rates are even.
The other pairs have separation probability two thirds or less.
The [root counts and the signed coefficients](SelectiveLaw.lean) give the required masses and the charge bounds.

Select an arbitrary set `D` of interior edges disjoint from `K`.
If the number of vertices is even, use a matching cover with frequency one quarter.
If the number is odd, first delete the root. Pair its edges.
The cover on the smaller graph retains that frequency on each interior edge.

Use the intersection of each matching with `D`. Keep `d` at frequency zero.
The [mixture](FlexibleRates.lean) gives the other edges frequency `7/12` in `D` and `2/3` elsewhere.

**Two minimum repairs.** Select a minimum tree `T` that omits `d` if possible. Let `D` contain all interior edges that are not in `T ∪ K`.
For each initial row `x` with minimum repair `H`, select a cheapest repair `R ⊆ T` with `d ∈ R` only if `d ∈ H`.

Write `Xₐ,Yᵦ` for the color classes of the initial row `x` and the new row `y`.
Let `F(A)` be the minimum connection price after root deletion with `A` free.
Use the symmetric sum

```text
J(x,y) = Σₐ,ᵦ F(Xₐ ∪ Yᵦ).
```

For one initial color, the two changes from `x` to `y` and to its complement give the two terms with that color.
Write `r(x)` for the minimum repair price. The [sum of the two credits](SelectiveCredit.lean) is `r(x) − J(x,y)`.

Make `Y₁` free and use `R`. Make `Y₀` free and use `H`. This gives

```text
J(x,y) ≤ w(R ∖ Y₁) + w(H ∩ Y₁),
r(x) − J(x,y) ≥ w(R ∩ Y₁) − w(H ∩ Y₁).
```

At constant frequency the two expectations cancel because `w(H) = w(R)`.
The omission can only help. The decrease from `2/3` to `7/12` affects only `H`.
Thus the mean credit for this row is `w(H ∩ D)/12` or more.
The argument also applies to counts at each price level. The two minimum repairs use equal counts at each level.

**The fraction in `D`.** Each [nonempty level](LevelFour.lean) has four or more edges.
Each paid edge has a cut in the level. Such a cut has three or more edges.
If the level has three edges, this cut uses all three and isolates a vertex.

For a repair on that cut, parity forces agreement on all four edges of the star.
Its probability must be `3ρ > 1/2`. The marked pair bounds this probability by `1/3`.

At a level `P` of size `m ≥ 4`, write `k = |T ∩ P|`.
The two cut bounds give `2k ≤ m` and `3(k + 1) ≤ 2m`.
Thus `k + 2 ≤ 5m/6`. For `m = 4,5` use integrality.

It follows that `|P ∩ D| ≥ m/6`. Each edge in this set has repair probability `ρ`.
The sum across the levels gives the stated credit in price and in count.

**The opposite direction.** The exact change in price is

```text
r(y) − r(x) = [r(y) − J(x,y)] − [r(x) − J(x,y)].
```

Let `A ≤ 0` be the mean sum of vertex charges for the new distribution.
In a failure the [credit from `y` to `x`](MarkedCredit.lean) has mean `ρ/72 − A/6` or more.
At some nonempty level it also has mean count `(ρ/72 − A/6)m` or more.
This last step uses optimality across all test triples. The new distribution can violate fixed edge frequencies.
The argument does not include the second marked pair at a contracted vertex.

## A direct bound on the repair cost

Use an interior comparison edge `f` and ordinary prices at all vertices.
Let `M` be the minimum tree price after root deletion. For test zero, omit `d = r(k)`. For a nonzero test, omit `d = f`.

Let `A` be the mean total vertex charge of the new distribution. As before, `A ≤ 0`.
This time a single distribution gives the full [repair bound](TreeBill.lean)

```text
6 E r(y) ≤ 5M − 3w(d).
```

In a [failure](TreeObstruction.lean), `5M ≥ 6ρ − A + 3w(d) > 1 + 3w(d)`.
Thus `M ≤ 1/5` prevents failure here.
The bound permits larger tree prices. The general repair budget remains open.

**The two connected sets.** Use the same set `K` of at most two edges as in the matching argument.
After root deletion, a [spanning tree](PinnedTrees.lean) disjoint from `K` has a connected complement.
Let `B` be a set of edges disjoint from `K`.
Write `k(B)` for the component count after deletion of `B`, less one.
The usual cut sum gives `2k(B) ≤ |B|`.

The second tree can use `K` for free. Its labels agree on `K`.
If the first labels also agree on `K`, the bound suffices for the two label counts.

If the first labels disagree on an edge of `K`, its ends are different. The cut bound of three gives `B ≠ ∅`.
The two ends are in one part after deletion of `B`.
If there are other parts, the boundary of this part before root deletion has six or more edges.
All other parts have four or more. Thus `2k(B) < |B|`, also for `k(B) = 0`.

The first label count uses `2k(B ∪ K) ≤ |B| + 2`. The two integer bounds give `k(B) + k(B ∪ K) ≤ |B|`.
This proves the [partition test](RepairLaw.lean) with `K` free only in the second copy.

Reserve `d` for the first set. If the other set needs `d`, [replace](BridgeExchange.lean) it with one tree edge.
The result is a forest `T` disjoint from `K`. The set `T ∪ {d}` and its complement are connected.

**The two groups.** [Divide](ForestRates.lean) the edges of `T` other than `d` into two groups.
At each vertex of positive even degree, put one edge in a group of its own.
At an odd degree, keep all the edges together.
The groups have zero or odd degree at each vertex.

Each forest edge has the same group name at its two ends.
For each edge, select a cut that meets the forest only at that edge.
If the names differ, reverse them on one side of the cut.

Give one group frequency `1/3` and the other `2/3`. All unassigned edges apart from `d` have frequency `2/3`.
The [parity argument](SelectiveRates.lean) uses only zero or odd degree in the low group.
An [equal mixture](TreeRates.lean) of the two choices gives frequency `1/2` on `T` apart from `d`.
It gives the root masses, exact separation `2/3` on the comparison and a nonpositive mean charge at each vertex.

**Payment for the two colors.** Let a color include each edge of a connected set with probability `1 − a` or more.
Its mean connection cost is at most `aM`.

Use the [forest charges](RecolorPrice.lean) on that set. Their sum is `M`. The charges of the edges without this color suffice for each repair.
First contract the edges that always have this color.

The first color has `d` with certainty. Its mean cost is at most `(M − w(d))/2`.
In fact, a [cut at the price of the edge](TreeSaving.lean) gives the full saving `w(d)`.
The other color has mean cost at most `M/3` on the complementary set.
The sum gives the bound.

**All price levels.** For each price level `P`, let `m = |P|` and `k = k(P)`.
With all other edges free, the same argument gives

```text
6 E D(y,P) + 3 [d ∈ P] ≤ 5k.
```

Optimality across all triples gives `(6ρ − A)m + 3 [d ∈ P] ≤ 5k` at some nonempty level.
Before a removal, there is no comparison. For a nonzero test, select an edge `f` of maximum price.
Each nonempty level contains `f`. Thus a failure of the [ordinary test](TreeObstruction.lean) gives

```text
5M > 1 + 3 maxₑ w(e),        m + 3 < 5k at some level with m ≥ 4.
```

Test zero gives `5M > 1` and `m < 5k` at some such level.
No frequency is fixed in the optimization that gives the lower bound.
Only the alternative distribution uses the two groups.

## A choice of omissions at the same prices

Let `D` be a set of edges. Give each edge of `D` color zero in all rows.
Give each other edge color one with probability `2/3`.
At each vertex, prescribe a pair with separation probability `2/3`.
Split the vertex into that pair and the opposite pair, with a link between them.

**Exact cut test.** Delete `D` from the split graph. Keep all the links.
[The frequencies are possible](OmissionRates.lean) if and only if no cut has size one.
The graph can be disconnected. Each remaining edge and each link must occur in some even row.
This proves necessity.

For sufficiency, use the odd pattern inequalities on each cut.

Let the pattern have a single bit one. On a deleted edge its error is one.
On a live edge its error is `1/3`. A second live edge gives error `2/3`.
Three or more specified ones cost one or more.
The [cut theorem](ManyPairs/LocalLaw.lean) gives the rows.

**Root and prices.** For test zero, omit one root edge.
For a nonzero test, mark `{r(0),r(s)}` at the root and omit no root edge, or omit two that exclude `r(0)`.
For the comparison, put a single one of its two edges in `D`.
The comparison then has mean charge zero for each scalar price.

At each other vertex with no omission, mark the positive coefficient if there is one.
All other coefficients there must be nonpositive.
At a vertex with an omission, the [signed cost](OmissionLaw.lean) needs no sign assumption.

* For one omission, each of the three pairs has separation `2/3`. The mean charge is zero.
* Two omissions must be in different halves. Their pair has separation zero. The other two have separation `2/3`.
  Thus the mean charge is the coefficient of their pair times two.

By parity, opposite pairs have equal separation.
Write `B(D)` for the sum of the contributions at the vertices with omissions. It bounds the total mean charge from above.

**A legal triple.** Let `F(A)` be the price to connect the graph after root deletion with the edges of `A` free.
Write `M = F(∅)`. The [bound on the mean cost per row](OmissionBill.lean) in a legal triple is

```text
2M + 4(F(D) + F(Dᶜ)) + B(D).
```

For color one, start at `F(Dᶜ)`. Each edge of `Dᶜ` has color zero with probability `1/3`.
The mean increase is at most `(M − F(Dᶜ))/3`.

For color zero, start with `D` free. Each other edge has color one with probability `2/3`.
The mean cost is at most `2F(D)/3`.
The proof uses the [forest charges](TreeBill.lean) for each color and then selects a triple.

In a balanced failure, the bound must be `6ρ` or more for **each** admissible `D`.
At some nonempty level `A` of the same prices, write `k_A(S)` for the deficit with `S ∪ Aᶜ` free.
Then

```text
(6ρ − B(D)) |A| ≤ 2 k_A(∅) + 4(k_A(D) + k_A(Dᶜ)).
```

Different sets `D` can use different levels. The optimum has no fixed omission set.
If the two complementary sets connect the interior and `B(D) ≤ 0`, then `2M ≤ ∑ w` suffices.
The [limit at equal prices](ProofAttempts.md#the-limit-of-the-bound-from-omissions) explains why this condition is restrictive.

### The discount from cuts of size three

Keep the same omissions and the same distribution. Let `U = Dᶜ`.
Include the links in each cut count after the split and deletion of `D`.
On a [cut of size three](OmissionRates.lean) each even row uses at most two edges.
The mean is two. Thus **each row uses two**.

For each physical edge `e ∈ U`, let `N(e)` contain all other physical edges in a cut of size three with `e`.
If `e` has color zero, all edges of `N(e)` have color one.
The cut can be at a single half of a vertex. A cut can have a large set on each side.
No assumption of disjoint cuts is necessary.

Select two orders of `U`. Write `Tₑ,Sₑ` for the edges before `e` in the first and second orders.
Write `d(A,e) = F(A) − F(A ∪ {e})`.
The [discount](ForcedFee.lean) is

```text
R(F) = Σ_{e ∈ U} (d(Tₑ,e) − d(Tₑ ∪ N(e),e)
              + d(D ∪ (Sₑ ∖ N(e)),e) − d(D ∪ Sₑ,e)).
```

Each difference is nonnegative by supermodularity.
For the same [legal triple](OmissionBill.lean), the mean of its three row costs is at most

```text
2M + 4(F(D) + F(U)) + B(D) − 2R(F).
```

**Proof.** Let `Z` contain the edges of `U` with color zero in one row.

* Start at `U ∖ Z`. Add the edges of `Z` in the first order.
  At `e`, the free set contains `Tₑ ∪ N(e)`. Thus the price decrease is at most `d(Tₑ ∪ N(e),e)`.
  The sum of the decreases is `F(U ∖ Z) − F(U)`.
* Start at `D`. Add the edges of `Z` in the second order.
  At `e`, the free set is a subset of `D ∪ (Sₑ ∖ N(e))`.
  Thus the decrease is `d(D ∪ (Sₑ ∖ N(e)),e)` or more.
  The sum is `F(D) − F(D ∪ Z)`.

Each edge in `U` has probability `1/3` to be in `Z`.
Subtract the second mean from the first.

Without the restrictions from `N(e)`, the sums are `M − F(U)` and `F(D)` before the factor `1/3`.
Each order counts each price decrease one time. Different edges can use the same forced edge.

**One level for all orders.** In a balanced failure there is a nonempty level `A` with

```text
(6ρ − B(D)) |A| + 2R(k_A) ≤ 2 k_A(∅) + 4(k_A(D) + k_A(U)).
```

First select the level from the mean deficit of the distribution. Then select the two orders.
The inequality must hold for all choices at this level.
A term of the first difference is one if `N(e)` connects the ends of `e` after contraction of the edges in `Tₑ` and `Aᶜ`.
The ends must be in different parts before addition of `N(e)`.
The second difference counts a loss of a connection after removal of `N(e)` from `Sₑ`.

Suppose `2 k_A(∅) = |A|` and the state charges are zero.
The condition `R(k_A) ≥ 2(k_A(D) + k_A(U))` then contradicts the level bound because `6ρ > 1`.
[Edge frequencies alone](ProofAttempts.md#the-limit-of-the-bound-from-omissions) give no such discount.
The general problem is to select the omissions and obtain sufficient discounts at all possible levels.

## How much probability can one row have?

Work on the split graph with the specified edges omitted. All live edges and links have frequency `2/3`.
Each cut has size zero or two or more. Select **one even set** that uses only live edges.
The set gives a row. A missed cut has no edge of this row.

For `0 ≤ α ≤ 1/3` rational, [mass `α` or more](RowCapacity.lean) is possible for this row if and only if
each missed odd cut of size `h` satisfies

```text
3α(h − 1) ≤ h − 3.
```

Thus a row that can occur with positive mass can have mass `1/6` or more.
There is no restriction on the number of vertices. The list length can be a multiple of six.

| Smallest missed odd cut | Maximum mass with limit one third |
| ---: | ---: |
| 3 | 0 |
| 5 | 1/6 |
| 7 | 2/9 |
| None | 1/3 |

**Necessity.** On a missed odd cut, the row contributes zero.
Each other row uses at most `h − 1` edges. The mean must be `2h/3`.

**Sufficiency.** Write `α = (n − k)/(3n)` with `0 ≤ k ≤ n` and `n > 0`.
Use `n − k` copies of the row per `3n` positions.
The proof can multiply all the counts by the same positive integer.

Use the symmetric difference with this row in each other position.
The changes have even degrees. Their denominator is `2n + k`.

A live edge in the specified row must change `n` times. A live edge that is not in that row must change `2n` times.
An omitted edge cannot change. The next cut test gives the remaining positions.

### A cut test for the changes

The [general test](CutCapacity.lean) also works for initial frequencies `0, 1/3, 2/3, 1`.
The specified row must have the fixed colors.
Count `l` edges with initial change frequency `1/3` and `h` with frequency `2/3` on a cut.
The exact conditions on this cut are

```text
h odd               n l + k h ≥ 2n + k,
h even and l > 0    n l + k h ≥ 2n.
```

The pattern of minimum error selects the `h` edges. Its error is `n l + k h`.
If `h` is even, an odd pattern must change one choice or more.
The smallest increase is `k` if `l > 0`. If `l = 0` and `h` is even, the bound holds automatically.
The [parity theorem](ManyPairs/ParityRates.lean) constructs a single list for all cuts.

For the omission law, `l` counts the edges of the specified row on the cut.
This count is even. Two such edges suffice in each inequality.
At `l = 0` only the missed odd cuts remain. The inequality then gives the stated limit.

For arbitrary feasible initial frequencies in thirds, mass `1/6` fails if and only if some cut has `l = 0, h = 3`.
The fixed colors and parity of the proposed row are necessary here too.

The [projection to the graph before the split](OmissionLaw.lean) keeps the reserved mass, root test and bounds on the mean charges.
A comparison across the omission set has separation probability `2/3` as before.

## Which rows can have mass together?

Keep the same split graph after omissions. Select `n` even sets of live edges, with repetitions permitted.
Select an integer `r ≥ 0` with `n+r > 0`.
Give each specified position mass `1/(3(n+r))`. The proof can multiply all counts by the same positive integer.

For each odd cut of size `h`, count all uses `b` of its edges in the specified positions.
The [exact test](PreferredRows.lean) is

```text
b + rh ≥ 2n + 3r.
```

For `r = 0` the specified family has mass one third.
Each odd cut must have mean use two or more in that family.
**Two rows can each have mass one sixth** if and only if their total use on each odd cut is four or more.
Each row must meet each cut of size three.
On a larger odd cut, a row with no uses needs four or more uses from the other row.

**Proof.** For a live edge `e` let `t(e)` count its specified uses.
The other `2n + 3r` positions must include `e` `2(n+r) − t(e)` times.
Thus they must omit it `r + t(e)` times. Deletions stay fixed.

On an odd cut the pattern that includes all live edges has minimum error.
Its error is `rh + b`. Thus the test is necessary.

On an even cut an odd pattern must change a bit.
A deleted edge gives the full required error.
For a live edge `e` the change adds `2n + 3r − 2(r + t(e))` to the minimum error.
The cut has two or more edges and `b ≥ 2t(e)` by parity in each specified row.
Thus the error is sufficient. The parity theorem gives the other positions.

The [projection](OmissionLaw.lean) keeps the required mass of the full family, even when different rows have the same projection.
It also keeps the root test and mean charge bounds.

## A common level for a mixture of omissions

Select a finite list of omission sets `Dⱼ` and probabilities `aⱼ`.
Each group must meet the cut, root and charge conditions of the [omission construction](#a-choice-of-omissions-at-the-same-prices).
The groups can have different splits and different edge frequencies.
Let `B` be the weighted mean of their charge bounds `B(Dⱼ)`.

The [mixture theorem](MixedLevels.lean) gives a **single nonempty level** `P` for this mixture in a balanced failure.
Select the credits below after the choice of `P`.

Select a group. Write `D = Dⱼ`, `U = Dᶜ` and `k(A) = k_P(A)`.
For `S ⊆ P ∖ D` let

```text
F(S) = k(U ∖ S) + k(D ∪ S).
```

This is the sum of the deficits after a transfer of `S` from color one to color zero.
Credits `v(e)` can be positive, zero or negative. Test only nonempty sets `S` with these two properties.

* Each cut of size three after the split and deletion contains at most one edge of `S`.
* For each nonempty proper subset `R` of `S`, `F(R) + F(S ∖ R) < F(S) + F(∅)`.

The test is `F(S) + Σ_{e∈S} v(e) ≤ F(∅)`.
The second property is automatic for a singleton.
For larger sets the cost must increase strictly across each division into two parts.

Write `Fⱼ,vⱼ` for the choices in group `j`. The same level must satisfy

```text
(6ρ − B) |P| ≤ 6 Σⱼ aⱼ (Fⱼ(∅) − (1/3) Σ_{e∈P ∖ Dⱼ} vⱼ(e)).
```

**Proof.** In a row let `Z` contain all paid edges of `U` with color zero.
Each subset of `Z` has the first property.
If the test fails on a subset, select a smallest such subset.
The bounds for its two parts add. Thus it also has the second property, a contradiction.

Each edge of `P ∖ D` has probability one third to be in `Z`.
This gives the term in parentheses as a bound from above on the mean deficit in that group.
Apply the level comparison to the full mixture before the choice of credits.

**A test with counts.** Use `b(e) = 1 − v(e)`.
The sum of `b` on `S` must be no less than the sum of two losses.

* `|S| + k(D ∪ S) − k(D)` counts edges in excess of a forest after contraction of `D` and the free edges.
* `k(U ∖ S) − k(U)` counts the increase in components after deletion of `S` from `U` after contraction of the free edges.

The [two orders](#the-discount-from-cuts-of-size-three) give such credits.
Use the gain at `D` less the loss at `U`.
Include the forced colors in each term.
The proof there applies to each set that satisfies the first property.

### The decrease from a specified row

Select one row in each group before the level test. Use a mass `αⱼ` from the [cut test](#how-much-probability-can-one-row-have).

In one group write `T = P ∖ D`. Let `W` be the edges of `T` with color one in the specified row.
Put `Z = T ∖ W`. Subtract this quantity from the bound in parentheses for that group.

```text
α max(0, F(∅) − F(Z) − Σ_{e∈Z} v(e)).
```

The expression after `α` is the difference between the row bound and the actual deficit.
The row has probability `α` or more. All other rows satisfy the first bound.

**A formula without credits.** Put `M = k(∅)`. The [same level](MixedLevels.lean) also satisfies

```text
R = F(∅) + M − F(W) − F(Z) ≥ 0,
(6ρ − B) |P| ≤ 6 Σⱼ aⱼ (M/3 + 2 Fⱼ(∅)/3 − αⱼ Rⱼ).
```

The [credit proof](CoverLoss.lean) orders `W` before `Z`.
Give each edge the decrease in `F` when it enters the set of previous edges.
By supermodularity these credits satisfy the test on each subset.
Their sums on `W` and `T` equal `F(∅) − F(W)` and `F(∅) − M`.
Here `F(T) = M` since the paid edges then have one color. Thus `R` is the difference for this row.

This gives a target for a choice of row.
A small deficit for the row helps. A small deficit for the opposite assignment on the live edges also helps.
The opposite assignment need not satisfy parity.

### The decrease for a family of rows

Use the [joint cut test](#which-rows-can-have-mass-together) in each group before the choice of the level.
The same level works for the [family](MixedLevels.lean).
Write `N = 3(n+r)` in one group. For each specified row `i` define `Wᵢ, Zᵢ` as above.

For each specified row, calculate the difference between its bound and its cost.
Subtract the sum of these differences divided by `N`.
Count each copy of a row. This subtraction uses the same credits for all the rows of the group.

There is also a formula without credits.
Let `Uᵢ` contain the edges of `T` in `i` or more of the sets `W₁,…,Wₙ`. Define

```text
R = Σᵢ (F(∅) + M − F(Uᵢ) − F(Zᵢ)).
```

The term for this group in the mixture bound is `M/3 + 2 F(∅)/3 − R/N`.
The sum `R` is nonnegative.

**Proof.** [Order the edges](CoverLoss.lean) by the number of occurrences, largest first.
The sum of the credits on `Uᵢ` equals `F(∅) − F(Uᵢ)`.
For each edge, its count in `(Uᵢ)` is the same as in `(Wᵢ)`.
Thus the sums of the credits on the two lists agree.
Subtract the credits on each `Wᵢ` from the total `F(∅) − M` to get the credits on `Zᵢ`.
This gives `R` as the sum of the differences.

For two rows the sets `U₁,U₂` are the union and intersection of `W₁,W₂`.
Supermodularity gives `F(U₁) + F(U₂) ≥ F(W₁) + F(W₂)`.
Consequently, the sum of the two individual decreases can be too large.

### Arbitrary reference colors

The [general bound](CoverLoss.lean) also applies to groups with different matchings or arbitrary edge frequencies.
Select a reference coloring for each group at the chosen level. Even degrees are optional for this reference.
For each direction of transfer use the same test, with one change to the first property.
Some row of positive mass must transfer all of `S` in this direction.

In the bound replace `1/3` on each edge by its probability of a change from the reference.
Use the sum of the two reference deficits for `F(∅)`.

To see why the two directions suffice, use `X` and `Y` for one color in the reference and the row.
Supermodularity gives `k(X) + k(Y) ≤ k(X ∩ Y) + k(X ∪ Y)`.
Add this for the two colors. The terms on the right give the costs for the two directions.
Thus the bounds apply when edges change in the two directions at the same time.

## The repair cost after a contraction

Use the two marks at `t`. Let `f` be port one. It can meet the root.
The [choice of omissions](LowMatching.lean) always includes `f`.
A second omission at the root can give the correct root masses.
No nonroot vertex has two omissions.

The root comparison edge `e` retains frequency `2/3`.

Use the pair of ports zero and one as the mark at `t`.
Keep port three at frequency `2/3`.
As port one always has color zero, parity gives the identity

```text
[y₀ ≠ y₂] = y₃.
```

This gives the [other mark](WeakRates.lean) separation probability `2/3`. The comparison also has separation probability `2/3`.
The third pair has separation probability at most `2/3`.
Each mean vertex charge is nonpositive, even if the first two coefficients at `t` are positive.

Put the mate of each omission at each nonroot end in `K`. Include port three of `t` in `K`.
The first tree can omit two specified edges of `K`. Give priority to the two highest prices.
Let `Z` contain the rest. A set of size zero or one has no remainder.

| Root test | Position of `f` | Maximum size of `K` | Maximum size of `Z` |
| --- | --- | ---: | ---: |
| Zero | At the root | 2 | 0 |
| Zero | Interior | 4 | 2 |
| Nonzero | All | 3 | 1 |

Let `T` be the forest from the [exchange](ForestRates.lean) with `d = f`.
Remove `Z` before the division into groups. Write `R = {f} ∪ (T ∖ Z)`.
The set `R ∪ Z` is connected. Thus `F(R) ≤ w(Z)`.
The [two frequency bounds](TreeBill.lean) give

```text
6 E r(y) ≤ 5M − 3w(f) + F(R).
```

**Proof.** Let `Y` be the random edge set of a color. Give the edges of `H` for free.
If each edge of `U` has probability at most `a` of omission from `Y`, then

```text
E [F(H ∪ Y) − F(H ∪ U ∪ Y)] ≤ a [F(H) − F(H ∪ U)].
```

Use the decreases in `F` as the edges of `U` enter in a fixed sequence.
Supermodularity bounds the decrease from each edge when `Y` is also free.
An edge in `Y` gives zero. Use the mean of the sum.

Color zero contains `f`. Each edge of `T ∖ Z` has probability at most `1/2` of omission from this color.
After this set is free, the edges of `T ∩ Z` have omission probability at most `2/3`.
Thus the mean for color zero is at most `(M − w(f) − F(R))/2 + 2F(R)/3`.
The mean for color one is at most `M/3` as before. This proves the bound.

**One choice at all levels.** In a [failure](WeakTrees.lean), `1 + 3w(f) < 5M + w(Z)`.
At each level `P`, the same law gives

```text
6 E D(y,P) + 3 [f ∈ P] ≤ 5k + rank(R,P)
                        ≤ 5k + max(0, |K ∩ P| − 2).
```

Here `rank(R,P)` counts connections after the edges in `R` and all edges in `Pᶜ` become free.
A nonempty level must have `m + 3 [f ∈ P] < 5k + max(0, |K ∩ P| − 2)`.
The bound on the cost alone can be above the budget, even with `Z` empty.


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
At each turn, only one pair with port zero keeps its agreement. Select that pair as the mark.
At other vertices select a positive coefficient if one exists.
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

There is a [second omission](SwitchBarrier.lean) on the even set itself.
If two of its edges have different colors, omit the two edges from the new repair.
Each color contains one of these two edges. The other has a path through the remaining edges.

This holds after reversal. The two copies can use the same repair.
The marks give different colors with probability two thirds at **each** turn.

### The price to reconnect the two colors

For a coloring `x`, let `r(x) = F(X₀) + F(X₁)` be the minimum repair price.
Here `F` is the connection price after root deletion, and `M = F(∅)`.
Write `x ⊕ Y` for the reversal on the edges of `Y`.
Use `Y` also for its indicator. No parity condition is necessary for the [price bounds](RepairTriangle.lean).

```text
r(x) + r(Y) ≤ M + r(x ⊕ Y),
r(x ⊕ Y) + |r(x) − r(Y)| ≤ M.
```

**Proof.** Write `A = X₁` and `B = Y`. Use supermodularity on `A,Bᶜ` and on `Aᶜ,B`.

The two intersections are disjoint. Their union is the set of differences.
The two unions cover all edges. Their intersection is the set of agreements.

Apply supermodularity to each of these two pairs. The two other terms are `F(∅) = M` and `F(E) = 0`.
This gives the first inequality. Apply it to `x ⊕ Y` with each of `x` and `Y` for the second.

Define `L(Y) = M − r(Y)`. The first inequality gives the triangle inequality for `L` under symmetric difference.
Use `Y` for each input to get `r(Y) ≤ M`.
The proof also applies after contraction of a fixed edge set. With unit prices above a threshold the second inequality becomes

```text
D(x ⊕ Y,P) + |D(x,P) − D(Y,P)| ≤ b(P) − 1,
```

where `b(P)` counts the free parts.
The bound uses the costs of `Y` and `Yᶜ`.

### A comparison with new minimum repairs

Use the comparison with ordinary prices. Select a fixed even change `Y` through `f` with no root edge.
Select a distribution with the root masses and edge budget. The sum of the retained charges must have nonpositive mean.
The [ordinary criterion](PairCharges.lean) supplies such a distribution. It can change with `Y`.

For an initial row `x` write `y = x ⊕ Y`. Let `d` indicate different colors on `e,f` in `x`.
Let `z` be the row in `{x,y}` with different colors there.
Let `A(z)` sum the signed coefficients of the changed vertex pairs that agree in `z`.

Count the three rows `x,y,z`. Two have different colors on the comparison. Its total charge is zero.
There are `2 − d` copies of `y`. Use a cheapest repair for each row.

The mean initial minimum price is at most one sixth of the total price. The [price floor](SwitchDistance.lean) gives

```text
δ ≤ E[A(z) + (4 − 2d)(r(y) − r(x))].
```

The bound on the actual change of repair price gives

```text
δ + E[(8 − 4d) max(0,r(x) − r(Y))] ≤ (4 − 2 E[d]) L(Y) + E[A(z)].
```

Thus `δ ≤ 4 L(Y) + p(B)` if all changes of positive pairs occur at vertices of `B`.
If `Y` contains all paid edges, then `L(Y) = 0`.
A reversal of all paid edges exchanges the colors after contraction of the free edges.

### Half the joint credit reduces the repair bound

Use two colorings `x,y` on the graph after root deletion. Let `z = x ⊕ y`.
Write `Xₐ,Yᵦ` for their color classes and `Eₐᵦ = Xₐ ∩ Yᵦ` for the four cells.
The [two discounts](CellExchange.lean) for initial color `a` are

```text
Aₐ(x,y) = F(Xₐ) − F(Xₐ ∪ Y₀) − F(Xₐ ∪ Y₁),
Iₐ(x,y) = M + F(Xₐ) − F(Eₐ₀) − F(Eₐ₁).
```

Each is nonnegative by supermodularity. The two cells of `Xₐ` can make some of the same connections.
The second discount measures this overlap. The first discounts sum to the [credit for the two orientations](#joint-credit-with-all-ordinary-charges).

**Bound.** The choices of `a,b` are independent. Parity and the root test have no role in this inequality.

```text
r(y) + r(z) + Aₐ(x,y) + Iᵦ(x,y) ≤ M + r(x).
```

Thus the increase `r(y) − r(x)` is at most `L(z) − (r(x) − J(x,y))/2 − maxᵦ Iᵦ(x,y)`.
The same result holds at each price level. Use unit prices on its paid edges and zero on the other edges.

**Different colors.** Set `a = 0, b = 1`. Use supermodularity on `Y₀,Z₁` and on `Y₁,Z₀`.
The intersections are `E₁₀,E₁₁`. The unions are `X₀ ∪ Y₀, X₀ ∪ Y₁`. Add the bounds and interchange the colors for the other case.

**The same color.** Use `a = b = 0`. Write `A,B,C,D` for `E₀₀,E₀₁,E₁₀,E₁₁` and `AB` for a union.
[Ingleton's inequality for connection prices](RepairIngleton.lean) gives

```text
F(AB) + F(AC) + F(AD) + F(BC) + F(BD)
  ≤ F(A) + F(B) + F(ABC) + F(ABD) + F(CD).
```

The left side is `F(X₀) + r(y) + r(z)`. Substitution gives the result.

**Proof of the price inequality.** At a fixed level, make all cheaper edges free.
For each set use the [space of binary vertex labels](BinaryAvoidance.lean) constant on its edges and the free edges.
Its dimension is the component count. Union of edge sets gives intersection of spaces.

Use the same letters for the spaces. Put `U = A + B` and write `d` for dimension.

```text
d(A ∩ C) + d(B ∩ C) ≤ d(U ∩ C) + d(A ∩ B ∩ C),
d(A ∩ D) + d(B ∩ D) ≤ d(U ∩ D) + d(A ∩ B ∩ D),
d(U ∩ C) + d(U ∩ D) ≤ d(U) + d(C ∩ D).
```

Add these bounds. Use `d(U) + d(A ∩ B) = d(A) + d(B)`.
Subtract one from each component count. Each side has five terms.

Select a minimum completion for each term on the right.
Use the number of copies of each edge as its capacity.
The rank inequalities for all paid sets give the [joint connection bound](JointFee.lean) for the five terms on the left.

**Consequence at the optimum.** Use the two independent samples of the [ordinary comparison theorem](MarkedCredit.lean).
Let `c ≤ 0` be the mean vertex charge of the new rows. In a failure,

```text
E[L(x ⊕ y) − maxᵦ Iᵦ(x,y)] ≥ ρ/144 − c/6.
```

In fact, the mean credit is `ρ/72` or more. The mean repair increase is `−c/6` or more.
At one nonempty level the same bound holds in counts, with the right side multiplied by the number of paid edges.
This is the same level as the bound on the credit in the opposite direction.
The result gives a necessary cost for the changes. A proof that some admissible distribution violates this bound remains open.

**Changes that depend on the row.** Use the [three copies](#a-comparison-with-new-minimum-repairs).
Each initial row can select its own even change `Y` through `f` without root edges.
Write `D(x,Y) = maxₐ Aₐ(x,Y) + maxᵦ Iᵦ(x,Y)`. Set

```text
S = max(D(x,Y), 2(r(x) − r(Y)) + D(Y,x)).
```

Apply the bound to `x,Y` in each order. The repair increase is at most `L(Y) − S`.
Let `T(x)` denote the retained charge. Use `A(z)` for the changed pairs in the copy with different comparison colors.
For total price `W`, the [full test](SwitchExchange.lean) requires

```text
δ + W ≤ E[T(x) + A(z) + 6 r(x) + (4 − 2d)(L(Y) − S)].
```

Only parity and the root masses are necessary for the initial distribution.
The inequality `S ≥ 2 max(0,r(x) − r(Y))` gives the bound for a fixed change.
The full test also retains the initial repair cost and the signed charges.

### An odd cut at the root

Do not split the vertices of `B`. Use the ordinary marks at the other vertices.
Select disjoint edge sets `R,T`. Prescribe a reversal on `R`. Only `T` can supply more reversals.

Keep `e,f` and the four root edges out of `T`.
Put one comparison edge in `R` and the other in `Rᶜ`. All four root edges must have the same membership.

The inequality below implies that some [cut of the split graph](RootOddCut.lean) has no edge in `T`.
This cut meets `R` in an odd number of edges.

```text
4 [M − F(R ∪ T) − F(Rᶜ)] + p(B) < δ.
```

**Proof.** In the absence of this cut, the [parity correction](FreeCorrection.lean) gives an even set `D` between `R` and `R ∪ T`.
At each `v ∉ B` the positive pair, if present, keeps its agreement.
If `D` contains the root edges, change all bits of `D`.
This gives a change `Y` that avoids the root and reverses the comparison.

The sets `Y,Yᶜ` are `D,Dᶜ` in some order. Thus `r(Y) ≥ F(R ∪ T) + F(Rᶜ)`.
This contradicts the comparison bound.

Take `R` to be the four root edges. They have price zero.
Purchase `R ∪ T` to get `M ≤ w(T) + F(R ∪ T)`. Thus `4 w(T) + p(B) < δ` suffices.
Some cut has no edge in `T` and contains one or three root edges.
This holds for **all prices of the interior comparison edge**.

Split only the vertices with a positive coefficient. Use the positive mark.
For `T` use the set of free interior edges minus `{f}`.
These edges cannot pair the four root contacts. The [induction](ForkSimple.lean) gives this cut and the path bound at the same prices.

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
## One price vector before each removal

Consider a [smallest failure](ForkAgreement.lean) of the ordinary price tests.
Use the root test that fails. Keep the optimal rate `ρ` and the prices **on the atom before removal**.
Write `δ = 6ρ − 1 > 0`. Each root edge has price zero.

Remove a vertex `v` other than the root. Put the root edge first if there is one.
Pair arms `0,1` to give a new edge `e`. Pair arms `2,3` to give `f`.
Write `Z₀,Z₁` for the monochrome price and the price of this split at `v`.

Use price zero on a new root edge. Give each other new edge the larger of its two arm prices.
Let `W` be this price vector, with no change to the other edges.
Let `L` be the total arm price less `W(e) + W(f)`.
Let `μ` be the minimum price of the interior arms. Thus `L ≥ 2μ`.

Set

```text
U = Z₀ + 6μ,    λ = (U − Z₁)/3,    M = (U + 2Z₁)/3.
```

The smaller graph inherits the root test and the state prices at all remaining vertices.
Write `C'` for the sum of these prices in a row.

In a row `y` with equal colors on `e,f`, select a refund `r(y) ≥ 0`.
For a positive refund, delete the root.
Use the color of `e` and all edges with price below `r(y)`.
The ends on arms one and two must be in different components.
Use zero refund in each row with different colors.

Each smaller triple with repairs `H` has the [mean cost bound](RemovalFloor.lean)

```text
E[6 W(H) + C'(y) + λ R(e,f) − 6 r(y)] ≥ W(all) + δ + L − M.
```

**Proof.** Insert the vertex. Give the two arms of each pair the color of their new edge.
The increase in excess is at most `U − L − 6 r(y)` on agreement and `Z₁ − L` on separation.
These two values equal `M − L + λ R(e,f) − 6 r(y)`.

The mean excess after restoration is `δ` or more. Subtraction gives the bound.

The statement applies to all three pairings. The coefficient `λ` can have either sign.
The bound uses the prices before a second optimization or normalization.

For `U > Z₁` let `A` be agreement with a connection at threshold `(U − Z₁)/6`.
Use the full threshold as the refund on agreement without that connection.
Each distribution with the root masses and edge budget then satisfies

```text
δ + L − Z₁ ≤ E[C'] + (U − Z₁) Pr(A).
```

If `Z₀ + 2Z₁ ≤ 0` and `E[C'] ≤ 0`, then `Pr(A) > 1/3`.
The [ordinary tests](OrdinaryLaw.lean) give such a distribution on the smaller graph.
Different removals can give different distributions.

### The monochrome price at each vertex

At a nonroot vertex select an interior arm `d`. Let `l` be a lower bound on the prices of all other interior arms.
The [state price bound](StarFloor.lean) applies without a circuit or a condition on the other marks.

```text
δ + max(l,w_d) ≤ Z₀ + 5w_d.
```

For an arm of minimum price, set `l` to the second lowest price. Include ties.
A free arm forces `Z₀ ≥ δ + l`. Each arm with `4w_d < δ` forces a positive mark.

**Proof.** Select a pairing with `Z₀ + 2Z₁ ≤ 0`. The [agreement theorem](ForkAgreement.lean) gives `Z₁ < L < Z₀ + 6μ`.
Use a triple that passes the smaller test. Take zero refund.
Its mean increase at restoration is at most `max(Z₀ + 6μ, Z₁) − L`.
Thus `δ + L ≤ Z₀ + 6μ`.

Two different interior arms contribute to `L`, one from each pair. The two costs are `μ` or more.
One is `l` or more. Use `L ≥ μ + max(l,μ)` and `μ ≤ w_d` to get the bound.


## Two bounds at each turn

Let `Y` be an even set of edges that avoids the root. It can contain more than one circuit.
There is a turn at `v` if two of its four edges belong to `Y`.
Use those edges as arms two and three. Let `T` be the other edges of `Y`.
Write `q` for the larger price of arms two and three.

A pair changes if `Y` contains one of its edges and omits the other.
Let `S` be the signed sum of the coefficients `aₜⱼ` of all changed pairs.
Let `B` be the sum of the positive coefficients of changed pairs at vertices **other than** `v`.
Select a second turn of `Y` at a different vertex.
Let `h` be a lower bound on the prices of its arms in `T`. Without a second turn use `h = 0`.
The [two inequalities](RemovalTurn.lean) at the first turn are

```text
δ + L − M + 2|q − h|/3        ≤ 10(w(T) − h)/3 + B,
2δ + 2L − 6μ + |q − h| − 4a   ≤ 5(w(T) − h) + S,
a = (Z₀ + 2Z₁)/6.
```

Here `a` is the coefficient of the pair that keeps its agreement at `v`.
The prices and `Y` can stay fixed while the turn varies.

**Proof.** In the smaller graph the change uses `f` and `T`. It changes the comparison bit.
The set `T` connects the ends of `f`. Use the cost bound after removal with zero refund.
Select a distribution with the edge budget and nonpositive mean price on the pairs that keep their agreement.

For the first inequality, count three copies as in the [path proof](#one-even-change).
For the second, count only the initial row and its reversal.

For each replacement repair, omit an edge of price `max(q,h)` or more.
On separation at the second turn, omit an edge of the other color of price `min(q,h)` or more.
One arm of this turn can be `f`. The other arm is in `T`.
The mean replacement price on `T ∪ {f}` is at most `w(T) + q − max(q,h) − 2 min(q,h)/3`.

Each changed pair adds its signed coefficient to the sum of the two charges.

The comparison adds `λ`. At `v` the two changed coefficients have sum `(Z₀ − Z₁)/3`.
Use these values in the cost bound to get the second inequality.

If `Y` uses only free edges and changes a positive pair at `v`, then `μ = q = 0` and `a ≤ 0`.
Thus **`S ≥ 2δ`**. The negative coefficients enter this bound with their signs.

### Two successive turns

Let `Y` have turns `d,e` at `v` and `e,f` at `t`. The three edges differ.
Let each positive pair at vertices other than `v` keep its agreement. This includes the positive pair at `t` if there is one.
Let `F` contain the remaining edges of `Y` and suppose `10w(F) < 3δ`.
There is **no price limit** on `d,e,f`.

Each of the [two turns](PaidTurns.lean) has a positive coefficient on its retained pair.
Each turn has separation probability `2/3` in the optimal distribution before removal.
Let `l ≥ 0` be a threshold with `w_i ≤ l` for each `i ∈ F`.
If one of the three edges has price above `l`, then

```text
w_d = w_f ≥ w_e,    w_d > l.
If w_e < w_d, then Pr(x_d = x_f) ≥ 2ρ > 1/3.
```

**Proof.** At `v` use the first bound with `h = w_f` from the turn at `t`.
The bound gives `3δ ≤ 6a + 10w(F)`. Thus `a > 0`.
Only one coefficient at `v` can be positive. Its pair keeps its agreement.

Repeat at `t` with `h = w_d`. Optimality gives exact separation for each positive pair.

Let `Y` have a paid edge at this threshold.
A single paid edge has a free path between its ends. Two paid edges in one turn become parallel after contraction.
Their agreement probability `1/3` is too small for two disjoint repair events of probability `ρ` each.
Thus each outer price exceeds `l`. Variation of the threshold gives the price equality and the bound on the middle edge.

If the middle price is lower, select threshold `max(l,w_e)`.
Only the two outer edges remain paid. The [parallel pair bound](LevelSupport.lean) gives the last inequality.

### A turn with no other charge

Let `T` be free. Let each positive pair at a vertex other than `v` keep its agreement.
The [first inequality](FreeTurn.lean) gives `3δ + 2q ≤ Z₀ + 2Z₁`. Thus `a ≥ δ/2`.
Each edge of the turn must also be free.

The positive coefficient forces separation probability `2/3` on the two arms.
If one arm has positive price, the other must have positive price too. A paid edge cannot have a free path between its ends.

The two arms then become parallel after contraction of the free edges.
A repair can use at most one of them, and only on agreement.
Each arm must have repair probability `ρ`, but `2ρ > 1/3`.
This [proof](TurnSupport.lean) uses the same optimum as the bound at the turn.

## A forest of agreement links

Split each vertex with a positive coefficient into its two pairs at that coefficient.
Add a [link](MarkLinks.lean) between its two halves. Keep each other vertex in one piece.
In an optimal row, an agreement link has equal colors on its marked pair.

**Theorem.** Select a row `i` of positive mass and a set `F` of interior edges.
Contract `F` in the split graph. The agreement links of this row give a forest if some edge `a` satisfies

```text
3w(F) + 2w(F ∖ {a}) + 2w(F ∖ Hᵢ) < 2δ.
```

Thus `7w(F) < 2δ` suffices for all rows. The stronger test gives credit for the maximum price and the current repairs.
The credits add even if the repair contains an edge of maximum price.

**Proof.** Let `Y` be an even change that avoids the root. Let `S` be the signed sum of all changed coefficients.
Let `Sᵢ` count only those with different colors in row `i`.
The increase in state price after reversal is `6 Sᵢ − 3 S`.

Use the repair `(Hᵢ ∖ Y) ∪ (Y ∖ {a})` for an edge `a ∈ Y`.
Deletion of one edge from an even set leaves a path between its ends.
Thus each color stays connected.
The root state stays the same.

Optimality of the row gives the [first bound](SwitchSigns.lean) below.
If `Y` changes a positive pair, use the second turn inequality at its vertex.

```text
3 S + 6w(Hᵢ ∩ Y) ≤ 6 Sᵢ + 6w(Y ∖ {a}),
6δ ≤ 3 S + 15w(Y).
```

The first bound also holds for `a ∉ Y`. The two bounds give

```text
2δ ≤ 2 Sᵢ + 3w(Y) + 2w(Y ∖ {a}) + 2w(Y ∖ Hᵢ).
```

Let a second path connect the ends of an agreement link through `F` and other agreement links.
The path and the link give an even set. Its projection is an even change `Y ⊆ F`.
At each split vertex, parity at one half shows that the pair changes if and only if the set contains its link.
All these links are agreement links. Thus `Sᵢ ≤ 0`, which contradicts the strict bound on `F`.

**Count.** Let the bound hold for the same `F` in each row of positive mass.
Each row can use a different `a`.

For a set `D` of positive links, let `c(F)` count components before the addition of `D`.
Each agreement link in `D` decreases the count by one. Each has probability one third.
The [mean count](MarkForest.lean) gives

```text
|D| ≤ 3 (c(F) − c(F ∪ D)).
```

At most three links can connect the same two components.
For three such links, each row of positive mass agrees on one link and disagrees on two.

## A bound on each path of three edges

Use the prices of the smallest failure **before** removal.
Select a path with successive edges `d,e,f` on four different vertices.
Its middle vertices `t,v` must each differ from the root. An outer end can be the root.

Identify `t` and `v`. Replace the path by one edge between the two outer ends.
The [new graph](BypassGraph.lean) has degree four.

A cut decreases only with the two outer ends opposite the two middle vertices. The decrease is two edges.
Before the change, the cut had six or more edges. Thus the smaller graph satisfies the induction hypotheses for quartic graphs.

Give the shortcut price `max(w_d,w_f)`. All other surviving edges keep their prices.
Give `d,f` [the color of the shortcut](BypassColors.lean). Parity determines the color of `e`.
Add `e` to the repair.

If the smaller repair uses the shortcut, [one outer edge suffices](BypassRepair.lean) in addition.
In the other color, deletion of the shortcut creates at most two components.
The new vertex belongs to one of them. Its outer edge to the other component restores the connection.
At the root no repair of the shortcut is necessary.

Let `Cₜ(x) + Cᵥ(x)` satisfy these bounds on even colorings with `x_d = x_f`.

| Condition | Bound |
| --- | --- |
| `x_e = x_d` | `A` |
| `x_e ≠ x_d` | `B` |

The two other arms from `t` agree for `x_e = x_d` and differ for `x_e ≠ x_d`.
Subtract `(A + 2B)/3` from each bound to get an admissible star price.
The smaller graph passes the test at these prices. The [restored triple](BypassPrice.lean) gives

```text
δ + min(w_d,w_f) ≤ 5w_e + (A + 2B)/3.
```

The factor five counts six units for the repair minus one unit from the original edge budget.
The minimum comes from the part of the outer edge budget that the shortcut does not use.

### A second tight pair at a cheap edge

Let `e` be an interior edge. At each end select the pair that contains `e` in the marked split.
Let `d,f` be the mates of `e` at its two ends `t,v`. If the two outer ends differ, these three edges give a path.
The proof requires no circuit.

At each of `t,v` write the coefficients as `a,b,c`. Use `a` for the mark and put `c ≤ b ≤ 0`.
Write `σ = a + b + c`. The monochrome price is `2σ`. Each split has price three times its coefficient less `σ`.

On agreement at this turn the monochrome price and the marked split price are at most `3a − σ`.
On disagreement the price is at most `3b − σ`.
Thus the contribution to `(A + 2B)/3` is `a + 2b − σ = b − c`.
The [path bound](StarSpread.lean) gives

```text
δ + min(w_d,w_f) ≤ 5w_e + (b_t − c_t) + (b_v − c_v).
```

Suppose `5w_e < δ`. At one end, `b − c ≥ (δ − 5w_e)/2 > 0`. Thus `c` is negative.
The [monochrome bound](#the-monochrome-price-at-each-vertex) gives `2σ ≥ δ − 4w_e`.
At this same end,

```text
2a ≥ 2δ − 9w_e,       2c ≤ 5w_e − δ.
```

**Each of these two pairs has separation probability two thirds in the optimal distribution.**
For a free edge, the mark has coefficient `δ` or more. The other coefficient is at most `−δ/2`.

Thus the vertices with two tight pairs cover all such edges that belong to no triangle.
If the outer ends coincide, the three edges give a triangle and the path proof does not apply.


## The price of a circuit

Select an even change `Y` away from the root. For each vertex set `Dᵥ = Cᵥ(Y) − Cᵥ(0)`.
Here `0` is the constant coloring.
Each pair with nonzero coefficient has separation probability `2/3`.
Thus `E Sᵢ = 2 S/3` and the mean increase in state price after reversal is `S = −Σᵥ Dᵥ/3`.

The repair rate on each paid edge is `ρ`.
Select an edge `a ∈ Y` and a pair `b,c ∈ Y`.
Let `h` be a lower bound on the prices in `{b,c} ∖ {a}`. Let `s` be the separation probability of `b,c`.
Omit `a`. If `b,c` differ, also omit the edge of this pair with color opposite to `a`.
The [mean of the row bound](SwitchMean.lean) gives

```text
Σᵥ Dᵥ ≤ 18 ((1 − ρ) w(Y) − w_a − sh).
```

Let all positive pairs keep their agreement. Then each `Dᵥ ≥ 0`.
At a turn, `Dᵥ` is minus three times the sum of the two nonpositive changed coefficients.
If all edges of `Y` are free, each changed coefficient is zero.

Select two successive turns of `Y` on a path `d,e,f` as above.
At `t` a retained pair agrees if and only if `d,e` agree.
A changed coefficient `a ≤ 0` gives a term of at most `−a`.
Thus [the two bounds](BypassTurn.lean) at `t` are `Cₜ(Y)` on agreement and `−Cₜ(0)/2` on disagreement.
The same argument applies to `v`. The path inequality becomes

```text
3 (δ + min(w_d,w_f) − 5w_e) ≤ Dₜ + Dᵥ.
```

Let `Y` be a simple circuit of length `k ≥ 4`.
Use each edge as the middle edge. Each vertex occurs in two inequalities.
Let `L` be the minimum edge price on `Y`. Sum the path inequalities and use the mean bound.
The [circuit inequality](BypassCircuit.lean) is

```text
k (δ + L) + 12 (w_a + sh) ≤ (17 − 12ρ) w(Y).
```

Select `a` of maximum price and `h = 0` to get `w(Y)/k > δ/15`. The proof uses optimality on all rows and the admissible state prices.

## Isolated triangles in the split graph

Omit the links and the root edges from the split graph.
Each interior circuit with total price below `3δ/10` is a triangle.
**Each interior triangle is isolated, with no price limit.** Its three edges have equal price. Each pair of edges has different colors with probability two thirds.

**Proof.** A path between the two halves of one positive mark gives an even change that crosses only that mark.
The first [turn bound](FreeTurn.lean) there gives `3δ ≤ 10w(Y)` for the edges of the change.
Thus a circuit below the price limit visits at most one half of each split vertex. Its [projection](MarkCircuit.lean) is a simple circuit.
Parity at each half preserves each positive pair.

For `k ≥ 5`, the circuit inequality would give `5δ ≤ 15w(Y)`.
For `k = 4`, use `12 max w_a ≥ 3w(Y)` to get `4δ ≤ 12w(Y)`.
Each bound contradicts the price limit. Simplicity leaves only length three.

Select a triangle in the split graph without a price limit.
Its three edges project to an even set in a simple graph. This set contains a circuit. Thus the projection is a triangle.

At each corner use the [two successive turns](#two-successive-turns) with `F = ∅`.
They give `Cᵥ(0) + 2 Cᵥ(Y) > 0`.
Thus each turn has a positive mark, and the split vertex has degree two.
No other edge can meet this triangle in the split graph.
The positive mark gives exact separation on the two edges of each turn.

Number the edges so that `w₁ ≤ w₂ ≤ w₃`. Let `w₁` be the threshold.
If `w₁ < w₃`, use the [bound on paid pairs](TurnSupport.lean) on edges two and three.
Edge one must then have price above `w₁`, a contradiction. This proves [price equality](MarkTriangle.lean).

These restrictions enter the [induction before removal](ForkAgreement.lean).
Triangles and longer circuits above the price limit remain possible.
The open problem is to control the repair cost in these configurations.

## Common boundaries at the turns

Delete the root. Work on the connected interior graph. Give each edge a color and a nonnegative price.
No parity condition on the colors is necessary in this section.

At level `l ≥ 0`, give each color all edges of price at most `l`.
The paid set `P` contains the other edges. The deficit `D(x,P)` is the sum of the two component counts less two.

Select two colorings `x,y`.
At a **turn**, some incident edges change color and some keep their color. Ignore loops.
Let `T` be a set of vertices that contains all turns. The set can be larger.

A **common boundary** in `T` is a vertex set `Z ⊆ T`.
Each color must contain an edge set with odd vertex set `Z`.
Each color can also use the free edges. The two sets of edges can differ.

Thus each component of each color with the free edges must contain an even number of vertices of `Z`.
The [boundary theorem](TurnBoundary.lean) also proves the converse.
These boundaries give a binary vector space with symmetric difference as addition. Write `d(x,P,T)` for its dimension.

**Exact identity.** The [rank theorem](TurnLabels.lean) gives

```text
D(x,P) + d(x,P,T) = D(y,P) + d(y,P,T).
```

It applies to each paid set, even without prices.
For `T` equal to the full vertex set of the interior graph, the sum is the number of interior vertices less one.

**Proof.** Give each component a binary label. Add the two labels at each vertex.
The space `Lˣ` of these sums has dimension `D(x,P) + 1`.
The only ambiguity is the addition of one constant to all labels. This follows from connectivity.

Let `K` be the space of vertex functions that vanish on `T`.
For a sum in `K` the two labels agree on `T`.

At each other vertex where all incident edges change color, put each label in the position of the other label.
The new labels satisfy the constraints of `y`. The sum stays the same.
The same exchange reverses the operation. Thus `Lˣ ∩ K = Lʸ ∩ K`.

The boundaries in `T` for the two colors are the orthogonal complement of `Lˣ + K`.
Orthogonality to `K` restricts their support to `T`.
Orthogonality to each component label gives the even counts.
The dimension formula for a sum of subspaces gives the identity.

### The price at the last vertex

Order `T`. Find the lowest level where `v` can be last in a boundary for the two colors.
Use this test at each vertex `v` after the first.
Write `aˣ(v)` for that level. Use price zero at the first vertex and at vertices not in `T`.
For existence, make all edges free and use the pair of `v` and the first vertex.

The [price theorem](TurnPrice.lean) gives two formulas for the minimum repair price `r`.

```text
r(y) − r(x) = Σᵥ (aʸ(v) − aˣ(v))       for T that contains all turns,
r(x) = Σᵥ aˣ(v)                          for T equal to all vertices.
```

**Proof.** At a fixed level count the possible last vertices of nonempty common boundaries.
This count is [the dimension](TurnBoundary.lean).
Select one vector for each possible last vertex. The last nonzero positions give linear independence.

The projection of the full space onto these positions is injective. Each nonzero vector has a last position.

As the level increases, a possible last vertex stays possible.
Thus the increase in deficit from `x` to `y` equals the increase in the number of individual prices above the level.
For the full vertex set, each deficit is equal to that count.
Sum the counts with the price increments between levels. Each minimum repair attains the deficit at each level.

Each position can use different edge sets.
The minimum price formula counts only the last vertices. Two boundaries at the same position give the same credit as one.

### Paths to previous turns

A second [price formula](TurnPaths.lean) uses one color at a time.
Let `qᵇ(x,v)` be the first level where color `b` connects turn `v` to a previous turn.
Set this price to zero at the first turn and off `T`.
Each row and each color can use a different order.

For each change from `x` to `y` with all turns in `T`,

```text
r(y) − r(x) = Σᵦ Σᵥ (qᵇ(y,v) − qᵇ(x,v)).
```

**Proof.** Select a level. On each component that misses `T`, all incident nonloop edges change color or all keep their color.
In fact, the two ends of each nonloop edge of the component have the same rule.
This includes each free edge.

Interchange the two colors on a component with a change.
This gives a bijection on the components that miss `T`, with the colors in the count.

For each color, a component that meets `T` has one first turn.
The other turns of the component have a path to a previous turn of that color.
Thus the change in the count of prices above the level equals the change in the deficit.
Sum with the increments of the level. The formula holds even for an empty set of turns.

### Independent tests on new components

Select `P` and `T`. Let `Uˣ` be the space of [common boundaries](#common-boundaries-at-the-turns) in `T` for `x`.
For each color of `y`, select one component to omit. On the other components `C`, test the parity of `Z ∩ C` for `Z ∈ Uˣ`.
The component index includes its color.

The [cut theorem](TurnCuts.lean) gives a family `A(x,y)` of components. **For each list of parities on this family, some `Z ∈ Uˣ` gives the full list.**
The opposite change gives a second family. Their sizes satisfy

```text
|A(x,y)| = dim Uˣ − dim(Uˣ ∩ Uʸ),
D(y,P) − D(x,P) = |A(x,y)| − |A(y,x)|.
```

**Proof.** The parity map has kernel `Uˣ ∩ Uʸ`.
Each `Z ∈ Uˣ` has even size. In each color this determines the missing parity.

Select independent coordinates of the image. Each assignment to these coordinates has a preimage.
Subtract the two dimension formulas and use the [rank identity](#common-boundaries-at-the-turns).

For a nonempty subset of `A(x,y)`, use the symmetric difference of its components.
Its cut contains paid edges of **each initial color**. In fact, select `Z ∈ Uˣ` with odd parity on exactly one component of this subset.
The intersection of the boundary with the symmetric difference has odd size.
Each initial color must connect across the cut. No free edge crosses it.

### Two trees on the same parts

Select a new edge color `k`. Keep the members of `A(x,y)` for the other color.
Give each such component one part. Give the rest of the vertices one more part.
The omitted component ensures that this part is nonempty.

Each edge between parts has new color `k` and belongs to `P`.
The [two trees](TurnForests.lean) on these parts have three properties.

* One tree has initial color zero. The other has initial color one.
* One uses only edges that change color. The other uses only edges that keep their color.
* For each initial color, select a subset of its edges that preserves its connections with the free edges.
  Use this subset for the tree of that color.

**Proof.** Each nonempty union of the selected components has a cut with an edge of each initial color.
Each set that preserves the connections must meet the cut.
Thus each initial color connects the parts. Select a spanning tree in each color.

In the formal proof the component labels give independent binary variables. Give the remaining part label zero.
For each initial color the map to edge differences is injective. Select a full set of independent coordinates on the edges.
Each assignment on these edges extends to the labels.
One edge can have difference one and all other tree edges difference zero.

Thus each tree edge has a cut of paid edges of its new color.
The cut meets its tree in that edge alone and meets the other tree.
For the two choices of `k`, the trees use disjoint edge sets.
The number of edges in the two trees of each initial color is `|A(x,y)|`.

## A common set of costly colorings

For an even coloring `x`, write `r(x)` for the minimum repair price and `c(x) = Σᵥ Cᵥ(x)`.
Let `L(j)` be the minimum row cost `B` at root state `j`. Use `j(x)` for the root state of `x`.
The excess `a` and the [margin](ComparisonMargin.lean) `m` have these formulas.

```text
a(x) = 6 r(x) + c(x) + γ R(e,f) − L(j(x)),
m(x) = 3γ [x(e) = x(f)] − a(x).
```

Thus `a(x) ≥ 0`, with equality on the support of the optimal distribution.
A positive margin requires agreement. Each optimal row with agreement has margin `3γ`.

**Lower bound.** Replace the charge of each coloring by `c(x) + m(x) − γ`.
With minimum repairs, each such row costs `L(j(x))`.
The [new charge](RankSwap.lean) retains the lower bound on all triples.
The proof replaces each row by a cheapest row with that root state.
The same reduction applies [before removal](ForkAgreement.lean), with no comparison.

Let `δ = 6ρ − 1`. An affordable distribution satisfies parity, connectivity, the root masses and the repair budget.
For each such distribution the mean repair price is at most one sixth. Thus

```text
δ + γ ≤ E c + E m.
```

Take `γ > 0` and `E c ≤ 0`. Let `p` be the probability of different colors on the comparison.
Let `h` be the mean repair price of the distribution. The same set `S = {x : m(x) > δ}` must satisfy

```text
γ + δ p − E c + (1 − 6h) ≤ (3γ − δ) Pr(S),     Pr(S) > 1/3.
```

The lower bound before use of the edge budget is `δ + γ + (1 − 6h) ≤ E c + E m`.
Bound `m` by `3γ` on `S`, by zero on differences and by `δ` on other rows.
The three terms after `γ` on the left are nonnegative.

Ordinary prices give an affordable distribution with `E c ≤ 0`.
After contraction the bound on `E c + E m` still holds. The second mark can prevent `E c ≤ 0`.

### A necessary loss at one turn

Let `x ∈ S`. Select a replacement `y` with parity, the same root state and different colors on the comparison.
Use the [set of all turns](#common-boundaries-at-the-turns) `T` for this change and order it.
Give each turn after the first a nonnegative allowance `d(v)`. Suppose that

```text
c(y) + 6 Σᵥ d(v) < c(x) + m(x).
```

Some turn `v` and price `l ≥ 0` must satisfy [two conditions](TurnMargin.lean).

1. In `x` there is a common boundary in `T` with last vertex `v` at level `l`.
2. In `y` there is **no** such boundary at level `l + d(v)`.

The new row can select a different boundary and different edge sets.
This conclusion holds in each order. The turn and the level can change with the order.

**Proof.** The equality of the two costs with the reduced charges gives

```text
6 Σᵥ (aʸ(v) − aˣ(v)) = c(x) + m(x) − c(y) − m(y).
```

Here `aˣ,aʸ` are the [individual prices](#the-price-at-the-last-vertex). The comparison gives `m(y) ≤ 0`.
Thus `aʸ(v) > aˣ(v) + d(v)` at some turn. Use `l = aˣ(v)`.

For `c(y) ≤ c(x)`, the total allowance can be `δ/6` because `m(x) > δ`.
With `k ≥ 2` turns, one choice is `δ/(6(k−1))` at each turn after the first.
Such a replacement needs two or more turns.

### What the margin requires of the cuts

Use the same `x,y` as in [the loss at a turn](#a-necessary-loss-at-one-turn).
Give each edge an allowance `a(e)` with

```text
c(y) + 6 Σₑ w(e) a(e) < c(x) + m(x).
```

At one nonempty level `P` the [two trees on the same parts](#two-trees-on-the-same-parts) must satisfy

```text
|A(x,y)| ≥ D(y,P) − D(x,P) > Σ_{e ∈ P} a(e).
```

In fact, the repair price increase is greater than the sum of the weighted allowances.
Sum the deficits and the allowances with the same price increments.
The [level](TurnLoss.lean) must work for each choice of initial spanning sets.
If `c(y) ≤ c(x)`, use `a(e) = δ/6`.
Each initial color then supplies more than `δ |P|/6` edges across its two trees.

**Orders with an edge to a previous turn.** Use an order of `T` with this property.
Give each turn after the first such an edge `t(v)`.
A circuit gives this order when each vertex of the circuit is a turn.

The assigned edge gives a path at price zero in its color in each row.
In the other color write `qˣ(v), qʸ(v)` for the [prices of a path to a previous turn](#paths-to-previous-turns).
The other color can change with the row. Use price zero at the first turn.
Write `d(v) = max(0,qʸ(v) − qˣ(v))`. Then

```text
6 Σᵥ d(v) ≥ c(x) + m(x) − c(y).
```

At each positive term, set `l = qˣ(v)`.
In `x` there is a path to a previous turn in the other color with the edges of price at most `l` free.
In `y` use the component of `v` in the other color with all edges of price **below** `l + d(v)` free.
It has no earlier turn. Its cut contains `t(v)`.

Each edge of this cut has the new color of `t(v)` and price `l + d(v)` or more.
The initial path needs an edge of the other initial color on the cut because `d(v) > 0`.
Thus the [cut at this turn](TurnLoss.lean) contains an edge that changes color and one that keeps its color.

### Binary equations for a repair budget

There is an [exact test](TurnFlows.lean) at arbitrary order. Delete the root to get the graph `G`.
Select a vertex order. Select nonnegative prices `aᵥ` of sum at most the repair budget.
Select one even edge set `Dᵥ` in `G` for each vertex.

Use binary arithmetic. Write `Δp(i)` for the sum of the labels at the ends of edge `i`.
For each vertex `v` after the first, use all labels `p` that satisfy two conditions.

* The label is zero at each previous vertex.
* Each edge `i` with `wᵢ ≤ aᵥ` has equal labels at its ends.

At the first vertex use only the zero label.
The coloring `y` admits a repair at or below the limit if and only if some selection satisfies

```text
Σᵢ Dᵥ(i) y(i) Δp(i) = p(v)
```

for each vertex and each of its labels. For fixed sets and prices these are linear equations in the colors.

**Proof.** Start with [two witnesses for the last vertex](#the-price-at-the-last-vertex) at level `aᵥ`.
Their sum `Dᵥ` is even. The terms on free edges are zero. The boundary sum is the label of the last vertex.

For the opposite direction, restrict the labels to those constant on the free edges.
Use the functional given by the left side less `p(v)`.
This functional is zero if the previous coordinates are zero. Thus it is a combination of the previous coordinates.
Add those coefficients to the unit vector at `v`. This gives a boundary with last vertex `v`.

On labels constant on one color and the free edges, the boundary sum is zero.
For the other color use evenness of `Dᵥ`.
The [boundary criterion](TurnBoundary.lean) gives the two witnesses.
Sum the minimum prices of the last vertices to conclude.

### One cut test for an even change

Select an initial coloring `x`. A second graph `J` uses the same edges.
Use an even change `Y` in `J` with `f ∈ Y ⊆ U`. Thus `y = x + Y`.
The set `U` can omit the first comparison edge `e` and all root edges.

The [exact budget test](TurnTargets.lean) permits selection of `Y` and the new repair together.
Select the prices and even sets as above. For each vertex select one permitted label `pᵥ`.
Use a binary label `z` on `J` and a bit `b`. Use all solutions of

```text
b [i = f] + Σᵥ Dᵥ(i) Δpᵥ(i) = Δⱼz(i)    for each i in U.
```

The notation `Δⱼ` uses the ends in `J`. All other differences use `G`.
There is a change at or below the limit if and only if some choice of prices and even sets gives

```text
b + Σᵥ (pᵥ(v) − Σᵢ Dᵥ(i) x(i) Δpᵥ(i)) = 0
```

for each solution.

**Proof.** Add the equations for the change and the condition `Y(f) = 1`.
A combination of their left sides is zero on all even subsets of `U` if and only if it gives a cut there.
The [binary linear alternative](TurnCircuit.lean) requires zero on the same combination of right sides.
The sum of permitted labels is a permitted label. Thus one label at each vertex suffices.

Suppose that the prices and even sets satisfy the equations for the initial coloring.
The sum after `b` is zero. The only obstruction is a cut solution with `b = 1`.
This test uses the selected even sets. A different selection can give different equations.

### The signed cost of the split

Use a distribution with the edge budget and root masses. Write `c(x) = Σᵥ Cᵥ(x)`.
Suppose `γ > 0` and `E c(x) + d ≤ δ` for some `d > 0`.
For ordinary prices the marks permit `d = δ`.
Start each row with its actual repair `H`.

The [costly rows](CostlySeparation.lean) have total mass `q` with

```text
γ ≤ (3γ − d) q,    q > 1/3.
```

Each has equal colors at `e,f`. Separation costs more than `6w(H) + c(x) + d` in repairs and vertex charges.
For a nonzero test, separation can use the other permitted split.

**Proof.** In each other row use a separation at or below this limit.
The costly rows stay unchanged. Thus the root masses stay the same.

The mean comparison charge is `3γq − γ`. The other costs increase by at most `(1−q)d`.
Comparison with the price lower bound gives the inequalities.

Select a costly row. To construct `J`, split a subset of the vertices at selected pairs.
A change uses all or none of a star, or uses two edges.
At a turn, one pair `j` retains its agreement. At a split vertex this must be the selected pair.
The [change of vertex charge](SplitCost.lean) is

```text
3 Σₖ≠ⱼ a(v,k) (2 diffₓ(v,k) − 1).
```

Here `a(v,k)` is the signed pair coefficient.
Set a maximum `tᵥ` on this expression for each permitted turn.
Include zero in the bound unless the star contains `f` and an edge excluded by `U`.
Then a turn is necessary and the limit can be negative.

Omit `e` from `U`. Keep all root edges unchanged for test zero and for a monochrome root.
For a nonzero test and a permitted root split, `J` can split the root at the prohibited pair.

Suppose `6 Σᵥ aᵥ + Σᵥ tᵥ ≤ 6w(H) + d`.
Then [each choice of even sets](TurnBlock.lean) gives a cut solution with nonzero right side.
The same rows have this property for each order, each choice of splits and each allocation of the budget.
The choice of prices and even sets that excludes these cuts in sufficient mass remains open.

### Independent comparisons with the same repair

**Existence theorem.** Start with a loopless quartic graph, an even row `x` and a repair `H` for both colors.
Let `G` be the graph after root deletion. Let `N` be its vertex count and `c(H)` the number of components of `H`.
Count isolated vertices. At each nonroot vertex specify two of the three local comparisons.

One can [select different vertices](FreeStarPairs.lean) and one of their two comparisons with these properties.

* The number of selected vertices is no less than the graphic rank `N − c(H)` of `H`.
* For each binary assignment on the selected comparisons there is an even row with those agreement bits.
* The four root colors and the repair `H` stay the same.

Each initial row and repair can give a different set of vertices. Select the vertices before the assignment.
The theorem applies to a fixed repair of arbitrary price. It has no condition on residues or on the graph size.

**Linear form.** Let `K` be a space of binary changes of dimension `m`.
Give a family of linear tests that distinguish the elements of `K`.
The [general theorem](RepairFreedom.lean) gives all assignments on a subset `S` of the tests with

```text
|S| ≥ m − c(H) + 1.
```

One binary label `p` constant on `H` detects each nonzero change `h ∈ K` that keeps the selected tests unchanged.
The edge set `h ∩ Δp` cannot be a cut of `G`, even the empty cut.

For the local result use all even changes with zero root bits.
Their [dimension](RootIntersection.lean) is `N − 1`.
Use port orders that give the two permitted comparisons at ports `2,0` and `2,1`.
The [basis of turns](EulerBasis.lean) selects one test at each vertex.

If all these tests give zero, the formula for the marked pairs gives zero there too.
The change is then constant on each star and hence on all edges. Its root values are zero.
Thus the tests at the nonroot vertices distinguish all changes, as necessary.

**Proof of the linear form.** Select an origin `o`. Use the space `L` of binary labels constant on `H` and zero at `o`.
Its dimension is `c(H) − 1`.

At each vertex `v` use the sum `Dᵥ` of two paths to `o`.
One path uses the first color and `H`. The other uses the second color and `H`.

For `h ∈ K`, apply this map to `p ∈ L`.

```text
M(h)p(v) = Σᵢ Dᵥ(i) (x(i) + h(i)) Δp(i).
```

The paths give `M(0)p = p`. Use a linear projection onto `L` to get an endomorphism `A(h)` with `A(0) = I`.
If `A(h)` is injective, `H` connects each color of `x+h`.
A disconnected color would give a nonzero label in `L` constant on that color.
Each coordinate of `M(h)p` would be zero by the evenness of `Dᵥ`.

**Parity argument.** Count pairs `(h,p)` with `A(h)p = 0`.
An injective map contributes one pair. Each other map contributes an even number.
Prescribe all tests to be zero. The count is one because this selects only `h = 0`.

Select a [smallest subset of tests](OddPrescriptions.lean) with odd count for some assignment.
On removal of one test the count is even for each assignment on the other tests.
Thus a change of one bit keeps the count odd.
Each assignment on `S` has odd count and permits an injective map.

First count the changes with zero tests on `S`. For some `p` this count is odd.
The map `h ↦ A(h)p` is affine. A nontrivial kernel of its linear part on those changes would give an even count.
Thus the tests in `S` together with `A(h)p` distinguish all changes. This gives the dimension bound.

If `h ∩ Δp` is a cut, its intersection with each even set `Dᵥ` has even size.
This gives `M(h)p = M(0)p` and proves the assertion about the cut.

### The rank of the signed comparisons

This application uses optimality for all changes of colors.
Select a row of positive mass at a balanced optimum. Include the comparison with coefficient `γ`.
Use all pairs with nonzero coefficients.

A pair is satisfied if it has the cheaper value.
Positive coefficients prefer different colors. Negative coefficients prefer equal colors.

Let `P` be the set of edges of positive price.
Let `k(P)` be the number of parts after contraction of `Pᶜ` less one.
Write `Dᵢ(P)` for the sum of the two color deficits.
Use the space of even changes with zero root bits.
Let `R` be the binary rank of all charged pair tests and let `Rᵢ` be the rank of the satisfied tests in row `i`.
The [row and mean bounds](SignedRank.lean) are

```text
R + Dᵢ(P) ≤ k(P) + Rᵢ,
R + ρ|P| ≤ k(P) + E Rᵢ.
```

**Proof.** Keep the satisfied tests at zero change.
Select a complement to the kernel of all tests in this space. Its dimension is `R − Rᵢ`.
Each nonzero change in the complement decreases the signed charge.

Add all free edges to the repair. The price stays the same.
If a nonzero change in the complement kept this repair, the row price would decrease.
Thus the [independent comparisons](#independent-comparisons-with-the-same-repair) must have an empty selection in this space.
Its dimension is at most `c(H ∪ Pᶜ) − 1`.
The [contraction inequality](RecolorPrice.lean) gives `c(H ∪ Pᶜ) − 1 ≤ k(P) − Dᵢ(P)`.

One label constant on the repair and the free edges detects all these changes.
The [same conclusion](ImprovementRank.lean) holds for other paid sets if each charge decrease covers more than six times the increase in connection price.
The purchased edges and the initial repair need only span the free edges.

Count the positive coefficients `n₊` and negative coefficients `n₋`.
Each charged pair has separation probability two thirds. Thus `3 E Rᵢ ≤ 2n₊ + n₋`.
Use `2k(P) ≤ |P|`, `ρ > 1/6` and `|P| > 0`.
The [count for the actual comparison and star prices](ComparisonRank.lean) gives

```text
3R < |P| + 2n₊ + n₋.
```

The rank can be less than the number of charged pairs.
The selection can omit the specified comparison.

### A parity test for a specified comparison

The [selection theorem](#independent-comparisons-with-the-same-repair) can omit a specified comparison.
The next test uses that comparison directly.
It gives a sufficient condition for each value of the comparison at a fixed repair price.

Use the graph `G` after root deletion. Set the repair `F` before the test.

Let `L` be the space of binary vertex labels constant on `F` and zero at an origin.
Its dimension is `r = c(F) − 1`, where `c(F)` counts the components of `F`.
Assume `r > 0`. Select a space `K` of even changes of dimension `r` with zero root bits.

For each edge vector `y` use the [linear map](RepairParity.lean) from `K` to the dual of `L` given by

```text
A(y)h(p) = Σᵢ h(i) y(i) Δp(i).
```

This is the boundary of the part of `h` in color one, after contraction of `F`.
The part in color zero gives the same boundary.
If `A(y)` is onto, `F` connects each color.
A disconnected color would give a nonzero label in `L` on which each boundary vanishes.

Count a change `h ∈ K` at `y` if `A(y+h)` is onto.
With these dimensions this is equivalent to injectivity.
Other changes can also keep the repair.

**One map for all initial colors and tests.** The count is even.
The binary sum `Z(y)` of the counted changes is [linear in the initial vector](AlternatingTests.lean).
It is zero on `K` and on the kernel of `A`.
Each linear test `a` gives two conclusions.

* If `a(Z(y)) = 1`, the count includes each value of `a(h)`.
* If `A(y)` is onto, a nonzero change in the count has `a(h) = a(Z(y))`.

For the second conclusion omit the zero change. An odd number of changes is left.
Use `a(h) = h(e) + h(f)` for a specified comparison.
The first conclusion also applies if `F` cannot repair the initial colors.

**Proof of linearity.** Count the pairs `(h,v) ∈ K × K` with `A(y+h)v = 0`.
For each `h` in the count the only solution is `v = 0`. Each other `h` contributes an even number.

For fixed `v`, the map `h ↦ A(h)v` has `v` in its kernel because `v` is even.
For `v = 0` the map is zero. Thus each inner count is even.

Weight each pair by `a(h)`. For fixed `v` the sum is a [fiber sum](CycleResidue.lean) at `A(y)v`.
In equal dimensions this sum is an affine function of the target.
Thus `a(Z(y))` is affine in `y`.
At `y = 0` the count is zero because `A(h)h = 0` and `r > 0`.
This proves linearity for each coordinate.

### A common test on the span of the costly rows

Use the [same set of costly rows](#a-common-set-of-costly-colorings) of mass above one third.
Use the repair `F` and space `K` of the parity test.
Let `c` be the state charge without the comparison. Let `d` be the permitted increase.
For a costly row `i`, include an initial coloring `y` with these properties.

* The coloring is even and uses a root state permitted for this row.
* For each `h ∈ K` the inequality `6 w(F) + c(y+h) ≤ 6 w(Hᵢ) + c(xᵢ) + d` holds.

Use the union of the initial colorings for all costly rows.
On their [binary span together with `K`](ComparisonParity.lean) one must have

```text
Z(y)(e) = Z(y)(f).
```

If the equality fails, linearity gives an initial coloring with `a(Z(y)) = 1`.
One of the counted changes then gives different colors on the specified pair at the permitted cost.
This contradicts the definition of a costly row.
The equality also holds on sums that have a different root state or have costs above the individual price limits.

### A change beyond a specified subspace

Let `C` be a space of permitted even changes. The dimension of `C` can be larger than `r`.
Use the same boundary formula on `C`. Assume `A(x)` is onto.
For each proper subspace `N` of `C` with codimension `r` or more,
[some change that is not in `N`](SubspacePartner.lean) keeps the repair.

For `r = 0` the repair connects all vertices.

For `r > 0` select an `r`-dimensional subspace `K` disjoint from `N` and from the kernel of `A(x)`.
At each stage, add the current span to each of these two subspaces.
The union of two proper subspaces cannot contain each vector. Select a vector that is not in this union.
On `K` the map `A(x)` is injective. The even count gives a nonzero change in `K` that keeps the repair.

For the full space of root-free changes the [paths to the origin](RootPartners.lean) give the required surjectivity when `F` repairs `x`.
On a loopless quartic graph with `n` vertices after root deletion, the changes have dimension `n − 1`.
Thus the changes that keep the repair span a space with this lower bound on its dimension

```text
min(n − 1, n − c(F) + 1).
```

For a disconnected repair this is one more than its graphic rank.
The dimension bound applies to the span. The proof gives no guarantee that a sum of such changes keeps the repair.

### A cut equation at the rank limit

Use a row `x` of positive mass at the joint optimum. Add edges `U` to its repair `H`.
Set `F = H ∪ U` and `r = c(F) − 1`.
Let `S` be the set of satisfied comparisons with nonzero coefficients.
Let `C` contain all root-free changes that keep the values on `S`, and no others.

Give a linear map `R` on `C` of positive rank `d ≥ r`.
For each change `h` with `R h ≠ 0` require

```text
Σ |tⱼ| > 2 w(U ∖ H),
```

where the sum uses the changed comparisons.
Here `tⱼ` is the coefficient of `2 − 3 diff`. Include the specified comparison.
For example, `R` can record each test with `|tⱼ| > 2 w(U ∖ H)`.
If `U` is free, use all charged tests. Then `d` equals the rank difference in the [row bound](#the-rank-of-the-signed-comparisons).

A [nonzero combination of the satisfied tests](SignedRelation.lean) must satisfy the same cut equation on **all** root-free changes `h`.
There is a nonconstant label `p` constant on `F` and a binary vector `v` with

```text
Σᵢ h(i) x(i) Δp(i) = Σⱼ∈S vⱼ (h(aⱼ) + h(bⱼ)).
```

The right side is nonzero for some `h`. Pair `j` consists of edges `aⱼ,bⱼ`.
Thus some satisfied test can change at fixed root colors.

**Proof.** Each change with `R h ≠ 0` saves [three times the sum](SignedRank.lean) in state charges.
Thus none can keep the larger repair.
The result on subspaces with `N = ker R` shows that `A(x)` on `C` cannot be onto.
A nonzero label `p ∈ L` then makes the left side zero on `C`.

The [linear alternative](RepairRelation.lean) expresses this functional as a combination of the tests that define `C`.
The full space gives all boundaries because `F` repairs `x`. Thus the functional is nonzero.

### A test for two replacements

Select `x,x′ ∈ S`. The two colorings can come from different distributions.
Select two even replacements `y,z`. Keep the root state of each row. Use different colors on the comparison in each replacement.

Let `D(x,P)` be the sum of the two component deficits at price level `P`.
If `c(y) + c(z) ≤ c(x) + c(x′)`, some nonempty level satisfies

```text
D(y,P) + D(z,P) > D(x,P) + D(x′,P) + δ |P| / 3.
```

**Proof.** The sum of margins decreases by more than `2δ`.
The sum of the minimum repair prices must therefore increase by more than `δ/3`.

Each minimum repair set attains the deficit at every price level.
Sum over the levels with their price increments. The weighted sum of `|P|` is one.
[The general inequality](ComparisonMargin.lean) permits a change in the state charges too.

**Consequence for paths.** Let the replacements keep the union of the two edge sets of each color.
For a specified color and level, include all free edges.

If the two replacements keep all the connections of one initial row,
the [sum of the deficits](RowOverlap.lean) for that color cannot increase.
The choice of initial row can vary with the color and the level.

To see this, add that initial row to the two sets. Neither component count changes.
Their union contains the other row. Their intersection contains the selected row.
Supermodularity of the component count gives the inequality.

If the two replacements connect vertices in different parts of the selected row, use a virtual edge.
Add this edge between these vertices in each replacement. Their counts stay the same.
The intersection now connects two parts of the selected row. The inequality becomes strict.

Thus each such pair of replacements violates this path condition for some color and level.
The test applies even if all interior edges have positive price.
The existence of replacements that satisfy the path condition at all levels remains open.

## What a single exchange must cost

Take two even colorings `x,x′` in `S`. Reversal of all colors [keeps the margin](PaidExchange.lean).
It keeps the root state and each vertex price. The two deficits exchange roles at each level.
Thus the second coloring can have the opposite color from the first on `e` and `f`.

Let `D` be the set of edges where the rows differ.
Exchange colors between the rows on an even subset `A` of `D` that contains `f` and avoids the root.
This gives different comparison colors in each new row.
There is no requirement on the size of the graph or the number of components of `A`.

### Only four differences can change a vertex price sum

If the rows agree on one or more edges at a vertex, they differ on zero or two edges there.
The exchange keeps or exchanges the two local states. The sum of their prices stays the same.

At a vertex with four differences the two local states coincide before the exchange and also after it.
Let `τ` be the sum of the changes of the first row's prices at these vertices.
Only an exchange of two of the four edges can give a nonzero term.
The [total change of the state charges](ExchangePrice.lean) is `2τ`, with either sign.

### A bound from the connections across the exchange

Fix a level `P` and a color `b`. Contract the free edges and the edges of color `b` common to the two rows.
Use `r` for graphic rank after contraction. Each loop has rank zero.
The [connectivity function](ExchangeRank.lean) of the two parts is

```text
λᵦ(A) = r(A) + r(D ∖ A) − r(D).
```

Each `λᵦ` is nonnegative. It bounds the increase in the sum of the two deficits for that color.

Write `K,L` for the sets of color `b` in `A` in the first and second row.
Use `M,N` for the two sets outside `A` in `D`.
Thus `A = K ∪ L`. For example, `KN` means `K ∪ N`.
Let `F(T)` count components less one after addition of `T` to the contracted graph.

The increase is `F(KN) + F(LM) − F(KM) − F(LN)`.
Supermodularity gives these four bounds.

```text
F(KN)  + F(MN) ≤ F(N)  + F(KMN)
F(KMN) + F(AM) ≤ F(KM) + F(D)
F(L)   + F(N)  ≤ F(∅)  + F(LN)
F(LM)  + F(A)  ≤ F(L)  + F(AM)
```

Their sum bounds the increase by `F(∅) + F(D) − F(A) − F(MN) = λᵦ(A)`.
The sum of margins decreases by more than `2δ`.
Thus at some [nonempty price level](PaidExchange.lean),

```text
(δ − τ) |P| / 3 < λ₀(A) + λ₁(A).
```

In particular, if the ranks add for each color at all levels, the exchange must have `τ > δ`.
This conclusion also applies when every interior edge has positive price.

### The same level needs a forest of paid edges

For `τ ≤ δ` the increase is positive at the specified level.
The two colors and the two directions of transfer give four terms for the increase.
One term must exceed `(δ − τ) |P| / 12`.

For this term, take the row that supplies the edges `K` as the first row.
Use their color from that row.

Let `X,Z` be the edges of this color outside `A` in the first and second rows.
Include the free edges in `X` and `Z`.
Write `c` for the component count. The term is

```text
[c(X) − c(XK)] − [c(Z) − c(ZK)].
```

Select a smallest subset `T` of `K` that gives all the new connections over `Z`.
Add a smallest subset `U` of `K` to `XT` for all connections still necessary over `X`.
Then `T` merges `|T|` pairs of components over `Z` and at most `|T|` over `X`.
Thus the term is at most `|U|`.

The [forest proof](ExchangeForest.lean) gives these simultaneous conditions.

* The disjoint subsets `T,U` use only paid edges. The set `U` has more than `(δ − τ) |P| / 12` edges.
* Each edge `d` of `U` crosses a cut that avoids `X`, `T` and all other edges of `U`.
* The ends of `d` have a path in `ZT`. Each such path must use a paid edge of `Z ∖ X` across the cut.

Thus each such path needs a difference outside the exchange, in the opposite direction.
The cut and the path can vary with `d`. The same sets `T,U` apply to all the cuts and paths.
The open problem is to force an exchange that violates these conditions or the bound on `λ₀ + λ₁`.
