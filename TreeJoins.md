# Uniform trees and parity correction

Let `T` be a uniform spanning tree of a four-regular graph with unit edge costs.
Let `J` be a minimum join of the odd vertices of `T`.
Its vertices of odd degree are the same as those of `T`.
Thus `T + J` is a connected even multigraph.
At the half-integral point, the budget for each edge is `2/3`.
The degree budget at each vertex is `8/3`.

Consider a ring with an even number of vertex pairs.
**The mean edge load is above two thirds if and only if the ring has 192 cities or more.**
The mean edge load tends to `27/40`.
A second example has no squares. At one vertex the expected degree is above the budget.
Each example has no proper cut of size four.

These are bounds on the multigraph before metric shortcuts.
They apply to a fixed tree law. The four-thirds conjecture remains open.
The [lower bound of 11/8](https://arxiv.org/abs/2311.01950) for maximum entropy uses a different family with cycle cuts.

## What a tree estimate controls

For a half-integral optimum, [Karlin, Klein and Oveis Gharan](https://arxiv.org/abs/1908.00227) give the factor `1.49993`.
[Gupta and coauthors, Theorem 1.1](https://arxiv.org/pdf/2111.09290#page=2) give `1.49842` for a half-integral solution.
[Klein and Taziki, Theorem 1.1](https://arxiv.org/pdf/2507.17999#page=2) give `1.49776` for maximum entropy at a half-integral optimum.

Let `G` be a simple quartic graph on `n` vertices.
Each cut with two or more vertices on each side must have six or more edges.
For even `n`, [Haddadan and Newman, Theorem 1.7](https://arxiv.org/pdf/1907.02120#page=27) give `3/2 − 1/42`.
A random perfect matching changes the tree marginals to one on the matching and one third elsewhere.

Their parity correction vector has mean `5/21` for each edge.
The tree gives `1/2` on average. The sum is `31/42`.
The target `2/3` requires a decrease of `1/14` for each edge in that calculation.

[Klein and Taziki, Theorem 1.2 and Section 6](https://arxiv.org/pdf/2507.17999#page=29) also use a random matching before the tree sample.
They give `1.4671` for even `n` and `1.4671 + O(1/n)` for odd `n`.
These factors control tour cost. A convex average of the stated bounds exceeds four thirds.
The [root price test](Complementary.md#the-two-price-inequalities) also requires a joint law of two colors and the same repair after root deletion.

The bound depends on the tree distribution.
On half-integral cycle cuts, [Jin, Klein and Williamson, Theorem 1.2](https://arxiv.org/pdf/2607.01536#page=3) give `10/7` for maximum entropy on rooted 1-trees with marginals `x`.
Their [cycle-cut construction](https://doi.org/10.1007/s10107-025-02193-5) gives four thirds on that class.
The [lower bound of `11/8 − o(1)`](https://arxiv.org/pdf/2311.01950#page=2) concerns the specified maximum entropy algorithm.
It gives no lower bound for all tree distributions.

## Choose the tree and join together

For a cycle-cut point fix any root.
The [six-tree law](SixTreeLaw.lean) uses every pair of root edges once.
Every edge copy belongs to three initial rows and one join.
The [proof](SixTreeTours.md) selects two complementary trees twice, with a different prescribed part each time.
The [three-tour result](SixTreeCycles.lean) can omit a specified edge before shortcuts.

The [one-path test](OnePath.md) gives an exact answer for a prescribed internal path.
Use it in a third of the rows. Its complement after closure must meet all cuts of size four or six.
The [necessity proof](PathFrequency.lean) uses no joins.
The [converse](ReserveTrees.lean) gives half marginals, uniform root pairs and a repair rate of one sixth.
The length of this list can vary.

For a general graph, fix a finite family of initial rows.
Allow every joint law of an initial row and a valid join, with half marginals on initial edges.
One can restrict each join to an edge set. Removal of two copies preserves parity and cannot increase nonnegative cost.
The feasible mean repair vectors form a compact convex set `Q`.

Suppose that for each nonnegative price table `w` some such law has repair cost at most `w(E)/6`.
Then one law has repair probability at most `1/6` on every edge.
Otherwise the constant vector `1/6` lies outside the sum of `Q` and the nonnegative orthant.
Strict separation gives a nonnegative price table that violates the assumption.
The converse follows by summation. This written argument requires the freedom to mix the laws.

## Parity correction on odd cuts

For the [dual cost estimate](AdaptivePrices.md) select a maximum entropy tree off the root.
Add a uniform pair of root edges independently of the tree.
Mean edge use is one half. Each odd cut needs capacity one in that sample.
The [affine bound](CutReflection.lean) gives a saving of `7/240` times the mean price on four-edge cuts.
An [unrestricted quadratic price](QuadraticCut.lean) already prevents this proof cut by cut.
Even with shared capacities, a [written packing](AdaptivePrices.md#shared-capacities-on-a-chain) exceeds the full budget for this fixed law.
This tree law differs from the uniform spanning tree on the full graph.

The [T-join theorem](TerminalJoin.lean) applies to each finite graph.
Set the entries of a symmetric nonnegative table `z` to zero on the diagonal and on missing edges.
Let `S` be the set of terminals. Require

```text
z(δ(U)) ≥ 2    whenever |S ∩ U| is odd.
```

One finite distribution of multigraphs has these properties.

- Each terminal has odd degree. Each other vertex has even degree.
- No multigraph has a loop. Parallel edges are permitted.
- Each edge `e` has mean multiplicity `z(e)/2`.

The last identity holds for all signed symmetric costs with zero diagonal.
Use the cost of one undirected edge to get its mean multiplicity.
The result is the sufficiency direction of the [Edmonds–Johnson description, Section 3](https://web.eecs.umich.edu/~pettie/matching/Edmonds-Johnson-chinese-postman.pdf).
Parity gives the reverse implication. Each multigraph crosses each cut with an odd number of terminals one or more times.

### Proof by vertex copies

[Make copies of each vertex](CopyMatching.lean) to divide the incident weight into shares of two or less.
Only terminals get an odd number of copies.
[Each pair of copies](CopyScale.lean) at the two ends gets the same share of the edge weight.
Fill the remaining degree with equal weights between distinct copies of the same vertex.

A cut through a group of copies has [weight two or more](CopyCut.lean).
For example, suppose the cut puts `x` of the `m` copies on one side, where `0 < x < m`.
The cut splits `x(m − x) ≥ m − 1` pairs in the group.
For each copy in a different group, the cut splits one or more pairs with this group.
These contributions cover the full row sum of one copy.

If no group splits, an odd cut corresponds to a cut with an odd number of terminals.
Thus the [perfect matching decomposition](MatchingDecomposition.lean) applies.
Project each matching back to the graph and discard loops.
This preserves parity and gives the stated means.

### From joins to tours

Let `D` be a connected spanning multigraph.
Take its [odd vertices](OddEndpointSet.lean) as terminals.
The cut inequality applies only where `D` crosses the cut an odd number of times.
Add a join to `D` and shortcut the resulting [Euler walk](ParityTour.lean).

The same [tour distribution](MetricOddJoin.lean) satisfies this bound for all symmetric metrics.

```text
mean tour cost ≤ cost(D) + (c · z)/2
```

The proof permits a different table for each initial graph.
The choice of a graph and a table that meet the four-thirds budget remains open.

## A ring of pairs

Let `r ≥ 4` be even. The graph has `r` pairs in a circle.
Join each two consecutive pairs by all four possible edges. These four edges make one tile.
The graph is simple, bipartite and transitive on edges and vertices.

Its uniform tree law has marginal `(2r − 1)/(4r)` on each edge.
Thus it has maximum entropy among all laws with these marginals.

Each cut with two or more vertices on each side has size six or more.
Each tile incident to a split pair contributes two edges.
Two split pairs touch three or more tiles.

With one split pair, the other pairs must change sides.
That change contributes four more edges.
Without a split pair, two changes contribute eight edges.

The graph has two complementary Hamiltonian cycles.
Use parallel matchings in `r − 1` tiles. Use a crossed matching in the last tile.
One exchange of the two labels makes a single cycle.
The complement has an odd number of exchanges.
Thus a different law gives mean load one half.

## Minimum joins in two parity classes

Tile `i` goes from pair `i` to pair `i + 1` modulo `r`.
Write `pᵢ` for the parity of the number of tree edges in tile `i`.
The two degrees at each pair have even sum in the completed graph.
Thus the tile parities of a join must equal `p` or its complement.
Write `C₀` and `C₁` for the minimum sizes in those two classes.

Reduce join multiplicities modulo two.
A tile and its complement have the same vertex parities.
Thus an odd tile needs one edge. An even tile needs zero or two edges.
An odd tile permits an independent choice of its end at each pair.
Two edges in an even tile can change the parities of the two vertices at one pair or at the two pairs.

A pair needs a two-edge tile if the two incident tiles are even and the two tree degrees are odd.
At all other pairs, zero changes from even tiles suffice.

Consider a maximal run of consecutive pairs with this requirement.
For length `j`, the minimum is `⌈j/2⌉` two-edge tiles.
One tile serves at most two pairs. Select the outgoing tile of each first unserved pair in order.
Each class has one or more odd tiles, because `2r − 1` is odd and `r` is even.

If the two degrees at a pair are odd, the incident tree tile parities agree.
Only one class then has a requirement. Adjacent requirements have the same class.

One bit records the payment at the previous pair.
The next payment bit `b` is one if and only if the two tree degrees are odd and the previous bit is zero.
A pair with unequal incident tile parities resets the bit.
This gives a unique cyclic choice.

At each pair the contribution to `C₀ + C₁` is `1 + 2b`.
The contribution to `D = C₀ − C₁` is one if `pᵢ ≠ b`, and minus one if `pᵢ = b`.
Consequently the minimum join has size `(C₀ + C₁ − |D|)/2`.

## A finite check for all even sizes

The [integer calculation](experiments/ring_joins.py) gives three identities.

```text
τ = r · 2^(3r − 2)
E[C₀ + C₁] = (14r + 3)/10 − (72r − 56)/(5 · 4^r)
E[D²] = (9r − 8)/25 − (1080r² − 4576r + 4592)/(25 · 4^r)
```

Here `τ` counts the spanning trees.
For an independent count, split the Laplacian into pair differences and pair constants.
On differences the eigenvalue is four with multiplicity `r`.
On constants the matrix is two times the cycle Laplacian.
The matrix-tree theorem gives `4^r · 2^(r−1) · r²/(2r) = τ`.

The calculation reads one tile at a time.
Exchanges in each pair reduce the first tile to six cases.
The state records which vertices of the first and current pairs are connected.
It also records two parity bits and the payment bit.

Reject an edge that closes a cycle.
Reject a component when its last vertex leaves the state.
At closure, check for one component and the initial payment bit.
The multiplicities account for the first-tile exchanges.

There are at most `15 · 4 · 2 = 120` states.
For each state keep the count and the sums of `C₀ + C₁`, `D` and `D²` for the tiles so far.
A difference increment `h` adds `2hD + h²` to the square.
Thus all updates use a fixed linear map of dimension at most 480.
The first tile and the initial bit affect only the first and last vectors.
The same map applies to all interior tiles.

For even sizes, use the square of this map.
By Cayley–Hamilton each output satisfies the same recurrence of order at most 480.
After multiplication by `τ`, the proposed means are sums of polynomials times `8^r` and `2^r`.
The degree for `8^r` is at most two. The degree for `2^r` is at most three.

With `X` the shift by two tiles, `(X − 64)^3 (X − 4)^4` annihilates these expressions.
The differences thus satisfy recurrences of order at most 487.
The program checks the first 487 even sizes from 4 through 976 with exact integers and fractions.

By Cauchy–Schwarz, `E|D| ≤ (3/5)√r`.
Hence `E|J|/r → 7/10` and `E[|T| + |J|]/(4r) → 27/40`.
For `r ≥ 144`, `E[C₀ + C₁] ≥ 7r/5` and `(3/5)√r ≤ r/20`.
Then `E|J| ≥ 27r/40 > 2r/3 + 1`.
This proves strict excess above two thirds.

For the finite range, the program also counts trees by the number of positive increments of `D`.
Each histogram bin has 802 bits for `r ≤ 200`.
There are at most `2 · 16^r` choices for the tiles and initial bit.
No bin can overflow.
The exact histogram check covers each even size from 4 through 200.

| Cities | Mean edge load before shortcuts |
| ---: | ---: |
| 100 | 0.662529013970 |
| 188 | 0.666660291251 |
| 192 | 0.666769109192 |
| 200 | 0.666975662432 |
| 400 | 0.669735935809 |

## A square-free example

Use 10 or 20 copies of the incidence graph with points and lines indexed modulo 13.
Point `i` meets the lines `i + d` for `d ∈ {0,1,3,9}`.
For points 0, 4 and 8, redirect the edge with `d = 0` to the next copy in a circle.
The [graph checks](experiments/plane_joins.py) verify degree four, girth six and bipartiteness.
They list all minimum cuts from vertex zero to each other vertex. Each minimum cut isolates one vertex.

If the tree crosses a cut `k` times, each even completion of the tree crosses `k + (k mod 2)` times or more.
Thus `E[degree] ≥ 2 + 2 Pr(deg_T ≥ 3)` at each vertex.
Give cut edges weight `z` and all other edges weight one.
The coefficient of `z^k` in a Laplacian cofactor counts the trees with `k` crossings.
The program calculates the coefficients by exact interpolation.

| Cities | Lower bound at point 4 | Lower bound across one copy |
| ---: | ---: | ---: |
| 260 | 2.654160490770 | 4.261477969337 |
| 520 | 2.668544565797 | 4.320040460728 |
| Budget | 8/3 | 4 |

A copy has six exterior edges.
Its budget of four follows from the pointwise edge budget.
It is not a tight cut of the half-integral point.
The vertex bound alone is above the tight-cut budget at 520 cities.
The calculation here uses uniform trees. It makes no assertion about trees with fitted edge weights.

## Reproduction

These calculations use Python. The recurrence proof is on this page.
Use the commands at the project root. Each program checks exact inequalities before it prints rounded values.

```sh
uv run --no-project python -S experiments/ring_joins.py
uv run --no-project --with igraph --with python-flint python experiments/plane_joins.py
```
