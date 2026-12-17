# TSP proofs

This project uses Lean 4.19.0 and Mathlib 4.19.0.

## Cut bounds with dirty vertices

Lean proves `SelectedCutTours.crossing_bound` for symmetric costs. Let `D` contain the `m` dirty vertices. All other vertices are clean.

The cut divides the vertices into sides `S` and `T`. This inequality must hold for each choice of four different clean vertices with `a,x ∈ S` and `b,y ∈ T`.

```text
c(a,x) + c(b,y) < c(a,b) + c(x,y).
```

Then each optimal tour crosses the cut at most `2m + 2` times. The anchor can be dirty. A closed tour has as many entries into `T` as exits. Each dirty vertex touches at most one entry. With `m + 2` entries, two entries have four clean endpoints. A 2-opt exchange then decreases the cost.

### Compatible cuts with ties

`WeakHierarchy.lean` permits equality in the exchange inequality. Take a finite family of compatible cuts. Two cuts are compatible if one of their four intersections is empty. Each cut can have its own set of dirty vertices.

`SelectedCutTours.simultaneous_weak_cuts` gives **one common optimum**. At each cut it has at most one clean entry and one clean exit. The total bound at that cut is still `2m + 2`.

The proof adds a small cost for each cut that an edge crosses. A repair at one cut cannot increase the count at any compatible cut. It strictly reduces the count at its own cut. A finite minimum permits a positive perturbation that preserves original optimality.

The conclusion about one optimum is necessary. If all costs are zero, an alternating tour is optimal and can cross a cut more than twice.

### Strict ultrametric margins

`UltrametricOutsideCut.every_optimum_crossing_bound` proves the same bound with the margin `A + B < h`. The symmetric function `U` must satisfy the strong triangle inequality on all vertices. The bounds below apply only to clean pairs.

| Pair of different clean vertices | Required bounds |
| --- | --- |
| Two in T | `U ≤ h` and `c ≤ A` |
| One on each side | `h ≤ U ≤ c` |
| Two in S | `c − U ≤ B` |

## Fractional optima and tours

The symmetric Held–Karp LP gives each edge a nonnegative weight. Each city has total weight two. Each cut with two nonempty sides has weight two or more.

`FractionalCuts.dirty_vertex_cut_bounds` uses the strict exchange inequality above. Each optimum has clean cut weight at most two. Its total cut weight is at most `2m + 2`. With no dirty cities, `strict_twoOpt_cut_eq_two` gives equality. The proof finds a single tight cut that contains all positive clean edges in the forward direction.

### Six cities with a gap

Use two rows and three columns. A row change costs one. A column change costs three. An edge that changes row and column costs four.

Each column passes the strict exchange test. The three columns give all the internal cuts of a binary tree. Each optimum of the LP gives each column cut weight two.

| Solution | Vertical edges | Horizontal edges | Diagonal edges | Cost |
| --- | --- | --- | --- | --- |
| Fractional optimum | Three of weight 1 | Six of weight ½ | None | 12 |
| Optimal tour | Three | Two | One | 13 |

The three vertical edges change rows three times. A closed tour must change rows an even number of times. The fractional point cannot come from a mixture of tours.

`CombGap.six_city_gap` proves the two optimal values. For an odd number `p ≥ 3` of columns, `CombGap.odd_gap` proves an LP optimum of `4p` and a tour lower bound of `4p + 1`. For `p ≥ 5`, the column cuts alone leave the order of the columns open.

The proof uses a [comb inequality](https://math.mit.edu/~goemans/18453S17/TSP-CookCPS.pdf#page=13). One row is the handle. Each column is a tooth.

## Consequence for bad edges

`SelectedCutTours.crossing_bound_of_bad_edges` uses a set of `k` bad edges. The exchange inequality must hold if no bad edge connects two of the four vertices.

Select one endpoint of each bad edge for `D`. No bad edge can connect two clean vertices. This excludes bad edges from the two new edges and the two removed edges. Thus `|D| ≤ k` gives at most `2k + 2` crossings. A smaller vertex cover gives a tighter bound with `SelectedCutTours.crossing_bound`.

## Why the bound is sharp

This is a proof on paper. For each `m ≥ 1`, let `S` contain two clean vertices `X` and `m` dirty vertices `D`. Let `T` contain `m + 1` clean vertices `Y`. Use the symmetric costs below.

| Edge | Cost |
| --- | --- |
| Between X and Y | 1 |
| Between X and D, or between two vertices in D | 2 |
| All other edges | 0 |

On clean vertices, each exchange replaces two edges of cost 1 with two edges of cost 0. Each tour must enter and leave `X`. Thus 2 is a lower bound on its cost. The tour below attains that bound.

```text
x₁ → x₂ → (yᵢ → dᵢ for i = 1, …, m) → yₘ₊₁ → x₁
```

Each optimum must use two edges between `X` and `Y`. No optimum can use an edge of cost 2. Thus the two neighbors of each dirty vertex belong to `Y`. These edges add `2m` crossings.

## Compile the proofs

Open a terminal in this folder. Use this command to compile all proof files and the example.

```sh
lake build
```

## Try a new proof

Open this folder in VS Code Insiders. Open `Research.lean`. The example uses `costs.1` to prove that one tour has a cost of 50.

Add a proof below the example. Save the file. After a full build, use this command to check the file.

```sh
lake env lean Research.lean
```

If you change an imported proof, use `lake build` again.

## Add a file

Make a file in this folder, for example `NewResult.lean`. Add `import TspLean` at the top to use all modules. Add `"NewResult"` to the `roots` list in `lakefile.toml`. Use `lake build` to compile the project.

## Mathlib cache on macOS

If macOS reports `__DATA_CONST segment missing SG_READ_ONLY flag` for the cache program, use these commands.

```sh
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get
lake build
```
