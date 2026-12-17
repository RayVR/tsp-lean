# Road tests for graph certificates

The test used all 15 road tables in the local benchmark suite. The network saw only synthetic tables before the test.
The experiment used no road costs to select weights, thresholds or the candidate sequence.

## What the network learned

Message weights decreased with cost.
It predicted a potential `p`, a diagonal shift `d` and a scale for each vertex.
The spectral decoder used the eight largest eigenvalues of the shifted Gram matrix to calculate the coordinates `z`.
It used a minimum eigenvalue of 10⁻⁶ before the square root.

Each city gave two candidate neighborhoods. One contained the city and its two nearest neighbors.
The other used the largest gap in the sorted costs that left three or more cities on each side.
The network scored the cuts and ranked the outliers in each cut.
The decoder kept eight different cuts and tried zero to three outliers by rank.

The loss used the worst exchange margin for each candidate and the frequency of violations at each vertex.
It also used spectral error and a hinge loss for star gains.
The optimizer used 600 updates on random clustered metrics with 12, 16 and 20 vertices.
The road tests used 30 to 200 vertices. Each test size was new.

## Decisions on the input costs

Lean read the integer tables and proposals from different files.
Each useful cut had three or more clean cities on each side and a maximum of three outliers.
The exchange test used strict inequalities in the two orientations.
The potential test accepted only positive residuals across the cut and nonpositive residuals on each side.

| Test | Accepted | Rejected | Second checks | Unsound acceptances |
|---|---:|---:|---:|---:|
| Neural cut | 146 | 334 | 480 | 0 |
| Neural potential | 0 | 480 | 480 | 0 |
| Neural star | 2 | 1,367 | 1,369 | 0 |
| Direct cut | 15 | 0 | 15 | 0 |

The network supplied an accepted cut on 12 tables. Each of the four clustered tables had an accepted cut without outliers.
Direct search found an accepted cut on all 15 tables.
The count of accepted cuts includes different outlier masks for the same cut.
The two stars excluded one edge each, on Luxembourg 30 and California 50.

The test rounded `p` and `d` at scale 2²⁰ and `z` at scale 2¹⁰.
It used `s = -2zzᵀ` for the star test.
Lean examined each star on the input costs and on `2s - c` at the same scale.
A second implementation compared the absolute gain error with the nominal gain.

None of the 15 residual matrices was positive semidefinite.
A numerical eigensolver proposed a direction for each table.
Lean and the second test gave the same negative integer value for each quadratic form.
The matrix for this test was `p1ᵀ + 1pᵀ + 2 diag(d) - 2zzᵀ - 2²⁰c` in integer units.
The cut proof uses only the source costs. It does not use the spectral fit.

## Time to an accepted cut

The first policy stopped at the first accepted proposal in the fixed sequence.
It examined 145 masks. It used direct search only on the three tables where Lean rejected all masks.

The direct method minimized the number of outliers. The first policy used one more outlier on two tables.
Each method met the same minimum requirements. The two methods can select different side sizes.

| Operation | Seconds for 15 tables |
|---|---:|
| Network inference, quantization and cut selection | 1.000 |
| Lean tests until first acceptance or failure | 2.248 |
| Direct search after failure | 4.220 |
| Lean tests of fallback cuts | 0.002 |
| **First policy total** | **7.470** |
| Direct search on all tables | 19.357 |
| Lean tests of direct cuts | 1.708 |
| **Direct total** | **21.065** |

The test of all proposals took 29.639 seconds for the Lean cut tests and 0.029 seconds for the potential tests.
Star selection took 0.299 seconds. Lean took 0.298 seconds for the star tests.
These times exclude process startup, file operations, training, second checks and the spectral diagnostic.

The experiment measured each stage one time on a shared machine. Host load varied.
The totals add the stage times. The times do not show a speed advantage for the tour solver.

The table gives the number of accepted masks out of 32 and the number of accepted stars out of all nominations.
The outlier columns give the direct and first policy counts. The rank column starts at one.
The size column gives the smaller clean side for the first policy.

| Table | Masks | Stars | Direct outliers | First outliers | Rank | Size | First ms | Direct ms |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| euroroad_100 | 18 | 0/83 | 0 | 0 | 1 | 7 | 112.7 | 202.9 |
| euroroad_200 | 22 | 0/158 | 0 | 0 | 1 | 21 | 1666.9 | 2523.5 |
| euroroad_50 | 8 | 0/46 | 0 | 0 | 1 | 6 | 6.0 | 19.7 |
| euroroad_clustered_60 | 18 | 0/21 | 0 | 0 | 1 | 10 | 44.9 | 418.1 |
| luxembourg_osm_clustered_120 | 25 | 0/39 | 0 | 0 | 1 | 15 | 279.9 | 8024.6 |
| luxembourg_osm_clustered_60 | 24 | 0/18 | 0 | 0 | 1 | 10 | 47.9 | 129.0 |
| luxembourg_osm_road_100 | 5 | 0/156 | 1 | 1 | 6 | 3 | 168.7 | 57.7 |
| luxembourg_osm_road_200 | 6 | 0/267 | 1 | 2 | 3 | 6 | 322.2 | 1355.5 |
| luxembourg_osm_road_30 | 10 | 1/38 | 1 | 1 | 2 | 3 | 2.4 | 14.7 |
| luxembourg_osm_road_60 | 0 | 0/85 | 2 | 2 | fallback | 3 | 185.1 | 360.0 |
| snap_roadnet_ca_100 | 0 | 0/149 | 2 | 2 | fallback | 3 | 1878.6 | 3204.3 |
| snap_roadnet_ca_50 | 0 | 1/81 | 3 | 3 | fallback | 3 | 2441.7 | 2079.5 |
| snap_roadnet_pa_100 | 1 | 0/142 | 2 | 3 | 28 | 3 | 295.4 | 879.7 |
| snap_roadnet_pa_50 | 5 | 0/70 | 2 | 2 | 3 | 4 | 3.4 | 1374.6 |
| snap_roadnet_pa_clustered_60 | 4 | 0/16 | 0 | 0 | 1 | 20 | 13.7 | 421.0 |

## Initial solver comparison

The same integer program used degree constraints and added subtour constraints after each disconnected result.
The solver stopped at a connected optimum or a time limit.
The target was five seconds for each run. Some solver calls continued after the target time.
The sequence of the three runs changed with each table.

The direct and network runs added at most one inequality. The inequality sets a limit of two edges between the clean sides.
The network run used the accepted proposal with the minimum number of outliers and then the largest smaller side.
If Lean rejected all cuts, it used the plain solver.
The solver did not use the star exclusions. The times exclude cut generation and verification.

| Table | Plain s | Direct s | Network s | Tour cost |
|---|---:|---:|---:|---:|
| euroroad_100 | limit | limit | limit | — |
| euroroad_200 | limit | limit | limit | — |
| euroroad_50 | 0.775 | 0.636 | 0.847 | 329 |
| euroroad_clustered_60 | 2.801 | 1.778 | 1.763 | 177 |
| luxembourg_osm_clustered_120 | limit | limit | limit | — |
| luxembourg_osm_clustered_60 | 3.615 | 3.487 | 4.268 | 246020 |
| luxembourg_osm_road_100 | limit | limit | limit | — |
| luxembourg_osm_road_200 | limit | limit | limit | — |
| luxembourg_osm_road_30 | 0.188 | 0.259 | 0.299 | 338102 |
| luxembourg_osm_road_60 | limit | limit | 3.262 | 459917 |
| snap_roadnet_ca_100 | limit | limit | limit | — |
| snap_roadnet_ca_50 | 0.739 | 0.295 | 0.347 | 4232 |
| snap_roadnet_pa_100 | limit | limit | limit | — |
| snap_roadnet_pa_50 | 0.177 | 0.235 | 0.275 | 3821 |
| snap_roadnet_pa_clustered_60 | 1.164 | 0.970 | 0.927 | 1609 |

All three runs gave the same cost on seven tables.
On these tables the totals were 9.459 seconds without a cut, 7.660 seconds with direct search and 8.726 seconds with network proposals.
On Luxembourg 60 without clusters, the network run used the plain solver. Its completion reflects timing variation.

The solver checked the degrees, connectivity, integer cost and reported lower bound.
Lean proved the restrictions on optimal tours. It did not prove the numerical solver results.

A second run without the time limit gave cost 463 for Euroroad 100 in all three runs.
The second experiment stopped after five minutes without a complete comparison for Euroroad 200.
The search found no Concorde executable or library in the local projects, system paths or the two Python environments.
The comparison has no Concorde times.

## Total time from the input table to a tour

The two methods solved the same 13 tables. The costs agreed on all 13.
The hybrid method used 8.344 seconds less in total on these tables.
The solver times differed by only 0.083 seconds.
The hybrid method finished first on eight of these tables.
Each method stopped at the time limit on the two tables with 200 cities.

The hybrid method kept the first policy and its fixed sequence of proposals.
It used direct search only on Luxembourg road 60 and California 50 and 100.
The direct method used the same direct search on each table.
The two methods used the same Lean test and the same integer program.
Each program had one limit on clean crossings and a solver target of 30 seconds.

The test started with the input matrix and the network weights in memory.
It used synthetic data for warmup and changed which method ran first after each pair.
It used one run for each method on each table. Host load varied.
The results do not show a repeatable difference in solver speed.

All times below are in seconds.
Search includes inference, quantization and all direct searches for that method.
Check includes proposal files, Lean startup, verification and the result conversion.
Reduction includes search, check and the cost file.
Total includes all operations through the solver result.
These times do not include training or the second checks.

| Tables | Method | Outliers | Search | Check | Reduction | Solver | Total |
|---|---|---:|---:|---:|---:|---:|---:|
| Initial seven | Direct | 6 | 7.160 | 0.868 | 8.038 | 4.671 | 12.710 |
| Initial seven | Hybrid | 6 | 4.268 | 0.812 | 5.122 | 4.694 | 9.817 |
| All 13 solved | Direct | 13 | 14.253 | 2.109 | 16.408 | 42.289 | 58.698 |
| All 13 solved | Hybrid | 14 | 6.336 | 1.762 | 8.147 | 42.206 | 50.354 |
| All 15 with limits | Direct | 14 | 16.104 | 4.243 | 20.399 | 103.734 | 124.135 |
| All 15 with limits | Hybrid | 16 | 7.342 | 3.851 | 11.247 | 102.588 | 113.838 |

The initial seven are the tables with three complete runs in the five-second trial.
The paired trial used a different SciPy environment. Compare methods only in the same trial.
For example, the hybrid and direct methods selected the same cut on California 100.
Their solver times differed by 1.595 seconds on that table.

All 30 selected cuts and all 26 tours passed the second checks.
They verified the first accepted rank, degrees, connectivity, integer costs and clean crossings.
A numerical solver supplied the lower bounds. Lean proved the cut restriction for each optimum.

The table uses D for direct and H for hybrid.
The k columns give the outlier counts after fallback.
The cost columns give the optimum from the solver or the status “limit” for an incomplete run.

| Table | D k | H k | D reduction | H reduction | D solver | H solver | D total | H total | D cost | H cost |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| euroroad_100 | 0 | 0 | 0.231 | 0.146 | 2.257 | 2.084 | 2.488 | 2.230 | 463 | 463 |
| euroroad_200 | 0 | 0 | 3.109 | 2.034 | 31.288 | 30.189 | 34.398 | 32.223 | limit | limit |
| euroroad_50 | 0 | 0 | 0.147 | 0.103 | 0.364 | 0.615 | 0.512 | 0.718 | 329 | 329 |
| euroroad_clustered_60 | 0 | 0 | 0.798 | 0.168 | 0.555 | 0.629 | 1.353 | 0.797 | 177 | 177 |
| luxembourg_osm_clustered_120 | 0 | 0 | 5.376 | 0.184 | 6.119 | 6.531 | 11.496 | 6.715 | 249276 | 249276 |
| luxembourg_osm_clustered_60 | 0 | 0 | 0.077 | 0.127 | 1.553 | 1.500 | 1.630 | 1.627 | 246020 | 246020 |
| luxembourg_osm_road_100 | 1 | 1 | 0.079 | 0.143 | 2.067 | 2.238 | 2.146 | 2.381 | 553756 | 553756 |
| luxembourg_osm_road_200 | 1 | 2 | 0.881 | 1.066 | 30.157 | 30.193 | 31.038 | 31.260 | limit | limit |
| luxembourg_osm_road_30 | 1 | 1 | 0.342 | 0.064 | 0.055 | 0.405 | 0.398 | 0.470 | 338102 | 338102 |
| luxembourg_osm_road_60 | 2 | 2 | 0.481 | 0.533 | 4.823 | 3.535 | 5.304 | 4.068 | 459917 | 459917 |
| snap_roadnet_ca_100 | 2 | 2 | 1.532 | 1.695 | 7.491 | 5.896 | 9.023 | 7.590 | 6754 | 6754 |
| snap_roadnet_ca_50 | 3 | 3 | 4.002 | 4.439 | 1.005 | 0.623 | 5.007 | 5.062 | 4232 | 4232 |
| snap_roadnet_pa_100 | 2 | 3 | 0.671 | 0.325 | 14.859 | 17.228 | 15.531 | 17.553 | 5758 | 5758 |
| snap_roadnet_pa_50 | 2 | 2 | 2.115 | 0.107 | 0.509 | 0.236 | 2.624 | 0.343 | 3821 | 3821 |
| snap_roadnet_pa_clustered_60 | 0 | 0 | 0.557 | 0.114 | 0.631 | 0.686 | 1.187 | 0.800 | 1609 | 1609 |

## Reproduction

Use the project root as the current directory.
The scripts read the road suite from `../tsp-verification` and the direct search, matrix reader and star routines from `../tsp-lean/benchmarks`.
The commands below assume one Python environment with PyTorch, NumPy, SciPy, NetworkX and tsplib95.

The recorded test used two existing environments.
The network and the paired runs used PyTorch 2.9.1, NumPy 2.4.0 and SciPy 1.16.3.
The road reader, the second checks and the five-second trial used the benchmark environment.
It had tsplib95 0.7.1, NetworkX 2.8.8, NumPy 2.5.5 and SciPy 1.18.1.

The linker command applies to the test Mac.
The executables receive the cost tables first and the proposals second.
The files in `.lake` contain the proposals, decisions and times in nanoseconds. The solver reports seconds.

```sh
lake build
lake env leanc -O3 -Wl,-no_data_const -o .lake/check .lake/build/ir/CutInput.c .lake/build/ir/experiments/RoadCheck.c
lake env leanc -O3 -Wl,-no_data_const -o .lake/first .lake/build/ir/CutInput.c .lake/build/ir/experiments/First.c
uv run python -B experiments/graph.py
uv run python -B experiments/roads.py
uv run python -B experiments/propose.py
.lake/first .lake/matrices.json .lake/trials.json > .lake/first.jsonl
uv run python -B experiments/fallback.py
.lake/first .lake/matrices.json .lake/fallback.json > .lake/fallback.jsonl
.lake/first .lake/matrices.json .lake/direct.json > .lake/direct-first.jsonl
uv run python -B experiments/audit.py
.lake/check .lake/matrices.json .lake/trials.json > .lake/learned-results.jsonl
.lake/check .lake/matrices.json .lake/comparison.json > .lake/direct-results.jsonl
uv run python -B experiments/solve.py
uv run python -B experiments/end_to_end.py
uv run python -B experiments/compare.py
```
