# A price obstruction on a tree of tight cuts

[Graph construction](BinaryCuts.md#from-a-real-point-to-a-graph) · [Failure record](ProofAttempts.md#the-cost-of-a-separate-law-for-each-graph) · [Results by question](Results.md)

A real subtour point with a binary tree of tight cuts gives a distribution of directed graphs.
The mean edge counts are `2x`. A walk can traverse an arc in its direction or against it.
The proposed proof used a separate law of walks on **each** such graph.
The target was a mean of at most `2/3` uses of each arc. Repetitions were possible.

**This rule fails.** The written proof below gives two obstructions.

- On 106 vertices each walk uses each arc at most one time.
  No law gives exact marginal `2/3` on each arc. The graph has degree four.
- On 134 vertices the walks can use repetitions and mean use below `2/3`.
  Positive integer prices sum to 27,716. The cheapest connected even spanning multigraph costs **18,478**.
  The proposed budget is `18,477⅓`.

The second graph has cuts of size three.
Half its edge table violates a subtour inequality.
The four-thirds conjecture remains open.
The [ordered-chain theorem](Spine.md) uses different assignments.
For integral `3x`, [nine walks](ThirdCuts/README.md) use the copies of the point directly.

## The graph on 106 vertices

A bar has 15 vertices in order. Put one arc in each direction at each step.
Name the ends top and bottom.
Make three cells in order. Each cell has two bars `P,Q`.

1. In each cell put a top rung `P → Q` and a bottom rung `Q → P`.
2. Between successive cells put an arc from the bottom of the first `P` to the top of the next `P`.
   Put an arc in the opposite direction on the `Q` side. These arcs are the links.
3. Put 16 more vertices in a path `R`. Put one arc in each direction at each step.
4. Connect one end of `R` to the top of the first `P` and the bottom of the last `P`.
   One arc goes to the top. The other comes from the bottom.
   Connect the other end to the top of the first `Q` and the bottom of the last `Q`. Use the opposite directions.

The four arcs in the last operation are the **outer contacts**.
The ladder contains the six bars.
Write `t_P,t_Q,u_P,u_Q` for the outer contacts in order of side at the top and then at the bottom.
The 14 contacts are six rungs, four links and four outer contacts.

Each vertex has two incoming and two outgoing arcs.
Contract each bar. The two vertices of each cell have one arc in each direction between them.
Contract the cells and then the ladder.
The result is a cycle with two arcs of opposite directions at each step.

Contract edges of this cycle until three vertices remain.
Each contraction joins the ends of two opposite arcs.
In the other direction these operations are [permitted splits](BinaryCuts.md#from-a-real-point-to-a-graph).

The minimum cut has size four.
The initial triangle has this property. A cut that separates the children of a split contains the new pair.
One or more other edges must cross the cut.
To see this, delete the parent before the split.
If two components remain, each has four or more edges to the parent. This contradicts degree four.

Thus the graph after deletion is connected.
Each child has two inherited contacts to this graph.
The cut has size three or more and has even size.
The splits here preserve degree four. This proves the induction step.

## A bound on a chain

Use a connected even spanning multigraph.
Use a chain of `m ≥ 2` disjoint nonempty sets with a nonempty exterior.
Use `m+1` disjoint pairs of edges in sequence.
An internal pair joins the two consecutive sets. Each end pair connects its end set to the exterior.
Each set has the pair immediately before it and the pair immediately after it as its boundary.
The end pairs are distinct, also when `m=2`.

Write `c₀,…,cₘ` for their counts and `C` for the sum.
The first and last counts are at most two in this test. The internal counts can be larger.
Let `A` be the indicator of a zero at one of the two ends.

```
A ≤ (C−2)/(m−1) − (c₀+cₘ)/2.                                  (1)
```

All counts have the same parity.
Two zero counts would isolate the interval between them.
For odd counts the two ends each have count one and `C ≥ m+1`.
For even counts `C ≥ 2m`. The end sum is `4−2A`.
This proves (1).

## The signed price test

Give each contact at most one use. Steps of the bars and of `R` can have multiple uses.
Use eight chains.

| Chain | Sets | End pairs | `210/(m−1)` |
| --- | ---: | --- | ---: |
| Each of the six bars | 15 vertices | Rung and other contact at each end | 15 |
| The ladder | 3 cells | Top pair and bottom pair | 105 |
| `R` | 16 vertices | Pair at `P` and pair at `Q` | 14 |

Write `N` for the total use of the outer contacts. The cut of the ladder gives `N=2` or `N=4`.
Then

```
2 − N/2 ≤ Σ A.                                                   (2)
```

Only `N=2` needs proof.
Two contacts at the same end give `A=1` on the ladder.
Two contacts on the same side give `A=1` on `R`.

For a diagonal the counts of the ladder chain are odd.
Each pair of successive cells has one link in use.

The selected side changes at a cell.
One bar uses the upper contact of that cell. The other uses the lower contact.
Parity on a bar forces the use of one rung.
The rung and one of these two contacts meet the same end of a bar.
The other end has count zero. This proves (2).

Multiply (2) by 210 and use (1) on each chain.
Let `B` be the total use of end contacts of the six bars, one time for each incidence.
The sum of all eight end totals is `B+2N`.
Thus

```
420 ≤ Σ [210/(m−1)](C−2) − 105(B+N).
```

Collect the coefficients as signed prices.

| Arc | Number | Coefficient | Signed price |
| --- | ---: | --- | ---: |
| Step of a bar | 168 | `15` | 15 |
| Step of `R` | 30 | `14` | 14 |
| Rung | 6 | `2·15−210` | −180 |
| Link | 4 | `105+2·15−210` | −75 |
| Outer contact | 4 | `105+14+15−210` | −76 |

Thus the signed cost satisfies `cost ≥ 420+2(6·15+105+14) = 838`.
The prices sum to `1,256`. Exact marginal `2/3` gives only `837⅓`.
This proves the first obstruction.

**Three rows fail on 21 vertices.**
Use three vertices in each bar and three in `R`. Keep three cells.
With three subgraphs of equal probability and exact marginals, each pair count totals four.
Its three counts are `2,1,1` or `2,2,0` in some order.
If one chain has a zero count in one row, all counts of that row on the chain are even.
The other two rows must also have even counts on that chain.

Thus each of four positions needs a zero in a different row.
Only three rows exist. Each `A` is therefore zero.
Equation (2) forces `N=4` in each row, above the total budget of eight.

## Positive prices with no limit on repetitions

Use the 106 vertices again.
For each contact `a → b` of signed price `−d`, insert two vertices as follows.

```
a → s ↔ t ↔ b
```

Each replacement uses a [pair of splits](BinaryCuts.md#two-new-vertices-force-exact-use).
The price of the first arc is `630−d`. Each of the four other arcs has price 315.
Keep the step prices.
There are `106+2·14=134` vertices.
The total price is `168·15+30·14+14·1890−1684=27,716`.

For each replacement path, count uses of the three steps.
Their parities agree. At most one count is zero.
Use an undirected copy of the initial contact for each unit in the projection column.

| Counts | Projection | Lower bound on cost |
| --- | ---: | ---: |
| All odd | 1 | `1260−d` |
| All even with a zero | 0 | `1260` |
| All even and positive | 2 | `2520−2d` |

In the middle row the other two counts are two or more. The minimum arc price on the path is 315.
The projection keeps parity at the initial vertices.
It also keeps connectivity. A path with a zero count gives no connection.

Subtract `14·1260` from the total cost to get the remainder `D`.
If no contact projects to two copies, the signed cost is a lower bound on `D`. Thus `D ≥ 838`.

Suppose a contact projects to two copies. Each contact contributes `−d` or more to `D`.
One contribution has lower bound `−d+(1260−d) ≥ −d+1080`.

For each bar and `R` the internal steps cost 210 or more.
For odd counts each step has positive count.
For even counts all but at most one step have count two or more.
This argument permits end counts above two.
Thus `D ≥ 7·210−1684+1080=866`.

This gives a lower bound of `14·1260+838=18,478` on the total cost.
The difference `3·18,478−2·27,716` is two.
No law of walks on this auxiliary graph has all arc means at most `2/3`.

### A walk at equality

Select the six rungs, the two links on the `P` side and the two outer contacts on the `P` side.
Use counts `1,1,1` on selected replacement paths and `0,2,2` on the other paths.

- On each `P` bar omit the first step. Use two copies of each other step.
- On each `Q` bar use one copy of each step.
- On `R` use two copies of each step.

Each cell has a path through the two rungs and the `Q` bar.
The links connect these paths. The two selected outer contacts connect `R`.
Each omitted contact has its two new vertices attached to its target vertex.
All degrees are even.

The signed cost is `3·390+3·210+420−6·180−2·75−2·76=838`.
Thus the price bound is exact.

## What the test excludes

A proof with a separate law for each sample needs a smaller class of samples or different bounds.
The example gives no lower bound above four thirds on a feasible subtour point.
A joint mean could allow excess use in one graph.
A direct choice of walks can also keep the initial contact weights.

**The graph can occur in the assignment.**
Start with the unit triangle on three cities. Follow the splits of the 134-vertex example.
At each split put a unit edge between the children. Divide each inherited weight equally between them.
All weights on distinct pairs remain positive. The tree cuts remain tight.

The subtour inequalities also remain valid.
Only a cut that separates the two children needs a check.
If one side is a singleton, its cut has weight two.
Otherwise let `C,D` be the two sides without the children.
The cuts of `C,D` have total weight four or more. They count the external weight of the two children one time.
That weight is two. Thus the weight between `C,D` is one or more. The new unit edge gives the rest.

In the [assignment](BinaryCuts.md#from-a-real-point-to-a-graph), divide the incoming mass equally between the two columns of each city.
The indicated arcs use each source slot one time and enter each city two times.
Thus they give a permutation of positive entries. Subtract a positive multiple of that permutation with its labels.
The residual matrix has equal row and column sums. A decomposition of that matrix gives the other samples.

This proves that a valid decomposition can include this graph. A different decomposition could avoid it.

A separate integer check used reduced contact counts of zero, one and two.
It found 66,382 vectors with positive even boundary counts on the bars, on `R` and on all cell intervals.
The minimum lower bound from the seven internal paths and the replacement costs was 18,478.
The proof above does not use this check.
