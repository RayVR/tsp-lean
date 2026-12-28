# A fractional cover by removable cycles

[Lean theorem](Cover.lean) · [Cut equality](Basic.lean) · [Detours](Detours.lean) · [Open target](../SplitTours.md#connected-parity-cuts)

## One cover for all edges

Let $G$ be a finite loopless quartic multigraph of minimum cut four.
Each edge copy has its own index. A cycle is a minimal nonempty even edge set.
A cycle is removable if its deletion leaves a connected graph on all the vertices.

The [cover theorem](Cover.lean) gives nonnegative weights $m_C$ on removable cycles with
$$
  \sum_{C\ni e}m_C=1,\qquad
  \sum_{C\supseteq\{e,f\}}m_C\le 1/3\quad(e\ne f).
$$

The second bound includes pairs at arbitrary distance.
It is [an equality](Basic.lean) on each pair in a cut of size four.
A cycle in the support meets such a cut in zero or two edges.
Fix one edge of the cut. The joint weights with the other three sum to one.

For each edge $e$, use the weights on the cycles through $e$ as probabilities.
Remove $e$ from the chosen cycle. This gives a simple path between its ends.
The other edges of $G-e$ give a connected even spanning graph.
Each edge of $G-e$ has probability at most one third on the path.

Thus for **each** nonnegative price table $w$ some [such path](Detours.lean) has price at most $w(E-e)/3$.
The law is common to all prices.

## Proof by removal of one vertex

With two vertices, give each pair of [parallel edges](Parallel.lean) weight one third.
For three or more vertices, select a vertex $v$ and one of its four edges $e$.
Pair $e$ with a different incident edge $f$. Pair the two remaining edges.
Remove $v$ and replace each pair by one new edge.

* A shore away from $v$ blocks $f$ if its cut has size four and receives exactly $e,f$ from $v$.
  Two such shores give the same pair by the [cut argument](../QuarticOrientation.lean).
  Thus at most one partner is blocked.

* Each [unblocked split](Smoothing.lean) keeps minimum cut four.
  Only a cut between the two pairs can decrease in size.
  The decrease is two. The initial cut size was even.
  A final size below four implies a shore that blocks the selected partner.
  The singleton cuts give degree four and exclude loops.

* Apply induction. [Expand](Lift.lean) the two new edges to their initial pairs.
  [Partition](Pieces.lean) each resulting even set into cycles. Give each part the full parent weight.
  The complement of each part connects the vertices other than $v$ by the initial connections.
  Two or more edges remain at $v$.

* [This lift](LiftWeights.lean) keeps all edge totals.
  Joint weight cannot increase for edges with distinct images.
  The selected pair has joint weight $\ge 2/3$.
  Only a parent with the two new edges can put its members in different parts.

* Each blocked partner has joint weight $\ge 1/3$ with $e$.
  In the cut that blocks it, the two edges away from $v$ each have joint weight at most one third with $e$.

Price the three partners. Lift a [cheapest unblocked split](Balance.lean).
Each more expensive partner gets at most one third. Each cheaper partner is blocked and gets $\ge 1/3$.

The three weights sum to one. Subtract the selected price from all three prices.
The total price is at most the uniform mean.

Finite separation gives a mixture with joint weight one third for each partner of $e$.
The four edge totals at $v$ force equal joint weights on opposite pairs.
All bounds away from that star survive the mixture.

## Why the total weight matters

For [connected parity cuts](../ConnectedParityCut.lean), the deletion set can be a union of cycles.
The complement must stay connected and spanning. Each deletion probability must be $\ge 1/3$.
The theorem gives an exact cover before normalization. Its total weight can be arbitrarily large.

### A written obstruction

Give each edge of a cycle on $n\ge 3$ vertices two copies.
Each parallel pair has joint weight one third. Its two copies meet the same vertex.
The only cycle that contains both is the pair itself.
Thus these pairs alone have total weight $n/3$.

No two pairs can share a deletion set. Two gaps disconnect the rim.

Select one copy at each step independently and uniformly for deletion.
The remaining copies give a spanning cycle. Each edge has deletion probability one half.
The construction changes which cycles occur together and which cycles occur at all.

The [odd rims with long paths](../RingCosts.md#one-copy-of-each-edge) show why a general proof must permit unequal edge totals.
For each nonnegative price table the target is a deletion set of price $\ge w(E)/3$.
The detour estimate gives an **upper** bound on one path. It supplies no such lower bound.
