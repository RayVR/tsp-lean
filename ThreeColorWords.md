# Three short cycles and two missing connections

[Two short cycles in Lean](KleinWalks.md) · [Exact checks](experiments/three_colors.py) · [More walks without a flow](ThreeCaps.md)

## A sharp bound on the number of short cycles

**Theorem.** Use the [path and visit conditions](KleinWalks.md#the-criterion).
Use triangles and at most three other cycles of length four or five.
Then each nowhere-zero two-bit flow gives **three connected even spanning walks** with total counts `4x`.
The construction includes zero steps. The three tours after shortcuts give the bound for all symmetric metrics.

For paths of two or more steps the flow condition is also necessary.

The third cycle uses a written proof with an exact finite check.
The [first two cycles](KleinWalks.lean) and [necessity for all lengths of cycles](PortKleinFlow.lean) have Lean proofs.
[Four squares with triangles](#four-squares-can-exclude-all-choices-of-flow) can have a flow but no three walks.

## A pair of short cycles can suffice

Integrate the flow around each cycle. Translate the triangle colors to avoid zero.
Contract the paths and triangles as in the [two-word argument](KleinWalks.md#two-short-words).
A *word* records the labels on a remaining cycle.

Each pair of successive labels has a side, with one of the four colors.
Each proper cut has four or more sides. Keep parallel sides and loops.

Use this reduction until no such triple remains.
Merge `v,x` for three consecutive positions `v x v` with `v ≠ x`.
The two side colors differ. They can connect the two labels in all rows after each translation.

If one is zero, give it two copies in the row that the other side omits.
The two sides become loops. Thus the reserved pairs are disjoint.
Each merger keeps the lower bound on cut size.

Erase the loops. Each short word with sides is a simple cycle, possibly a doubled link.
If this fails, one label has two disjoint runs. The two gaps between them each have two or more positions.
This would require six positions.

For a compressed word on `d` labels, write `e` for the number of adjacent equal color pairs, in cyclic order.
Each such pair has one or more erased loops between its sides. The intervening runs are disjoint. Thus `d + e ≤ 5`.

**Pair criterion.** Select two such short cycles `A,B` with these properties.

* They have a common label. Their union contains all labels.
* Each has at most two labels that the other omits.

There is no bound on the number or lengths of the other words.
There is no color condition on their sides in the connectivity argument.
Use a single translation on the other words after the triangle contraction.

**Two requests.** First use only `A,B`.
The finite lemma below gives translations and doubled sides with three properties.

1. One row connects all labels.
2. Each other row has at most two components.
3. If there are two components, one exterior side joins them.

Select one such exterior side for each disconnected row.
For a request in row `r` on a side of color `a`, exclude the two translations `a, a+r`.
This gives the requested side a nonzero color different from `r`.

Two requests have distinct rows.
The two excluded pairs lie on lines with different directions in the binary plane.
They have one common element. Their union omits a translation.

Use this translation on all exterior words. Give the doubled sides there to arbitrary rows.
Reverse the mergers and expand the paths. Each row is connected.

The [parity and count proof](KleinWalks.md#the-parity-equations) completes the construction.

### Why three short cycles suffice

A single label has no proper cut. With two active words, use the two-word argument before loop erasure.
A single active short word cannot have a proper cut bound of four after compression.


With three active words each label occurs on two or more words by its singleton cut.
Select the two longest compressed words `A,B`. Their union contains all labels.
Write `a ≥ b ≥ c` for the lengths and `n` for the number of labels.

The incidence count gives `2n ≤ a + b + c ≤ a + 2b`.
Thus `n − a ≤ n − b ≤ a/2 ≤ 5/2`. These two differences are integers.
The cycles meet because `n < a + b`. The pair criterion applies.

## The finite lemma

[Start the checker](experiments/three_colors.py) with the command below.

```sh
uv run --isolated --with scipy python experiments/three_colors.py
```

The proof uses only integer operations. The shared module supplies the cyclic orders and cut masks.
No linear program is necessary.

* Use `2 ≤ n ≤ 7` labels. The size bound follows from one cycle of length at most five and two other labels.
* Select the lengths of `A,B`. The length sum minus `n` is the size of their intersection.
  Give the two cycles consecutive intervals of labels with this overlap. Try all cyclic orders.
  Use the [same identification of equivalent words](ThreeCaps.md#exact-certificate-for-the-rank-inequality) as in the rank calculation.
* For each graph of exterior sides, record the proper cuts with no exterior side.
  Start with all cuts for the empty graph. Each new edge removes the cuts that separate its endpoints.
  For each current set add its intersection with the set of cuts that keep the endpoints together.
  The result contains the constant cuts of all partitions.
* Discard each set that contains a cut with less than four sides on `A,B`.
  The full graph cannot realize such a set. Keep only maximal sets for inclusion.
  A solution for a larger set suffices for each subset.
* Translate the first color on each cycle to zero. Enumerate all other colors with `d + e ≤ 5`.
  For each translation, select the row of each doubled side independently.
  Record all missed cuts in each row, with complementary cuts counted as one.
* The intersection of two such records gives the missed cuts on the union.
  Keep results with at most two missed cuts in total and at most one in each row.
  None can be constant on the exterior. A graph with `c` components misses `2^(c−1)−1` proper cuts.
  These tests give the three properties.

Use the longer cycle first. For equal lengths, use the first cycle in the order from `canonical`.
This order depends on the incidence pattern. The colors have no effect on this order.
The first cycle can select its state before the second colors are known.
The second cycle can then select its state before the exterior colors are known.
The only exterior data in the check are the components of the exterior graph.

### Counts of the exact checks

The pair test covers `1,909,142` choices of a pair, a maximal set of constant cuts and two normalized color lists.
A second test uses three cycles directly.
Each label must occur in two or more words. Thus the three omitted sets are disjoint.
Put these sets on successive intervals of labels. Enumerate all cyclic orders.

Keep the triples with four or more sides on each proper cut.
For each pair of states, record the third color lists with a state that connects the three rows.
Their union for all first and second states must cover all third lists.

| Labels | Pairs | Pairs with exterior | Pair colors with exterior | Triples | Triple colors |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 1 | 1 | 16 | 1 | 64 |
| 3 | 3 | 4 | 361 | 4 | 4,579 |
| 4 | 7 | 18 | 8,190 | 16 | 397,170 |
| 5 | 14 | 66 | 100,350 | 98 | 8,276,400 |
| 6 | 14 | 226 | 648,225 | 179 | 28,055,925 |
| 7 | 6 | 320 | 1,152,000 | 70 | 14,148,000 |
| **Total** | **45** | **635** | **1,909,142** | **368** | **50,882,138** |

These are checks of the reduced lemma. They put no limit on the number of cities or triangles.

## A sufficient condition for arbitrary numbers of cycles

[Lean proof](KleinRequests.lean). After triangle contraction, select a tree of sides for each row.
Group the remaining cycles as necessary. A request is one side in one of its trees.

* Each group can have two requests, even on the same side.
* It can have three if their sides are distinct.

Then each flow gives three walks. The lengths of the cycles are arbitrary.
For three distinct sides, each request forbids one translation.
If the translated color is zero, give the doubled side to the requested row.
These choices are independent because the sides are distinct.
For two requests on the same side, select the nonzero color of the unrequested row.

The theorem `cover_of_requests` also allows a set of cycles with prescribed translations.
Their active sides and the requests together must connect each row.
This is the implication used after the finite lemma.

## Four squares can exclude all choices of flow

[Lean construction](KleinNecklace.lean) · [Equal port values](PetersenPole.lean) · [Passage bound](KleinBarrier.lean)

Use the Petersen graph without two adjacent vertices.
It has the eight-cycle `0 1 2 3 4 5 6 7` and the chords `15,37`.
The two pairs of terminals are `0,4` and `2,6`.

Join the pairs through a chain of `m ≥ 4` squares.
Two links join each consecutive pair of squares.
At each end use two links to the specified terminal pair.
Each of the two groups of links at a square occupies adjacent positions.
The eight fragment vertices give triangles. This defines the graph `H` of cycles.

Deletion of one vertex keeps `H` connected.

If a proper cut of path labels has only two sides, it splits only one cycle.
All labels on the other cycles agree, because their vertices stay connected.
All links at the split cycle also touch those vertices. Thus the cut is constant.
This proves the four-side condition. Use paths of two or more steps.

An alternating pair of values on the eight-cycle and the third value elsewhere give a two-bit flow.
The argument below applies to **all** flows.

* At each terminal pair, the two link values agree.
  If one pair differs, conservation gives distinct values on the other pair too.
  Restore the two deleted vertices. The common nonzero sum on the two pairs gives their joining edge.
  This would give three edge colors on the Petersen graph.
  The [Lean proof](PetersenPole.lean) checks equality directly from the eight-cycle.
* Conservation propagates equality along each pair of links.
  Call the two sides between the groups of a square a *passage*.
  Add the port parities on its first group. The internal side contributes two times.
  Thus each row of a flow uses an even total on each passage.
* Suppose there are three walks with total counts at most `4x`.
  Read a flow from [two distinct rows](PortKleinFlow.lean), with the first row of choice.
  Each passage has even use in all rows.
  Each passage has total budget four. Thus some row omits it.
  Two of the four omissions occur in one row. This disconnects all links between the two passages.

Thus **no three walks** respect the budget.
For four squares, `Necklace.obstruction` proves feasibility, flow existence and nonexistence of walks in Lean.
The formula permits different lengths on the twenty paths.
The proof for arbitrary `m` is written.

This also limits the choice of [circuit partition](PentagonRanks.md#two-visits-at-one-city).
No new partition of the same point can give a sufficient test for three walks.
A change of partition can still help a construction with more rows.

### Why a mixture of flows cannot suffice

In each connected even row all passage totals have the same parity.
The cut between two of them proves this assertion.
The sum of the totals is `m` or more for odd parity and `2(m−1)` or more for even parity.
The budget is `4m/3` in the mean. Thus odd parity must have probability at least

`2(m−3)/(3(m−2))`.

Even a different flow for each row gives probability zero.
For `m = 4`, [`no_flow_mixture`](KleinNecklace.lean) excludes all finite probability laws of this type.
The [general square theorem](SquarePoints.md#triangles-and-squares) still gives the four-thirds bound.

## Six walks can change the passage parity

The [six-walk construction](PassageWalks.md) attains the required bound on this chain.
It permits longer cycles and gives a family with only pentagons.
The question is how to choose such path parities in a general block.
