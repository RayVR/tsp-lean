# Three walks from a two-bit flow

[Lean criterion](KleinWalks.lean) · [Two pentagons](TwoPentagons.lean) · [General walk bound](PentagonRanks.md) · [Short cycles](SquarePoints.md)

## The criterion

Give the disjoint paths weight one on each step. The paths cover the cities.
A path with zero steps has two visits at one city.
The cycles on the visits have weight one half on each side.
Add the contributions on each city pair. The resulting point `x` must be subtour feasible.

Contract each cycle of visits to a vertex of `H`. Each path gives one edge of `H`.

Keep parallel edges and loops. A **two-bit flow** assigns one of `01,10,11` to each edge.
The sum modulo two at each vertex is zero. A loop contributes two times.

**Theorem in Lean.** Use triangles and two other cycles of length four or five.
There is no limit on the number of triangles.
If `H` has a two-bit flow, [three connected even spanning walks](KleinWalks.lean) have aggregate counts `4x`.

One flow works for all nonnegative path lengths.
Select one shortcut tour for each walk. The same three tours give the four-thirds bound for each symmetric metric.

If each path has two or more steps, the flow is necessary even for aggregate counts at most `4x`.
This implication holds for all numbers and lengths of cycles.
It applies before shortcuts. The absence of a flow gives no lower bound on the number of metric tours.

With **two pentagons alone**, [three walks and three tours](TwoPentagons.lean) always suffice.
[Two cycles alone have a flow](TwoCycleFlow.lean) for all cycle lengths.
If only one path joins the two cycles, the paths of one cycle give a cut with only two sides.
This contradicts the [cut bound](TwoCycleFlow.lean).

Assign arbitrary nonzero values to all but two cross paths.
Each two-bit value is the sum of two nonzero values. Use those values on the last two paths.
If there are no cross paths, each path is a loop.

## The parity equations

[The long path theorem](RailSplitNecessary.lean) gives the same parities at the two ends of a path.
Two or more of the three rows have odd parity.
Use the parities of the first two rows. Their pair is nonzero.

The two incident sides at a port give this pair by addition.
Each side occurs two times in the sum on its cycle. Thus the path values give a flow.
[The proof on arbitrary lists](ListPortBudget.lean) allows different path lengths.

[Integrate a flow](PortKleinFlow.lean) along each cycle.
Two consecutive side colors must add to the given value at their common port.
The zero sum around a cycle permits this assignment.
Adjacent colors are distinct. A translation of the cycle leaves each port value unchanged.
The proof uses the existing [binary boundary theorem](BinaryAvoidance.lean).

Index the rows by the three nonzero colors.

* A nonzero side gives one copy to each of the two other rows.
* A zero side gives two copies to one row of choice.

Each path has odd incidence in the two rows other than its own color.
Use one copy of the path in each of these rows. Use two copies in the third.
Each step has total count four. Each side has total count two.
The [lift to cities](RailMatchingWalk.lean) also permits a path of zero steps.

On each triangle, translate the three colors to avoid zero.
Each row has a path through the triangle.
Contract all paths and triangles for the connectivity proof.
This quotient differs from `H`. Its edges are the sides of the two other cycles.
By [feasibility](RailNecessaryCut.lean) each proper cut has four or more sides.

## Two short words

**Stronger connectivity lemma in Lean.** Use two cyclic words of lengths at most five.
Labels may repeat. Keep loops and parallel sides. Each proper cut must have four or more sides.
Give each word side colors with distinct adjacent colors.

[Translations and doubled sides](CapReturns.lean) connect every row.
This lemma has no flow equation at the labels. It uses no enumeration of word pairs.

First make each word span the labels.
If a word omits `v`, the other has two exits from `v` and two entries.
With at most five positions it must contain `v x v` with `x ≠ v`.

These two sides have distinct colors after each translation.
Two nonzero colors cover all rows.
If one side is zero, use two copies in the row that the other side omits.
The two labels `v,x` agree on each cut that a row misses.

Identify these two labels. The two reserved sides become loops after this identification.

Each word [omits at most one label](CapWordCuts.lean).
Two omitted labels would require four visits in the other word.
Their union must also have two exits to other labels.
Thus one reserved pair in each word is sufficient.
The Lean proof restricts the cuts directly.

Each remaining proper cut has two or more sides from each word.
The crossing positions on one word determine the cut up to a complement.
To see this, compare two cuts with the same positions. Their binary sum is constant along the word.
The word spans. Thus the sum is constant on all labels.

### Two types of color assignments

Each color occurs in at most two positions. Its occurrences and their successors are disjoint.
[Translate the colors](CapColors.lean) to obtain one of two types.

* **A** omits zero. Some nonzero color `w` occurs in at most one position.
  Row `w` connects, because it misses at most one side.
  This row also connects after a translation by `w`.
* **B** uses four colors. Make a color of maximum frequency zero.
  Each nonzero color has one position.
  Let `r,t,s` be the three distinct nonzero colors.

  Translate by `t` and give the doubled sides to `r`.
  Row `r` misses only the old `s` position. Row `s` misses only the old `r,t` positions.
  Row `t` can miss three positions of old colors `0,t`.

In the argument below all color names refer to positions before these translations.
A missed cut with only two possible positions uses the two positions. It is unique up to a complement.
[The translation proof](CapTranslations.lean) uses only this fact and the size bounds.

### The three cases

**A and A.** Start with the indicated colors.
If a row `r` fails at a cut `D`, each word has only its two `r` positions across `D`.

Use `w` from the first word. Then `r ≠ w`. Write `s` for the third color.

Translate the first word by `w` and give its doubled sides to `s`.
Row `w` connects.

On the second word, `r` can miss only `D`.
The first word supplies `r` there.
On the first word, `s` can miss only `D`.
The second word supplies `s` there.

**A and B.** Translate B by `w`. Give its doubled sides to `r ≠ w`.
Only the third row `s` can fail. If it fails, B determines one cut `D`.

Translate A by `w` and give its doubled sides to `s`.
The old `s` positions on A supply `s` across `D`.
The other two rows connect as before.

**B and B.** Translate the first by `t`. Give its doubled sides to `r`.
Translate the second by `r`. Give its doubled sides to `t`.

Only `s` can fail. If it does, each word has only its `r,t` positions across the same cut.
Try this for each `s`. If all attempts fail, such a cut exists for each pair of colors.

Keep the last two translations and give all doubled sides to `s`.
Row `s` connects. On the second word, `t` can miss only the cut with positions `r,s`.
The first supplies `t` there. The same argument with the words exchanged excludes failure of `r`.

Finally apply the reserved choices at the returns.
[The three rows](CapFlowCover.lean) connect all path labels.

## A flow can exist without three retained rows

Use the pentagon orders `01234` and `02413` and join equal labels by paths.
The flow exists by the two-cycle result.
A list of three retained rows would omit each side one time.

At a port, the two side omissions must differ. Each row retains one or two sides.
The third color records the row with two sides. It is the same at the two ends of a path.

This would color the two pentagons and their five links as a cubic graph with three edge colors.
That graph is the [Petersen graph](PetersenSplit.md#the-petersen-example), which has no such coloring.
Thus the flow test is sufficient here.

## Triangles can exclude a flow

Insert two vertices on one edge of the Petersen graph.
Replace the link between the new vertices by four parallel links.
The new vertices have degree five. All other vertices have degree three.
A two-bit flow would give equal values on the two outer links by conservation.

Contract the two outer links and replace the four parallel links by one edge. The resulting flow would give three edge colors on the Petersen graph.

This is a feasible obstruction with two pentagons and triangles.
Expand the vertices into cycles in arbitrary orders. Use paths of two or more steps.
After deletion of one vertex the graph of cycles stays connected.

A cut of path labels with only two crossing sides would split only one cycle.
All other cycles would have the same label value. Each port on the split cycle would have that value too.
Thus the [four-side bound](CycleExpansion.lean) holds.

The [general tour theorem](PentagonRanks.md) applies.
The construction of this obstruction is a written argument.

## Three and four short cycles

The [three-cycle proof](ThreeColorWords.md) gives three walks for each flow.
It uses an exact finite check on two words and the edges that can connect them.
The [three-cap theorem](ThreeCaps.md) permits more walks without a flow.

In Lean, [four squares with eight triangles](KleinNecklace.lean) can have a flow with no three walks.
Even a different flow for each row of a mixture cannot suffice there.
The [six-walk construction](PassageWalks.md) changes the path parities.
