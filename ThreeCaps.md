# Three pentagons and triangles

[Two pentagons in Lean](PentagonRanks.md#the-lean-proof) · [Exact certificate](experiments/three_caps.py) · [Integral repair](RepairLaw.lean) · [Results](Results.md)

## The tour bound

**Theorem (written proof with an exact finite check).**
Let `x` be a feasible half-integral subtour point on three or more cities.
Suppose the half edges form vertex-disjoint cycles of lengths three through five.
At most three of the cycles have length four or five.
Then one list of tours has mean cost at most `(4/3)c·x` for all symmetric metrics `c`.

The [circuit test](PentagonRanks.md#two-visits-at-one-city) permits cycles that meet at cities.
A *cap* is a square or pentagon. The unit paths between ports can have arbitrary positive lengths.
Each list of `3k` retained rows gives **`12k` connected even walks** with total counts `16k x` before shortcuts.
One value of `k` works for all path lengths with the same permutation of path ends.

A second result permits arbitrarily many caps.
Contract the paths and triangles. Ignore loops for the block test. Count two parallel edges as a circuit.
For each biconnected block one of these conditions must hold.

* At most three caps contribute sides.
* The block has at most three vertices.

The same `12k` walks suffice. The block test applies before the price contractions.
The [contraction rule](#arbitrarily-many-caps) below also applies to other blocks.

The [triangulation method](CapContractions.md) gives a choice of the initial path parities.
It permits [five labels in a block](CapContractions.md#five-labels-in-a-block) for these lengths.
The result below instead works for each retained list.

The sum of the three bits modulo two can be fixed without loss of pairwise independence.

A doubled triangle shows why this matters. Let the two sides of each link always agree.
Independent bits then give mean deficit `5/8`.
Select no links or two links, each of the four possibilities with probability `1/4`. The mean deficit falls to `1/2`.
Each pair of bits has the uniform distribution.

## The input rows

Each half edge is a side. A port is a city on a fractional cycle.
Unless the point itself is a tour, the unit edges form paths that pair the ports.
The [necessary cut bound](RailNecessaryCut.lean) gives four or more crossing sides for each nonconstant binary label on paths.

Use the [retained rows](CapWordMixture.lean) for the permutation of the path ends.
The construction gives a positive `k`. The proof uses these properties of the `3k` rows.

* Each side occurs in `2k` rows.
* Each port has one or two retained sides. The two ends of a path have equal retained degrees.

Use one copy of a path when its ends have degree one. Use two copies when the ends have degree two.
Each port has degree one in `2k` rows, by the sum of its two side counts.
Thus each step of a path has mean use `4/3`. Each triangle stays connected.

The two choices on a cap are the retained set and its complement.
A *change* at a port means that the two incident side bits differ.
The choice preserves changes and the necessary degree parities.
Each position has change probability `2/3`.

Contract the paths and triangles.
Each cap gives a cyclic word of vertex labels.
A side joins two consecutive positions. Keep loops and all label occurrences.
A selection has even total degree at each label. The four-side cut bound survives.
These statements also hold after each identification of labels.

For the rank argument only, extend a word of length four to length five by a second copy of a label and a loop.
At the chosen port, split its `2k` changes equally between the two new positions.
In the other `k` rows change at the two positions. This sets the loop bit.

Each position has `2k` changes. Remove the loop after the choice of bits.

## The simultaneous rank test

Let `P` be a set of sides. Contract the full complement of `P`.
Let `h` count the sides between distinct labels and `D` count the components of the selected sides minus one.
Include isolated labels. The target for **one law and all P** is

```text
E[D] ≤ h/12.                                                     (1)
```

A partition constant on selected and free sides has deficit at most `D`, and `h ≤ |P|`.
Thus for `12k` choices the sum of partition deficits is at most `k |P|`.
The [integral partition theorem](RepairLaw.lean) assigns connectors to the choices. Each side occurs in at most `k` connector sets.

Use two copies of each connector. Discard it if the side was selected.
A side on a cap has mean use at most `1/2 + 2/12 = 2/3`. A triangle side has mean use `2/3`.

Lift to the paths. Connectivity and even degree give the walks.
Each side has an even shortfall from its exact total. Add pairs of copies to fill it.
The [walk argument](CycleExpansion.lean) and fixed metric shortcuts give the theorem.

## The three-word rank theorem

This part also applies to words that do not come from paths.
Take at most three cyclic words on a set of labels. Give each word four or five positions.
Each cut of the labels has four or more sides.

A row gives the two complementary selections for each word.
At each position the probability of a change is `2/3`.
The changes can have arbitrary dependence. **There is no parity assumption at the labels.**

For each row, use four equally likely choices. Each word has a fair bit for complementation.
Each pair of bits is independent. For three words use one of the two parity classes of bit triples.
Different rows can use different parities. Use the same parity in a row for all identifications of labels.

**Claim.** There is such a choice that satisfies (1) after each identification of labels.
For four positions use the extension to five positions above.
For a probability law, refine the rows first to split each change equally between the two positions.

### A return in a word

A word can contain three consecutive positions `a x a` with `a ≠ x`.
Merge `a,x` and keep all word positions. The decrease of `h` is two or more.
The deficit decreases by at most one.

A decrease is possible only when the selection contains no side of this pair.
The probability is at most `(1/3)(1/2) = 1/6` since a change at `x` excludes this event.
Thus (1) after the merger implies (1) before it, for each law with fair individual bits.
The Lean lemma [`return_average`](CapReturn.lean) applies to arbitrary finite choices and words of any length.

Repeat this operation in each projection.
When there is no return, the positions of each label in a word form a single cyclic interval.
Two disjoint runs of that label have two gaps of length two or more. This takes six or more positions.
Compress each interval to one position for the graph test. An active word becomes a simple cycle or a doubled link.
A constant word has no effect.

### At most two active words

For one label the deficit is zero. For more labels the cut bound gives two or more active words at each label.
With two active words, each word thus visits all `t` labels.
The Lean theorem [`two_word_deficit`](CapWordAverage.lean) also handles repeated labels without equal binary boundaries.

On two labels the deficit is at most `1/4` in mean by independence.
Let `3 ≤ t ≤ 5`. Let `r` be graphic rank and `S,T` the complementary selections on the first cycle.
Let `A,B` be those on the second. Submodularity gives

```text
r(S ∪ A) + r(S ∪ B) ≥ r(S) + t − 1.
```

Apply the same bound to `T`. The sum of the four deficits is at most `2(t−1) − r(S) − r(T)`.
The rank sum satisfies `r(S)+r(T) ≥ t−1`, with value `t` if the first cycle has two colors.

Some run has length one since `t ≥ 3` and there are only five positions.
A change there gives two colors.
The mean deficit is at most `(t−1−2/3)/4 ≤ 2t/12`.
This proves (1). The argument also explains why the [two-word bound](CapWordAverage.lean) extends to subsets of words.

### Select the parity before prices

With three active words, two labels again give a mean deficit of at most `1/4`.
In the other cases `3 ≤ t ≤ 7`, since `2t ≤ h ≤ 15`.
The rule below refers to all projections of the input words of length five, before the price test.

1. Test for a projection to a doubled triangle with one link for each word.
   The two sides of each link must be nonadjacent in their word.
   If one exists, minimize the sum of the four deficits on this triangle.
2. In the absence of such a triangle, look for a [six-label projection of one of three specified forms](#the-four-other-triples).
   If one exists, minimize the sum on that projection.
3. In all other cases there is no restriction.

Minimize in each input row. In a tie the choice is free.

Such a triangle is unique apart from the names.
Use the index of the missing word as the name of the part.
In two such projections, a cell with distinct names can occur only in the third word.

Its positions are the intersection of two cyclic intervals of length two or three in a cycle of length five.
If the intersection were disconnected, the intervals would cover the cycle.
The intersection would then have size at most one, a contradiction.
A nonempty cell with distinct names would thus have boundary two. The cut bound excludes it.

A doubled triangle of a price projection lifts to the initial words.
Consequently the parity rule sees the same triangle in all tests that require it.

### Exact certificate for the rank inequality

The [checker](experiments/three_caps.py) uses this finite argument.
Use this command at the repository root.

```sh
uv run --isolated --with scipy python experiments/three_caps.py
```

Erase loops temporarily. Each remaining position represents a run of equal labels.
A run of length one retains its change rate. For a compressed word of length `m`, the minimum number of such positions is `max(0,2m−5)`.
Try each possible set of this size. A price proof using only that set applies even if more runs are single.

Order the three lengths. Each label occurs in two or three compressed words.
Thus the three sets of missing labels are disjoint.
The three lengths and `t` specify the sizes of these sets.

Try all cyclic orders. Remove duplicates under rotations, reversals, permutations of words and renaming of labels.
Check the size of each cut.

For each word, set the first selection bit to zero. Try all choices of the other bits.
Complementation supplies the other choice. Use the full Cartesian product of the three lists.
No boundary restriction enters this step.

For each pattern and each parity, sum the four deficits.
The checker represents a binary cut by its shore without the last label. Do not use the empty shore.
For a graph with `c` components there are `2^(c−1)−1` such shores constant on its edges.
Thus the bit length of that count is the deficit.
For a projection count only shores constant on its parts.

Let `s` be the larger of the two deficit sums. Let `aᵢ` be the change indicator at a single position.
The first certificate has rational prices `pᵢ` with

```text
3s + Σᵢ pᵢ (3aᵢ − 2) ≤ h                                      (2)
```

for **each** pattern.
The mean of the price terms on the input rows is zero. Division by twelve gives (1).

A linear program gives candidate prices. The checker clears denominators and tests each inequality with integers.
Zero prices and one-position proofs use direct integer comparisons.
If a certificate is missing, the checker restores all compatible run lengths.
It then tests all fifteen change rates.

The table gives the counts from the check.
The last two columns count expanded triples for the two tests below.

| Labels | Compressed triples | Doubled triangle | Other triples |
| ---: | ---: | ---: | ---: |
| 3 | 4 | 2 | 0 |
| 4 | 16 | 5 | 0 |
| 5 | 98 | 11 | 0 |
| 6 | 179 | 11 | 3 |
| 7 | 70 | 3 | 1 |

For each of the 32 triangle cases, select a parity that minimizes the triangle deficit.
In a tie, test the larger sum in (2).
The checker verifies (2) again. This includes all ties.

### The four other triples

The words below use the canonical labels of the checker.
The first three lines are the six-label projections in the parity rule.

```text
00123 00425 11435
00123 04225 11435
00123 04255 11435
00123 04256 14356
```

The cut bound gives two or more positions for each label in a refinement of the triple.
Only the first triple has a label with four positions. It is `0`.
To refine it, split it into two pairs. A pair of adjacent positions would have boundary two.

Thus split the two runs of `0`. The two alignments are equivalent by exchange of `4,5` and reversal of the last two words.
The result is the last triple, after the allowed symmetries.

In the last triple the pair `5,6` is the only pair with two sides.
Its contraction gives the first triple after a change of names and orders.
No other merger can give one of the three six-label triples since that requires a decrease of two sides.
None of the four triples has the required doubled triangle.
This proves uniqueness and excludes a conflict with the triangle rule.

For each of the first three triples the checker proves (2) for the smaller deficit sum.
For the last triple minimize the sum after contraction of `5,6`. In a tie test the larger sum before contraction.
This proves (1) for all tests with one parity for each input row.

## Arbitrarily many caps

Use these operations before the price test.
Each operation keeps all positions. A word with only one label is inactive.

* Merge a return `a x a`. This requires only a fair individual bit.
* Select a set of at most three active words. Let `A` be the set of their labels.
  Each nonconstant cut of `A` must have four or more crossings in their sides.
  Apply the three-word theorem there. Identify all of `A`.
* The second operation also works with more words if `A` has at most three labels.

For the last assertion, first remove returns.
On two labels, two active words suffice.
On three labels the simple cycles and doubled links give two or three pairs.
If only two pairs occur, each has two or more doubled links. Merge one pair at a time.

For three pairs select one side for each pair from distinct words.
Hall's condition holds. Each pair has a word.
Two pairs have two or more words between them, since their shared vertex has degree four or more.
The three pairs together have three or more words.

Select the parity for which zero or two of these three representative sides occur.
The four choices give mean deficit at most `2/4 = 1/2 ≤ h/12`.
On two labels the two remaining representatives have independent bits. Thus the mean is at most `1/4`.
All other words use fair bits. They can only improve connectivity.

### Why the operations compose

In a price projection, use the `1/6` estimate for each return that retains two distinct labels.

For a set `A`, use the induced projection of its chosen words.
If their selected graph has deficit `d`, then `d` more edges suffice to join the image of `A`.
The deficit of the full graph is at most `d` plus the deficit after identification of that image.
All nonloop sides in the local test become loops. Thus the decrease of `h` pays for the local bound.
The local test puts no boundary condition on other words.

Each word with a specified joint choice becomes inactive at that operation.
Use the same four indices for all operations.
A word with no joint requirement takes a fair bit.
The selections use all words. Thus total degree parity stays unchanged.
If the operations leave one label, (1) holds for all prices.

This proves sufficiency of the block test.
Remove returns first. A merger along an edge can split a block but cannot join two different blocks.
Each external component attaches at a single vertex.

Each remaining active word is a simple cycle or a doubled link. It belongs to one block.
Each cut in a block lifts to a cut of the full graph by the attachments.
Use the applicable operation on each block.

This argument also permits the use of a proper subset of words to meet a local cut bound.
The other words keep all positions.

## A sharp obstruction on four or more links

Let a projection give a cycle of `r ≥ 3` links.
Each link has two sides from its own word. There are no other nonloop sides.
A link is *split* if its two side bits differ.
The changes specify this property before the choice of complements.

In a row with even total degrees, all links split or none split.
Let `p` be the fraction of rows with all links split.
In a split row, a connected lift with the prescribed parities uses `r` or more sides.
In all other rows, it needs `r−1` or more links, each with two or more sides.
The mean bound on each side thus gives

```text
p r + (1−p) 2(r−1) ≤ 4r/3,
p ≥ 2(r−3) / (3(r−2)).
```

The lower bound also applies without conditional fairness.
For the projected graph the condition also suffices, with conditional fairness.

* For split rows use one side of each link with fair bits.
* In all other rows select a uniform link. Use only its two sides or all sides of the other links with equal probability.
  In the first case omit one uniform other link. Join each remaining missing link by two copies of a uniform side.

Each side has probability `(1−p)(r−2)/(4r) ≤ 1/12` of a doubled addition.
This proves sufficiency for the cycle in isolation. The choices need not serve other price tests.

The [ring of pentagons](PentagonRanks.md#a-limit-for-three-words) has a distribution with `p = 0`.
In port order `0,1,2,3,4` the three rows can omit the sets of sides
`{34,12}`, `{40}` and `{01,23}`, respectively.
These are the three colors of the real edges in the ring construction, in the order blue, red, green.
On each triangle keep the two sides at the doubled path.
Each side occurs two times. The changes at ports `1,2` always agree.

For four links the necessary probability is `1/3`.
No coordination of the cap bits can repair those fixed path parities.
Other path distributions remain possible. The [ordered bundle proof](PentagonRanks.md#ordered-bundles-of-paths) illustrates the effect of coordinated choices on related rings.

## Scope

The exact enumeration concerns projected words. It is independent of the number of triangles and the lengths of the paths.
The result uses the [integral repair theorem in Lean](RepairLaw.lean).
The three-word certificate and the argument for many blocks are outside Lean.
The [two-cap theorem](TwoPentagons.lean) has a Lean proof.

The [three-walk criterion](ThreeColorWords.md) gives a smaller list when a two-bit flow exists.
Four squares with triangles can exclude a mixture of such rows.
The open problem is the choice of path parities when more words meet in a block.
The link obstruction rules out a theorem that accepts each distribution of changes.
