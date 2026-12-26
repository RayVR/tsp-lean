# Which square points satisfy the cycle-cut condition?

The answer depends on the incidences of the squares.
For example, change the direction of one of two equal cyclic orders. This change can move the point into the cycle-cut class.

[Jin, Klein and Williamson, Definition 2 and Theorem 1](https://arxiv.org/pdf/2211.04639#page=6)
give the cycle-cut condition and a four-thirds bound for half-integral points in that class.
[Boyd and Sebő, Theorem 8](https://arxiv.org/pdf/1705.02385#page=11) give a bound of `10/7` for all square points.
A square point can have paths of unit edges between squares.
The [four-thirds proof for all square points](SquarePoints.md) permits these paths and needs no cycle-cut assumption.

The results below compare the hypotheses. They make no claim of priority.

On the full cycle-cut class, [six rooted trees](SixTreeLaw.lean) have half marginals and their joins partition the edge copies.
[Three fixed tours](SixTreeCycles.lean) save twice the cost of any one prescribed positive edge in total.
The [construction](SixTreeTours.md) uses the disjoint split in the test below.

## An exact test

Multiply the subtour point by two. Replace each unit step by two edges and each half edge by one edge.
Each city has degree four. Each proper nonempty shore has four or more edges across its cut.
A **tight** shore has four.

The cycle-cut condition requires each tight shore with two or more cities to be the union of two strictly smaller tight shores.
This includes the complement of one city.

Start with one block for each city. The blocks below always have tight cuts.

1. Accept if two blocks remain.
2. If three or more blocks remain, merge a pair of blocks with two edges between them. Discard internal edges.
3. Reject if no such pair exists. Repeat after each merge.

For disjoint tight blocks `A,B`, the cut of their union has size `8 − 2e(A,B)`.
Thus a pair can merge if and only if its union is tight.

### Why the order does not matter

[The partition proof](TightMerges.lean) uses cut weights before doubling.
First, replace two strict tight subsets by disjoint ones.
The two strict subsets cannot contain one another. Thus posimodularity gives tight differences.
One difference and the opposite subset suffice.

The proof tests tight unions of blocks.
A valid test on a finer partition implies the test on each coarser partition of tight blocks.

Select a disjoint tight split that respects as many coarse blocks as possible.
If the split divides a block, move the full block to one side.
Keep the other side nonempty.
The cut inequalities preserve tightness. The new split respects more blocks, a contradiction.

If the test passes after a merge, it also passes before the merge.
A tight shore that contains only one of the two merged blocks splits at that block.
Its remainder is tight by posimodularity with the merged block.
The merged block itself has the specified split.
All other tight unions keep their splits.

With two blocks, no proper union needs a split.
With three or more blocks, the complement of one block is a tight union of two or more blocks.
Select a smallest such tight union by number of blocks.
If the test holds, its two parts must be single blocks.
Thus a terminal partition with three or more blocks disproves the condition.

Each merge decreases the number of blocks by one.
A scan of all block pairs after each merge suffices.
The Lean proof covers the test and its terminal conditions. It gives no machine runtime bound.

## Applications

First merge along the paths of unit edges, called rails.
Each nonempty proper prefix has two edges to the next city and two exterior cap edges.
Each full rail has four cap edges.
After contraction one vertex represents each rail. Keep parallel edges.

[The quotient theorem](TightQuotient.lean) also gives a direct rejection certificate.
Each tight partition with a simple 4-regular quotient fails the test.
Use [the costs between labels](RailQuotient.lean).
These costs are constant between blocks and zero in each block.

| Family | Result | Reason |
| --- | --- | --- |
| [Equal square caps](RailSquarePoint.lean) or [two squares in different orders](TwoCapBound.lean) | Yes | Four labels force a parallel pair. |
| [Squares at vertices of a directed graph](BipartiteSquares.lean) | Depends on the input | Opposite arcs can give parallel edges. |
| [Two odd cycles at one square](MetricBounds.md#two-odd-cycles-at-one-square), doubled directed odd cycle example | No | No pair of opposite arcs exists. |
| [Two cyclic orders](OrderSquares.lean) | Depends on the input | For three or more squares, equal orders fail and reversed orders pass. |
| [Cubic base](SquareMixture.lean) | No for simple bases | Rows are triangles and the cross edges have distinct endpoint pairs. |
| [Cyclic orders](RotationSquares.lean), [twists](TwistTours.lean), [degree bounds](DegreeSquares.lean) | No for simple bases of minimum degree three | No twist gives a parallel edge. |
| [Degree-two vertices only](DigonTours.lean) | Yes | Merge each digon to obtain a doubled cycle. |
| [Chains](MixedSquares.lean), [one tour per matching](SoloMixture.lean) | No if each chain has two or more squares and the base has a cubic vertex | Each chain gives a distinct interior block. |
| [Triangles and squares](GraphSquares.lean) | Depends on the input | These points also have half-weight triangles. |

The table includes mathematical examples. The text identifies the results that also have Lean proofs.
Use the same test for a specified multigraph with given twists and chain lengths.

### Two square caps

After contraction, two square caps give eight edges on four labels.
There are only six possible unordered pairs. Thus a parallel pair exists.
After one merge the three remaining blocks have degree four.
The three degree equations force two edges between each pair. One more merge suffices.

### Directed squares and parallel edges

In the directed construction, each arc gives one rail label.
At each vertex a square connects each incoming label to each outgoing label.
Two distinct labels can occur together two times only for opposite arcs.
[Lean proves exclusion](SimpleCaps.lean) if there are no opposite arcs.

For an even directed cycle of length four or more, give each step two copies in the same direction.
The graph is bipartite, with two or more exits from each proper nonempty shore. The test rejects it.
The same rejection holds for the doubled odd directed cycle in the example with two odd cycles.

Use one arc in each direction on each edge of an even cycle.
The cut and bipartition conditions hold.
The two arcs of each opposite pair have two edges between their labels.
Merge each pair.

Adjacent pairs have two edges between them, one for each direction through their common vertex.
A doubled cycle gives two blocks. Thus the test accepts.

These arguments also apply to two equal or reversed cyclic orders on three or more squares.
With equal orders there are two arcs with the same direction on each step.
With opposite orders each arc has an opposite arc.
The two orders at the ends of three parallel edges give examples with cubic base degrees.

### Simple bases and chains

In the cyclic-order construction, the rail labels at a vertex form a row cycle.
Each base edge gives two cross edges between the rows at its ends.
On a simple base, only this base edge connects these two rows.
Its two cross edges have distinct endpoints in each row.
A row of length three or more has no parallel edges.
Thus the quotient is simple for all twists.

[Lean checks the incidence argument and the cut obstruction](SimpleCaps.lean).

A row of length two is a digon. Merge its two labels.
If all rows have length two, the cross edges give a doubled cycle, or four edges on two blocks.
This includes the arrangement of squares in a [donut](https://arxiv.org/pdf/1705.02385#page=11).

Let each base vertex have degree three or more.
Replace each edge by a chain of two or more squares, with no loops in the base.
Each chain has one or more internal digons.
After the digon merges, two consecutive internal blocks on the chain have two edges between them.
Merge these blocks into one block for each chain.

This block has one edge to each of two distinct labels at each end.
The terminal rows have no parallel edges.
Even parallel chains have distinct internal blocks.
The quotient is simple. Thus the test rejects.
The chain lengths can differ.

For equal lengths of two or more, the [formal proof](ChainCycleCuts.lean) merges all internal digons of each chain into one block.
For equal lengths of three or more, the [same points](SquareChainBound.lean) are extreme and have a tour mixture at four thirds.
The latter theorem needs four or more changes in each nonconstant edge coloring of the base rotation.

### A mixed example

In the [graph with triangles and squares](GraphSquares.lean), use the notation `aᵢ,bᵢ` of the [construction](MetricBounds.md#one-square-for-each-edge-of-a-connected-graph).
For minimum base degree two, each row of labels `aᵢ` has length four or more.
Each `bᵢ` has two distinct neighbors in its row and two distinct neighbors on its square.
The quotient is simple.

For one base edge with distinct ends, each row of two labels `aᵢ` is a digon.
Merge the two labels in each row.
Each label `bᵢ` has two edges to its own row.
Merge these labels into their rows. The two remaining blocks have four edges between them.
