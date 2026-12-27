# Six marks with one choice of labels

## The theorem

**[Lean proof](Omissions.lean).** Use a finite family of finite multigraphs. Each graph contains three edge-disjoint spanning trees.
Mark a maximum of six edges in each graph. Form disjoint groups of at most three marks.
A group can use marks from different graphs.

Give the marks labels in $\{0,1,2\}$, distinct in each group. One choice of these labels has this property.

> Select a graph and a label $r$. Partition its edges into three connected spanning classes.
> All marks retain their labels with at most one exception. The exception must have label $r$.

Each graph can have its own $r$. Select $r$ after the labels.
The partition can change with $r$. With [five marks](../FiveMarks/README.md), one partition retains all labels.

One exception is sometimes necessary.
The [triangle with doubled spokes](../FiveMarks/README.md#why-six-can-fail) has two marked triples and no connected partition with distinct colors in each triple.
Thus each of its three partitions must change one mark. The changes concern different marks.

**[Reserve theorem](Extra.lean).** The bound of six counts only marks that are not in a reserve of edges.
After deletion of the reserve, the graph must contain three disjoint spanning trees.
At minimum cut six, [three specified edges](../LinkPaths/Reserve.lean) can form this reserve. Thus the cut hypothesis permits nine specified marks.
The edges in reserve can keep all their labels in each partition.

## Twelve tours at arbitrary depth

**[Application in Lean](../LinkPaths/Expose.lean).** Start with a loopless six-regular network of minimum cut six on two or more vertices.
Select at most nine links.

Replace vertices with [six-edge pieces](../LinkPaths/Crossings.md#the-result) in successive layers.
Each piece has degree six with its port ends included. Each nonempty proper set must have six or more internal exits and port ends in total.
Select at most six internal links from each piece.

After all replacements, form [disjoint groups](../LinkPaths/Regroup.lean) of at most three selected links.
A group can use links from different pieces and different layers.
Apply the [quartic block and path theorem](../LinkPaths/README.md#the-path-theorem).
Its hypotheses on the internal repair choices and on adjacent meetings remain necessary for this construction.

For the quartic graph put $x$ equal to half the edge multiplicities.
Use $S$ for the unchanged links and the selected reserve in the quartic blocks.
For each start the [same twelve tours](../LinkPaths/GroupTours.lean) satisfy

$$
\frac1{12}\sum_j c(T_j)\le \frac43c^\top x-\frac16c(S)
$$

for all symmetric metrics $c$. This cost reserve differs from the reserve of links in the proof of the nine-mark bound.

**A class with no restriction on the choice of groups.** A starting network with $n$ vertices has $3n$ links.
A piece with $n$ vertices has $3n-3$ internal links by the degree sum.
Thus if the initial network and each piece have at most three vertices, all links can enter the groups.
The count applies to each piece.

The network after the replacements can have arbitrarily many vertices.
This consequence uses the written degree count and the Lean results above.

## Why one choice of labels works

The [balance theorem](../FiveMarks/Ordering.lean) gives two marks of each color for six marks.
Number them in the order $0,0,1,1,2,2$ of the initial colors.
Keep the unmarked equations of the [binary connectivity test](../FiveMarks/README.md#a-binary-test-for-connected-colors).

For a vector potential on the vertices, record one bit at each mark.
It is the endpoint difference in its initial coordinate.
For each coordinate, its two recorded bits give the same coordinate of the other four differences by linear forms.
This gives [one list](Restriction.lean) of $3\cdot4\cdot2=24$ binary coefficients.

Select a position $d$ to be free of the label condition.
Use its initial coordinate direction in the rank test. This sets its recorded bit to zero.
Put the other mark of the same initial color last.
The [five resulting equations](Coordinates.lean) use sixteen of the initial coefficients.
After the test, the extension lemma can give $d$ a different color.

## Selection of the parts

Choose one of the two [arrangements](Pairings.lean) for the six marks.

| Local parts | Auxiliary positions | Arrangements | Possible partitions into pairs for each arrangement |
|---|---|---:|---:|
| Two triples | None | 10 | 6 |
| Three pairs | One in each part with distinct auxiliary labels | 15 | 8 |

Each part requires distinct labels, with its auxiliary position included.
Thus two marks have each label.
The equal labels form pairs. No pair is internal to a part.

For a proposed partition into pairs and a choice of omitted pair, try each end $d$ of that pair.
Each choice gives an equality pattern on the other five marks.
One pattern that meets the five-equation test suffices.
The order of the choices in the [proof](Cover.lean) is essential.

1. Select the list of twenty-four coefficients.
2. Select one arrangement of parts.
3. Consider all its partitions into pairs.
4. Consider each choice of omitted pair.
5. Select one free position in that pair and a basis for the five equations.

The [bipartite edge coloring](../LinkPaths/Auxiliary.lean) supplies the labels across graphs between the second and third steps.
Use the local parts on the left and the prescribed groups on the right.
In the second arrangement all three auxiliary positions use one private right vertex.
All degrees are at most three. The [composition proof](../LinkPaths/Coordination.lean) keeps these local conditions through each replacement.

## The finite proof

A direct test requires the calculation on five positions for each deletion and each list of twenty-four coefficients.
The proof uses [short binary expressions](Minors.lean) to select sufficient tests.

Write the five equations as rows. The first two coordinates contribute two columns each. The third contributes one column.
An ordered division of the five rows into sets of sizes $2,2,1$ specifies a product.
Use one binary minor in each of the first two blocks and the last entry in the third block.
There are thirty products.

The test for a pattern asks for an odd sum on one of its specified lists of products.

The Lean kernel verifies two statements.

* On all $2^{16}$ lists, success of a short test implies that one of ten bases detects all nonzero inputs.
* On all $2^{24}$ lists, one arrangement meets all the requirements, with a choice of free position for each omission.

The first check uses the [five equations directly](../FiveMarks/Directions.lean).
Thus the proof requires only sufficiency of the short tests. Failure of a test does not prove an obstruction.
The second check uses eight blocks of $2^{21}$ bits to limit memory.
These calculations have no graph size parameter.

## The open question

Can the [two connected even rows in each order](../LinkPaths/Orders.md#what-the-path-proof-needs) admit arbitrary disjoint triples on a network of minimum cut six?
A proof can use different partitions or select the rows directly.
The [eight-triple obstruction](../LinkPaths/Groups.md#eight-triples-can-prevent-a-connected-partition) rules out one common connected partition.
The theorem limits the number of selected links in each individual piece.
See the [source comparison](../research/Literature.md#groups-of-marked-edges).
