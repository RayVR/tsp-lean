# Two connected colors in each order

[Eight disjoint triples](Groups.md#eight-triples-can-prevent-a-connected-partition) can prevent a partition of the links into three connected classes.
The obstruction persists at arbitrary order. The same family admits twelve tours.
The [general theorem](TwoTriples.md#new-triples-at-successive-cuts) permits two arbitrary triples in each piece through successive cuts.
The [six-mark theorem](../SixMarks/README.md) permits all six links to enter groups across different cuts.

## What the path proof needs

Use a loopless six-regular graph of links. Mark some links and give each mark a label in $\{0,1,2\}$.
For each $r$ modulo three, divide all links into two connected spanning even sets, with bits zero and one.
The marks have these [requirements](Orders.lean).

| Label | Bit in order $r$ |
| --- | --- |
| $r$ | Zero or one |
| $r+1$ | One |
| $r+2$ | Zero |

Each unmarked link can have bit zero or one. Only the labels must stay the same across all three orders.
Three connected spanning classes [suffice](Classes.lean). An empty set of marks works at minimum cut six.

**[Tour theorem in Lean](Network.lean).** Use the [blocks and paths](README.md#the-path-theorem).
At each new city, let two marked links with different labels meet.
The omitted label must change between adjacent new cities.
Six choices in each block suffice. The same twelve tours work for all symmetric metrics with the same reserve.

In fact, the [repair count](Connections.lean) uses the specified bits only at the new cities.
In order $r$ the two copies use the same bits on all links.
This gives a maximum of one charge on each edge.

For [groups of marks](GroupTours.lean) give each group distinct labels.
Use disjoint groups and require different pairs at adjacent meetings.
Each edge between new cities belongs to a link common to their groups. Thus the groups coincide and the omissions differ.

## A replacement that preserves the orders

At a vertex of the network, put a graph with six ports. An internal edge can have a mark.
Each internal vertex must have degree six with the port ends included.

A [response](Orders.lean) must work for each order and each assignment of bits to ports with even counts.
It divides the internal edges into two connected spanning sets with the indicated bits on marks.
At each internal vertex, each bit must have even degree with its port ends included.

**[Composition in Lean](Replace.lean).** Use independent replacements.
Use the bit of the incident link at each port. Each count is even on the initial network.
Each port end contributes one unit to the [total degrees](../SixBlocks/Varied.lean).
Each connected color on the network stays connected as the color connects each interior.

Keep the initial labels and all new labels. The [six port numbers](Renumber.lean) at each new vertex allow a new replacement.
These replacements precede the quartic blocks and the paths.

## Two triples at every vertex

**[Lean theorem](SpokeTours.lean).** Start with a loopless six-regular graph of minimum cut six on two or more vertices.
At each vertex put a triangle $ABC$ and a center with two spokes to each rim vertex.
Put two ports at each rim vertex. At each copy mark two triples.

* Give $BC$ label zero. Give the two spokes to $A$ labels one and two.
* Give $AC$ label zero. Give the two spokes to $B$ labels one and two.

Use the blocks, meetings and reserves above. There is no bound on the number of copies.
This includes all initial networks on four or more vertices, where the three connected classes cannot exist.

### The local calculation

Only the parity at each rim vertex matters. The set of rim vertices with odd counts of bit one is empty or has size two.
Select the bits on the five free edges from this [table](Spokes.lean).

| Order | Empty | $AB$ | $AC$ | $BC$ |
| --- | ---: | ---: | ---: | ---: |
| 0 | 3 | 12 | 1 | 2 |
| 1 | 28 | 12 | 6 | 5 |
| 2 | 3 | 19 | 6 | 5 |

Read each entry in binary from the least significant bit.
Use the free edge of the first triple, then the free edge of the second.
Use the next two bits on the spokes to $C$ and the last bit on $AB$.
For example, in order zero with no odd rim vertices, both free rim edges have bit one.
Each of the other three free edges has bit zero.

The [proof](Spokes.lean) checks the two connectivity tests and the parity at each vertex.
The same labels apply to all requests. The third triple has no marks.
The result leaves open the question for arbitrary disjoint triples on a network of minimum cut six.
