# Triples across different pieces

A [six-edge piece](TwoTriples.md#new-triples-at-successive-cuts) can supply a triple of its own.
It can also supply three links to triples that cross cuts.
Decide which links form those triples after all the replacements.

## The result

**[Lean theorem](Regroup.lean).** Start with three disjoint triples on a loopless six-regular network of minimum cut six.
The [group theorem](GroupTours.lean) also permits one or two triples and mixtures with pairs.
Optionally select one initial group for new triples. Its links are exposed.

At each replacement, count all six port ends in the degrees.
Use loopless pieces of degree six. Each nonempty proper subset of a piece must have a total of six or more internal exits and port ends.
Choose two disjoint sets of at most three internal links in each piece.

* Keep the first set as a group.
* Expose the second set.
* Keep all old groups and exposed links.

There is no limit on the depth. Form arbitrary disjoint groups of at most three exposed links each.
Keep the other groups intact.
The graph of sets and groups can have cycles.

Apply the [quartic block and path theorem](README.md#the-path-theorem).
At a new city, two links in one group meet. Adjacent new cities must use different pairs.
The [twelve tours](GroupTours.lean) work for all symmetric metrics.
Their mean cost is at most $4c^\top x/3-c(S)/6$, with the same reserve $S$ as in the path theorem.

## Why the labels can wait

The [two-triple theorem](ShoreTriples.lean) supplies distinct labels in each local set.
Each assignment of distinct labels on one set comes from a permutation of the three labels.
[Permute the classes](Expose.lean) before the parity correction. Each omission uses the partition for its inverse image.
This works for all even port requests.

At the initial network an order can exchange its two bits.
The two bits give connected even spanning sets. Thus each choice of one initial group permits arbitrary distinct labels.
The [replacement theorem](Nested.lean) preserves this freedom simultaneously on all exposed sets.

For each exposed link, join its initial set on the left to its new group on the right.
Give the other links private endpoints. This bipartite multigraph has maximum degree at most three.
A [proper edge coloring](Double.lean) with three colors gives distinct labels to all links in each initial set and in each new group.
The proof completes the graph to a regular one and uses [perfect matchings](../RegularMatching.lean).

For example, take three pieces. From each piece expose one link to each of three new triples.
The graph of sets and triples is the complete bipartite graph on two sides of size three.
The three perfect matchings give the labels.
Each piece can also have its own disjoint internal triple.

## Limits

The result permits a prescription of distinct labels on one of the two local sets.
The [partition obstruction](Groups.md#eight-triples-can-prevent-a-connected-partition) excludes a single connected partition in general.
The construction can change the partition with the choice of omitted label.
