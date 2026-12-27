# Two triples with a common choice of labels

The [path construction](Orders.md) uses two of three labels at a time.
Two triples in one piece can prevent a common partition into three connected classes.
One assignment of the labels works for all three orders.

## The theorem for two triples

**[Lean proof](TwoTriples.lean).** Let a finite multigraph have three edge-disjoint spanning trees.
Select two disjoint triples $A,B$ of edges. There is a bijection between the triples with this property.

> Select two of the matched pairs. The edges have a partition into three connected spanning classes.
> The first pair lies in one class and the second pair lies in a different class.

Fix the bijection before the selection of the two pairs. The partition can change with this selection.
There is no restriction on the ends of the edges, or on the positions of the triples.

Give the three pairs labels zero, one and two. Omit one label.
The other two labels extend to a partition of the edges into three connected classes.
The two edges with the omitted label need no common color in this partition.
For sets of size below three, add loops to complete the triples and remove them after the partition.

A single partition must give three distinct colors to each triple.
The [four-vertex example](Groups.md#eight-triples-can-prevent-a-connected-partition) has three disjoint spanning trees and no such partition.
For example, use the star of three spokes as the first tree.
The edge $AB$ and one spoke to each of $A,C$ give the second. The last three edges give the third.

**Written consequence for matroids.** For a finite ground set partitioned into three bases of one matroid, the same assertion holds with bases as the classes.
The proof below uses only [equitable balance](https://arxiv.org/pdf/2507.12100#page=2) and [multiple symmetric exchange](https://doi.org/10.2307/2038987).
The Lean proof of the assertion concerns graphs.

## A choice of two pairs

The edges of $A\cup B$ are the marks.
A mixed pair has one edge from each triple.
A class contains a mixed pair alone if the edges of the pair are its only marks.
Different pairs can use different partitions.

The [balance theorem](Balance.lean) gives two marks in each class.
If all classes are mixed, keep this partition.
In the other distribution, the three classes have marks of types $AA,AB,BB$ in that order.
Let $a,b$ be the mixed pair.

**[Change the member from the first triple](Mixed.lean).**
Move one mark of the first class to the mixed class by [exchange](Exchange.lean).
Only the two classes change. The two marks of $A$ other than $a$ have different colors.
One of them, say $x$, has a different color from $a$.

The only other possible mark with $x$ is $b$.
If $x$ is alone, move one of the two marks of $B$ in the third class to the class of $x$.
If $x$ stays, it has the new mark as partner.
If $x$ moves, it has the other mark of the third class as partner.

Thus a class can contain a mixed pair alone with a new member from $A$.
Interchange the triples to get a pair with a new member from $B$.
These two pairs and the initial pair include [two disjoint pairs](TwoMixed.lean).
Use the disjoint pairs and match the two marks that remain.

**[Alignment](Align.lean).** Select two of the three pairs in this matching.
A class can contain one of the selected pairs alone. Keep this class fixed.
Write $x,y$ for the other selected pair and $u,v$ for the third pair, with $x,u\in A$.

If $x,y$ agree in color, the partition suffices.
If $x,y$ differ and $u$ has the color of $x$, move $u$ to the color of $y$.
The exchange does not move $x$. If $y$ moves, it joins $x$.
If $y$ stays, $x,u$ differ and $u,y$ agree.

If $y,v$ differ, each triple has three distinct colors.
That partition gives a full matching with no more changes.
If $y,v$ agree, move $v$ to the color of $x$. This leaves $u,y$ together.
If $x$ moves it joins $y$. If it stays, each triple has three distinct colors.

Thus in the absence of a simultaneous partition, the chosen matching works for all three omissions.

## A proof of balance by the tight sets

The [equitable partition theorem](https://arxiv.org/pdf/2507.12100#page=2) of Akrami, Liu, Raj and Végh applies to matroids.
The next argument proves the needed exchange directly from the [deficit test](../DeficitPartition.lean).
It applies to connected classes with extra edges.

Here $A$ and $B$ denote the marks of two connected classes.
Let $D$ be all the unmarked edges in those classes. Let $f(H)$ count the components of $H$ minus one on the full vertex set.
This function is antitone and supermodular. One edge can decrease it by at most one.
This test is necessary and sufficient for the two classes to divide $D$ for connectivity.

$$
 f(A\cup X)+f(B\cup X)\le |D\setminus X| \qquad (X\subseteq D).
$$

**[Transfer theorem](Transfer.lean).** If $|A|>|B|$, one mark can move from $A$ to $B$ without a violation of the test.
Only unmarked edges need other changes.

Assume a failure for each $e\in A$. At a set $Z_e$ where the new test fails, the old test is tight.
Removal of $e$ increases the first deficit by one. Addition of $e$ leaves the second deficit unchanged.

A union or intersection of two tight sets is tight. Each deficit is modular on these sets.
This follows by addition of the two bounds and supermodularity.
Put $d(X)=f(B\cup X)-f(A\cup X)$.
At the smallest tight set $W$, all the marks of $A$ are essential because $W\subseteq Z_e$ for each mark.
The [removal bound](Drop.lean) gives

$$
 f(A\cup W)=f(W)-|A|,\qquad f(B\cup W)\ge f(W)-|B|.
$$

Thus $d(W)>0=d(D)$.

Select tight sets $X,Y$ with $d(X\cup Y)<d(X)$.
Maximize $|X|$, then minimize $|Y|$.
The [separation lemma](TightGap.lean) gives $Z\subseteq X$ or $Y\subseteq Z$ for each tight $Z$.
If $Z\not\subseteq X$, maximality gives $d(X\cup Z)\le d(X\cup Z\cup Y)$.
Modularity gives $d(X\cup(Y\cap Z))\le d(X\cup Y)$.
Minimality gives $Y\subseteq Z$.

Apply this to the witnesses $Z_e$.
Each mark of $A$ is redundant for $B\cup X$ or essential for $A\cup Y$.
Remove from $A$ all marks essential at $Y$. Write the remaining set as $L$.

The same removals increase the deficit by the same amount at $X\cap Y$.
Adding $L$ to $B\cup X$ or $B\cup X\cup Y$ has no effect.
Since $L\cup(X\cap Y)\subseteq L\cup B\cup X$, [supermodularity](Drop.lean) gives

$$
 f(A\cup(X\cap Y))-f(A\cup Y)
 \ \ge\ f(B\cup X)-f(B\cup X\cup Y).
$$

By modularity the left side equals $f(A\cup X)-f(A\cup X\cup Y)$.
This contradicts the strict decrease of $d$.

The [graph theorem](Balance.lean) minimizes the sum of the squares of the mark counts.
If the difference is two or more, one move decreases the sum.
This works for all numbers of classes.

## New triples at successive cuts

Start with a loopless six-regular graph of minimum cut six on two or more vertices.
Use a maximum of [three disjoint triples](GroupTours.lean) on its links.
At a vertex put a loopless graph with six ports. Count port ends in its degrees, which must be six.
For each nonempty proper subset of the piece, require six or more internal exits and port ends in total.
These are the local bounds for a six-edge shore in a graph of minimum cut six.

**[Lean composition theorem](Nested.lean).** Add two arbitrary disjoint triples of internal links in each piece.
Shorter groups and empty groups also work. Keep all initial groups.
Repeat this operation with different pieces at different vertices.
A single vertex with six ports can stay unchanged.

* The [cut bound](ShoreTriples.lean) gives three disjoint connected classes. Charge one unit at each port end.
* Use the same labels on the two triples for all requests. For order $r$, omit label $r$.
* The classes for labels $r+1$ and $r+2$ give bit one and bit zero.
  The [third class](Requests.lean) corrects parity for each even request on the ports.
* The [composition proof](Replace.lean) preserves the three orders after all the replacements.

After these operations, use the [quartic blocks and paths](README.md#the-path-theorem).
Each new city uses two links from one group. Adjacent new cities must use different pairs.
The [same twelve tours](GroupTours.lean) give the four-thirds bound with the same reserve for all symmetric metrics.
The number of layers does not change the number of tours.

The number of triples has no fixed limit.
Each new triple stays in the piece that supplies it. The proof does not cover a new triple across pieces.
