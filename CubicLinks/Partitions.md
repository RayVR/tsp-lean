# Three cycle partitions can share one matching

[Two sides](Sides.lean) · [Exact allocation of links](Sharing.lean) · [Four spare edges](Reserve.lean) · [Cubic blocks](README.md)

## A different side for each color pair

**[Lean theorem](Sides.lean).** Use two cubic graphs of the same order and minimum cut three.
Give each graph a proper edge coloring in colors 1, 2 and 3.
Add an arbitrary perfect matching between the graphs and give it color 0.

For each pair of internal colors select one side.
That pair must form a Hamiltonian cycle on the selected side.
On the other side each cycle of this pair must have length six or more.
The selected side can change with the pair.

The full graph has minimum cut four.
[Twelve walks](../LinkPairs/Walks.lean) meet all turn quotas. Each edge has at most eight uses in total.
Give protection to a set $Z$ of internal edges.
Each pair of internal colors can contain at most four edges of $Z$.
Each protected edge has at most six uses.

One list of walks gives a mean tour cost of at most $(4/3)c·x-c(Z)/6$ after metric shortcuts.
Here $x$ has value one half on each edge. The [expansion theorem](../LinkPairs/Tours.lean) also permits all rotations and path lengths.

For protection of $p$ links, use length $6+p$ on the other side.

* At length seven a specified root can have protection on all four incident edges.
  The [first price inequality](Root.lean) follows after root deletion.
* At length ten the [full reserve](Reserve.lean) follows.
  The reserve survives [repeated joins at four-edge cuts](../TripleLines/Splice.lean).
  On a loopless graph of order $n$, [one list of $6n$ tours](../TripleLines/Tours.lean) gives the ratio $4/3-2/(3n)$ for all symmetric metrics.

The two graphs can each lack a Hamiltonian pair in the specified coloring. The proof uses no common order on the cycles.

### A family with many cycles on each side

**Written construction.** Select an odd integer $a ≥ 5$.
In each cubic graph use two classes of cities indexed modulo $a²$.
A shift $b$ joins each left city $i$ to right city $i+b$.
Use shifts $0,1,1+a$ for the three colors.

A pair of shifts with difference $d$ has $\gcd(a²,d)$ cycles of length $2a²/\gcd(a²,d)$.
The pairs that use shift zero give Hamiltonian cycles since $a²$ is coprime to $1+a$.
The other pair gives $a$ cycles of length $2a$.

The cubic graph has minimum cut three.
An odd shore has an exit of each color.
On an even shore each color has an even number of exits.
A cut of size two would miss one pair of colors.

If that pair has two or more cycles, the shore is a union of the cycles for shifts 1 and $1+a$.
Each such cycle uses a residue class on the left and the next class on the right modulo $a$.
The zero shift has $a$ edges between each two successive classes of cycles.
A proper nonempty union has $2a$ or more exits of that color.

Give shift zero different colors in the two graphs.
Each pair is Hamiltonian on one side or on the two sides.
Thus the full reserve applies for all choices of the matching.
The [common block test](Blocks.lean) fails for this coloring. The internal color pairs have different cycle partitions.

## The general test

Start with a loopless quartic graph of minimum cut four and a proper coloring in four colors.
Select the matching $M$ of color 0.
For each $j$ in 1, 2 and 3 let $X_j$ have colors $0,j$ and let $Y_j$ have the other two colors.

1. Each nonconstant cut that misses some $X_j$ must have eight edges or more.
2. In each $Y_j$ partition the cycles into $m_j$ nonempty groups. Let $B_j$ contain the links of $M$ between groups.
   For all three partitions together, require

$$
 2\sum_j(m_j-1) ≤ |(B_1 ∪ B_2 ∪ B_3) ∖ Z|.
$$

3. Require $|Y_j ∩ Z| ≤ 4$ for each $j$.

The [walk theorem](Eight.lean) gives the twelve walks with protection on $Z$.
The [second test](Sharing.lean) is exact for the rows without links.
It holds if and only if disjoint link sets can connect two copies of each $Y_j$.
A link that crosses two or three partitions has one unit of capacity.

**[Simpler tests](Trees.lean).** In each quotient require six available links for each group after the first, for each partition.
Sum the three inequalities. A link occurs at most three times.
This gives the joint test without a simultaneous choice of six trees in each quotient.

A lower bound of twelve on all nonconstant cuts of each link quotient before protection suffices.
Count the exits of the groups at the two ends. This gives six links for each group and permits six protected links.
Together with the first test this gives the [full reserve](Reserve.lean) without conditions on the cubic graph after deletion of $M$.

### The price of the other three factors

Pay for the edge set $P$ and add all other edges to each row.
Let $d_j$ count components minus one for $X_j$.
For positive $d_j$ each component has eight or more exits. All exits belong to $Y_j ∩ P$.
The [count at the two ends](Price.lean) gives $4(d_j+1) ≤ |Y_j ∩ P|$.
The four reserves imply $4d_j ≤ |Y_j ∩ (P ∖ Z)|$.

Each edge outside $M$ occurs in two of the $Y_j$.
Thus the available paid edges of the three internal colors cover the doubled deficit.
Only the rows $Y_j$ use links for repairs.
The [same proof](Eight.lean) works for each paid set. Integral packing gives disjoint connectors for the twelve rows.

### Why two cubic graphs suffice

A nonconstant cut that misses $X_j$ splits each side since each city has a link to the other side.
Inside each side it has three or more exits by the cubic cut bound.
It has an even number there since only cycles of $Y_j$ can cross.
Thus each side supplies four or more exits. This proves the first test.

For each $Y_j$, put the Hamiltonian cycle in its own group or in a group with other cycles.
Each of the remaining groups contains $6+p$ or more cities, all opposite the Hamiltonian cycle.
Their links enter the group of the Hamiltonian cycle.
Even after protection of $p$ links, each group has six or more available links.
The [one-side proof](OneSide.lean) gives the second test.

## A limit on independent choices

**Written obstruction.** Two connectors in each quotient without a common capacity test do not suffice.
Use the same shift construction on the residues modulo six.
In color order use shifts $0,1,5$ on the first side and $3,0,1$ on the second.

| Color pair | First side cycle lengths | Second side cycle lengths | Links for two connectors |
| --- | --- | --- | ---: |
| 1 and 2 | 12 | 4, 4, 4 | 6 |
| 1 and 3 | 12 | 6, 6 | 4 |
| 2 and 3 | 6, 6 | 12 | 4 |

Each quotient is a star with four or more parallel edges on each arm.
It permits two disjoint connectors.
The three quotients need fourteen links in total. The matching has twelve.

The cubic minimum cut is three by the residue argument above.
For a pair with $r$ cycles the remaining shift joins their residue classes in a cycle with $6/r$ copies of each step.
Here $r$ is two or three and the step is a unit modulo $r$.

This refutes a claim about connectors restricted to $M$.
Other internal repairs, choices of colors and tour laws remain possible.
Can part of the internal budget pay for a row $Y_j$ that the links alone cannot connect?
The general half-integral conjecture remains open.
