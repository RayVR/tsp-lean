# One repair budget at a six-edge cut

[Two shores](Assistance.lean) · [All boundary colors](Pool.lean) · [Signed prices](RootTest.lean) · [Open conjectures](../FourThirds.md)

## The two sums

**Lean theorem.** At a clean six-edge cut, two sums suffice to pay for the last connection after the initial repairs.
The **total** repair probability of each edge is $1/6$ or less.
The two sides keep their full distributions of partial rows and boundary colors.
The [proof](Pool.lean) permits different distributions for each price test.

Start with a quartic atom. Each cut with two or more vertices on each side has six or more edges.
Let $S$ be a shore with six exits and six distinct port vertices in $S$.
Two or more exterior ports can share a vertex.
The root $u$ lies on the exterior. No exit touches the root or belongs to the repair.

Each boundary coloring $t$ has mass $M_t$ on each side. The masses sum to one.
Four exits have one color. The other two have the other color.
Each side supplies a distribution of [local rows](Glue.lean) for each coloring.
All masses below include the factor $M_t$.

* Each color has even degree at each vertex of its side before repair.
* After root deletion and the initial repairs, each component of each color must have a port of that color. This is visibility.
* Use the same repair edges for the two colors.

There are three splits of the four majority ports into pairs.
A split occurs on one side if no component on that side joins the two pairs.
The two minority ends on the inside lie together by parity.
The [exact conflict test](SixFlags.lean) thus needs only the majority splits.

Write $p_{tk}$ for the interior mass with split $k$, and $q_{tk}$ for the exterior mass that excludes that split.

An interior row has at most one split. An exterior row can exclude none, one or all three.
Let $p_t$ count the mass with an interior split. Let $q_t$ count the mass that excludes all three.
The proof uses two excess masses. The second includes a factor of $1/6$.

$$
d_t=\max\{0,\max_k(p_{tk}+q_{tk}-M_t)\},\qquad
a_t=\tfrac16\max\{0,p_t+q_t-M_t\}.
$$

For each edge, first sum the initial loads **across all colorings**. Subtract this sum from $1/6$.
Let $R$ be a nonnegative lower bound on the remaining capacity of each internal edge of $S$.
Let $Z$ give such a bound on all other edges.
Use $m=3$ for arbitrary minority pairs. Use $m=4$ for the [six choices from two triples](../SixPortRepairs.md#the-choice-of-triples).

The sufficient conditions are

$$
\boxed{\sum_t a_t\le R,\qquad
       \sum_t\max\{d_t,m a_t\}\le m R+Z.}
$$

The [theorem](Pool.lean) also permits a larger positive integer $m$.
Then each internal cut that divides the four ports equally must have $m$ or more edges.
At most one new edge in each row suffices. The two colors then connect all remaining vertices after root deletion.
The tests are sufficient. Individual edges can have more capacity than the two lower bounds.

## What the bounds permit

* **One coloring.** With the full $1/6$ available on each side, the first test always holds.
  If each interior split has probability at most $2/3$, all visible exterior laws work.
  For the six choices above the threshold is $5/6$.
  These are [consequences](AtomBudget.lean) for the last repair alone.
* **Initial repairs on each side.** Let the initial load of each edge be at most $1/12$.
  For one coloring, $p_k+q_k\le 4/3$ for each split and $p+q\le 3/2$ suffice.
  Here $R=Z=1/12$ and $m=3$.
* **All rows of one coloring can need repair.** Let each exterior row have a root edge of the minority color.
  Then [each row accepts a split](SixFlags.lean). Thus each $a_t$ is zero.
  The interior can use the full $1/6$ for visibility if the exterior uses zero and $\sum_t d_t\le1/6$.
  Take six equally likely colorings. If five admit free couplings, all rows of the sixth can have a conflict.

These numerical implications assume the specified visible laws. They do not give such a law for each assignment of vertex prices.

On [four blocks](../Complementary.md#exact-cost-of-a-clean-boundary-on-four-blocks), a clean boundary increases the sharp allowance from $1/132$ to $1/114$.
Two clean boundaries give $1/102$. The [certificate](../experiments/branch_prices.py) gives compatible rows in this example.
The new estimates also permit positive excesses.

## Why a single exterior split suffices

Select one coloring and omit its index. Reserve $r$ for each internal edge and $s$ for each exterior edge.
An [interior cut](Atom.lean) has three or more edges. An internal cut that separates the majority ports equally has $m$ or more edges.

The [exterior remains connected](RootWidth.lean) after root deletion.
Partition the remaining exterior into two nonempty sets $X,Y$.
Add the root to each. Each cut has six or more edges.
If $b$ edges join $X$ to $Y$, the sum of the two cut sizes is $6+4+2b$.
Thus $b\ge1$, even with repeated exterior ports.

For two distinct splits, the [sum of their excess masses](Excess.lean) is at most $p+q-M$.
The interior events are disjoint. The exterior events intersect only on the rows that forbid all splits.
If $a\le r$, at most one split has excess above $3r$.
Only that split can have a deficit on the interior.

Use the [capacity test on rectangles](../CutRepairs.md#a-flow-test-for-the-capacities).
For each rectangle of pairs in conflict, count the capacity of all available repairs.
The restriction to one exterior split makes the users of each repair a product of two sets.

* For one split, the available edges include an [interior cut](TerminalCuts.lean).
  For the selected split, they also include an [exterior cut](Outside.lean).
  These edges pay for the excess when $d\le mr+s$.
* For two different interior splits, the two cuts give [four nonempty parts](Cells.lean).
  Each part has three or more exits inside the shore. The union of the cuts counts each exit edge one time.
  The four boundaries count it two times. Thus the available capacity is $6r$ or more.

This proves the [two-shore result](Assistance.lean).
It also works with edge-specific capacities and the actual sums on each cut.
For internal repairs alone, [a different bound](Shared.lean) uses half the sum of the three terminal cut bounds.

To [divide the capacity](Pool.lean), first reserve $a_t$ internally for each coloring.
The remaining demand is $\max(0,d_t-ma_t)$.
The second test bounds its sum by $m(R-\sum_t a_t)+Z$.
Divide that demand in the same proportion for each coloring.

One unit of internal capacity pays for $m$ units of demand.
The two marginal laws determine the [initial load](Shared.lean) of each edge.
The sum of the initial and new loads bounds the probability of use.

## Three bits for the last repair

The [five states](../BoundaryFlags.md#the-space-at-four-ends) are the zero subspace, three lines and the plane.
In their dimension distance the two poles have distance two. Two different lines also have distance two.
Each line has distance one from each pole. This is the graph metric of $K_{2,3}$.

**Written estimate for the full metric.** In a cut metric the sum on the six pole–line pairs dominates the sum for pairs in the same group.
If the cut takes $i$ poles and $j$ lines, the difference is $(j-i)(j-i-1)\ge0$.
This holds for each nonnegative sum of cut metrics.
A noncontracting map thus gives a sum of eight or more on the six pairs. The sum increases by two or more.

Send zero to $000$ and the lines to the three unit vectors.
Send the plane to the sum of the two unit vectors other than a selected one.
Only the distance from the plane to the selected line increases, from one to three.
For nonnegative pair weights the minimum weighted increase is two times the smallest weight on a pole–line pair.
Exchange the poles if necessary. An equal mixture of the six choices gives optimal distortion $4/3$.

**Lean result for actual repairs.** Use the selected exterior split for the exceptional line.
A [compatible join](Coordinates.lean) has disjoint split sets. The distance between its codes is the sum of their numbers of ones.

An interior repair erases one line. An exterior repair removes the selected split.
If the exterior had all three splits, one other split survives.
Indeed, if the edge separates two binary labels, their sum is constant on that edge.

Thus [each necessary new edge changes exactly one bit](Assistance.lean) in one common code for this coloring.
These repairs and the compatible joins do not use the exceptional plane–line transition.
The code counts edges. It gives no bound on edge prices or the cost of initial visibility.

## The missing local laws

For each [root test](../Complementary.md#the-two-price-inequalities), use its [root probabilities](../RootMass.lean) on the exterior.
The first test gives each split state mass $1/3$ at the root.
The other tests omit one split and give the monochrome state mass $1/3$.
The two permitted splits can share the remaining mass in arbitrary proportions.

One side can have a positive sum of vertex prices. The mean sum for the two sides must be nonpositive.
The [price theorem](RootTest.lean) then selects a passing triple for each nonnegative edge price vector.
The joint law keeps the distributions for that selection.

**Written limit.** The [marked pair law](../SixPortRepairs.md#the-half-edge-shortfall) gives each internal edge majority frequency $1/3$.
On $n$ vertices the interior has $N=2n-3$ edges.
Let $p=\sum_t p_t$. In a visible row the majority has one or two components.
Thus its mean internal edge count after the initial repair is $n-1-p$ or more.

The mean size of the initial repair must be $n-1-p-N/3$ or more.
Thus the total remaining interior capacity is at most

$$
N/6-(n-1-p-N/3)=p-1/2.
$$

Visibility forces $p\ge1/2$ and $NR\le p-1/2\le1/2$.
Thus the $1/12$ example above cannot apply to these fixed frequencies for $n\ge6$.
The open step is to select the internal frequencies and boundary colors together for the given signed prices.
A useful test permits the exterior to complete a split even when the interior has no reserve.
