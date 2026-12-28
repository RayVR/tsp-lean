# A sharp gap at logarithmic girth

[Finite lift](Lift.lean) · [Ratios and thresholds](Logarithmic.lean) · [Degrees](PrimeDegrees.lean) · [Upper bound with expansion](README.md)

## Exact gaps on uniform supports

Let $d\ge2$ be even and let $q=2d-1$ be a prime power.
Select a real number $1<\rho<4/3$.
There is a constant $C$ and there are arbitrarily large simple bipartite graphs with these properties.

* The graph has $N$ vertices, degree and minimum cut $2d$, and girth $g$ with $N^4\le Cq^{3g}$.
* A symmetric metric has distance one or more between distinct cities. Each triangle with distinct consecutive cities has strict slack.
* The vector $y$ of weight $1/d$ on the edges and zero elsewhere is a subtour optimum.
* The minimum tour cost is $\rho$ times the positive subtour minimum.
* For each integer $k>0$, an optimum with entries in multiples of $1/k$ exists if and only if $d$ divides $k$.

Thus $g\ge(4/3)\log_q N-(1/3)\log_q C$. Each ratio and degree can have a different constant.
At $d=2$ the point is half-integral. The result makes no claim of uniqueness or equality at $4/3$.

**Proof status.** [The Lean theorem](Logarithmic.lean) assumes the existence of pieces with explicit size, girth, degree, cut and port conditions.
The [graph input](#the-graph-input) below uses a published theorem without a Lean proof here.
The same distinction applies to the asymptotic test below.

## Two roles for expansion

With a fixed bound $K$ on the ratio of smaller shore size to cut size, [large girth gives a ratio near one](README.md).
This holds at all even degrees from four with the same girth threshold.
In the lower bound, one piece with $m$ vertices has only $2d$ exits. Thus $K\ge m/(2d)$.
Each graph used to make a piece has strong expansion before vertex removal. The assembled graphs have no common expansion bound.

Projection gives zero cost to internal edges. The full cost can occur on the external edges.
A constant charge on all edges then gives a strict metric.
Thus most of the cost can occur on a small fraction of the edges.

The [expander test](../ExpanderTours.md) fixes $K$ and permits short cycles.
The [test below](#an-asymptotic-test) removes short cycles and permits sparse cuts.
These tests ask different questions. The first needs control of short cycles. The second needs control of joins across sparse cuts.

## The graph input

**Written argument.** Use an odd prime power $q=2d-1$ and write $k=q+1$.
Select an arbitrarily large even integer $j$.
A generator of the multiplicative group of $\mathbb F_{q^j}$ is a nonsquare.
Its order is larger than the size of each proper subfield. Thus its degree is $j$.

Use its minimal polynomial. The residue of the variable is a nonsquare.

[Morgenstern, Theorem 4.13(b)](https://www.cs.ubc.ca/sites/default/files/tr/1991/TR-91-11.pdf#page=16)
gives a bipartite $k$-regular Ramanujan graph of order $n_0=q^{3j}-q^j$ and girth $L>(4/3)\log_q n_0$.

Here is a check of the minimum cut.
For a smaller shore of size $s$, subtract the mean from its indicator.
Its squared norm is $s(1-s/n_0)$ and its Laplacian energy is the cut size.
Thus the cut size is $(k-2\sqrt q)s/2$ or more by the eigenvalue bound.

Select $j$ with $L>2k/(k-2\sqrt q)$.
For $s\ge L$ the cut has $k$ or more edges.
A nonempty set with $s<L$ induces a forest. Its cut has $(k-2)s+2\ge k$ edges or more.

Remove a vertex. Its $k$ neighbors give the ports of a piece with $m=n_0-1$ vertices.
All ports have the same color. The two positions of the removed vertex give the two local cut bounds.
Restoration also gives the degree identity.

Each nonempty set of size below $L$ induces a forest.
If $|A|+1<L$, add the removed vertex to $A$. Thus

$$
 |E(A)|+\#\{\text{ports in }A\}\le |A|.
$$

These inequalities and $m^4\le q^{3L}$ give all the hypotheses on the pieces in [the formal statement](Logarithmic.lean).

## The cost of a lift

**[Lean proof](Lift.lean).** Start with a feasible subtour point $x$ on $n$ cities such that $dx$ is integral.
The [twin graph](../UniformLift.lean) gives two vertices for each city. Its degree and minimum cut are $2d$.
Replace each vertex by the same piece. Assign each incident edge a different port.

The [cut proof](../JoinExpandedGraph.lean) preserves the minimum cut. Use the bipartition of the twins to orient each piece.

The [girth proof](Replacement.lean) counts edges in a nonempty set of size below $L$.
With no external edge, each intersection induces a forest.
An external edge requires two or more pieces. Each intersection has size at most $L-2$.
Apply the port inequality to each intersection. Each external edge inside the set uses two ports.

Thus the number of induced edges is smaller than the number of vertices.

The projection $p$ from the $N=2nm$ new vertices to the cities is onto.
The uniform point $y$ is feasible and $N^4\le(2n)^4q^{3L}$.
Use $c'(u,v)=c(p(u),p(v))$ for each symmetric cost $c$ with zero diagonal.
Then $c'\cdot y=c\cdot x$.

For a metric, [contraction](../FixedLift/Optimal.lean) preserves optimality. The [shortcut](../DirectedProjection.lean) gives a base tour of the same or lower cost.
[A tour through consecutive fibers](../DirectedExpansion.lean) has the cost of the base tour.

## Strict metrics and denominators

**[Lean proof](Prices.lean).** For even $d$, select $\rho<\sigma<4/3$.
The [exact denominator theorem](../FixedLift/Exact.lean) supplies a base optimum with ratio $\sigma$ and cost $P>0$.
It also gives the stated condition on denominators after each surjective copy of the cities.

Use the cost $w(u,v)=Bc'(u,v)+\mathbf 1_{u\ne v}$ with

$$
 B=\frac{(\rho-1)N}{(\sigma-\rho)P}>0.
$$

The degree equations give the same increase $N$ for each feasible point. Each tour also pays $N$.
The sets of LP optima for $c'$ and $w$ coincide.
The tour minimum is $B\sigma P+N=\rho(BP+N)$.
This proves the ratio, the strict triangle inequalities and the denominator claim on the same graphs.

## An asymptotic test

**[Lean implication](Logarithmic.lean) with the graph input above.**
Select $d\ge2$ with $2d-1$ a prime power.
For each positive integer $C$ and each $\varepsilon>0$, use a different order threshold if necessary.
Ask for a tour of cost at most $(4/3+\varepsilon)c\cdot y$ for each symmetric metric.

Test only sufficiently large simple bipartite graphs of degree and minimum cut $2d$ with $N^4\le C(2d-1)^{3g}$.

This suffices at denominator $d$. Select the base graph first and set $C=(2n)^4$.
The piece can be larger than the order threshold. Project a tour and use the [expander implication](../ExpanderTours.lean).
Thus $d=2$ gives the half-integral target.

For general four thirds, [Dirichlet's theorem in Lean](PrimeDegrees.lean) permits a restriction to sufficiently large $d$ with $2d-1$ prime.
For each denominator $h$, select a large prime $q\equiv-1\pmod{2h}$.
Then $d=(q+1)/2$ is a multiple of $h$. Each point on the $1/h$ grid belongs to the $1/d$ grid.
The remaining tour inequality is open.
