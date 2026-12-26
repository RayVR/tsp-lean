# Exact substitution for chains of triangles and squares

[Triangle regions](TriangleTerminals.md) · [Square price](SquareTerminalBound.lean) · [Parity](ParityInterval.lean) · [Connectivity](TerminalCuts.lean)

**The order at one square can change the answer.**
At path length four, two adjacent pairs can limit single passage to `26/27`.
With alternating pairs, the same graph can have single passage in each row.

The theorem below gives the exact test for a chain of arbitrary length.
All path lengths can differ. At most two triangles and one square suffice for the same test.
An internal piece here has a nonterminal vertex.
With [two paths directly between squares](SquareRuns.md), use all consecutive intervals.
There is then no fixed bound on the number of squares in an equivalent chain.
This is a written proof. Lean verifies the local price inequality for unequal lengths.
It also gives the probability bound for four equal lengths from the local hypotheses.

## The input

A piece is a connected loopless multigraph with two distinct terminals of degree two. All other vertices have degree three.
Its closure by one edge between the terminals must be three-edge-connected.
Parallel edges are possible. Order the terminals from left to right.

Join a list of one or more pieces in series. Identify the right terminal of each piece with the left terminal of the next.
An internal piece must have a nonterminal vertex.
An end piece can have only two vertices with two parallel edges.

Replace each identified vertex by a square. Replace each other vertex by a triangle.
Each edge `e` in a piece becomes a path of `Lₑ ≥ 1` unit steps between its ports.
Use the two free ports for paths of lengths `a,b ≥ 1` to distinct exterior vertices `u,v`.
All ports and path interiors use distinct new cities.

At a square, two ports face the piece on the left. The other two face the piece on the right.
The square is **adjacent** if the left ports are neighbors. It is **alternating** if they are opposite.
The order at each square is prescribed.

Use the [exterior convention](TriangleTerminals.md#the-graph-and-the-test).
Replace the chain and its attachments by one edge `uv` of count zero, one or two.
Each row must be connected, even and spanning. The limit on the mean is `4/3` on unit steps and `2/3` on cycle sides.
The exterior can have its own limits.

## The two inequalities

Use `p = Pr(1)` and `q = Pr(0)` on the replacement edge.
Put `F = a + b + 2 + m`, where `m` is the number of adjacent squares.
Calculate `P` as the largest value of `2/3 + t` for `0 ≤ t ≤ 1/3` subject to the tests below.

* In each piece, for each two-edge cut `{e,f}`, use the [triangle bound](TriangleTerminals.md#necessary-frequencies)
  `t ≤ (2/3)(1/Lₑ + 1/L_f)`.
* At each adjacent square, number the ports in cyclic order `1,2,3,4` with the left pair `1,2`.
  Write `L_i` for the length at port `i`.
  Use four numbers `g_i` subject to

```text
g_i ≥ 0,       g_1 + g_2 = g_3 + g_4 = t/2,
u_i = 1/3 − L_i g_i ≥ 0,       ∑ u_i ≥ t/2.                     (1)
```

The first three constraints of (1) are the two triangle bounds for the pairs at the square.
Thus only the last inequality is new.
At fixed `t`, give each shorter path in a pair as much of `t/2` as its limit permits.
This maximizes `∑ u_i`, since the cost of a unit of `g_i` is `L_i`.
Each square has its own choices. A smaller `t` is possible by proportional reduction of the `g_i`.

**Theorem.** A distribution on the exterior rows admits an extension if and only if

```text
p ≤ P,                   2q ≥ F(2/3 − p).                        (2)
```

The projection gives count one for odd passage, two for even passage with a connection through the chain, and zero for no connection.
Each other exterior count stays the same in each row.
Finite rational laws have finite rational extensions. The number of rows can change.
The theorem gives a test for the walk budget before shortcuts.

For four lengths equal to `L` at an adjacent square, (1) gives `4/3 − Lt ≥ t/2`.
Thus the extra bound is

```text
p ≤ 2/3 + 8/(3(2L+1)).
```

At an alternating square only the bound `p ≤ 2/3 + 4/(3L)` from the two pairs applies locally.

## Necessity

Replace each triangle by arms as in the [triangle proof](TriangleTerminals.md#necessary-frequencies).
At a square use the sum of the two incident side counts as the arm count at a port.
This is only a count. Keep the square sides for the connectivity test.
Each arm has mean at most `4/3` and the same parity as the incident path.
Two gaps on the same path with its two arms would isolate cities.

In each piece a two-edge cut separates the terminals. Its two edges have different parities if and only if passage is odd.
A cut away from the terminals would contradict the cut bound of the closure.
For each path with even probability `d_i`, the [gap bound](TriangleTerminals.md#necessary-frequencies) gives
`d_i ≤ 1/3 + 2/(3L_i)`. The sum of the two probabilities on a cut is `≥ p`.
These facts give the triangle bounds.

The `a+b` exterior steps and the two terminal arms at the ends of the chain have the passage parity.
At an adjacent square the sum of the counts on sides `23,41` also has this parity.
Its mean is at most `4/3`.

These `F` counts are in series. Each two consecutive positions enclose one or more cities.
Two zero counts would isolate cities. Each zero prevents passage.
A zero has probability `≥ (2/3−p)/2` at each position. This gives the second inequality of (2).

### The price at an adjacent square

In one row put `X = s₁₂ + s₃₄` and `Y = s₂₃ + s₄₁` for side counts `s`.
Let `O` be one for odd passage and zero for even passage.
Put `D_i = 1` for even parity on the path at port `i` and zero for odd parity.
Let `H_i` count the `L_i` steps and the arm at the triangle end of this path.
Write `A_i` for the square arm.

Each path at a square has a triangle at the other end.
In a piece with nonterminals, a direct edge between the terminals would give only two exits for the other vertices.
The hypothesis on internal pieces excludes the only other possibility.

The [weighted price inequality](SquareTerminalBound.lean) is

```text
∑ H_i + 2X + Y ≥ ∑ (L_i + 3/2 + (L_i − 1/2) D_i) + 2O.           (3)
```

For even passage use `H_i + A_i/2 ≥ L_i + 3/2 + (L_i − 1/2)D_i`.
On an odd path all positions are positive.
On an even path with a gap in `H_i`, the other positions there have count two or more and `A_i ≥ 2`.
Without that gap, `H_i ≥ 2(L_i+1)` on the even path.
Add the bounds for the four paths and use `∑ A_i/2 = X+Y`.

For odd passage there is one even path in each pair. Let `k` count gaps in the four path sums `H_i`.
The lower bound `H_i ≥ (L_i+1)(1+D_i)` loses at most two for each gap.
For (3) it is sufficient to prove `2X+Y ≥ 1+2k`. Here `Y` is odd.

* If `Y = 1`, a gap implies a positive side of `X` at its port.
  The square arm there is `≥ 2`.
  The two possible gaps use different sides of `X`.
* If `Y ≥ 3` and `X ≥ 1`, use `k ≤ 2`.
* If `Y ≥ 3` and `X = 0`, the two even ports share a cross side.
  Two gaps away from the square would isolate the two path ends on that side. Thus `k ≤ 1`.

Lean proves (3) from the path bounds and this last exclusion.
For equal lengths it also sums the inequality with arbitrary nonnegative weights of total one.

Taking means in (3) gives

```text
∑ (L_i − 1/2)(d_i − 1/3) ≤ 4 − 2p.
```

Let `p = 2/3 + t` with `t ≥ 0`. If all `d_i ≥ 1/3`, select `2g_i ≤ d_i−1/3` with the pair sums in (1).
This is possible by parity. Then `∑ g_i = t` and the last display gives `∑ L_i g_i ≤ 4/3−t/2`.

If some `d_i < 1/3`, give its partner the full `t/2`.
The partner has capacity for this by the pair sum and the path bound.
For the other pair use its triangle bound.
The path with `g_i = 0` gives `u_i = 1/3 ≥ t/2`.
This proves necessity.

## Construction in the pieces

Use the [two-terminal proof](TriangleTerminals.md#construction-for-high-single-frequency) in each piece.
At an end that will meet a square, first use a temporary triangle.
Keep the path and its count at that end. Remove the temporary triangle before insertion of the square.
Record the parity and the location of a gap, if present.

In a piece all two-edge cuts are separating and pairwise disjoint.
Two different pairs with a shared edge would give a cut away from the terminals by symmetric difference.
This would contradict three-edge connectivity of the closure.

Here is why removal of the temporary triangles is safe.
In the high construction the paths with gaps meet each pair at most one time.
All such paths belong to separating pairs.
In the low construction there are no internal gaps.
For each temporary end with no gap on its two paths, mark one of those paths for deletion.
The end pairs are distinct when there are two temporary ends.

The [deletion lemma](TerminalCuts.lean) keeps the piece connected.
Each temporary end has degree one after these deletions.
Remove these leaves. All other vertices of the piece stay connected by intact paths.

A path with one gap can have a segment at the square. The rules below connect each such segment.
An intact path connects its square port to the rest of its piece, even if the arm in the temporary triangle was zero.
For an end piece with two parallel edges, the remaining vertex is the outer terminal.

## High single frequency

Let `p = 2/3 + t`. In each piece use the high construction with this `p`.
On a pair at an adjacent square use the increments `δ_i = 2g_i` from (1).
At an alternating square use pairs `13,24` and drop the last inequality in (1).
The triangle bounds give the required allocations there and on all other pairs.

The construction in a piece gives these probabilities for an incident path at the square.
All table entries are masses in the full distribution.

| State | Mass |
| --- | ---: |
| Even with a gap at the temporary arm | `g_i` |
| Even with a gap elsewhere | `(L_i+1)g_i` |
| Even without a gap | `u_i = 1/3−L_i g_i` |
| Even, total | `1/3 + 2g_i` |

At odd passage one path in each pair is even. At even passage all four are odd.
At the square give a zero arm only to a path with a gap at its temporary arm.
Its physical steps and its other arm are positive.

### Adjacent order

Choose `α+β = t/2` with `0 ≤ α ≤ u₂+u₃` and `0 ≤ β ≤ u₁+u₄`.
The last inequality in (1) gives this choice.
Use the side counts below in cyclic order `12,23,34,41`.

| Mass | Sides | Condition |
| ---: | --- | --- |
| `1−p` | `0,1,0,1` | Even passage |
| `α` | `0,2,0,1` | Path 2 or path 3 is intact |
| `β` | `0,1,0,2` | Path 1 or path 4 is intact |
| `1/3 + β` | `A,1,B,0` | Set `A = 0` on mass `g₁` and `B = 0` on mass `g₄` |
| `1/3 + α` | `A,0,B,1` | Set `A = 0` on mass `g₂` and `B = 0` on mass `g₃` |

Use one for all other entries of `A,B`. The two omission sets in a row of the table can overlap.
Each side has mean `2/3`. For side `12` the mean is `2/3+α+β−g₁−g₂`.
For side `23` it is `1−p+2α+2β+1/3`.
Rotation by two positions gives the other sides.

At port 1 the even mass is `β+g₁+(1/3+α−g₂) = 1/3+2g₁`.
The zero arm mass is `g₁`. The same calculation applies to the other three ports.
The positive even arm mass at each port is `1/3+g_i`.

For the row of mass `α`, divide this mass between the two available sets of intact paths.
Reserve one intact path on each subevent. The other port needs only a positive even arm.
The available positive even mass at each port exceeds `α` since `α ≤ t/2 ≤ 1/6`.
Make the same choice for `β` on the other two ports.
Fill all other positive even places with the remaining intact paths and path segments.

These allocations specify one state in each piece at this end.
The other path in its pair is odd and intact. Thus these choices keep the joint law of the pair.
The two odd paths connect across the square.
When a doubled side forms a separate pair of ports, the reserved intact path connects it to a piece.
All other segments at the square meet the connection between the pieces.

### Alternating order

On mass `1−p` use the two pairs of opposite square sides with equal probabilities.
On odd passage the two even paths are adjacent.
Use a nonnegative table `h_ij` for `i` in `{1,3}` and `j` in `{2,4}`.
Give it row sums `g_i` and column sums `g_j`. These have equal total `t/2`.

For each pair `i,j` use these two choices.

* On mass `h_ij` use only the side between the odd ports. The even arms vanish.
* On mass `1/6 + h_ij` use all three other sides. The even arms are positive.

Thus each path has zero arm mass `g_i` and positive even arm mass `1/3+g_i`, as required.
Each square side has mean `(1−p)/2 + 3/6 + t/2 = 2/3`.
The row with three sides connects all ports. With one side, each zero arm path is intact away from the square.

### Assembly along the chain

Use the same passage parity in all pieces.
On each link the square table has the correct marginal law at each of its two ends.
These tables and the joint laws in the pieces form a path of distributions.

Start with the first piece. Draw the square table conditional on the known end state.
Draw the next piece conditional on its newly specified end state. Continue in order.
This keeps the full law of each piece. The two ends of a piece can be dependent.

Use one copy of each exterior step on odd passage and two on even passage.
In each zero row omit the first step from `u`.
The chain then attaches to `v` and the exterior connects `u` to `v`.
Keep the terminal arm adjustments of the triangle construction at the two outer ends.

## Low single frequency

Let `p < 2/3`. Put `r = (2/3−p)/2` and `d = 1−p`. Thus `Fr ≤ q ≤ d`.
Use the [low construction](TriangleTerminals.md#construction-for-low-single-frequency) in each piece.
Use the law at `2/3` with weight `3p/2` and the law at zero with weight `3r`.
There are no gaps on the internal paths.

On odd passage use the conditional square tables for `t = 0`.
Each pair has one doubled path with equal probabilities for the two choices.
On even passage the two paths of a pair are odd together or double together.
The latter event has unconditional mass `r`. Only the law at zero contributes, with probability `1/3` in that law.

### Coupling of the doubled pairs

In the even rows select one set of mass `2r`.
Put all events of a doubled pair in this set. At a square use the same event for its two incident pairs.
This is possible even when the two ends of a piece are dependent.

The law of each piece gives two events of mass `r` with an intersection of some mass `c`.
Use mass `c` of the first event for the second event.
Put mass `r−c` in the other half of the set of mass `2r`.
Use the conditional law of the piece for the two event indicators.
This gives the next event along the chain and keeps each joint law.

Reserve disjoint sets of mass `r` for the `m` adjacent squares, outside the set of mass `2r`.
These can all be zero rows. In fact `q ≥ (m+4)r`, so the set of mass `2r` and all the reserved sets can be in zero rows.
The exterior law specifies only the common replacement count. Rows with that count can be split for these choices.

### Square sides on even passage

At an adjacent square use the following distribution.

| Mass | Paths | Sides |
| ---: | --- | --- |
| `r` | All odd, reserved for this square | `12,34` |
| `r` | All double | Two copies of `23` or two copies of `41` with equal probabilities |
| `d−2r` | All odd, other rows | `23,41` |

The first row of the table breaks passage at this square.
Each other row connects the pieces. The doubled paths are intact even when the square omits the two sides at a port.
With the odd rows included, the mean on `12,34` is `p+r ≤ 2/3` for each side.
On `23,41` it is `p/2+d−r = 2/3` for each side.

At an alternating square use a uniform pair of opposite sides for four odd paths.
For four doubled paths double one uniformly chosen side. All choices connect across the square.
The mean on each side is `3p/4+d/2 ≤ 2/3`.

### Gaps at the exterior

The other zero rows have mass `q−mr ≥ (a+b+2)r`.
Use disjoint mass `r` for a gap at each exterior step and each outer terminal arm.
Put the excess gaps on the first step from `u`.
The [terminal triangle construction](TriangleTerminals.md#assembly) gives the required side means.

Each zero row now has one break in passage.
All cities attach to one end or the other, and the exterior connects those ends.
All positive rows connect through the chain.
Degrees are even by construction. This proves (2).
As for [triangle regions](TriangleTerminals.md#assembly), a convex combination of rational laws gives the assertion for real probabilities.

## Sharp examples and compression

For a simple example use two copies of the complete graph on four vertices.
In each copy remove one edge and use its ends as terminals. Identify two terminals, one from each copy.
The closure of the resulting graph is simple and three-edge-connected.

Each copy before identification is a complete graph with one missing edge.
A cut that splits one copy costs `≥ 2` there. Equality implies separation of its terminals.
If the other copy is constant, the closure edge then crosses too.

Give each path at the square length four. Give the other paths length one.
All ordinary pair bounds allow `p = 1`.
The sharp value with adjacent pairs is `26/27`. With alternating pairs it is one.
Thus the triangle formula alone fails, and the order of the square ports matters.

### At most three fractional cycles

The pair `F,P` gives the full exterior test. Use one of these replacements.

* If `P = 1`, use a single path of length `F` by the [path test](TriangleTerminals.md#consequences).
* If an ordinary pair gives the minimum, join two triangles with the two path lengths of that pair.
  Give the exterior paths lengths `1,F−3`.
* If an adjacent square gives the minimum, keep that square and its four path lengths.
  Use a single triangle for the other ends of each pair. Give the exterior paths lengths `1,F−4`.
  Here `F ≥ 5`. The two end pieces are the permitted parallel pairs.

These graphs have the same inequalities (2).
The [distinction by one other exterior edge](TriangleTerminals.md#why-the-two-numbers-matter) shows necessity of the two numbers.

**Sharpness in this class.** One adjacent square with all four lengths eight gives `P = 2/3 + 8/51`.
No region of triangles has this value. Otherwise there would be positive integers with

```text
1/A + 1/B = 4/17,         (4A−17)(4B−17) = 289.
```

Each factor is positive by the first equality. Each is three modulo four.
But the only positive divisors of `289` are `1,17,289`, all one modulo four.
Thus three fractional cycles can be necessary among these replacements.

The [shared path theorem](SquareRuns.md#no-fixed-number-of-squares) gives the limit of this compression.
It permits parallel pairs as internal pieces. A square inside a piece without this division at its ports needs a different argument.
