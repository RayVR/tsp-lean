# Shared paths in a chain of squares

[Separated squares](SquareTerminals.md) · [Triangle pieces](TriangleTerminals.md) · [Rank](SquareRunRank.lean) · [Allocation](SquareRunAllocation.lean) · [Gap](SquareRunThreshold.lean)

**A path between two squares has one budget.** At length four the test at each square allows single passage with probability `26/27`.
For two adjacent squares with a shared pair of paths, the sharp probability is `20/21`.
A test on each consecutive interval gives the exact answer for chains of arbitrary length.

Two numbers describe the effect on the exterior.
But no fixed number of squares suffices for an exact replacement by a different chain.
This holds even with arbitrary triangle pieces and positive integer path lengths.

These are written theorems. Lean verifies the rank bound on a row, the allocation by intervals and the arithmetic gap at a tight interval.

## The two numbers

Use the [chain and exterior](SquareTerminals.md#the-input).
Remove the restriction on internal pieces. Allow a piece with only two terminals and two parallel edges.

Each piece has a three-edge-connected closure. Each edge gives a path of positive integer length.
A junction has a square. All other vertices have triangles.
The two exterior paths have lengths `a,b ≥ 1`.

A square has *adjacent order* if the ports from the left are consecutive. The other order is *alternating*.
At adjacent order number the ports cyclically with `1,2` on the left.
A *run* is a sequence of consecutive squares of adjacent order. Between successive squares there are only two parallel paths.
A single square of adjacent order also gives a run.

Use a replacement edge with counts `0,1,2` in connected even spanning exterior rows.
Write `p` for the probability of one and `q` for that of zero.
In an extension, one means odd passage. Two means even passage with a connection through the region.
Zero means no connection.

Keep all other exterior counts in each row.
The mean limits are `4/3` for each path step and `2/3` for each cycle side.

Put `F = a+b+2` plus the number of squares of adjacent order.
For high passage put `t = p−2/3` and `T = 3t/2`.
Calculate the largest `T` in `[0,1/2]` that passes the two tests below.

1. For each two-edge cut in a piece, order the lengths of its two paths as `A ≤ B`.
   Require `T ≤ 1/A + 1/B`.
2. For each run of `m ≥ 1` squares, list its `m+1` pairs of incident paths from left to right.
   Include the two outer pairs. Count each shared pair one time. The test is

```text
∑ f(A,B,T) ≥ mT,        f(A,B,T) = min(2−AT, 1+B/A−BT).             (1)
```

Apply (1) to **all** intervals of a maximal run. A longer interval can give a stronger inequality.
Each function in (1) is nonincreasing. The first test is equivalent to nonnegative capacity for each pair.
Put `P = 2/3 + 2T/3` at the largest allowed value.

**Theorem.** An extension exists if and only if

```text
p ≤ P,                  2q ≥ F(2/3−p).                              (2)
```

The result holds for finite probability laws. Rational laws have rational extensions.
The number of rows can change. The [exterior with one more edge](TriangleTerminals.md#why-the-two-numbers-matter) distinguishes a change in one or two numbers.

## Capacity of a pair

Let `d_e` be the probability of even parity on a path of length `L_e`.
At a triangle use the three arms from the [triangle proof](TriangleTerminals.md#necessary-frequencies).
At a square the arm count at a port is the sum of its incident side counts.
An arm has mean at most `4/3` and the same parity as its path.

A gap is a zero count. Two gaps on one path with its two arms would isolate cities.
Thus `d_e ≤ 1/3 + 2/(3L_e)`.

A two-edge cut in a piece puts its terminals on different sides. For the two paths `e,h` on this cut, `d_e+d_h ≥ p`.
These inequalities give the first test.
The [series argument](SquareTerminals.md#necessity) gives the second inequality of (2).
It applies to parallel paths. Two consecutive square cuts enclose their ports, even for unit lengths.

For `t ≥ 0`, choose numbers for each pair with

```text
g_e + g_h = t/2,       0 ≤ g_e ≤ 1/(3L_e),       u_e = 1/3 − L_e g_e.
```

Use the same rule for `h`. The first test allows this choice.
In the construction, `u_e` is the mass on which the path is even and has positive counts on all steps and the two arms.
To maximize `U = u_e + u_h`, put as much of `t/2` as possible on the shorter path.
The shorter path then has `3g = min(T,1/A)`. Thus `3U = f(A,B,T)`.

## Necessity on an interval

Fix `m` squares in a run. Count all `2(m+1)` paths of its incident pairs.
For the two outer pairs include the arm at the end away from the interval.
This can be a square arm.
For each other pair count only the path steps.

In one row let `O` indicate odd passage. Let `D_e` indicate even parity on path `e`.
At each square put `X = s₁₂+s₃₄` and `Y = s₂₃+s₄₁` in terms of its side counts.
Let `R` be the sum of the counted steps and outer arms plus `∑(2X+Y)`.
Use the reference sum

```text
E = ∑outer (L_e + 3/2 + (L_e−1/2) D_e)
  + ∑inner (L_e + 1   + (L_e−1) D_e).
```

**Row inequality.** Each connected row satisfies `R ≥ E + 2m O`.

For even passage, `2X+Y` is never less than half the sum of the four arm counts.
An odd path has positive counts at all positions.
On an even path there is at most one gap. Each positive count is two or more.
These bounds give `E` path by path.

For odd passage each pair has one even path.
Let `B` count gaps on the counted steps and outer arms of these paths.
Without gaps an outer pair contributes `∑(L_e+1)(1+D_e)` or more.
For an inner pair the lower bound is `∑L_e(1+D_e)`.
The sum of these bounds is `E+2−m`. Each gap costs at most two units of this bound.

Remove the square sides of the interval. Identify the exterior and the odd paths with one vertex.
Include the ends beyond the outer arms in that vertex.

There are `m−1+B` or more other components.
Each internal even path gives one. A step gap splits it into two.
A gap on an outer even path or its outer arm leaves a component at the square.

At a square, `Y` is odd. The gain in rank from its sides is at most `(2X+Y−1)/2`.

* At price one, the single side joins odd ports.
* At price three with `X = 1`, at most one even port has a positive arm.
  At price three with `X = 0`, at most one side joins the two even ports.
* At price five or more, the two even ports give a rank increase of at most two.

The [rank lemma](SquareRunRank.lean) proves this sum bound from connectivity on the component labels.
Thus the price is `≥ m+2(m−1+B)`. Addition gives the row inequality.

Take means. The bound on the mean of `R` is `(4/3)∑ L_e + 16/3 + 4m`.
Substitution of `p = 2/3+t` gives

```text
∑outer (L_e−1/2)(d_e−1/3) + ∑inner (L_e−1)(d_e−1/3)
    ≤ 4(m+1)/3 − 2mt.                                                (3)
```

If all `d_e ≥ 1/3`, first choose `2g_e ≤ d_e−1/3` on each pair.
The pair sum and the gap bound permit this.
Replace each difference by `2g_e` in (3).
The left side becomes `4(m+1)/3 − 2∑ U − mt`. Thus `∑ U ≥ mt/2`.
Maximization of each `U` gives (1).

If `d_e < 1/3`, give its partner all of `t/2`.
This is possible since the partner has even mass more than `1/3+t`.
Then `U ≥ 1/3 ≥ t` for this pair. This capacity covers the two incident squares, or one at an end.
Remove those squares and apply the argument to the shorter intervals. This proves (1) by induction.

## High passage

Use the capacity maximum on each pair. Each square of adjacent order needs `t/2` from its two pairs.
The [allocation theorem](SquareRunAllocation.lean) proves that (1) is sufficient. Use capacities `U` and demands `t/2`.
From left to right use the remaining capacity on the left first.
A shortage would give an interval with too little capacity.

Split the allocations of each pair between its paths. Do not count the same intact mass two times.

Use the [laws in the pieces](SquareTerminals.md#construction-in-the-pieces) with the same passage parity.
In a piece with nonterminals keep the joint law of its two ends.

For two parallel paths between squares use this law.
On even passage the two paths are odd. On odd passage one is even.
The even event for path `e` has mass `1/3+2g_e` in the full law.
The two masses add to `p`. On this event use disjoint states.

| State of the even path | Mass |
| --- | ---: |
| Gap at the left arm | `g_e` |
| Gap at the right arm | `g_e` |
| Gap on a step | `L_e g_e`, equal mass per step |
| Intact and reserved by the left square | Its allocation on this path |
| Intact and reserved by the right square | Its allocation on this path |
| Intact and free | Remainder of `u_e` |

The positive step counts are two on an even path and one on an odd path.
Each step has mean `4/3`. The state at each end has the [required marginal law](SquareTerminals.md#high-single-frequency).
For an outer pair in a larger piece, mark the reserved mass within its intact event.

Use the [adjacent table](SquareTerminals.md#adjacent-order).
For `α` use the reservations by this square on paths 2 and 3. For `β` use those on paths 1 and 4.
In each row with a doubled side, assign one reservation on that side.
At the other port use a positive arm with no reservation by this square.
This can include a reservation by the far square.

This assignment fits. For example port 1 has positive even mass `1/3+g₁`.
Its doubled side needs mass `β ≤ 1/6`, including all reservations by this square on path 1.

Fill the other positions by the remaining positive states. Put the zero arms as in the table.
The other three ports obey the same rule. Use the [alternating table](SquareTerminals.md#alternating-order) without reservations.
The step and arm states, with the reservations, agree on each shared pair.

Condition in order along the chain as in the [assembly](SquareTerminals.md#assembly-along-the-chain).
This keeps each joint law. The even passage rows have two odd paths at each pair and connect across each square.
On odd passage the odd paths connect through all squares. Each larger piece connects its interior by the deletion lemma.
Only a doubled side between even ports can need a connection.

Follow its reserved path. It is intact and the far arm is positive.
If a second doubled side occurs there, its reservation must use the next path.
The direction stays fixed. The finite route ends at an interior piece, an end triangle or a side connected to the odd paths.

Each segment at a gap also has a positive arm at the opposite end of the segment.
This proves connectivity. Use the same exterior steps and terminal arms as in the assembly.

## Low passage

For `p < 2/3` put `r = (2/3−p)/2` and `d = 1−p`.
Use the [low law](SquareTerminals.md#low-single-frequency) in each piece.
On odd passage use the tables at `t = 0`.
On even passage the two paths of an incident pair are odd together or doubled together.
The latter event has unconditional mass `r`. Internal paths have no gap.

Use the [same set of mass 2r](SquareTerminals.md#coupling-of-the-doubled-pairs) for the events of doubled pairs.
A direct parallel pair uses the same event at its two ends.
Put all breaks at squares on disjoint sets of mass `r` in the zero rows apart from the events of doubled pairs.
This fits since `q ≥ Fr` and `F` is the number of these squares plus four or more.

**Use one copy of each side when all four paths are doubled.**
This connects the two paths even when the next piece is a parallel pair.
Use these choices on the other even rows.

* At adjacent order use `12,34` on the break event and `23,41` elsewhere.
* At alternating order choose a uniform pair of opposite sides.

At adjacent order each inner side has mean `p+2r = 2/3`.
Each cross side has mean `p/2+d−r = 2/3`.
At alternating order each side has mean `3p/4+(d−r)/2+r = 2/3`.

Put the remaining breaks on exterior steps or terminal arms as in the [gap construction](SquareTerminals.md#gaps-at-the-exterior).
They can coincide with the events of doubled pairs.
Without a break the two paths continue across each square or all four ports connect.
With one break all pieces connect to an exterior end. Thus (2) suffices.

## No fixed number of squares

**Sharp gap.** For `M ≥ 2` the smallest possible maximum `T` strictly above `2/5` among chains with at most `M` squares of adjacent order is

```text
2/5 + 1/(60(10M+1)).                                                 (4)
```

At equality one run must contain all `M` squares of adjacent order.

**Lower bound.** The cap `1/2` is larger than (4).
If the maximum is below `1/2`, one or more inequalities are tight. Include an ordinary tight pair as an interval with `m = 0`.

For `T < 1/2` a pair with `A ≤ 2` has capacity `2−AT > 2T`.
It covers its neighbors with strict slack. The remaining intervals meet their own inequalities.
Thus a tight interval has no such pair.

For `T > 2/5` the pair bound now forces `A = 3` or `A = 4`.
For `A = 4` it gives `4 ≤ B ≤ 6`.
The capacity on each pair is `1+B/A−BT`.
Let `s` and `w` sum the lengths `B` in the two groups in this order.
With `D = m+s+w`, equality in (1) gives

```text
60(T−2/5)D = 36m+60−4s−9w = C,          4D = 40m+60−C−5w.
```

Here `C` is a positive integer. If `C ≥ 2`, then `D ≤ 10M+15 < C(10M+1)`.

If `C = 1`, then `w ≡ 3` modulo four.
A sum of terms in `{4,5,6}` with this residue is eleven or more.
Thus `D ≤ 10m+1 ≤ 10M+1`.
This proves the lower bound and the equality restriction. Lean verifies the [arithmetic for a tight interval](SquareRunThreshold.lean).

**Attainment.** Use `M` consecutive squares of adjacent order with a triangle at each end.
Use the pairs in this order.

```text
(4,5), (3,8), M−2 copies of (3,9), (4,6).
```

At `T = 2/5` the values of `60(f−T)` are `−9,4,0,−18` for these four types.
The slack in (1), multiplied by 60, is `24` plus the sum of these values.
The full interval has slack one in these units. Each proper interval has six or more, since it omits an end.

The unscaled slack of the full interval decreases with slope `−(10M+1)`.
No shorter interval loses more. This includes the individual pair constraints.
Thus (4) is attained. The exterior distinction in (2) excludes each exact replacement with fewer squares of adjacent order.

## Examples

For `k` consecutive squares of adjacent order with all incident lengths `L` the full interval gives the strongest test.

```text
P = min(1, 2/3 + 4(k+1)/(3((k+1)L+k))).
```

For `k = 2` and `L = 4` this is `20/21`.
With pairs `(4,4),(3,3),(4,4)` the two square tests allow `p = 1`.
The full interval gives `P = 38/39`.

With `L = 4` and `k = 48M+4` the maximum `T` equals (4).
The construction at equality has the same `P`. Increase one exterior length to match `F`.
Thus for this infinite family the minimum number of squares of adjacent order in an equivalent chain is exactly `M`.

This lower bound concerns equality of the exterior tests. A replacement sufficient for one direction of a tour proof can have a smaller `P`.
