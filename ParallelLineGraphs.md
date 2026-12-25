# Parallel edges and the order of the ports

[Strict bound for cubic line graphs](CubicLineGraphs.md) · [Limit on one law for all orders](#why-the-order-can-matter)

This written proof completes the [row theorem](CubicLineGraphs.md#the-cut-and-the-row) for multigraphs.
Specify the port orders and the protected label `r`.
The caps at `r` must have a uniform odd pair and no doubles. At other labels the split probability must be `2/3`.
Each cap has mean use at most `2/3`.

## A pair with two exits

Take parallel edges `p,s` at vertices `u,v`. The exit labels are `c` at `u` and `d` at `v`.
Write the caps in their two triangles as

```text
xᵤ = ps,   yᵤ = pc,   zᵤ = sc
xᵥ = ps,   yᵥ = pd,   zᵥ = sd.
```

At `p` the three possible pairs of ports have these names. The two sets in a row are the two path ends.

| Name | First end | Second end |
| --- | --- | --- |
| T | `xᵤ,yᵤ` | `xᵥ,yᵥ` |
| P | `xᵤ,xᵥ` | `yᵤ,yᵥ` |
| X | `xᵤ,yᵥ` | `xᵥ,yᵤ` |

Replace `y` by `z` at `s`. Each label can have its own pairing.

### Marked exits

The exits are marked together with probability `1/3`.
In this event the bits at `u,v` are fair, with probability `q` of equality.
At each tail use `y,z` there. With two heads use `xᵤ,xᵥ`.
With one head also use one `x`. Use the one at the head with probability `θ` and the other with probability `1 − θ`.

A list of caps gives the edges of multiplicity one.

These choices connect `p,s` and all tail exits. Use one of the two available caps at each head exit for a double if necessary.
A specified head has probability `1/6` before a tree decision. A uniform choice of its cap costs at most `1/12` for each cap in double probability.

### Unmarked exits

With the other probability `2/3` use one of these mixtures with weights `w₁,w₂,w₃`.
Select among the nonempty columns of each mixture with equal probabilities. Each choice connects the exits by a path.

| Mixture | First | Second | Third | Fourth |
| --- | --- | --- | --- | --- |
| 1 | `yᵤ,xᵥ,zᵥ` | `zᵤ,xᵤ,yᵥ` | | |
| 2 | `zᵤ,xᵥ,yᵥ` | `yᵤ,xᵤ,zᵥ` | | |
| 3 | `yᵤ,yᵥ` | `zᵤ,zᵥ` | `yᵤ,yᵥ,xᵤ,xᵥ` | `zᵤ,zᵥ,xᵤ,xᵥ` |

In the first two columns of mixture 3, attach the isolated label by a double on a uniform `x`.
Each `x` receives this double with probability `w₃/6`. The choices below have `w₃ ≤ 1/2`.
In each mixture the choices at each exit are fair. Use randomness independent of the exterior.

Each cap has probability `1/2` of a single use in each mixture and with marked exits.
Thus the mean use bound holds.

### The probabilities for each order

The probability that `p` does **not** split, multiplied by three, follows from the tables.

```text
T    (1 − q)(1 − θ) + 2w₂ + w₃
P    q + 2w₃
X    (1 − q)θ + 2w₁ + w₃
```

Exchange `w₁,w₂` at `s`. Use these parameters. Each required expression then equals one.

| Pairings at `p,s` | `θ` | `w₁` | `w₂` | `w₃` |
| --- | ---: | ---: | ---: | ---: |
| One or two P | 1 if T occurs, else 0 | `(1+q)/4` | `(1+q)/4` | `(1−q)/2` |
| T,T | 1 | `1/2` | `1/2` | 0 |
| X,X | 0 | `1/2` | `1/2` | 0 |
| T,X | `1/2` | `(3−q)/4` | `(1+q)/4` | 0 |
| X,T | `1/2` | `(1+q)/4` | `(3−q)/4` | 0 |

If `q = 1` the choices give a uniform pair at each of `p,s`.
The two equal bit patterns give the two pairs of type P. The first two mixtures give the four other pairs.
There is no double on an `x`.

## Chains of parallel pairs

Unless there are only two vertices, the parallel pairs are vertex-disjoint.
Their exit edges form chains through the pairs or a ring of pairs.
In a chain a **link** connects two pairs or connects a pair to the exterior.

Replace each maximal chain by a virtual edge `e = ab`.
The end vertices differ since a return to the same vertex would give a bridge.
The smaller graph is cubic and bridgeless. No two real edges have the same ends.
Use the [induction with virtual edges](CubicLineGraphs.md#the-induction-at-cuts-of-size-two).

For a root on a real edge of this smaller graph, keep that root.
For a root in a chain, select its virtual edge as the root, with the parameter specified below.
Expand each chain with the same mark status on all links as on `e`.

* Without a mark, use independent choices from the unmarked table at the pairs.
  This replaces the passage through `e` by a connected passage through all the pairs.
* With a mark, use opposite bits on the two ends of each link.
  Keep the exterior bits at `a,b`. Give internal links independent fair orientations except where specified below.
  For each pair use its probability `q` of equal bits given the mark.
  Select links for the tree as below. At a selected link, double one cap at its head.
  This joins the pieces at its two ends since the tail attaches to the link.

For a chain away from the root, select all internal links.
Select the two end links if `e` was in the tree.
If the tree omitted it, select one end link. Use an exterior tail if possible. With two exterior heads, use the charged end.

The charges at the exterior vertices do not increase. Use the [assignment of doubles](CubicLineGraphs.md#how-to-assign-doubles) at each such vertex.
Each link has a uniform odd pair. When unmarked its two choices come from independent samples, and when marked its tail is fair.

### A root in a chain

For a chain of one pair with a root in that pair, use root parameter one.
Use zero for all other roots in chains.

The tree omits the virtual root. With marked links, omit one link and select the others.
This attaches each piece to the connected exterior. At `a,b` the possible new charge of `1/6` and the reserved `1/12` sum to `1/4`.

* For a link root, omit that link.
  If it touches an exterior vertex, put all charges there on the side opposite the root.
  They occur only without a mark, with probability at most `1/12`.
* For a root `p` in a pair, give the two bits of that pair equal values.
  With one pair this follows from the root parameter.
  With more pairs, one adjacent link is internal. Set its bit at the pair equal to the bit from the other link.
  Its opposite end receives a fair bit. Use the resulting equality probability at each other pair.
  Omit one of the two adjacent links with equal probabilities, independently of the bits.
  Each vertex of the root pair receives a charge with probability `1/12`. Put the charge to `z`, away from `p`.
  For root `s` exchange `y,z`.

These rules keep all four caps at the root free of doubles.

### A ring of pairs

Mark all links with probability `1/3` and no links with probability `2/3`.
For marked links use independent fair opposite bits on the links.
For a link root omit that link. For a pair root use the preceding rule.
One adjacent link supplies the equal bit.

This includes a ring of two pairs. The other links connect the ring.
With unmarked links the independent passages connect the ring. The same probability calculations apply.

## Three parallel edges

Here `G` is a triangle with two copies of each side. Label its vertices `1,2,3` with root `1`.
Write `aᵢ,bᵢ` for the sides opposite `i`.
At `2` or `3` a pairing puts parallel sides together or pairs them across.
For a cross pairing at `2`, put the names `a₁,a₃` together. Use `a₁,a₂` at `3`.

Use these rows with total probability `1/3`.
Select `i = 2` or `3` with equal probabilities. Use `aᵢ,bᵢ`.
With equal probabilities add `a₁,b₁` or two copies of a uniform member of `a₁,b₁`.

Each side at the root has mean use `1/6` from these rows. The other sides have mean use `1/3` each.
At each nonroot label the split mass is zero for a parallel pairing and `1/6` for a cross pairing.

With probability `2/3` use a triangle. Use independent fair choices of copies on sides 2 and 3.
If they agree, select the other copy index on side 1. If they differ, select a fair index there.

Each side has additional mean use `1/3`. Each cross pairing at a nonroot label splits with conditional probability `3/4`.
Each parallel pairing there splits with conditional probability one.
The root has the six pairs with probability `1/6` each and no double. This proves the statement in all cases.

## Why the order can matter

A single law can fail for simultaneous port orders. Use a ring of an odd number of parallel pairs, three or more.
Assume a split probability of `2/3` or more at each label for each of its three pairings.
An even set of four incidences splits for at most two pairings. Equality requires two odd incidences in each row.
Each pairing thus fails with probability `1/3`.

Mark a label if its two odd incidences belong to one triangle.
Each triangle has one or three marked labels. The number of unmarked labels is even by the degree sum in the triangle.
The mean number of marks is one. Thus each triangle has one mark in each row.

The marks form a perfect matching. Each triangle uses the two sides at its mark or the opposite side.
The bits at a mark must be opposite.

At a parallel pair, its two exits are marked together or unmarked together.
The pairing P at `p` always splits with unmarked exits. In fact the mark then lies in the parallel pair.
With marked exits, P fails if and only if the two vertex bits are equal.
The demand of `1/3` failures uses the full probability of marked exits. Thus the bits must agree there.

In a ring all links are marked together with probability `1/3`.
The bits must then agree across each parallel pair and differ across each link.
This contradicts the odd size of the ring. The obstruction uses simultaneous orders.
The [strict tour bound](CubicLineGraphs.md) holds for each specified order.
