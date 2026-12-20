"""Check two-factor and even-subgraph prices on a bipartite ring."""

from collections import Counter
from fractions import Fraction
from itertools import pairwise, product

import networkx as nx
import numpy as np
from complementary import check_column, check_graph
from quartic_prices import components, price_oracle
from scipy.optimize import linprog


def ring():
    """Index the two squares, the gate edges and the double paths in each cell."""
    edges = []
    classes = []
    for k in range(3):
        b = 16 * k
        for t in (0, 4):
            a = b + t
            edges.extend(
                ((a, a + 1), (a, a + 2), (a + 1, a + 3), (a + 2, a + 3), (a + 2, a + 3))
            )
            classes.extend((0, 1, 1, 2, 2))
        for s in range(2):
            edges.append((b + 6 + s, (b + 18 + s) % 48))
            classes.append(3)
        for s in range(2):
            path = [b + s, *range(b + 8 + 4 * s, b + 12 + 4 * s), b + 4 + s]
            for edge in pairwise(path):
                edges.extend((edge, edge))
                classes.extend((4, 4))
    check_graph(edges)
    assert nx.is_bipartite(nx.Graph(edges))
    return edges, np.array(classes)


def patterns(two):
    """List reduced color masks up to color exchange."""
    # Gate pairs have the same parity. Set the first bit of gate zero to blue.
    for g in [0, 1]:
        for h1, h2 in product(range(2), repeat=2):
            h = [0, h1, h2]
            options = []
            for k in range(3):
                choices = []
                for bit, c, d in product(range(2), repeat=3):
                    rails = [bit, bit ^ g]
                    blocks = []
                    for side, mid in enumerate((c, d)):
                        u, v = (mid ^ p for p in rails)
                        left = h[(k + side) % 3]
                        candidates = []
                        for copies in range(3):
                            x = left + u + copies
                            y = (left ^ g) + v + copies
                            valid = x == y == 2 if two else x % 2 == y % 2 == 0
                            if valid:
                                candidates.append(
                                    [mid, u, v, int(copies > 0), int(copies == 2)]
                                )
                        blocks.append(candidates)
                    for start, end in product(*blocks):
                        mask = start + end + [h[(k + 1) % 3], h[(k + 1) % 3] ^ g]
                        for s, p in enumerate(rails):
                            if p:
                                mask += [0, 1] * 5
                            elif two:
                                val = 2 - start[0] - start[1 + s]
                                if val != 2 - end[0] - end[1 + s] or val not in (0, 2):
                                    break
                                mask += [
                                    val // 2,
                                    val // 2,
                                    1 - val // 2,
                                    1 - val // 2,
                                ] * 2 + [val // 2, val // 2]
                            else:
                                # Each connected color covers four or five segments.
                                # Equal prices permit the same order for each unsplit path.
                                mask += [0, 0] + [1, 1] * 4
                        if len(mask) == 32:
                            choices.append(mask)
                options.append(choices)
            for a, b, c in product(*options):
                yield a + b + c


# Each word gives the red mask of a cell, with bit zero first.
# The last tuple in each row lists the edge indices of the repair.
PAIRS = [
    (4, (0xAA8CC96B,) * 3, (0, 12, 14, 16, 18, 32, 44, 46, 48, 50, 64, 76, 78, 80, 82)),
    (4, (0xAA8CC96B,) * 3, (1, 12, 14, 16, 18, 33, 44, 46, 48, 50, 65, 76, 78, 80, 82)),
    (3, (0xAAAAA1CE, 0xAAAAA1CE, 0xAAAAA32E), (1, 6, 10, 33, 38, 42, 74)),
]
GENERAL = [
    (30, (0xAAAAA1CE, 0xAAAAACCE, 0xAAAAA329), (1, 6, 10, 33, 38, 65, 70)),
    (35, (0xAABFC96B,) * 3, (0, 5, 14, 16, 18, 32, 37, 46, 48, 50, 64, 69, 78, 80, 82)),
    (
        119,
        (0xAABFC964, 0xAABFC58B, 0xAABFC96C),
        (3, 12, 14, 16, 18, 20, 44, 46, 48, 50, 52, 76, 78, 80, 82, 84),
    ),
    (
        60,
        (0xAAAAA021, 0xAAAAA02E, 0xAAAAA02E),
        (1, 3, 6, 8, 10, 33, 38, 40, 42, 72, 74),
    ),
]


def order(k, reflect, side, copy, shift):
    """Permute the cells, the sides, the parallel copies and the path segments."""
    for i in range(3):
        base = 32 * ((k - i if reflect else k + i) % 3)
        for t in range(2):
            start = base + 5 * (t ^ reflect)
            yield start
            for x in (0, 1):
                yield start + 1 + (x ^ side)
            for x in (0, 1):
                yield start + 3 + (x ^ copy)
        for x in range(2):
            yield (base - 32 * reflect) % 96 + 10 + (x ^ side)
        for rail in range(2):
            for seg in range(5):
                pos = (shift + (4 - seg if reflect else seg)) % 5
                for x in (0, 1):
                    yield base + 12 + 10 * (rail ^ side) + 2 * pos + (x ^ copy)


def law(edges, two, metric):
    """Check each outcome and the exact mean for each individual edge."""
    use = np.zeros(96, dtype=np.int64)
    total = 0
    pool = []
    walks = set()
    for args in product(range(3), range(2), range(2), range(2), range(1 if two else 5)):
        perm = list(order(*args))
        assert sorted(perm) == list(range(96))
        for mass, words, H in PAIRS if two else GENERAL:
            red = {perm[i] for i in range(96) if words[i // 32] >> (i % 32) & 1}
            connectors = {perm[i] for i in H}
            check_column(edges, red, connectors)
            if two:
                assert set(Counter(v for e in red for v in edges[e]).values()) == {2}
                assert len(red) == 48
                blue = set(range(96)) - red
                walks.add(
                    tuple(
                        sum(metric[e] for e in color)
                        + 2 * sum(metric[e] for e in connectors - color)
                        for color in (red, blue)
                    )
                )
            row = np.zeros(96, dtype=np.int64)
            row[list(connectors)] = 1
            use += mass * row
            total += mass
            pool.append(row)
    if two:
        assert (1512, 1946) in walks
        assert min(a + b for a, b in walks) == 2 * 1729
    mean = Fraction(int(max(use)), total)
    print("Law", len(pool), mean, Counter(map(int, use)), total)
    return np.array(pool).T, mean


def metric_test(edges, types):
    """Check all triangles and a decomposition of twice the cost into tight cuts."""
    group = np.zeros(48, dtype=np.int64)
    coord = np.zeros(48, dtype=np.int64)
    cuts = []
    tour = []
    for i in range(3):
        b = 16 * i
        gate = [b + 2, b + 3, (b - 10) % 48, (b - 9) % 48]
        cuts.append((108, gate))
        group[gate] = 3 * i
        tour.extend(gate)
        for s in range(2):
            rail = [b + s, *range(b + 8 + 4 * s, b + 12 + 4 * s), b + 4 + s]
            group[rail] = 3 * i + 1 + s
            coord[rail] = np.arange(6)
            cuts.append((63, rail))
            for j in range(1, 6):
                cuts.extend([(9, rail[:j]), (9, rail[j:])])
            tour.extend(rail)
    d = np.where(group[:, None] == group, abs(coord[:, None] - coord), 12)
    c = 9 * d + (1 - np.eye(48, dtype=np.int64))
    assert np.array_equal(c, c.T)
    assert (c.diagonal() == 0).all() and (c[~np.eye(48, dtype=bool)] > 0).all()
    for row in c:
        assert (c <= row[:, None] + row).all()
    assert np.array_equal(
        c[tuple(np.array(edges).T)], np.array([109, 109, 1, 1, 10])[types]
    )
    twice = np.zeros_like(c)
    for mult, shore in cuts + [(1, [i]) for i in range(48)]:
        q = np.isin(np.arange(48), shore)
        assert sum(q[u] != q[v] for u, v in edges) == 4
        twice += mult * (q[:, None] != q)
    assert np.array_equal(twice, 2 * c)
    assert sorted(tour) == list(range(48))
    assert sum(c[x, y] for x, y in pairwise(tour + [tour[0]])) == 1290
    assert sum(c[x, y] for x, y in edges) == 2 * 1290
    print("metric and optimum", 1290, "cuts", len(cuts) + 48)


def widths(edges):
    """Count cuts through width ten, up to exchange of the two sides."""
    words = np.arange(1 << 16, dtype=np.uint32)
    # A transition fixes two entry bits of this cell and two of the next cell.
    d = np.zeros((4, 4, 11), dtype=np.int64)
    for end in range(4):
        bits = words | (np.uint32(end) << 18)
        deg = sum(((bits >> u) ^ (bits >> v)) & 1 for u, v in edges[:32])
        for first in range(4):
            d[first, end] = np.bincount(deg[((words >> 2) & 3) == first], minlength=11)[
                :11
            ]
    # The trace of the cube closes the ring. Higher powers of the variable cannot contribute.
    p = np.zeros_like(d)
    for i in range(11):
        for j in range(11 - i):
            p[:, :, i + j] += d[:, :, i] @ d[:, :, j]
    counts = [
        int(sum(np.trace(p[:, :, i] @ d[:, :, k - i]) for i in range(k + 1)))
        for k in range(11)
    ]
    assert counts == [2, 0, 0, 0, 348, 0, 2718, 0, 42558, 0, 306804]
    print(
        "Nontrivial cuts",
        {k: counts[k] // 2 - (48 if k == 4 else 0) for k in (4, 6, 8, 10)},
    )


def verify(edges, types, two):
    """Check a law on all copies and a price certificate for its optimality."""
    print("2-factors" if two else "Even subgraphs")
    price = np.array([12, 12, 0, 0, 1])[types]
    pool, mean = law(edges, two, 1 + 9 * price)
    n = pool.shape[1]
    lp = linprog(
        [0] * n + [1],
        A_ub=np.column_stack((pool, -np.ones(96))),
        b_ub=np.zeros(96),
        A_eq=[[1] * n + [0]],
        b_eq=[1],
    )
    assert lp.success and abs(lp.fun - float(mean)) < 1e-8
    masks = np.asarray(list(patterns(two)), dtype=np.uint8)
    assert len(masks) == len(np.unique(masks, axis=0)) == (872 if two else 46656)
    for i in range(48):
        deg = masks[:, [j for j, e in enumerate(edges) if i in e]].sum(axis=1)
        assert np.all(deg == 2 if two else deg % 2 == 0)
    labels = components(edges, masks)
    if two:
        segments = [0, 0, 1, 1, 0, 0, 1, 1, 0, 0]
        dual = np.tile([6, 6, 6, 0, 0] * 2 + [0, 0] + segments * 2, 3)
        expected = [48, 439, 24]
    else:
        dual = np.array([7, 15, 0, 15, 7])[types]
        expected = [15, 151, 105]
    for w, cost in zip((price, 1 + 9 * price, dual), expected, strict=True):
        repairs, fees = price_oracle(edges, labels, w)
        i = fees.argmin()
        assert fees[i] == cost
        red = set(np.flatnonzero(masks[i]))
        conn = set(np.flatnonzero(repairs[i]))
        check_column(edges, red, conn)
        assert sum(w[j] for j in conn) == cost
        print("Masks", len(masks), "total price", sum(w), "minimum", cost)
    assert Fraction(expected[-1], int(sum(dual))) == mean
    assert mean == (Fraction(2, 11) if two else Fraction(35, 244))


if __name__ == "__main__":
    edges, types = ring()
    assert Counter(Counter(edges).values()) == {2: 36, 1: 24}
    widths(edges)
    metric_test(edges, types)
    for two in (True, False):
        verify(edges, types, two)
