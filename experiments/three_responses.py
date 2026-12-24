"""Check that three different interior rows can each minimize a six-port price."""

from itertools import combinations, product

import networkx as nx

# Block edges have row-major order. At each star the first two internal
# edges form the marked pair. The fourth edge goes to another block.
INSIDE = tuple((i, 3 + j) for i, j in product(range(3), repeat=2))
ROOT = 9
PORTS = (0, 0, 0, 0, 1, 1)
SCALES = (57, 7, 25, 45, 13, 30)
PRICES = (11, 2, 11, 12, 8, 12, 4, 9, 12)
EXTERIORS = (
    ((0, 1, 1, 1, 0, 1, 1, 1, 0), {(6, 10), (11, 14), (14, 15)}),
    ((1, 0, 1, 0, 1, 1, 1, 1, 0), {(6, 10), (11, 14), (14, 16)}),
    ((0, 1, 1, 1, 0, 1, 1, 1, 0), {(11, 14)}),
)


def minimum(last, repairs):
    """Test all internal colorings and repairs against one fixed exterior."""
    colors = {}
    for offset, mask in ((6, (0, 1, 1, 0, 0, 1, 0, 1, 0)), (12, last)):
        colors.update({(i + offset, j + offset): b for (i, j), b in zip(INSIDE, mask, strict=True)})
    for j in range(3):
        colors[j, 15 + j] = PORTS[j]
        colors[3 + j, 6 + j] = PORTS[3 + j]
        colors[9 + j, 12 + j] = 0
    assert repairs <= colors.keys()
    assert all(min(e) >= 6 and ROOT not in e for e in repairs)
    assert all(ROOT not in e for e in colors if min(e) < 6)
    assert all(c == 0 for e, c in colors.items() if ROOT in e)
    assert all(sum(c for e, c in colors.items() if v in e) % 2 == 0 for v in range(6, 18))
    assert all(sum(v in e for e in (*colors, *INSIDE)) == 4 for v in range(18))
    base = []
    for bit in range(2):
        g = nx.Graph()
        g.add_nodes_from(set(range(18)) - {ROOT})
        g.add_edges_from(e for e, c in colors.items() if c == bit and ROOT not in e)
        g.add_edges_from(repairs)
        base.append(g)
    best, winners = None, set()
    for mask in product(range(2), repeat=9):
        stars = [[b for e, b in zip(INSIDE, mask, strict=True) if v in e] for v in range(6)]
        if any((sum(stars[v]) + PORTS[v]) % 2 for v in range(6)):
            continue
        price = sum(t * (2 if x == y else -1) for t, (x, y, _) in zip(SCALES, stars, strict=True))
        for fix in product(range(2), repeat=9):
            total = price + 6 * sum(w * b for w, b in zip(PRICES, fix, strict=True))
            if best is not None and total > best:
                continue
            for bit, fixed in enumerate(base):
                g = fixed.copy()
                g.add_edges_from(e for e, c, f in zip(INSIDE, mask, fix, strict=True) if c == bit or f)
                if not nx.is_connected(g):
                    break
            else:
                if total != best:
                    winners.clear()
                winners.add((mask, fix))
                best = total
    return best, winners


if __name__ == "__main__":
    assert min(SCALES) > 0 and min(PRICES) >= 0
    costs, choices = zip(*(minimum(*e) for e in EXTERIORS), strict=True)
    assert costs == (-30, -21, -9) and all(len(rows) == 1 for rows in choices)
    assert all(a.isdisjoint(b) for a, b in combinations(choices, 2))
    print("Minimum charges", costs)
    print("Numbers of minimizers", tuple(map(len, choices)))
