"""Check metric-independent connector distributions on three quartic graphs."""

from collections import Counter
from fractions import Fraction
from itertools import pairwise, product

import networkx as nx
import numpy as np
from scipy.optimize import linprog


def check_graph(edges):
    """Verify degree four and minimum cut four with parallel edges."""
    graph = nx.MultiGraph(edges)
    assert nx.number_of_selfloops(graph) == 0
    assert set(graph) == set(range(len(edges) // 2))
    assert set(dict(graph.degree).values()) == {4}
    simple = nx.Graph()
    for i, j in graph.edges():
        simple.add_edge(i, j, weight=graph.number_of_edges(i, j))
    assert nx.stoer_wagner(simple)[0] == 4


def all_pairs(edges):
    """Build all masks up to complement from a fundamental cycle basis."""
    n = len(edges) // 2
    tree = nx.Graph()
    tree.add_nodes_from(range(n))
    groups = nx.utils.UnionFind(tree)
    cols = []
    for i, (u, v) in enumerate(edges):
        if groups[u] != groups[v]:
            groups.union(u, v)
            tree.add_edge(u, v, index=i)
        else:
            col = np.zeros(len(edges), dtype=np.uint8)
            col[i] = 1
            for a, b in pairwise(nx.shortest_path(tree, u, v)):
                col[tree[a][b]["index"]] = 1
            cols.append(col)
    assert len(cols) == n + 1
    # The last chord is absent. Every complement pair has exactly one such member.
    digits = (np.arange(1 << n)[:, None] >> np.arange(n)) % 2
    return (digits.astype(np.uint8) @ np.array(cols[:-1])) % 2


def check_column(edges, red, repairs):
    """Check both parities and both connections in one column."""
    assert red | repairs <= set(range(len(edges)))
    for color in (red, set(range(len(edges))) - red):
        graph = nx.MultiGraph()
        graph.add_nodes_from(range(len(edges) // 2))
        graph.add_edges_from(edges[i] for i in color)
        assert all(d % 2 == 0 for _, d in graph.degree)
        graph.add_edges_from(edges[i] for i in repairs - color)
        assert nx.is_connected(graph)


def check_law(name, edges, columns, target):
    """Check a uniform law and solve the LP on its columns.

    A column contains a set of red edges and a set of connectors.
    Each connector adds one edge to the color that lacks it.
    """
    check_graph(edges)
    loads = np.zeros((len(edges), len(columns)), dtype=np.int64)
    for j, (red, repairs) in enumerate(columns):
        check_column(edges, red, repairs)
        loads[list(repairs), j] = 1
    n = len(columns)
    counts = loads.sum(axis=1)
    assert Fraction(int(max(counts)), n) == target <= Fraction(1, 6)
    result = linprog(
        [0] * n + [1],
        A_ub=np.column_stack((loads, -np.ones(len(edges)))),
        b_ub=np.zeros(len(edges)),
        A_eq=[[1] * n + [0]],
        b_eq=[1],
    )
    assert result.success
    assert abs(result.fun - float(target)) < 1e-8
    assert max(loads @ result.x[:-1]) <= float(target) + 1e-8
    assert abs(sum(result.x[:-1]) - 1) < 1e-8
    print(
        name,
        n,
        "pairs",
        "maximum",
        target,
        "edge counts",
        dict(Counter(map(int, counts))),
    )


def one_repair(edges):
    """Try every even pair up to exchange of the two colors.

    The fundamental cycles of a spanning tree give all even masks.
    The two colors cannot both be connected. Each edge can suffice as a single repair.
    """
    check_graph(edges)
    columns = {}
    for mask in all_pairs(edges):
        red = set(np.flatnonzero(mask))
        parts = [nx.utils.UnionFind(range(len(edges) // 2)) for _ in range(2)]
        for i, edge in enumerate(edges):
            parts[i in red].union(*edge)
        deficit = sum(len(list(part.to_sets())) - 1 for part in parts)
        assert deficit >= 1
        if deficit == 1:
            for i, (u, v) in enumerate(edges):
                other = parts[i not in red]
                if other[u] != other[v]:
                    columns.setdefault(i, (red, {i}))
    assert len(columns) == len(edges)
    return list(columns.values())


def meredith():
    """Replace each vertex of the Petersen graph with a complete bipartite graph."""
    internal, external = [], []
    for i in range(10):
        internal.extend(
            (7 * i + a, 7 * i + b) for a, b in product(range(4), range(4, 7))
        )
        j = (i + 1) % 5 if i < 5 else 5 + (i + 2) % 5
        external.append((7 * i, 7 * j + 1))
        if i < 5:
            external.extend((7 * i + t, 7 * (i + 5) + t) for t in (2, 3))
    core = [(u // 7, v // 7) for u, v in external]
    columns = []
    for chosen, (e,) in one_repair(core):
        ports = [[] for _ in range(10)]
        for i in chosen:
            for v in external[i]:
                ports[v // 7].append(v % 7)
        red = {120 + i for i in chosen}
        repairs = {120 + e}
        for i, used in enumerate(ports):
            if len(used) == 2:
                order = [used[0], *sorted(set(range(4)) - set(used)), used[1]]
                local = {3 * v + j for j in range(3) for v in order[j : j + 2]}
            else:
                assert len(used) in (0, 4)
                (root,) = [v % 7 for v in external[e] if v // 7 == i]
                leaves = sorted(set(range(4)) - {root})
                star = {3 * v + j for j in range(3) for v in (root, leaves[j])}
                local = star if used else set(range(12)) - star
                repairs.add(12 * i + 3 * root)
            red.update(12 * i + j for j in local)
        columns.append((red, repairs))
    return internal + external, columns


def junction():
    """Form the two regions with the same ports as CrossJunction.lean."""
    edges = []
    for b, t in product((0, 24), range(4)):
        edges.extend((b + 3 * t + i, b + 3 * t + (i + 1) % 3) for i in range(3))
    gates, legs = [], []
    for b in (0, 24):
        gates.append((b + 3, b + 6))
        for j in range(2):
            legs.append(
                (j, [b + 1 + j, *range(b + 12 + 6 * j, b + 18 + 6 * j), b + 4 + j])
            )
            legs.append((j, [b + 7 + j, b + 10 + j]))
    gates.extend([(0, 48), (24, 48), (9, 49), (33, 49)])
    for e in gates:
        edges.extend([e, e])
    paths = []
    for j, leg in legs:
        start = len(edges)
        for e in pairwise(leg):
            edges.extend([e, e])
        paths.append((j, list(range(start, len(edges), 2))))
    return edges, paths


def even_gates(paths):
    """Omit one link per color on a circuit of fourteen links."""
    for i in range(7):
        for shift in range(7):
            red = {e for _, path in paths for e in path}
            repairs = set()
            for j in range(14):
                pair = (
                    (3 * j, 3 * j + 2)
                    if j < 8
                    else (24 + 2 * (j - 8), 25 + 2 * (j - 8))
                )
                if j != i:
                    red.update(pair)
                elif j < 8:
                    red.add(3 * j + 1)
                if j % 7 != i:
                    repairs.add(pair[((i - j) % 7 + shift) % 2])
            yield red, repairs


def odd_gates(paths):
    """Select one inactive leg per pair and pay for a segment or its endpoint."""
    for which, i in product((0, 1), range(45)):
        red = set(range(24, 36, 2))
        repairs = set()
        for t in range(8):
            for r in range(3):
                if (r != (which + 2) % 3) == (t % 2 == 0):
                    red.add(3 * t + r)
            replace = i % 15 < 7 if t % 4 < 2 else i % 3 == 0
            if replace and (i + which) % 2 == t % 2:
                repairs.add(3 * t + 1)
        for j, path in paths:
            if j != which:
                red.update(path)
                continue
            for k, e in enumerate(path):
                if (i + which) % 2 == 0:
                    red.update((e, e + 1))
                offset = (i - k) % (15 if len(path) == 7 else 3)
                if offset:
                    repairs.add(e + offset % 2)
        yield red, repairs


def check_junction(edges, paths, columns):
    """Check the two nested price levels and a pair for the original metric."""
    gates = set(range(24, 36))
    k = gates | {e for e in range(24) if e % 3 != 1}
    q = k | {3 * t + 1 for t in (0, 1, 4, 5)}
    red = {e for e in range(24) if (e % 3 == 2) == (e // 3 % 2 == 0)} | set(
        range(24, 36, 2)
    )
    repairs = set()
    for j, path in paths:
        if len(path) == 7:
            q.update(i for e in path for i in (e, e + 1))
        if j:
            red.update(path)
            continue
        repairs.update(path)
        if len(path) == 7:
            for index in (0, 2, 4):
                red.update((path[index], path[index] + 1))
        elif edges[path[0]][0] < 24:
            red.update((path[0], path[0] + 1))
    assert len(k) == 28 and len(q) == 88
    for _, h in columns:
        assert len(h & k) + 6 * len(h & q) == 84
    check_column(edges, red, repairs)
    w = [5 if e < 24 else int(e in q and e not in k) for e in range(100)]
    assert sum(w) == 176
    for color in (red, set(range(100)) - red):
        walk = [*color, *list(repairs - color) * 2]
        assert sum(1 + 200 * w[e] for e in walk) == 20466


def main():
    """Compare the three uniform laws with the respective LP values."""
    graph = nx.convert_node_labels_to_integers(
        nx.line_graph(nx.petersen_graph()), ordering="sorted"
    )
    edges = list(graph.edges)
    check_law("Petersen line graph", edges, one_repair(edges), Fraction(1, 30))
    check_law("Meredith", *meredith(), Fraction(1, 20))
    edges, paths = junction()
    columns = [*even_gates(paths), *odd_gates(paths)]
    check_law("Two regions", edges, columns, Fraction(21, 139))
    check_junction(edges, paths, columns)


if __name__ == "__main__":
    main()
