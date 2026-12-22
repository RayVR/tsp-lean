"""Check two limits on the size of an overlap in a bipartite quartic graph."""

from itertools import combinations, pairwise, product

import networkx as nx
from sympy import GF
from sympy.polys.matrices import DomainMatrix


def edges(cycle):
    """Return the edges in cyclic order with unordered endpoints."""
    return [frozenset(e) for e in pairwise(cycle + cycle[:1])]


def realize(cycles, marks, phases):
    """Change the second bit at each mark on each first cycle."""
    chosen = set()
    for cycle, initial in zip(cycles, phases, strict=True):
        bit = initial
        for v, e in zip(cycle, edges(cycle), strict=True):
            bit ^= v in marks
            if bit:
                chosen.add(e)
        assert bit == initial
    return chosen


def deficiency(graph, x, y):
    """Return the nullity after removal of one component in each class."""
    columns = []
    ground = set(map(frozenset, graph.edges))
    assert x <= ground and y <= ground
    for row in (x, y, x ^ y):
        for color in (row, ground - row):
            sub = nx.Graph()
            sub.add_nodes_from(graph)
            sub.add_edges_from(tuple(e) for e in color)
            assert all(d % 2 == 0 for _, d in sub.degree)
            for part in nx.connected_components(sub):
                if min(graph) not in part:
                    columns.append([int(v in part) for v in graph])
    return len(columns) - DomainMatrix.from_list(columns, GF(2)).rank()


def minimum_size():
    """Check all 24 shortest overlaps and a larger one on 16 vertices."""
    graph = nx.from_graph6_bytes(b"Os_????Boj@[X_WgBKBg?")
    assert nx.is_bipartite(graph) and set(dict(graph.degree).values()) == {4}
    assert (
        min(nx.cut_size(graph, s) for n in range(2, 9) for s in combinations(graph, n))
        == 6
    )
    assert graph.has_edge(5, 9)
    order = sorted((tuple(sorted(e)) for e in graph.edges), key=lambda e: e[::-1])
    x = {frozenset(e) for j, e in enumerate(order) if (969692051 >> j) & 1}
    left = nx.cycle_basis(graph.edge_subgraph([tuple(e) for e in x]))
    right = nx.cycle_basis(
        graph.edge_subgraph(e for e in graph.edges if frozenset(e) not in x)
    )
    assert len(left) == 3 and len(right) == 2
    cycles = left + right
    for side in (left, right):
        assert sorted(v for c in side for v in c) == list(range(16))
    incidence = nx.MultiGraph()
    for i, a in enumerate(left):
        for j, b in enumerate(right, len(left)):
            for v in set(a) & set(b):
                incidence.add_edge(i, j, key=v)

    def connected(marks):
        h = nx.Graph()
        h.add_nodes_from(incidence)
        h.add_edges_from((i, j) for i, j, v in incidence.edges(keys=True) if v in marks)
        return nx.is_connected(h)

    def best(marks):
        return min(
            deficiency(graph, x, realize(cycles, marks, phase))
            for phase in product(range(2), repeat=5)
        )

    # Six marks require two on each of the three left cycles.
    count = 0
    for pairs in product(*(combinations(c, 2) for c in left)):
        marks = set().union(*pairs)
        if 5 not in marks or 9 in marks or not connected(marks):
            continue
        if all(len(marks.intersection(c)) % 2 == 0 for c in right):
            assert best(marks) == 1
            count += 1
    assert count == 24
    first, second, correction = {1, 4, 6, 12}, {0, 2, 7, 13}, {2, 7, 13}
    assert connected(first) and connected(second) and first.isdisjoint(second)
    marks = first | {5} | correction
    assert connected(marks) and best(marks) == 0
    assert all(
        not connected(s) or any(len(set(s).intersection(c)) % 2 for c in cycles)
        for s in combinations(marks, 6)
        if 5 in s
    )
    print("16 vertices, all 24 minimum overlaps fail, eight marks suffice")


def three_paths():
    """Check three disjoint paths and optimal solutions for all 120 ordered adjacent pairs."""
    ring = list(range(1, 31))
    long = [2, 5, 20, 7, 4, 19, 12, 15, 30, 17, 14, 29, 22, 25, 10, 27, 24, 9]

    def shift(block, i):
        return [(v - 1 + 10 * i) % 30 + 1 for v in block]

    short = [shift([1, 6, 3, 8], i) for i in range(3)]
    cycles = [ring, long, *short]
    graph = nx.Graph()
    for cycle in cycles:
        nx.add_cycle(graph, cycle)
    assert nx.is_bipartite(graph) and set(dict(graph.degree).values()) == {4}
    assert sorted(long + [v for cycle in short for v in cycle]) == ring
    # A cut with more than four transitions on the ring already has size six or more.
    for k in (2, 4):
        for changes in combinations(range(30), k):
            side = {
                v
                for a, b in zip(changes[::2], changes[1::2])
                for v in range(a + 1, b + 1)
            }
            if 2 <= len(side) <= 28:
                assert nx.cut_size(graph, side) >= 6

    used = set()
    for i, cycle in enumerate(short):
        block = set(shift(range(1, 9), i))
        path = shift(long[:5], i)
        assert used.isdisjoint(path) and set(path) <= set(long)
        used.update(path)
        assert block ^ set(cycle) <= set(path)
        assert sum(len(e & block) == 1 for e in edges(ring)) == 2
        crossings = {e for e in edges(long) if len(e & block) == 1}
        assert len(crossings) == 4
        start = long.index(path[0])
        assert path == long[start : start + 5]
        assert crossings <= {edges(long)[start + j] for j in range(-1, 5)}

    x = set(edges(ring))
    covered = set()
    for marks, flips in [
        ([1, 2, 3, 5, 11, 12, 16, 21, 22, 26], [0, 0, 0]),
        ([1, 2, 4, 6, 11, 12, 16, 21, 22, 26], [0, 0, 0]),
        ([2, 5, 6, 8, 11, 12, 16, 21, 22, 26], [0, 0, 0]),
        ([1, 5, 6, 9, 11, 12, 16, 21, 22, 26], [0, 0, 0]),
        ([1, 2, 5, 6, 10, 12, 13, 16, 21, 26], [1, 0, 0]),
        ([1, 2, 5, 6, 11, 13, 17, 21, 22, 26], [1, 1, 0]),
    ]:
        y = realize(cycles, marks, [0, 0, *flips])
        for i in range(3):
            r = set(shift(marks, i))
            rotated = {frozenset(shift(e, i)) for e in y}
            assert deficiency(graph, x, rotated) == 0
            assert len(r) == 10 and r == {
                v for v in ring if sum(v in e for e in x & rotated) % 2
            }
            covered.update((v, w) for v in r for w in graph[v] if w not in r)
    assert covered == {(v, w) for v in graph for w in graph[v]}
    print(
        "30 vertices, three disjoint paths, ten marks suffice on all",
        len(covered),
        "pairs",
    )


if __name__ == "__main__":
    minimum_size()
    three_paths()
