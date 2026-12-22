"""Check parity intersections and Euler circuits in quartic graphs."""

from collections import Counter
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


def trails(graph, x, y, marks):
    """Split the unmarked vertices along the two first colors. Count trails by second color."""
    sizes = []
    for row in (y, set(map(frozenset, graph.edges)) - y):
        split = nx.Graph()
        for edge in row:
            u, v = [(i, None if i in marks else edge in x) for i in edge]
            split.add_edge(u, v)
        assert all(d == 2 for _, d in split.degree)
        sizes.append(nx.number_connected_components(split))
    return tuple(sizes)


def parts(graph, color):
    """Return all components of an even class, with the isolated vertices."""
    sub = nx.Graph()
    sub.add_nodes_from(graph)
    sub.add_edges_from(tuple(e) for e in color)
    assert all(d % 2 == 0 for _, d in sub.degree)
    return list(nx.connected_components(sub))


def deficiency(graph, x, y):
    """Return the nullity after removal of one component in each class."""
    ground = set(map(frozenset, graph.edges))
    assert x <= ground and y <= ground
    columns = [
        [int(v in part) for v in graph]
        for row in (x, y, x ^ y)
        for color in (row, ground - row)
        for part in parts(graph, color)
        if min(graph) not in part
    ]
    return len(columns) - DomainMatrix.from_list(columns, GF(2)).rank()


def intersection_tests():
    """Check the two matrix tests, the one-row failure and a limit on contractions."""
    for code, first, second, omit, expected, split_counts, nullity in [
        (b"I?BvUqw]?", 632169, 651279, 5, [(2, 1, 0), (1, 1, 0), (2, 1, 0)], (2, 1), 1),
        (
            b"K??FeZor@wF_",
            11101545,
            15974451,
            8,
            [(2, 2, 0), (2, 2, 1), (2, 2, 1)],
            (2, 2),
            0,
        ),
    ]:
        graph = nx.from_graph6_bytes(code)
        order = sorted((tuple(sorted(e)) for e in graph.edges), key=lambda e: e[::-1])
        ground = set(map(frozenset, order))
        x, y = [
            {frozenset(e) for j, e in enumerate(order) if (mask >> j) & 1}
            for mask in (first, second)
        ]
        marks = {v for v in graph if sum(v in e for e in x & y) % 2}
        assert nx.is_bipartite(graph) and set(dict(graph.degree).values()) == {4}
        assert set(dict(graph.edge_subgraph(tuple(e) for e in x).degree).values()) == {
            2
        }
        assert len(x) == len(graph)
        assert 0 in marks and omit not in marks and graph.has_edge(0, omit)
        assert (
            min(
                nx.cut_size(graph, s)
                for n in range(2, len(graph) // 2 + 1)
                for s in combinations(graph, n)
            )
            == 6
        )
        for row, (p, q, rank) in zip((x, y, x ^ y), expected, strict=True):
            left = [a & marks for a in parts(graph, row) if a & marks]
            right = [b & marks for b in parts(graph, ground - row) if b & marks]
            assert (len(left), len(right)) == (p, q)
            if row == x:
                assert all(a & b for a in left for b in right)
                assert len(parts(graph, row)) + len(parts(graph, ground - row)) == p + q
            table = [[len(a & b) % 2 for b in right] for a in left]
            assert DomainMatrix.from_list(table, GF(2)).rank() == rank
        assert trails(graph, x, y, marks) == split_counts
        assert deficiency(graph, x, y) == nullity

    # Each list gives the neighbors of vertices 0 through 5 in one matching.
    shifts = (
        [0, 1, 2, 3, 4, 5],
        [1, 5, 4, 2, 3, 0],
        [2, 4, 0, 1, 5, 3],
        [4, 3, 1, 5, 0, 2],
    )
    edges_in_order = [(i, 6 + b) for row in shifts for i, b in enumerate(row)]
    graph = nx.Graph(edges_in_order)
    ground = set(map(frozenset, edges_in_order))
    x = set(map(frozenset, edges_in_order[:12]))
    y = {frozenset(e) for j, e in enumerate(edges_in_order) if (0x76213B >> j) & 1}
    assert len(ground) == 24 and nx.is_bipartite(graph)
    assert (
        min(nx.cut_size(graph, s) for n in range(2, 7) for s in combinations(graph, n))
        == 6
    )
    assert {v for v in graph if sum(v in e for e in x & y) % 2} == set(graph) - {8, 10}
    classes = [
        parts(graph, color) for row in (x, y, x ^ y) for color in (row, ground - row)
    ]
    assert (
        max(
            sum(any({u, v} <= part for part in row) for row in classes)
            for u, v in combinations(graph, 2)
        )
        == 4
    )
    assert deficiency(graph, x, y) == 0
    print("10 and 12 vertices, both matrix examples and the contraction limit verified")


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
    for marks in [
        [2, 3, 5, 8, 11, 12, 16, 21, 22, 26],
        [1, 2, 3, 5, 11, 12, 16, 21, 27, 28],
        [1, 2, 3, 5, 11, 12, 16, 21, 24, 26],
        [1, 2, 6, 11, 12, 16, 20, 23, 25, 26],
        [1, 2, 6, 7, 11, 12, 16, 21, 22, 26],
        [1, 2, 6, 11, 15, 16, 19, 21, 22, 26],
    ]:
        y = realize(cycles, marks, [0, 1, 0, 0, 0])
        for i in range(3):
            r = set(shift(marks, i))
            rotated = {frozenset(shift(e, i)) for e in y}
            assert trails(graph, x, rotated, r) == (1, 1)
            assert deficiency(graph, x, rotated) == 0
            assert len(r) == 10 and r == {
                v for v in ring if sum(v in e for e in x & rotated) % 2
            }
            covered.update((v, w) for v in r for w in graph[v] if w not in r)
    assert covered == {(v, w) for v in graph for w in graph[v]}
    print(
        "30 vertices, ten marks and two trails on all",
        len(covered),
        "pairs",
    )


def trail_limits():
    """Test two restrictions on trails with a fixed first factor."""
    graph = nx.from_graph6_bytes(b"K??FeZor@wF_")
    order = sorted((tuple(sorted(e)) for e in graph.edges), key=lambda e: e[::-1])
    ground = set(map(frozenset, order))
    x, y, other, same, mixed = [
        {frozenset(e) for j, e in enumerate(order) if (mask >> j) & 1}
        for mask in (11101545, 13289132, 11101785, 9815301, 12821850)
    ]
    # Direct the first color from left to right. Reverse the other edges.
    assert all(u < 6 <= v for u, v in order)
    directed = nx.DiGraph(
        (u, v) if frozenset((u, v)) in x else (v, u) for u, v in order
    )
    assert all(directed.in_degree(v) == directed.out_degree(v) == 2 for v in graph)
    directed.remove_node(0)
    counts = Counter(
        trails(graph, x, set(edges(c)), set(c))
        for c in nx.simple_cycles(directed)
        if 6 in c
    )
    assert counts == {(1, 2): 8, (1, 3): 1, (1, 4): 1}

    # On two first cycles, two omissions leave only the choices of the two initial bits.
    cycles = [
        nx.cycle_basis(graph.edge_subgraph(map(tuple, row)))[0]
        for row in (other, ground - other)
    ]
    assert all(len(c) == len(graph) for c in cycles)
    total = Counter()
    for v in set(graph) - {0, 7}:
        r = set(graph) - {7, v}
        for phases in product(range(2), repeat=2):
            chosen = realize(cycles, r, phases)
            if all(sum(w in e for e in chosen) != 2 for w in (7, v)):
                total[sum(trails(graph, other, chosen, r))] += 1
    assert total == {3: 10, 4: 10}

    for first, second, omitted, mono in [
        (x, y, {0, 5}, True),
        (other, same, {1, 2, 3, 7}, True),
        (other, mixed, {2, 7}, False),
    ]:
        r = set(graph) - omitted
        assert r == {v for v in graph if sum(v in e for e in first & second) % 2}
        assert all(sum(v in e for e in second) != 2 for v in omitted) == mono
        assert trails(graph, first, second, r) == (1, 1)
        assert deficiency(graph, first, second) == 0
    print("12 vertices, two restrictions fail and three alternatives pass")


def euler_switches():
    """Verify the two circuits and the three independent rows on each graph."""
    for code, digits, word, switches, lengths in [
        (
            b"H_qtjpw",
            "113213321",
            [0, 1, 7, 2, 8, 3, 5, 0, 4, 8, 1, 4, 7, 3, 6, 5, 2, 6],
            {2, 3, 8},
            [3, 3, 6, 6],
        ),
        (
            b"OIP????@|BOke_e_Ck@s?",
            "1213333321311211",
            [
                0,
                10,
                2,
                14,
                7,
                10,
                8,
                9,
                5,
                1,
                2,
                15,
                4,
                12,
                3,
                15,
                6,
                12,
                0,
                11,
                8,
                14,
                5,
                11,
                7,
                9,
                6,
                13,
                4,
                1,
                3,
                13,
            ],
            {4, 6, 14},
            [6, 8, 18],
        ),
    ]:
        graph = nx.from_graph6_bytes(code)
        order = edges(word)
        assert len(order) == len(set(order)) == graph.number_of_edges()
        assert set(order) == set(map(frozenset, graph.edges))
        assert word[0] == 0 and all(word.count(v) == 2 for v in graph)
        j = word.index(0, 1)
        assert switches <= set(word[:j]) & set(word[j:])
        assert switches.isdisjoint(graph[0]) and len(switches) % 2 == 1
        x = set()
        bit = 0
        for v, e in zip(word, order, strict=True):
            bit ^= v in switches
            if bit:
                x.add(e)
        y = set(order[:j])
        pairs = {}
        for v in graph:
            ns = sorted(graph[v])
            pairs[v] = {ns[0], ns[int(digits[v])]}
            assert (
                len({(e in x, e in y) for e in [frozenset((v, w)) for w in pairs[v]]})
                == 2
            )
        split = nx.Graph()
        for u, v in graph.edges:
            split.add_edge((u, v in pairs[u]), (v, u in pairs[v]))
        assert sorted(map(len, nx.connected_components(split))) == lengths
        marks = {0} | switches
        assert marks == {v for v in graph if sum(v in e for e in x & y) % 2}
        assert trails(graph, x, y, marks) == (1, 1)
        assert deficiency(graph, x, y) == 0
        print(len(graph), "vertices, one circuit covers all four neighbors of the root")


if __name__ == "__main__":
    intersection_tests()
    trail_limits()
    euler_switches()
    minimum_size()
    three_paths()
