"""Solve the connector price LP with all even masks on small quartic graphs."""

from collections import Counter
from fractions import Fraction
from random import Random

import networkx as nx
import numpy as np
from complementary import all_pairs, check_column
from scipy.optimize import linprog
from triple_hull import integer_scale


def merge(labels, i, j, active):
    """Merge two components in each active row."""
    a = labels[:, i]
    b = labels[:, j]
    change = active & (a != b)
    idx = np.flatnonzero(change)
    if len(idx):
        old = labels[idx]
        labels[idx] = np.where(old == b[idx, None], a[idx, None], old)
    return change


def components(edges, masks):
    """Record the two component maps of each pair."""
    labels = np.tile(np.arange(len(edges) // 2, dtype=np.uint8), (2, len(masks), 1))
    for i, (u, v) in enumerate(edges):
        for c in range(2):
            merge(labels[c], u, v, masks[:, i] == c)
    return labels


def price_oracle(edges, labels, w):
    """Apply the same Kruskal order to both colors of every pair."""
    part = labels.copy()
    repair = np.zeros((part.shape[1], len(edges)), dtype=np.int64)
    for j in sorted(range(len(edges)), key=w.__getitem__):
        u, v = edges[j]
        for a in part:
            repair[:, j] += merge(a, u, v, True)
    assert repair.max() <= 1 and np.all(part == part[:, :, :1])
    return repair, repair @ w


def solve_dual(g):
    """Maximize the minimum price of a connector and check both certificates."""
    edges = list(g.edges())
    masks = all_pairs(edges)
    labels = components(edges, masks)
    m = len(edges)
    w = np.ones(m, dtype=np.int64)
    pool = {}
    witnesses = {}
    repairs, costs = price_oracle(edges, labels, w)
    if costs.min() == 0:
        check_column(edges, set(np.flatnonzero(masks[costs.argmin()])), set())
        return Fraction(0), 1
    while True:
        best = np.flatnonzero(costs == costs.min())
        old = len(pool)
        for i in best:
            key = repairs[i].tobytes()
            pool.setdefault(key, repairs[i])
            witnesses.setdefault(key, i)
        assert len(pool) > old
        mat = np.array(list(pool.values())).T
        n = mat.shape[1]
        res = linprog(
            [0] * n + [1],
            A_ub=np.column_stack([mat, -np.ones(m)]),
            b_ub=np.zeros(m),
            A_eq=[[1] * n + [0]],
            b_eq=[1],
        )
        assert res.success
        nums, scale = integer_scale(res.x[:-1])
        assert min(nums) >= 0 and sum(nums) == scale
        target = Fraction(max(mat @ nums), scale)
        dual, total = integer_scale(-res.ineqlin.marginals)
        assert min(dual) >= 0 and sum(dual) == total
        assert Fraction(min(dual @ mat), total) == target
        assert total * m < 2**62
        w = dual.astype(np.int64)
        repairs, costs = price_oracle(edges, labels, w)
        lower = Fraction(int(costs.min()), total)
        assert lower <= target
        if lower == target:
            for key, weight in zip(pool, nums, strict=True):
                if weight:
                    red = set(np.flatnonzero(masks[witnesses[key]]))
                    check_column(edges, red, set(np.flatnonzero(pool[key])))
            return target, len(set(w))


def narrow(n, rng):
    """Replace one vertex at a time with a random four-port graph."""
    g = nx.MultiGraph(nx.complete_graph(4))
    g.add_edges_from([(0, 1), (2, 3)])
    for size in range(4, n, 2):
        v = rng.randrange(size)
        outer = [u for _, u in g.edges(v)]
        rng.shuffle(outer)
        g.remove_node(v)
        a, b = size, size + 1
        if rng.choice((False, True)):
            g.add_edges_from([(v, a), (v, b), (a, b), (a, b)])
            ports = [v, v, a, b]
        else:
            g.add_edges_from([(v, a), (v, a), (a, b), (a, b)])
            ports = [v, v, b, b]
        g.add_edges_from(zip(ports, outer, strict=True))
    return g


def cut_counts(g):
    """Count nontrivial cuts once, with one fixed vertex on the second shore."""
    n = len(g)
    bits = np.arange(1, (1 << (n - 1)) - 1)
    bits = bits[(bits & (bits - 1)) != 0]
    counts = sum(((bits >> i) ^ (bits >> j)) & 1 for i, j in g.edges())
    assert counts.min() >= 4 and np.all(counts % 2 == 0)
    return np.bincount(counts, minlength=11)[4:11:2]


def cases(n, size, mode):
    """Sample labelled graphs of degree four and edge connectivity four."""
    rng = Random(1300 * n + mode)
    count = 0
    while count < size:
        if mode == 0:
            g = nx.MultiGraph(nx.random_regular_graph(4, n, seed=rng))
        elif mode == 1:
            g = nx.configuration_model([4] * n, seed=rng)
        elif mode == 3:
            g = narrow(n, rng)
        else:
            base = nx.random_regular_graph(3, n, seed=rng)
            g = nx.MultiGraph(base)
            matches = nx.max_weight_matching(base, maxcardinality=True)
            if len(matches) * 2 != n:
                continue
            g.add_edges_from(matches)
        if nx.number_of_selfloops(g) or not nx.is_connected(g):
            continue
        simple = nx.Graph()
        for i, j in g.edges():
            simple.add_edge(i, j, weight=g.number_of_edges(i, j))
        if nx.stoer_wagner(simple)[0] != 4:
            continue
        count += 1
        yield g


if __name__ == "__main__":
    for mode in range(4):
        for n in (8, 10, 12, 14, 16):
            scores = Counter()
            cuts = []
            for g in cases(n, 10, mode):
                assert set(dict(g.degree).values()) == {4}
                cuts.append(cut_counts(g))
                mu, d = solve_dual(g)
                scores[(mu, d)] += 1
            print(
                mode,
                n,
                scores,
                "min cuts",
                np.min(cuts, axis=0),
                "max cuts",
                np.max(cuts, axis=0),
                flush=True,
            )
