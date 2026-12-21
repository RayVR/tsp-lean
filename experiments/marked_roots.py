"""Test the four root laws on simple quartic graphs of order five to ten."""

from itertools import combinations, product
from random import Random

import networkx as nx
import numpy as np
from scipy.optimize import linprog

from complementary import all_pairs
from degree_cuts import graphs, root_cases
from quartic_prices import merge, price_oracle
from triple_hull import integer_scale


def blocks(order):
    """Complete one star at a time, up to permutations that preserve the completed set."""
    if order < 8:
        yield from (g for g in graphs() if len(g) == order)
        return
    start = nx.empty_graph(order)
    start.add_edges_from((0, v) for v in range(1, 5))
    start.nodes[0]["fixed"] = True
    level = [start]
    match = nx.algorithms.isomorphism.categorical_node_match("fixed", False)
    for v in range(1, order):
        fresh = []
        for g in level:
            choices = [u for u in range(v + 1, order) if g.degree(u) < 4]
            for add in combinations(choices, 4 - g.degree(v)):
                h = g.copy()
                h.add_edges_from((v, u) for u in add)
                h.nodes[v]["fixed"] = True
                if all(not nx.is_isomorphic(h, t, node_match=match) for t in fresh):
                    fresh.append(h)
        level = fresh
    for g in level:
        if all(nx.cut_size(g, part) >= 6 for size in range(2, order // 2 + 1)
               for part in combinations(g, size)):
            yield g


def columns(edges, target):
    """Return the local differences and internal components with the root absent."""
    n = len(edges) // 2
    masks = all_pairs(edges)
    stars = np.array([[i for i, e in enumerate(edges) if v in e] for v in range(n)])
    assert not (masks[:, stars].sum(axis=2) % 2).any()
    # Opposite pairs have equal differences. Three columns per vertex suffice.
    rates = (masks[:, stars[:, 0], None] ^ masks[:, stars[:, 1:]]).reshape(len(masks), -1)
    if target == (2, 2, 2):
        keep = rates[:, :3].sum(1) == 2
    else:
        keep = (rates[:, :3].sum(1) == 0) | (rates[:, target.index(2)] == 1)
    masks = masks[keep]
    labels = np.tile(np.arange(n - 1, dtype=int), (2, len(masks), 1))
    inner = []
    for i, (u, v) in enumerate(edges):
        if u != 0:
            inner.append((u - 1, v - 1))
            for color in range(2):
                merge(labels[color], u - 1, v - 1, masks[:, i] == color)
    return rates[keep].astype(int), labels, inner


def check_marks(edges, target):
    """Cover all the marks for one root and omitted state by exact integer certificates."""
    rates, labels, inner = columns(edges, target)
    n = len(edges) // 2
    ids = np.arange(3, n * 3, 3)
    rng = Random(173)
    left = set(product(range(3), repeat=n - 1))
    count = 0
    # All probabilities have a factor of three to make the bounds integral.
    bounds = np.r_[np.full(3 * (n - 1), 2), np.ones(len(inner), dtype=int)]
    totals = np.r_[3, target, np.full(n - 1, 2)]
    while left:
        marks = min(left)
        equal = np.c_[np.ones(len(rates), dtype=int), rates[:, :3], rates[:, ids + marks]]
        for attempt in range(10):
            order = list(range(len(inner)))
            if attempt:
                rng.shuffle(order)
            misses, _ = price_oracle(inner, labels, np.array(order))
            limits = np.c_[rates[:, 3:], misses]
            fit = linprog(-rates[:, 3:].sum(axis=1), A_ub=limits.T, b_ub=bounds,
                          A_eq=equal.T, b_eq=totals, method="highs-ds")
            if fit.success:
                break
            if fit.status != 2:
                raise ArithmeticError(fit.message)
        else:
            raise ArithmeticError(("No certificate in the tested orders", edges, target, marks))
        c, d = integer_scale(fit.x)
        if (min(c) < 0 or (c @ limits > d * bounds.astype(object)).any()
                or (c @ equal != d * totals.astype(object)).any()):
            raise ArithmeticError("Incorrect integer certificate.")
        tight = (c @ rates[:, 3:] == 2 * d).reshape(n - 1, 3)
        left.difference_update(product(*(np.flatnonzero(row) for row in tight)))
        assert marks not in left
        count += 1
    return count


def run(n):
    """Test one representative of each root and omitted state."""
    size = cases = proofs = 0
    for g in blocks(n):
        assert all(d == 4 for _, d in g.degree())
        size += 1
        for h, choices in root_cases(g):
            edges = sorted(tuple(sorted(e)) for e in h.edges())
            for choice in choices:
                target = (2, 2, 2) if min(choice) else tuple(2 if v == 0 else 1 for v in choice)
                proofs += check_marks(edges, target)
                cases += 1
    print(n, size, cases, cases * 3 ** (n - 1), proofs, flush=True)


if __name__ == "__main__":
    print("order graphs roots-and-omissions marks certificates")
    for order in range(5, 11):
        run(order)
