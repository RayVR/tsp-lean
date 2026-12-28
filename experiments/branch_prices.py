"""Check the sharp rooted repair allowance on four complete bipartite blocks."""

from collections import defaultdict
from fractions import Fraction
from itertools import product

import networkx as nx
import numpy as np
from atom_prices import exact_weights
from quartic_prices import merge
from scipy.optimize import linprog


def edges_of_blocks():
    """Join each ordered pair of blocks with one link."""
    edges = [
        (6 * i + a, 6 * i + 3 + b) for i, a, b in product(range(4), range(3), range(3))
    ]
    for i, j in product(range(4), repeat=2):
        if i != j:
            edges.append((6 * j + i - (i > j), 6 * i + 3 + j - (j > i)))
    return edges


def choices():
    """List each internal mask by its six blue degrees."""
    options = defaultdict(list)
    for mask in product(range(2), repeat=9):
        grid = np.array(mask).reshape(3, 3)
        key = (*grid.sum(axis=1), *grid.sum(axis=0))
        options[key].append(mask)
    return options


def candidates(edges, options, partner):
    """Find colorings with one blue cycle and a red tree after root deletion."""
    links = np.array(list(product(range(2), repeat=12)), dtype=np.int8)
    degree = np.full(24, 2, dtype=int)
    index = [next(i for i, e in enumerate(edges[36:]) if v in e) for v in range(24)]
    if partner is None:
        links = links[links[:, index[0]] == 0]
    else:
        degree[[0, partner]] = 0
    local = (degree - links[:, index]).reshape(-1, 4, 6)
    batches = []
    for row, link in zip(local, links, strict=True):
        groups = [options[tuple(target)] for target in row]
        if all(groups):
            grid = np.array(list(product(*groups)), dtype=np.int8).reshape(-1, 36)
            batches.append(
                np.column_stack((grid, np.broadcast_to(link, (len(grid), 12))))
            )
    masks = np.vstack(batches)
    for color in range(2):
        labels = np.tile(np.arange(24), (len(masks), 1))
        for i, (u, v) in enumerate(edges):
            if u:
                merge(labels, u, v, masks[:, i] == color)
        if color and partner is not None:
            labels = np.delete(labels, partner, axis=1)
        masks = masks[(labels[:, 1:] == labels[:, 1:2]).all(axis=1)]
    return masks


def check_rows(edges, stars, masks, partner):
    """Check parity, all repair choices and the state of each vertex."""
    degree = masks[:, stars].sum(axis=2)
    required = np.full(24, 2)
    if partner is not None:
        required[[0, partner]] = 0
    assert (degree == required).all()
    repairs = (
        [None] if partner is None else [d for d in stars[partner] if 0 not in edges[d]]
    )
    for mask in masks:
        for c in range(2):
            graph = nx.Graph()
            graph.add_nodes_from(range(1, 24))
            graph.add_edges_from(
                edges[d] for d in np.flatnonzero(mask == c) if 0 not in edges[d]
            )
            if partner is not None and c == 1:
                graph.remove_node(partner)
                assert all(partner in edges[d] and mask[d] == 0 for d in repairs)
            assert nx.is_connected(graph)
    same = masks[:, stars[:, :3]] == masks[:, stars[:, 3:]]
    return np.where(same.all(axis=2), 3, same.argmax(axis=2)), repairs


def certificate(states, counts):
    """Check a mixture with the specified integer state counts after a common scale."""
    matrix = np.column_stack(
        (
            np.ones(len(states), dtype=int),
            (states[:, :, None] == np.arange(4)).reshape(len(states), -1),
        )
    ).T
    total = counts[0].sum()
    assert (counts.sum(axis=1) == total).all()
    rhs = np.r_[total, counts.ravel()]
    fit = linprog(np.zeros(len(states)), A_eq=matrix, b_eq=rhs, method="highs-ds")
    assert fit.success
    x, d = exact_weights(matrix, rhs, fit.x, len(states))
    active = np.flatnonzero(x)
    assert d > 0 and min(x) >= 0
    assert (matrix[:, active] @ x[active] == d * rhs.astype(object)).all()


def boundary_allowances(edges, partners, inner):
    """Check the exact edge loads when specified links cannot serve as repairs."""
    # Exchange blocks two and three. This gives the groups (3, 5) and (4,).
    swap = (0, 2, 1, 3, 5, 4, 6, 8, 7, 9, 11, 10, *range(18, 24), *range(12, 18))
    assert swap[0] == 0 and swap[3:6] == (3, 5, 4)
    assert {(swap[u], swap[v]) for u, v in edges} == set(edges)
    cuts = [
        {i for i, (u, v) in enumerate(edges) if (u // 6 == b) != (v // 6 == b)}
        for b in range(4)
    ]
    for excluded, denominator in (
        (cuts[3], 114),
        (cuts[2] | cuts[3], 102),
        (set.union(*cuts), 99),
    ):
        available = set(inner) - excluded
        slots = {v: {i for i in available if v in edges[i]} for v in partners}
        size = {v: len(slots[v]) for v in partners}
        assert 3 * len(available) == denominator
        # Each pair group gives equal partner mass to its two vertices.
        a = min(size[3], size[4])
        b = size[3] - a
        groups = {(3, 4): a, (3, 5): b, (4,): size[4] - a, (5,): size[5] - b}
        groups.update({(v,): size[v] for v in partners[3:]})
        assert min(groups.values()) >= 0
        assert sum(len(group) * units for group, units in groups.items()) == len(available)
        loads = defaultdict(Fraction)
        for group, units in groups.items():
            for v in group:
                for i in slots[v]:
                    loads[i] += Fraction(units, denominator * size[v])
        assert set(loads) == available
        assert set(loads.values()) == {Fraction(1, denominator)}
        print(f"{len(available)} permitted edges have repair probability 1/{denominator}.")


def check():
    """Test all four root omissions and cover every choice of signed vertex prices."""
    edges = edges_of_blocks()
    assert len(set(edges)) == 48
    stars = np.array([[i for i, e in enumerate(edges) if v in e] for v in range(24)])
    assert stars.shape == (24, 4)
    assert (stars[:, 3] >= 36).all()
    options = choices()
    base, _ = check_rows(edges, stars, candidates(edges, options, None), None)
    target = np.tile([1, 1, 1, 0], (24, 1))
    certificate(base, target)
    partners = [v for v in range(24) if v % 6 >= 3]
    groups = [partners[:2], *[[v] for v in partners[2:]]]
    inner = [i for i, e in enumerate(edges) if 0 not in e]
    used = []
    tests = 1
    for group in groups:
        profiles = [base]
        sizes = []
        for v in group:
            rows, repairs = check_rows(edges, stars, candidates(edges, options, v), v)
            assert repairs
            used.extend(repairs)
            profiles.append(rows)
            sizes.append(len(repairs))
        states = np.vstack(profiles)
        size = sum(sizes)
        for skip, *preferred in product(range(3), *[(1, 2)] * len(group)):
            counts = target * size
            counts[0, skip] = 0
            counts[0, 3] = size
            for v, amount, mark in zip(group, sizes, preferred, strict=True):
                counts[v, :3] -= amount
                counts[v, mark] += 2 * amount
                counts[v, 3] += amount
            certificate(states, counts)
            tests += 1
    assert sorted(used) == inner
    assert len(inner) == 2 * len(stars) - 4 == 44
    print(tests, "exact mixtures verified for all four root tests")
    print("Repair probability on each internal edge in each median test is 1/132.")
    boundary_allowances(edges, partners, inner)


if __name__ == "__main__":
    assert __debug__
    check()
