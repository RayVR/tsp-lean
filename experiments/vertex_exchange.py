"""Test four walks that restore a missing vertex and avoid one edge."""

from itertools import combinations_with_replacement
from random import Random

import networkx as nx
import numpy as np
from complementary import all_pairs, check_graph
from quartic_prices import components, narrow


def four_sets(candidates, partial, other):
    """Find two pairs of omission masks with the required sum.

    Each edge in the partial set needs one omission. Each other permitted edge
    needs two. The XOR and the intersection encode counts one and two.
    """
    pairs = {}
    for a, b in combinations_with_replacement(candidates, 2):
        if a & b & partial:
            continue
        counts = (a ^ b, a & b)
        need = (a ^ b ^ partial, other & ~(a | b))
        pairs[counts] = (a, b)
        if need in pairs:
            return (a, b) + pairs[need]
    raise ValueError(f"No four sets for masks {partial}, {other}")


def check_set(edges, mask, vertices):
    """Reconstruct an undirected multigraph and check the full vertex set."""
    graph = nx.MultiGraph()
    graph.add_edges_from(edge for i, edge in enumerate(edges) if mask >> i & 1)
    assert set(graph) == vertices and nx.is_eulerian(graph)


def sample(graph, random, limit):
    """Check sampled choices of a missing vertex, a forbidden edge and a partial set."""
    edges = list(graph.edges())
    check_graph(edges)
    n = len(graph)
    half = all_pairs(edges)
    rows = np.vstack((half, 1 - half))
    labels = components(edges, rows)[1]
    count = (labels == np.arange(n)).sum(axis=1)
    full, split = rows[count == 1], rows[count == 2]
    blocks = []
    for t in range(n):
        star = [i for i, edge in enumerate(edges) if t in edge]
        near = split[split[:, star].sum(axis=1) == 0]
        if not len(near):
            continue
        through = full[full[:, star].sum(axis=1) == 2]
        for i in set(range(len(edges))) - set(star):
            eligible = np.flatnonzero(near[:, i] == 0)
            if len(eligible):
                blocks.append((t, i, through, near, eligible))
    random.shuffle(blocks)
    unit = np.uint64(1) << np.arange(len(edges), dtype=np.uint64)
    tested = 0
    for t, i, through, near, eligible in blocks:
        permit = (1 << len(edges)) - 1 - (1 << i)
        masks = [permit ^ int(v) for v in through[through[:, i] == 0] @ unit]
        random.shuffle(masks)
        size = min(len(eligible), max(1, limit // len(blocks)))
        for j in random.sample(list(eligible), size):
            partial = int(near[j] @ unit)
            check_set(edges, partial, set(graph) - {t})
            omissions = four_sets(masks, partial, permit ^ partial)
            selected = [permit ^ mask for mask in omissions]
            for mask in selected:
                check_set(edges, mask, set(graph))
            for k in range(len(edges)):
                expected = 0 if k == i else 2 + (partial >> k & 1)
                assert sum(mask >> k & 1 for mask in selected) == expected
            tested += 1
            if tested == limit:
                return tested
    return tested


def main():
    """Use multigraphs with narrow cuts and simple regular graphs."""
    random = Random(134)
    total = 0
    for n in range(4, 15):
        tested = 0
        for i in range(32):
            if i < 16 and n % 2 == 0:
                graph = narrow(n, random)
            elif n == 4:
                continue
            else:
                graph = nx.random_regular_graph(4, n, seed=random)
                if nx.edge_connectivity(graph) < 4:
                    continue
            tested += sample(graph, random, 6 if n >= 12 else 60)
        total += tested
        print(n, tested)
    print("Total", total)


if __name__ == "__main__":
    main()
