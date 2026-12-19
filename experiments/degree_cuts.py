"""Check the boundary triangle for all simple degree cuts of orders five to seven."""

from fractions import Fraction
from itertools import combinations, product

import networkx as nx
import numpy as np
from scipy.optimize import linprog
from triple_hull import integer_scale


def graphs():
    """Use complements of degree zero, one and two."""
    yield nx.complete_graph(5)
    yield nx.octahedral_graph()
    yield nx.complement(nx.cycle_graph(7))
    yield nx.complement(nx.disjoint_union(nx.cycle_graph(3), nx.cycle_graph(4)))


def root_cases(graph):
    """Select one root and one preferred pair from each orbit."""
    maps = list(nx.isomorphism.GraphMatcher(graph, graph).isomorphisms_iter())
    for root in graph:
        if root != min(f[root] for f in maps):
            continue
        g = nx.relabel_nodes(graph, {0: root, root: 0})
        # The uniform distribution uses no preferred pair.
        targets = [(2, 2, 2)]
        neighbors = sorted(g[0])
        fixed = [f for f in nx.isomorphism.GraphMatcher(g, g).isomorphisms_iter() if f[0] == 0]
        seen = set()
        for j in range(3):
            pair = frozenset((neighbors[0], neighbors[j + 1]))
            if pair in seen:
                continue
            for f in fixed:
                image = frozenset(f[i] for i in pair)
                seen.update((image, frozenset(neighbors) - image))
            # For a preferred pair the two bits are equal. The two other XORs have mean 2/3.
            targets.append(tuple(0 if i == j else 2 for i in range(3)))
        yield g, targets


def columns(g, edges):
    """List the even masks and the minimal sets of double edges that connect the children."""
    index = {edge: i for i, edge in enumerate(edges)}
    space = [0]
    for cycle in nx.cycle_basis(g):
        mask = sum(
            1 << index[tuple(sorted(edge))] for edge in nx.utils.pairwise(cycle, cyclic=True)
        )
        space += [s ^ mask for s in space]
    # The first four edges lead to the root.
    for s in space:
        parts = nx.utils.UnionFind(range(1, len(g)))
        for i, edge in enumerate(edges[4:], 4):
            if s >> i & 1:
                parts.union(*edge)
        count = len(list(parts.to_sets()))
        links = {}
        for i, (u, v) in enumerate(edges[4:], 4):
            if parts[u] != parts[v]:
                links[i] = parts[u], parts[v]
        for tree in combinations(links, count - 1):
            forest = nx.utils.UnionFind()
            for i in tree:
                u, v = links[i]
                if forest[u] == forest[v]:
                    break
                forest.union(u, v)
            else:
                yield s, sum(1 << i for i in tree)


def outcomes(g):
    """Verify each outcome and compute the three split indicators at each vertex."""
    edges = sorted(tuple(sorted(e)) for e in g.edges())
    masks = list(columns(g, edges))
    for s, d in masks:
        cut = nx.Graph()
        cut.add_nodes_from(g)
        cut.add_edges_from(edge for i, edge in enumerate(edges) if s >> i & 1)
        if any(k % 2 for _, k in cut.degree) or s & d or d & 15:
            raise ArithmeticError("Invalid parity mask or double edge.")
        cut.remove_node(0)
        cut.add_edges_from(edge for i, edge in enumerate(edges) if d >> i & 1)
        if not nx.is_connected(cut):
            raise ArithmeticError("Disconnected interior.")
    odd, double = np.array(masks, dtype=np.int64).T
    bits = odd >> np.arange(len(edges))[:, None] & 1
    copies = double >> np.arange(4, len(edges))[:, None] & 1
    scores = []
    for v in range(len(g)):
        i, *rest = [i for i, edge in enumerate(edges) if v in edge]
        scores.append(bits[i] ^ bits[rest])
    return bits, copies, np.array(scores)


def test(bits, copies, scores, target, splits):
    """Minimize the largest double probability and verify the witness with integers."""
    n = bits.shape[1]
    selected = scores[np.arange(1, len(scores)), list(splits)]
    equal = np.vstack((np.ones(n, dtype=int), 2 * bits, 3 * scores[0], 3 * selected))
    rhs = np.array([1] * (1 + len(bits)) + list(target) + [2] * len(splits))
    other = np.array([row for v, k in enumerate(splits, 1)
                      for j, row in enumerate(scores[v]) if j != k])
    upper = np.vstack((copies, 3 * other))
    cap = np.array([0] * len(copies) + [2] * len(other))
    multiplier = [-1] * len(copies) + [0] * len(other)
    result = linprog(
        [0] * n + [1],
        A_eq=np.column_stack((equal, np.zeros(len(equal)))),
        b_eq=rhs,
        A_ub=np.column_stack((upper, multiplier)),
        b_ub=cap,
        method="highs",
    )
    if not result.success:
        raise ArithmeticError((target, splits, result.message))
    support = np.flatnonzero(result.x[:-1] > 1e-10)
    weights, scale = integer_scale(result.x[support])
    if min(weights) < 0 or not np.all(equal[:, support] @ weights == rhs.astype(object) * scale):
        raise ArithmeticError("The root, split or bit probabilities differ.")
    if max(other[:, support] @ weights) * 3 > 2 * scale:
        raise ArithmeticError("An alternative split exceeds the bound.")
    largest = Fraction(max(copies[:, support] @ weights), scale)
    if largest > Fraction(1, 12):
        raise ArithmeticError((target, splits, largest))
    return largest


def main():
    """Report the largest double probability in the verified witnesses."""
    total = 0
    for graph in graphs():
        n = len(graph)
        if min(nx.cut_size(graph, s) for k in range(2, n // 2 + 1)
               for s in combinations(graph, k)) < 6:
            raise ArithmeticError("Invalid degree cut.")
        for g, targets in root_cases(graph):
            data = outcomes(g)
            largest = max(test(*data, t, p) for t in targets for p in product(range(3), repeat=n-1))
            count = len(targets) * 3 ** (n - 1)
            total += count
            print(n, sorted(g.edges()), count, largest, flush=True)
    print("Verified cases", total)


if __name__ == "__main__":
    main()
