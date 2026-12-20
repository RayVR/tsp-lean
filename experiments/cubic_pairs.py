"""Check connector laws on cubic graphs with doubled paths of two lengths."""

from collections import Counter
from fractions import Fraction
from itertools import combinations

import networkx as nx
from complementary import check_law


def edge(a, b):
    """Give an undirected edge one order."""
    return (min(a, b), max(a, b))


def covers(g, hamiltonian):
    """List the six matchings for the Petersen graph or the cube."""
    matchings = []
    for chosen in combinations(g.edges(), len(g) // 2):
        if not nx.is_perfect_matching(g, set(chosen)):
            continue
        complement = g.copy()
        complement.remove_edges_from(chosen)
        if not hamiltonian:
            assert not nx.is_connected(complement)
        if nx.is_connected(complement) == hamiltonian:
            matchings.append({edge(a, b) for a, b in chosen})
    assert len(matchings) == 6
    return matchings


def large():
    """Substitute a Petersen graph with one vertex absent for each black cube vertex."""
    cube = nx.cubical_graph()
    black, white = map(sorted, nx.bipartite.sets(cube))
    packs = covers(cube, True)
    p = nx.petersen_graph()
    small = covers(p, False)
    ports = sorted(p[9])
    p.remove_node(9)
    g = nx.Graph()
    g.add_nodes_from(range(40))
    matchings = [set() for _ in packs]
    for t, u in enumerate(black):
        vertex = range(9 * t, 9 * t + 9)

        g.add_edges_from((vertex[i], vertex[j]) for i, j in p.edges)
        for a, v in zip(ports, sorted(cube[u])):
            link = edge(vertex[a], 36 + white.index(v))
            g.add_edge(*link)
            local = [m for m in small if (a, 9) in m]
            chosen = [m for m, c in zip(matchings, packs) if edge(u, v) in c]
            assert len(local) == len(chosen) == 2
            for out, inside in zip(chosen, local):
                out.add(link)
                out.update((vertex[i], vertex[j]) for i, j in inside if j != 9)
    return g, matchings


def groups(g, matched):
    """Return the matching edges that can join each local cycle to the other cycles."""
    rest = g.copy()
    rest.remove_edges_from(matched)
    parts = sorted(nx.connected_components(rest), key=len)
    assert len(parts) == len(g) // 10 + 1
    groups = []
    for block in parts[:-1]:
        choices = sorted(e for e in matched if len(set(e) & block) == 1)
        assert len(choices) == 5
        assert all(len(set(e) & parts[-1]) == 1 for e in choices)
        groups.append(choices)
    return groups


def inflation(g, matchings, length):
    """Construct the graph and a list of equally likely complementary pairs."""
    assert nx.edge_connectivity(g) == 3 and set(dict(g.degree).values()) == {3}
    assert all(nx.is_perfect_matching(g, m) for m in matchings)
    assert Counter(e for m in matchings for e in m) == {
        edge(a, b): 2 for a, b in g.edges
    }
    copies = 10 * (length + 1)
    bound = 5 * length + 2
    miss = 5 * (length + 1) + 3
    ports = [(u, v) for u in g for v in sorted(g[u])]
    idx = {p: i for i, p in enumerate(ports)}
    arcs = []
    # The three incident rails at each triangle follow the same cyclic order.
    turn = {}
    for u in g:
        a, b, c = [idx[u, v] for v in sorted(g[u])]
        for i, j in ((a, b), (b, c), (c, a)):
            turn[i] = j
            arcs.append((i, j))
    paths = {}
    start = len(ports)
    for u, v in sorted(edge(a, b) for a, b in g.edges):
        path = [idx[u, v], *range(start, start + length - 1), idx[v, u]]
        start += length - 1
        paths[u, v] = list(range(len(arcs), len(arcs) + 2 * length, 2))
        for pair in nx.utils.pairwise(path):
            arcs.extend([pair, pair])
    columns = []
    for match in matchings:
        red = [set() for _ in range(copies)]
        fixes = [set() for _ in range(copies)]
        tree = {e: set() for e in match}
        for choices in groups(g, match):
            for j, e in enumerate(choices):
                tree[e] = set(range(j, copies, len(choices)))
        for (u, v), path in paths.items():
            if (u, v) not in match:
                for row in red:
                    row.update(path)
                continue
            # Assign exactly two different omissions to each row outside the tree.
            rest = sorted(set(range(copies)) - tree[u, v])
            skip = []
            offset = 0
            for amount in [miss, *[6] * length, miss]:
                assert amount <= len(rest)
                skip.append({rest[(offset + j) % len(rest)] for j in range(amount)})
                offset += amount
            assert offset == 2 * len(rest)
            first = [
                next((i for i, s in enumerate(skip) if t in s), None)
                for t in range(copies)
            ]
            for i, e in enumerate(path, 1):
                used = 0
                for t in range(copies):
                    if first[t] != i:
                        red[t].update((e, e + 1))
                    if t not in skip[i]:
                        fixes[t].add(e + used % 2)
                        used += 1
            for key, pos in [((u, v), 0), ((v, u), length + 1)]:
                p = idx[key]
                for t in range(copies):
                    if first[t] == pos:
                        red[t].add(turn[p])
                    else:
                        red[t].update((p, turn[turn[p]]))
                    if t not in skip[pos]:
                        fixes[t].add(turn[turn[p]])
        columns.extend(zip(red, fixes))
    assert all(len(h) == len(g) // 10 * bound for mask, h in columns)
    return arcs, columns


if __name__ == "__main__":
    petersen = nx.petersen_graph()
    for g, matchings in [(petersen, covers(petersen, False)), large()]:
        for length in (7, 13):
            edges, columns = inflation(g, matchings, length)
            ratio = Fraction(5 * length + 2, 30 * (length + 1))
            check_law(f"core {len(g)}, length {length}", edges, columns, ratio)
