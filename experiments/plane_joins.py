"""Test two necessary conditions on uniform spanning trees of square-free rings."""

from fractions import Fraction

from flint import fmpz_mat
from igraph import Graph


def plane_ring(blocks):
    """Redirect three disjoint incidence edges from each plane to the next one."""
    edges = []
    for b in range(blocks):
        for i in range(13):
            for d in (0, 1, 3, 9):
                q = (b + 1) % blocks if d == 0 and i in (0, 4, 8) else b
                edges.append((26 * b + i, 26 * q + 13 + (i + d) % 13))
    graph = Graph(26 * blocks, edges)
    assert graph.is_simple() and graph.is_bipartite() and graph.girth() == 6
    assert set(graph.degree()) == {4}
    # Every minimum cut separates 0 from some other vertex.
    arcs = graph.as_directed(mode="mutual")
    for sink in range(1, graph.vcount()):
        cuts = arcs.all_st_mincuts(0, sink)
        assert cuts and all(
            c.value == 4 and min(map(len, c.partition)) == 1 for c in cuts
        )
    return edges


def tree_histogram(n, edges, shore):
    """Count trees by the number of edges across a cut via the matrix-tree theorem."""
    base = fmpz_mat(n, n)
    change = fmpz_mat(n, n)
    degree = 0
    for u, v in edges:
        crosses = (u in shore) != (v in shore)
        degree += crosses
        matrix = change if crosses else base
        matrix[u, u] += 1
        matrix[v, v] += 1
        matrix[u, v] -= 1
        matrix[v, u] -= 1
    # Delete the last row and column. The cut edges have weight z.
    base = fmpz_mat([row[:-1] for row in base.tolist()[:-1]])
    change = fmpz_mat([row[:-1] for row in change.tolist()[:-1]])
    values = range(degree + 1)
    powers = fmpz_mat([[z**k for k in values] for z in values])
    counts = fmpz_mat([[(base + z * change).det()] for z in values])
    coeffs = powers.solve(counts)
    hist = [int(coeffs[k, 0]) for k in values]
    assert powers * fmpz_mat([[v] for v in hist]) == counts
    assert hist[0] == 0 and min(hist) >= 0
    return hist


def verify(blocks):
    """Compare the exact lower bound on each mean cut load with its budget."""
    n = 26 * blocks
    edges = plane_ring(blocks)
    vertex = tree_histogram(n, edges, {4})
    block = tree_histogram(n, edges, set(range(26)))
    assert len(vertex) == 5 and len(block) == 7 and sum(vertex) == sum(block)
    for hist in (vertex, block):
        size = len(hist) - 1
        lower = Fraction(sum((k + k % 2) * v for k, v in enumerate(hist)), sum(hist))
        assert (lower > Fraction(2 * size, 3)) == (size == 6 or blocks == 20)
        print(n, size, f"{float(lower):.12f}", lower)


if __name__ == "__main__":
    for count in (10, 20):
        verify(count)
