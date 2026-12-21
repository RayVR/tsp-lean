"""Check three samples of equal weight on the small quartic atoms."""

import sys

import networkx as nx
import numpy as np
from complementary import all_pairs
from degree_cuts import root_cases
from quartic_prices import components, cut_counts


def cover(rows, free, fixed):
    """Check all extensions of the fixed marks by a case split."""
    # A set bit means that this triple fails for that mark.
    for bad in rows:
        if bad & fixed:
            continue
        # The triple works unless a vertex has one of the remaining bad marks.
        choices = bad & free
        while choices:
            bit = choices & -choices
            start = 3 * ((bit.bit_length() - 1) // 3)
            cover(rows, free & ~(7 << start), fixed | bit)
            choices ^= bit
        return
    raise ArithmeticError(("No triple for these fixed marks", fixed))


def test_triples(omit, states, bad, keep, n):
    """Use the first two samples to determine the third."""
    if omit:
        left = np.flatnonzero(keep & (states == 0))
        right = np.flatnonzero(keep & (states != 0) & (states != omit))
    else:
        left = np.flatnonzero(keep & (states == 1))
        right = np.flatnonzero(keep & (states == 2))
    # The row index in all_pairs gives the coefficients of the cycle basis.
    rows = set()
    for start in range(0, len(left), 128):
        i = left[start : start + 128, None]
        allowed = keep[i ^ right]
        # A mark fails only if its two edges have equal colors in each of the first two samples.
        failures = (bad[i] & bad[right])[allowed]
        if (failures == 0).any():
            return
        rows.update(map(int, np.unique(failures)))
    cover(sorted(rows, key=int.bit_count), (1 << (3 * (n - 1))) - 1, 0)


def check(graph):
    """Check each root test for all marks at the other vertices."""
    n = len(graph)
    count = 0
    for h, choices in root_cases(graph):
        edges = sorted(tuple(sorted(e)) for e in h.edges())
        masks = all_pairs(edges)
        stars = np.array([[i for i, e in enumerate(edges) if v in e] for v in range(n)])
        bits = masks[:, stars]
        if (bits.sum(2) % 2).any():
            raise ArithmeticError("Odd degree")
        diff = bits[:, :, :1] ^ bits[:, :, 1:]
        live = diff.any(2)
        state = np.where(live[:, 0], np.argmin(diff[:, 0], axis=1) + 1, 0)
        # Put the three possible marks of each vertex into consecutive bits.
        weights = 1 << np.arange(3 * (n - 1), dtype=np.int64)
        bad = (1 - diff[:, 1:].reshape(len(masks), -1)) @ weights
        # Loops replace the four root edges. Ignore the root component.
        labels = components([(0, 0)] * 4 + edges[4:], masks)
        for choice in choices:
            omit = choice.index(0) + 1 if min(choice) == 0 else 0
            a, b = edges[0][1], edges[omit][1]
            reach = (labels == labels[:, :, [a]]) | (labels == labels[:, :, [b]])
            keep = (reach[:, :, 1:].sum(0) == 1 + live[:, 1:]).all(1)
            keep &= live[:, a] & live[:, b]
            # The path from a to b can be missing only in the color of a monochromatic root.
            same = labels[:, :, a] == labels[:, :, b]
            other = same[1 - masks[:, 0], np.arange(len(masks))]
            keep &= same.all(0) | ((state == 0) & other)
            test_triples(omit, state, bad, keep, n)
            count += 1
    return count


if __name__ == "__main__":
    for line in sys.stdin.buffer:
        g = nx.from_graph6_bytes(line.strip())
        if not 5 <= len(g) <= 13 or set(dict(g.degree).values()) != {4}:
            raise ValueError("Expected a quartic graph with 5 to 13 vertices")
        if nx.edge_connectivity(g) == 4 and cut_counts(g)[0] == 0:
            print(len(g), line.strip().decode(), check(g), flush=True)
