"""Test the two price inequalities with paths to one or two fixed vertices."""

from fractions import Fraction
import sys

import networkx as nx
import numpy as np

from atom_prices import root_load
from degree_cuts import root_cases
from marked_roots import columns
from quartic_prices import cut_counts


def check(graph):
    """Test all marks for each root and each omission on this graph."""
    count = 0
    for h, choices in root_cases(graph):
        edges = sorted(tuple(sorted(e)) for e in h.edges())
        for choice in choices:
            split = min(choice) > 0
            target = (2, 2, 2) if split else tuple(2 if v == 0 else 1 for v in choice)
            rates, labels, _ = columns(edges, target)
            # Vertex zero is the root. The other vertices have indices from zero in labels.
            second = 0 if split else 1
            live = rates[:, 3:].reshape(len(rates), -1, 3).sum(2) > 0
            reach = (labels == labels[:, :, :1]) | (labels == labels[:, :, second : second + 1])
            # A vertex with two colors must have two paths. Each other vertex must have one.
            keep = (reach.sum(0) >= 1 + live.astype(int)).all(1)
            keep &= live[:, : second + 1].all(1)
            # Each sample must connect the selected vertices in one or two colors.
            # The single repair edge measures the loss of the other color.
            keep &= (labels[:, :, 0] == labels[:, :, second]).any(0)
            if not keep.any():
                raise ArithmeticError("No available coloring")
            pair = labels[:, keep, : second + 1]
            bound, _ = root_load(edges, target, Fraction(1, 3), rates[keep], pair, [(0, second)])
            if bound > Fraction(1, 3):
                raise ArithmeticError((edges, target, bound))
            count += 1
    return count


if __name__ == "__main__":
    for line in sys.stdin.buffer:
        g = nx.from_graph6_bytes(line.strip())
        if set(dict(g.degree).values()) != {4}:
            raise ValueError("Expected a quartic graph")
        if nx.edge_connectivity(g) == 4 and cut_counts(g)[0] == 0:
            print(len(g), line.strip().decode(), check(g), flush=True)
