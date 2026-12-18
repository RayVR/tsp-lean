"""Search for edges that prevent a path through the remaining cities."""

from argparse import ArgumentParser
import json
from pathlib import Path
from time import perf_counter

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import breadth_first_order, maximum_bipartite_matching

from instances import instances, matrix


def certificate(c, allowed, a, b):
    """Find a Hall obstruction after the tour edge from a to b.

    Each internal edge from x to y must satisfy the exchange inequality.
    A path on n-2 cities uses n-3 different successor assignments.
    """
    n = len(c)
    other = np.ones(n, dtype=bool)
    other[[a, b]] = False
    possible = allowed & (c[a, b] + c <= c[a, :, None] + c[b, :])
    possible[[a, b], :] = False
    possible[:, [a, b]] = False
    sinks = np.flatnonzero(other & ~possible.any(axis=1))
    if len(sinks) >= 2:
        return sinks[:2], np.flatnonzero(other)
    sources = np.flatnonzero(other & ~possible.any(axis=0))
    if len(sources) >= 2:
        return np.flatnonzero(other), sources[:2]
    matching = maximum_bipartite_matching(csr_matrix(possible), perm_type="row")
    matched = matching >= 0
    if matched.sum() >= n - 3:
        return None
    # An alternating path starts at a free row. A matched column leads to its row.
    # Row a acts as a temporary source because it has no incident assignment.
    transitions = np.zeros_like(possible)
    transitions[:, matching[matched]] = possible[:, matched]
    transitions[a] = other
    transitions[a, matching[matched]] = False
    rows = breadth_first_order(csr_matrix(transitions), int(a), directed=True,
                               return_predecessors=False)[1:]
    blocked = np.flatnonzero(other & ~possible[rows].any(axis=0))
    if len(rows) + len(blocked) < n:
        raise ArithmeticError("The matching obstruction has insufficient cardinality")
    return rows, blocked


def search(c):
    """Propagate proven exclusions in simultaneous rounds to a fixed point."""
    allowed = ~np.eye(len(c), dtype=bool)
    rounds = []
    while True:
        found = []
        for a, b in zip(*np.nonzero(np.triu(allowed, 1)), strict=True):
            cert = certificate(c, allowed, a, b)
            if cert is not None:
                rows, blocked = cert
                found.append([int(a), int(b), rows.tolist(), blocked.tolist()])
        if not found:
            return rounds
        for a, b, _, _ in found:
            allowed[a, b] = allowed[b, a] = False
        rounds.append(found)


def main():
    """Write the path obstruction witnesses for each matrix."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("suite", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for path in instances(args.suite):
        c = matrix(path)
        start = perf_counter()
        rounds = search(c)
        duration = perf_counter() - start
        data = {"name": path.stem, "rounds": rounds, "seconds": duration}
        (args.output / (path.stem + ".json")).write_text(
            json.dumps(data, separators=(",", ":")), encoding="utf-8")
        print(path.stem, list(map(len, rounds)), round(duration, 3), flush=True)


if __name__ == "__main__":
    main()
