"""Compute the least repair allowance for the two root price inequalities."""

from fractions import Fraction
from math import lcm
import sys

import networkx as nx
import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog

from degree_cuts import root_cases
from marked_roots import columns
from quartic_prices import cut_counts, price_oracle
from triple_hull import integer_scale


def numerators(values):
    """Use machine integers only if the scale and every partial sum fit."""
    a, d = integer_scale(values)
    if d + sum(abs(x) for x in a) < 2**56:
        a = a.astype(np.int64)
    return a, d


def exact_weights(matrix, rhs, solution, size):
    """Solve the active constraints on the positive support over the rationals."""
    # Only this expensive calculation needs the symbolic library.
    from sympy import Matrix

    support = np.flatnonzero(solution > 1e-9)
    rows = np.flatnonzero(np.abs(matrix @ solution - rhs) < 1e-8)
    active = matrix[rows][:, support]
    _, _, pivots = qr(active.T, pivoting=True, mode="economic")
    chosen = pivots[:len(support)]
    vector = Matrix(active[chosen].tolist()).inv() * Matrix(rhs[rows[chosen]].tolist())
    scale = lcm(*(int(t.q) for t in vector))
    x = np.zeros(size, dtype=object)
    for j, t in zip(support, vector, strict=True):
        if j < size:
            x[j] = int(t * scale)
    return x, scale


def root_load(edges, target, best, rates, labels, inner):
    """Test all marks with the supplied color classes and repair edges.

    The graph edges give the vertex count and the order for the certificate.
    The target selects the root test. The rows of rates give the pair differences.
    The labels give the components that the edges in inner can connect.
    Return a new maximum with its certificate only if the allowance exceeds best.
    """
    # With mass three, two rates of two force the third for a split root.
    # For the other test, only the rate of the omitted split must equal two.
    root = (0, 1) if target == (2, 2, 2) else (target.index(2),)
    n, m = len(edges) // 2, len(inner)
    q = np.column_stack((np.ones(len(rates), int), rates[:, root], rates[:, 3:]))
    b = np.full(q.shape[1], 2, int)
    b[0] = 3
    first = 1 + len(root)
    repairs, sizes = price_oracle(inner, labels, np.ones(m, int))
    pool = np.column_stack((q, repairs))[sizes <= 2]
    full = False
    witness = None
    # Each row gives the possible marks at one vertex. The boxes partition all marks.
    boxes = [np.ones((n - 1, 3), bool)]
    while boxes:
        box = boxes.pop()
        fixed = box & (box.sum(axis=1)[:, None] == 1)
        equal = np.r_[np.ones(first, bool), fixed.ravel()]
        prefer = first + np.flatnonzero((box & ~fixed).ravel())
        # For an unsettled vertex, penalize each deficit in the box.
        # Only exact equalities can close the box.
        required = equal.copy()
        required[prefer] = True
        limits = np.r_[np.flatnonzero(~required), len(b) + np.arange(m)]
        rhs = np.r_[b[~required], np.zeros(m, int)]
        extra = np.zeros((len(b) + m, len(prefer) + 1), int)
        extra[prefer, np.arange(len(prefer))] = 1
        extra[len(b):, -1] = -1
        while True:
            matrix = np.column_stack((pool.T, extra))
            fit = linprog(np.r_[np.zeros(len(pool)), np.full(len(prefer), 4), 1],
                          A_eq=matrix[:len(b)][required], b_eq=b[required],
                          A_ub=matrix[limits], b_ub=rhs, method="highs-ds")
            if not fit.success:
                if not full and fit.status == 2:
                    full = True
                    pool = np.vstack((pool, np.column_stack((q, repairs))[sizes > 2]))
                    continue
                raise ArithmeticError(fit.message)

            for exact in (False, True):
                if exact:
                    x, d = exact_weights(matrix, np.r_[b, np.zeros(m, int)], fit.x, len(pool))
                else:
                    x, d = numerators(fit.x[:len(pool)])
                totals = x @ pool
                local = totals[:len(b)]
                demand = d * b.astype(x.dtype)
                if min(x) >= 0 and (local <= demand).all() and (local[equal] == demand[equal]).all():
                    break
            else:
                raise ArithmeticError("Incorrect local distribution")
            complete = (local[prefer] == 2 * d).all()
            load = Fraction(int(max(totals[len(b):])), 3 * d)
            if complete and load <= best:
                break

            # Calculate the minimum repair cost for each coloring.
            dual = np.zeros(len(b) + m)
            dual[np.flatnonzero(required)] = fit.eqlin.marginals
            dual[limits] = fit.ineqlin.marginals
            a, _ = numerators(dual)
            w = -a[len(b):]
            if min(w) < 0:
                raise ArithmeticError("Negative repair price")
            # Compare against the best current column. This removes the offset
            # in the coefficient of total mass after rational reconstruction.
            repair, cost = price_oracle(inner, labels, w)
            excess = q @ a[:len(b)] - cost
            improve = excess > max(pool @ a)
            if improve.any():
                pool = np.vstack((pool, np.column_stack((q[improve], repair[improve]))))
                continue

            # At most one positive coefficient at each star gives admissible signed prices.
            triples = a[first:len(b)].reshape(n - 1, 3)
            second = np.sort(triples, axis=1)[:, 1]
            if max(second) <= 0 and complete:
                a[0] -= max(excess)
                if sum(w) == 0 or load != Fraction(int(a[:len(b)] @ b), 3 * int(sum(w))):
                    raise ArithmeticError("The two bounds differ")
                best = load
                witness = edges, w.tolist(), triples.tolist()
                break

            # Test one mark and the remaining marks in different boxes.
            j = int(np.argmax(second)) if max(second) > 0 else int(
                (prefer[local[prefer] < 2 * d][0] - first) // 3)
            choices = np.flatnonzero(box[j])
            k = choices[np.argmax(triples[j, choices])]
            if len(choices) < 2:
                raise ArithmeticError("No other choice of mark")
            one = box.copy()
            one[j, :] = False
            one[j, k] = True
            box[j, k] = False
            boxes.extend((one, box))
            break
    return best, witness


def allowance(graph):
    """Test one root and one omission from each orbit of the graph."""
    best, witness, cases = Fraction(0), None, 0
    for h, choices in root_cases(graph):
        edges = sorted(tuple(sorted(e)) for e in h.edges())
        for choice in choices:
            target = (2, 2, 2) if min(choice) else tuple(2 if v == 0 else 1 for v in choice)
            best, record = root_load(edges, target, best, *columns(edges, target))
            if record:
                witness = record
            cases += 1
    return cases, best, witness


if __name__ == "__main__":
    for line in sys.stdin.buffer:
        g = nx.from_graph6_bytes(line.strip())
        if set(dict(g.degree).values()) != {4}:
            raise ValueError("Expected a quartic graph")
        if nx.edge_connectivity(g) == 4 and cut_counts(g)[0] == 0:
            count, value, prices = allowance(g)
            print(len(g), line.strip().decode(), count, value, prices, flush=True)
