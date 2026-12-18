"""Compare the minimum tour factors with and without prescribed turns."""

from fractions import Fraction
from hashlib import sha256
from io import BytesIO
from itertools import combinations
from math import lcm
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from triple_hull import integer_scale, tour_indices

# Vertices of the Subtour Polytope, https://doi.org/10.60507/FK2/JK95PC, version 3.
FILES = {
    6: (2, "63b480d51ab220600050a4c3a4b564dc5080216691b20292802c2edf4fecd27c"),
    7: (3, "887971d6ae19751168da9f62daf653991be2bf0f7b717b311d1c6d01d741c605"),
    8: (13, "a15740257d58751cd59c700f81408cec770ce51496e6ef80261f32fdd7e358d6"),
    9: (56, "a3a19f62870837af1cec459e6e916788695571d6b0e068557f8f065958f102ac"),
    10: (462, "f89fa15db7d089c5620e674e160abd501ba66f55347554c9aa872412bc77cf31"),
    11: (4973, "f4501d69d8308630177510fa85859260f557644a13e1ae7f3f563e2db622dec9"),
}


def points(n, edges):
    """Read the rational edge weights and check all subtour constraints."""
    count, digest = FILES[n]
    data = Path(f"vertices{n}.txt").read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError("Unexpected Bonn file.")
    rows = np.loadtxt(BytesIO(data), dtype=str, comments="c")
    if rows.shape != (count, len(edges)):
        raise ValueError("Unexpected number of rows or edges.")
    degrees = np.array([[v in e for e in edges] for v in range(n)], dtype=int)
    cuts = np.array(
        [
            [int((i in shore) != (j in shore)) for i, j in edges]
            for k in range(2, n - 1)
            for shore in combinations(range(1, n), k)
        ]
    )
    for row in rows:
        values = [Fraction(w) for w in row]
        q = lcm(*(w.denominator for w in values))
        x = np.array([int(w * q) for w in values])
        if min(x) < 0 or np.any(degrees @ x != 2 * q) or min(cuts @ x) < 2 * q:
            raise ValueError("Infeasible subtour point.")
        yield x, q


def model(x, q, index, kind):
    """Form the residual equations, arm totals and subset bounds.

    The input x stores q times the subtour point. Each unordered turn
    adds two arms and subtracts the shortcut. After the turn columns,
    the last column is for s = t - 1. Tour columns enter in optimize.
    """
    n = len(index)
    fixed = kind == "projected"
    if fixed:
        kind = "balanced"
    turns = [
        (v, a, b)
        for v in range(n)
        for a, b in combinations(range(n), 2)
        if v not in (a, b) and (kind == "free" or (x[index[v, a]] and x[index[v, b]]))
    ]
    arms = (
        [(v, a) for v in range(n) for a in range(n) if v != a and x[index[v, a]]]
        if kind in ("paired", "balanced")
        else []
    )
    row = {e: len(x) + 1 + j for j, e in enumerate(arms)}
    eq = np.zeros((len(x) + 1 + len(arms), len(turns) + 1), dtype=int)
    for k, (v, a, b) in enumerate(turns):
        eq[index[v, a], k] = eq[index[v, b], k] = q
        eq[index[a, b], k] = -q
        if arms:
            eq[row[v, a], k] = eq[row[v, b], k] = q
    eq[: len(x), -1] = -x
    for e, j in row.items():
        eq[j, -1] = -x[index[e]]
    rhs = np.zeros(len(eq), dtype=int)
    rhs[: len(x)] = x
    rhs[len(x)] = 1
    if fixed:
        # Fix s = 1/3 to test the triple projection.
        eq = np.vstack((eq, np.zeros(eq.shape[1], dtype=int)))
        eq[-1, -1] = 3
        rhs = np.append(rhs, 1)
    shores = (
        [s for k in range(3, n) for s in combinations(range(n), k)]
        if kind == "balanced"
        else []
    )
    ub = np.zeros((len(shores), len(turns) + 1), dtype=int)
    if shores:
        membership = np.array([[i in s for i in range(n)] for s in shores])
        ub[:, :-1] = membership[:, turns].all(axis=2)
        ub[:, -1] = 2 - membership.sum(axis=1)
    allowed = (x > 0) | (eq[: len(x), :-1] < 0).any(axis=1)
    return turns, eq, rhs, ub, allowed


def optimize(x, q, index, tours, kind):
    """Return the minimum factor, its positive tours and the dual edge costs.

    Add tour columns until the integer certificates agree. The edge
    prices use a common positive scale.
    """
    _, eq, rhs, ub, allowed = model(x, q, index, kind)
    m = len(x)
    if not allowed.all():
        tours = tours[allowed[tours].all(axis=1)]
    count = len(tours)
    if count == 0:
        raise ArithmeticError("No tour in the allowed support.")
    score = x[tours].sum(axis=1)
    selected = score >= np.partition(score, -min(96, count))[-min(96, count)]
    # Use temporary variables for edges until the tour set suffices.
    extra = np.eye(len(eq), m, dtype=int)
    base = np.column_stack((eq, extra, -extra))
    while True:
        chosen = tours[selected]
        columns = np.zeros((len(eq), len(chosen)), dtype=int)
        columns[chosen, np.arange(len(chosen))[:, None]] = q
        columns[m, :] = 1
        mat = np.column_stack((base, columns))
        cost = np.zeros(mat.shape[1])
        cost[eq.shape[1] - 1] = 1
        cost[eq.shape[1] : base.shape[1]] = 8
        bounds = None
        if len(ub):
            bounds = csr_matrix(np.pad(ub, ((0, 0), (0, mat.shape[1] - ub.shape[1]))))
        lp = linprog(
            cost,
            bounds,
            np.zeros(len(ub)) if len(ub) else None,
            csr_matrix(mat),
            rhs,
            method="highs-ds",
        )
        if not lp.success:
            raise ArithmeticError(lp.message)
        pi = lp.eqlin.marginals
        value = q * pi[:m][tours].sum(axis=1) + pi[m]
        violated = (~selected) & (value > 1e-8)
        if not violated.any():
            break
        candidates = value[violated]
        k = min(96, len(candidates))
        high = np.partition(candidates, -k)[-k]
        selected[np.flatnonzero(violated & (value >= high))[:192]] = True
    a, d = integer_scale(lp.x)
    if min(a) < 0 or any(a[eq.shape[1] : base.shape[1]]):
        raise ArithmeticError("Artificial or negative primal weights.")
    active = np.flatnonzero(a)
    turns_s = a[: eq.shape[1]]
    if np.any(mat[:, active] @ a[active] != d * rhs.astype(object)) or np.any(
        ub @ turns_s > 0
    ):
        raise ArithmeticError("Infeasible primal certificate.")
    prices, den = integer_scale(np.r_[pi, lp.ineqlin.marginals])
    lam, beta = prices[: len(eq)], prices[len(eq) :]
    lhs = lam @ eq + beta @ ub
    if any(beta > 0) or any(lhs[:-1] > 0) or lhs[-1] > den:
        raise ArithmeticError("Infeasible dual turn prices.")
    if len(index) * max(abs(lam[:m])) >= 2**62:
        raise ArithmeticError("Tour prices exceed integer range.")
    best = int(lam[:m].astype(np.int64)[tours].sum(axis=1).max())
    if q * best + lam[m] > 0:
        raise ArithmeticError("Infeasible dual tour prices.")
    s = Fraction(turns_s[-1], d)
    if s != Fraction(lam @ rhs, den):
        raise ArithmeticError("Primal and dual certificates disagree.")
    return 1 + s, chosen[a[base.shape[1] :] > 0], -q * lam[:m]


if __name__ == "__main__":
    print("cities row denominator free support proportional balanced projected")
    for n in FILES:
        edges = list(combinations(range(n), 2))
        index, tours = tour_indices(n, edges)
        for number, (x, q) in enumerate(points(n, edges), 1):
            values = [
                optimize(x, q, index, tours, kind)[0]
                for kind in ("free", "support", "paired", "balanced", "projected")
            ]
            if values[-1] != Fraction(4, 3) or values != sorted(values):
                raise ArithmeticError((n, number, values))
            print(n, number, q, *values, flush=True)
