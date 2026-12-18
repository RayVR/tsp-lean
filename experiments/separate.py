"""Search for a separating signed cost without a facet catalog."""

from fractions import Fraction
from itertools import combinations, permutations

import numpy as np
from scipy.optimize import linprog
from sympy import Matrix
from triple_hull import integer_scale, triple_program


def boundary(edges, y):
    """Test the rank and the two share conditions at cities 0, 1 and 2."""
    n = edges[-1][1] + 1
    weight = dict(zip(edges, y, strict=True))
    cols = [[weight[i, j] for i in range(3)] for j in range(3, n)]
    if Matrix(cols).rank() < 3:
        return False
    p = [[Fraction(x, sum(col)) for x in col] for col in cols if sum(col)]
    low = any(4 * min(col) < 1 for col in p)
    high = any(2 * max(col) > 1 for col in p)
    pair = any(2 * (u[i] + v[i]) < 1 for u, v in combinations(p, 2) for i in range(3))
    return low and (high or pair)


def confirm_mixture(tours, y, denominator):
    """Check a rational tour distribution against every projected edge."""
    allowed = np.asarray(y > 0)
    support = tours[allowed[tours].all(axis=1)]
    if not len(support):
        raise ArithmeticError("The projected support contains no tour.")
    matrix = np.zeros((len(support), len(y)), dtype=int)
    matrix[np.arange(len(support))[:, None], support] = 1
    lp = linprog(np.zeros(len(support)), A_eq=matrix.T, b_eq=y, method="highs-ds")
    if not lp.success:
        raise ArithmeticError((lp.message, y, denominator))
    weights, scale = integer_scale(lp.x)
    active = np.flatnonzero(weights)
    if min(weights) < 0 or sum(weights) != denominator * scale:
        raise ArithmeticError("Invalid total tour weight.")
    if np.any(weights[active] @ matrix[active] != scale * y):
        raise ArithmeticError("Tour weights do not reproduce the projected edges.")


def compare(n):
    """Compare exact triple and tour optima for signed and sparse costs."""
    edges, triples, incidence, solve = triple_program(n)
    index = np.zeros((n, n), dtype=int)
    for k, (i, j) in enumerate(edges):
        index[i, j] = index[j, i] = k
    # Use city zero as the start and one direction for each cycle.
    walks = np.array([(0, *p, 0) for p in permutations(range(1, n)) if p[0] < p[-1]])
    tours = index[walks[:, :-1], walks[:, 1:]]
    cut = np.array([int(i < 3 <= j) for i, j in edges])
    crossings = cut[tours].sum(axis=1)
    rng = np.random.default_rng(2026 + n)
    for family in ("signed", "sparse", "tie"):
        gaps = []
        tight = hard = 0
        for trial in range(256):
            c = rng.integers(-9, 10, len(edges))
            if family != "signed":
                # Charge for one or two of the three labels at each exterior city.
                for j in range(3, n):
                    c[index[rng.choice(3, 1 + (j + trial) % 2, replace=False), j]] += 24
            costs = c[tours].sum(axis=1)
            if family == "sparse":
                c += 64 * cut
                costs += 64 * crossings
            if family == "tie":
                # Make the best two-crossing and best higher-crossing tours tie.
                two = int(costs[crossings == 2].min())
                shift = max(
                    Fraction(two - int(costs[crossings == r].min()), r - 2)
                    for r in (4, 6)
                )
                a, b = shift.numerator, shift.denominator
                c = b * c + a * cut
                costs = b * costs + a * crossings
                if costs[crossings == 2].min() != costs[crossings > 2].min():
                    raise ArithmeticError("Tour costs differ after the shift.")
            best = int(costs.min())
            value, x, q, *_ = solve(c)
            if value < best:
                support = [(t, v) for t, v in zip(triples, x, strict=True) if v]
                raise ArithmeticError(
                    (n, family, trial, c.tolist(), best, value, q, support)
                )
            gaps.append(value - best)
            y = incidence @ x
            confirm_mixture(tours, y, 3 * q)
            if x[0] == q:
                tight += 1
                hard += int(boundary(edges, y))
        print(n, family, len(gaps), tight, hard, min(gaps), flush=True)


if __name__ == "__main__":
    for size in range(6, 11):
        compare(size)
