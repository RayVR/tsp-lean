"""Minimize a signed edge cost over triple projections with exact LP checks."""

from fractions import Fraction
from itertools import combinations, permutations
from math import factorial, lcm

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix


def integer_scale(values):
    """Recover integer numerators before the primal and dual checks."""
    nonzero = np.flatnonzero(values)
    entries = [Fraction(float(values[i])).limit_denominator(1_000_000) for i in nonzero]
    scale = lcm(*(x.denominator for x in entries))
    result = np.zeros(len(values), dtype=object)
    result[nonzero] = [int(x * scale) for x in entries]
    return result, scale


def tour_indices(n, edges):
    """Index the edges and list each tour once with city zero first."""
    index = np.zeros((n, n), dtype=np.int16)
    for k, (i, j) in enumerate(edges):
        index[i, j] = index[j, i] = k
    walks = np.array(
        [(0, *p, 0) for p in permutations(range(1, n)) if p[0] < p[-1]], dtype=np.int16
    )
    if len(walks) != factorial(n - 1) // 2:
        raise ArithmeticError("Incorrect tour count.")
    return index, index[walks[:, :-1], walks[:, 1:]]


def triple_program(n):
    """Construct the degree equations and all proper subset bounds for one size.

    The solver takes costs in lexicographic edge order. It returns the exact
    optimum and the two witnesses. Integer arithmetic checks both witnesses.
    """
    vertices = range(n)
    edges = list(combinations(vertices, 2))
    triples = list(combinations(vertices, 3))
    shores = [s for k in range(3, n) for s in combinations(vertices, k)]
    degree = np.array([[i in t for t in triples] for i in vertices], dtype=int)
    incidence = np.array(
        [[set(e) <= set(t) for t in triples] for e in edges], dtype=int
    )
    inside = np.array([[set(t) <= set(s) for t in triples] for s in shores], dtype=int)
    cap = np.array([len(s) - 2 for s in shores], dtype=object)
    # Degree equations imply equality on each shore of size n - 1.
    ub = csr_matrix(inside[:-n])
    rhs = cap[:-n].astype(int)

    def solve(cost):
        """Find the minimum and require equal rational primal and dual values."""
        if len(cost) != len(edges) or not np.issubdtype(
            np.asarray(cost).dtype, np.integer
        ):
            raise ValueError("Expected one integer cost per edge.")
        c = np.asarray(cost).astype(object) @ incidence
        lp = linprog(c, ub, rhs, degree, np.full(n, 3), method="highs-ds")
        if not lp.success:
            raise ArithmeticError(lp.message)
        x, q = integer_scale(lp.x)
        dual, d = integer_scale(np.r_[lp.eqlin.marginals, -lp.ineqlin.marginals])
        p, z = dual[:n], dual[n:]
        active = np.flatnonzero(x)
        priced = np.flatnonzero(z)
        if min(x) < 0 or np.any(degree @ x != 3 * q):
            raise ArithmeticError("Invalid triple weights or degrees.")
        if np.any(inside[:, active] @ x[active] > q * cap):
            raise ArithmeticError("A proper subset has too much triple mass.")
        if min(z) < 0 or np.any(p @ degree - z[priced] @ inside[priced] > d * c):
            raise ArithmeticError("Invalid dual prices.")
        value = Fraction(c @ x, 3 * q)
        lower = Fraction(3 * sum(p) - z @ cap[:-n], 3 * d)
        if value != lower:
            raise ArithmeticError(f"Primal {value} differs from dual {lower}.")
        return value, x, q, p, [(shores[i], z[i]) for i in priced], d

    return edges, triples, incidence, solve
