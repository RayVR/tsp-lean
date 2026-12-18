"""Tabulate positive input arms that vanish on the entire optimal face."""

import csv
import json
from fractions import Fraction
from itertools import combinations
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
from triple_hull import integer_scale, tour_indices
from turn_factors import model, optimize, points


def face(x, q, index, tours, kind):
    """Find an array and a cost that are strictly complementary on the turns."""
    factor, chosen, base_cost = optimize(x, q, index, tours, kind)
    turns, eq, _, _, allowed = model(x, q, index, kind)
    # Omitted edges can have cost 2n times the maximum absolute price.
    # This puts each tour with an omitted edge above all compatible tours.
    if not allowed.all():
        tours = tours[allowed[tours].all(axis=1)]
    m = len(x)
    k = len(turns)
    # Scale the mixture at the exact minimum. Its total is the denominator
    # of the factor times D, where D ≥ 1 is the last variable before the tours.
    # Each flag in [0,1] is at most the mass of its turn.
    C = np.zeros((m + 1, 2 * k + 1), dtype=int)
    C[:, :k] = eq[:, :k]
    C[:m, -1] = -factor.numerator * x
    C[m, -1] = -factor.denominator
    obj = np.r_[np.zeros(k), -np.ones(k), 0]
    bounds = [(0, None)] * k + [(0, 1)] * k + [(1, None)]
    side = np.column_stack((-np.eye(k), np.eye(k), np.zeros(k)))
    while True:
        mat = np.zeros((m + 1, len(chosen)), dtype=int)
        mat[chosen, np.arange(len(chosen))[:, None]] = q
        mat[m, :] = 1
        A = np.column_stack((C, mat))
        U = csr_matrix(np.pad(side, ((0, 0), (0, len(chosen)))))
        lp = linprog(
            np.r_[obj, np.zeros(len(chosen))],
            U,
            np.zeros(k),
            csr_matrix(A),
            np.zeros(m + 1),
            bounds + [(0, None)] * len(chosen),
            method="highs-ds",
        )
        if not lp.success:
            raise ArithmeticError(lp.message)
        y = lp.eqlin.marginals
        values = q * y[:m][tours].sum(axis=1) + y[m]
        nbad = min(128, np.count_nonzero(values > 1e-8))
        if nbad == 0:
            break
        chosen = np.vstack((chosen, tours[np.argpartition(values, -nbad)[-nbad:]]))
    counts, _ = integer_scale(lp.x)
    active = np.flatnonzero(counts)
    if counts[2 * k] <= 0 or min(counts) < 0 or any(A[:, active] @ counts[active]):
        raise ArithmeticError("Invalid turn or tour distribution.")
    total = counts[2 * k] * factor.denominator
    a = counts[:k]
    if sum(counts[2 * k + 1 :]) != total:
        raise ArithmeticError("Incorrect tour count.")
    # A triangle is tight if and only if the turn has positive weight.
    # If necessary, add a positive multiple of the first optimal cost.
    lam, _ = integer_scale(y)
    cost = -q * lam[:m]
    if factor == 1:
        cost = np.ones(m, dtype=object)
    elif cost @ x <= 0:
        cost = cost + (1 - cost @ x) * base_cost
    if cost @ x <= 0:
        raise ArithmeticError("Nonpositive objective.")
    if len(index) * max(abs(cost)) >= 2**62:
        raise ArithmeticError("Prices exceed integer range.")
    best = int(cost.astype(np.int64)[tours].sum(axis=1).min())
    if q * best != factor * (cost @ x):
        raise ArithmeticError("The cost does not expose the optimum.")
    slack = (cost @ eq[:m, :k]) // q
    if any(slack < 0) or np.any((slack == 0) != (a > 0)):
        raise ArithmeticError("Strict complementarity fails.")
    if kind == "free" and any(cost < 0):
        raise ArithmeticError("Negative global metric.")
    arms = {
        (i, j): [0, None]
        for i in range(len(index))
        for j in range(len(index))
        if i != j and x[index[i, j]]
    }
    for (v, i, j), z, p in zip(turns, a, slack, strict=True):
        for e in ((v, i), (v, j)):
            if e in arms:
                b, l = arms[e]
                arms[e] = [b + z, p if l is None else min(l, p)]
    return factor, {
        e: (Fraction(z, total), Fraction(p, best)) for e, (z, p) in arms.items()
    }


def compare(n, writer, summary):
    """List the arm weights, minimum slacks and nontrivial tight cuts."""
    edges = list(combinations(range(n), 2))
    index, tours = tour_indices(n, edges)
    shores = [set(z) for k in range(2, n - 1) for z in combinations(range(1, n), k)]
    cuts = np.array([[(i in s) != (j in s) for i, j in edges] for s in shores])
    all_cities = set(range(n))
    for ix, (x, q) in enumerate(points(n, edges), 1):
        factor, global_arms = face(x, q, index, tours, "free")
        local, support = face(x, q, index, tours, "support")
        tight = [shores[k] for k in np.flatnonzero(cuts @ x == 2 * q)]
        forced = [
            " ".join(f"{v}>{a}" for (v, a), (w, _) in group.items() if w == 0)
            for group in (global_arms, support)
        ]
        shore_names = json.dumps([sorted(s) for s in tight])
        summary.writerow((n, ix, q, factor, local, *forced, shore_names))
        for (v, a), (z, p) in global_arms.items():
            zu, pu = support[v, a]
            at_city = [s if v in s else all_cities - s for s in tight]
            label = json.dumps([sorted(s) for s in at_city])
            writer.writerow(
                (
                    n,
                    ix,
                    v,
                    a,
                    Fraction(x[index[v, a]], q),
                    factor,
                    local,
                    z,
                    p,
                    zu,
                    pu,
                    len(tight),
                    sum(a not in s for s in at_city),
                    label,
                )
            )


if __name__ == "__main__":
    with (
        Path("turn_arms.csv").open("w", newline="") as log,
        Path("zero_arms.csv").open("w", newline="") as out,
    ):
        summary = csv.writer(out, lineterminator="\n")
        summary.writerow(
            (
                "n",
                "row",
                "denominator",
                "t",
                "support_t",
                "zeros",
                "support_zeros",
                "shores_without_zero",
            )
        )
        writer = csv.writer(log, lineterminator="\n")
        writer.writerow(
            (
                "n",
                "row",
                "v",
                "a",
                "x",
                "t",
                "support_t",
                "U",
                "slack",
                "support_U",
                "support_slack",
                "tight",
                "separate",
                "shores_at_v",
            )
        )
        for n in range(6, 11):
            compare(n, writer, summary)
