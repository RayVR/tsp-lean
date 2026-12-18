"""Solve the Held–Karp relaxation and return a checked dual bound."""

from __future__ import annotations

import math
from fractions import Fraction
from typing import Any

import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix


_SEPARATION_TOLERANCE = 1e-8
_DUAL_SCALE = 1_000_000


def _canonical_cut(vertices: set[int], n: int) -> tuple[int, ...]:
    """Return one stable name for a cut and its complement."""
    side = tuple(sorted(vertices))
    complement = tuple(i for i in range(n) if i not in vertices)
    if len(side) < len(complement):
        return side
    if len(complement) < len(side):
        return complement
    return min(side, complement)


def _cut_value(x: np.ndarray, edges: list[tuple[int, int]], side: set[int]) -> float:
    """Return the weight of one cut."""
    return float(sum(x[e] for e, (i, j) in enumerate(edges) if (i in side) != (j in side)))


def _separate(
    x: np.ndarray,
    edges: list[tuple[int, int]],
    n: int,
) -> tuple[list[tuple[int, ...]], float]:
    """Return violated cuts from a Gomory–Hu tree and its minimum weight."""
    graph = nx.Graph()
    graph.add_nodes_from(range(n))
    graph.add_edges_from(
        (i, j, {"capacity": float(x[e])})
        for e, (i, j) in enumerate(edges) if x[e] > 0
    )
    tree = nx.gomory_hu_tree(graph, capacity="capacity")
    minimum = min(float(data["weight"]) for _, _, data in tree.edges(data=True))
    violated: list[tuple[int, ...]] = []
    for u, v, data in list(tree.edges(data=True)):
        if float(data["weight"]) >= 2.0 - _SEPARATION_TOLERANCE:
            continue
        tree.remove_edge(u, v)
        side = set(nx.node_connected_component(tree, u))
        tree.add_edge(u, v, **data)
        if not 1 < len(side) < n - 1:
            continue
        if _cut_value(x, edges, side) < 2.0 - _SEPARATION_TOLERANCE:
            violated.append(_canonical_cut(side, n))
    return violated, minimum


def _cut_matrix(
    cuts: list[tuple[int, ...]],
    edges: list[tuple[int, int]],
) -> csr_matrix:
    """Build the negated cut matrix for upper-form inequalities."""
    rows: list[int] = []
    columns: list[int] = []
    values: list[float] = []
    for row, cut in enumerate(cuts):
        side = set(cut)
        for column, (i, j) in enumerate(edges):
            if (i in side) != (j in side):
                rows.append(row)
                columns.append(column)
                values.append(-1.0)
    return coo_matrix((values, (rows, columns)), shape=(len(cuts), len(edges))).tocsr()


def _quantized_dual(
    costs: np.ndarray,
    edges: list[tuple[int, int]],
    cuts: list[tuple[int, ...]],
    potential: np.ndarray,
    cut_multipliers: np.ndarray,
) -> dict[str, Any]:
    """Quantize a dual and correct all negative reduced costs exactly."""
    p_num = [int(round(float(value) * _DUAL_SCALE)) for value in potential]
    cut_num = [
        max(0, int(round(float(value) * _DUAL_SCALE)))
        for value in cut_multipliers
    ]
    cut_sets = [set(cut) for cut in cuts]
    correction: list[dict[str, Any]] = []
    correction_total = 0
    for i, j in edges:
        cut_shift = sum(
            multiplier
            for side, multiplier in zip(cut_sets, cut_num, strict=True)
            if (i in side) != (j in side)
        )
        reduced_num = (
            int(costs[i, j]) * _DUAL_SCALE - p_num[i] - p_num[j] - cut_shift
        )
        if reduced_num < 0:
            amount = -reduced_num
            correction_total += amount
            correction.append({"edge": [i, j], "numerator": amount})
    lower_num = 2 * sum(p_num) + 2 * sum(cut_num) - correction_total
    exact_lower = Fraction(lower_num, _DUAL_SCALE)
    lower_float = math.nextafter(float(exact_lower), -math.inf)
    dual_cuts = [
        {
            "vertices": list(cut),
            "multiplier": numerator / _DUAL_SCALE,
            "numerator": numerator,
        }
        for cut, numerator in zip(cuts, cut_num, strict=True)
        if numerator
    ]
    return {
        "lower": lower_float,
        "lower_numerator": lower_num,
        "lower_denominator": _DUAL_SCALE,
        "potential_numerators": p_num,
        "cut_dual": dual_cuts,
        "upper_correction": correction,
    }


def held_karp(c: np.ndarray) -> dict[str, Any]:
    """Solve the symmetric Held–Karp LP.

    Args:
        c: A dense symmetric integer cost matrix with a zero diagonal.

    Returns:
        The objective, degree potentials, cut duals, solution, and an exact dual certificate.

    Raises:
        ValueError: The matrix does not satisfy the input requirements.
        RuntimeError: The LP solver or cut separation does not converge.
    """
    source = np.asarray(c)
    if source.ndim != 2 or source.shape[0] != source.shape[1]:
        raise ValueError("c must be a square matrix")
    n = int(source.shape[0])
    if n < 4:
        raise ValueError("c must contain at least four vertices")
    if not np.issubdtype(source.dtype, np.integer):
        raise ValueError("c must have an integer dtype")
    if not np.array_equal(source, source.T):
        raise ValueError("c must be symmetric")
    if np.any(np.diag(source) != 0):
        raise ValueError("c must have a zero diagonal")
    if not np.all(np.isfinite(source)):
        raise ValueError("c must contain finite values")
    integer_limit = np.iinfo(np.int64)
    if np.any(source < integer_limit.min) or np.any(source > integer_limit.max):
        raise ValueError("c must fit in signed 64-bit integers")

    costs = source.astype(np.int64, copy=False)
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
    objective = np.fromiter((costs[i, j] for i, j in edges), dtype=float)

    eq_rows: list[int] = []
    eq_columns: list[int] = []
    for column, (i, j) in enumerate(edges):
        eq_rows.extend((i, j))
        eq_columns.extend((column, column))
    degree_matrix = coo_matrix(
        (np.ones(len(eq_rows)), (eq_rows, eq_columns)),
        shape=(n, len(edges)),
    ).tocsr()

    cuts: list[tuple[int, ...]] = []
    known_cuts: set[tuple[int, ...]] = set()
    rounds = 0
    simplex_iterations = 0
    result = None
    minimum_cut = 0.0
    while True:
        rounds += 1
        cut_matrix = _cut_matrix(cuts, edges) if cuts else None
        cut_rhs = -2.0 * np.ones(len(cuts)) if cuts else None
        result = linprog(
            objective,
            A_ub=cut_matrix,
            b_ub=cut_rhs,
            A_eq=degree_matrix,
            b_eq=2.0 * np.ones(n),
            bounds=(0.0, 1.0),
            method="highs",
        )
        simplex_iterations += int(result.nit)
        if not result.success:
            raise RuntimeError(f"Held–Karp LP failed: {result.message}")
        violated, minimum_cut = _separate(result.x, edges, n)
        new_cuts = [cut for cut in violated if cut not in known_cuts]
        if not new_cuts:
            if minimum_cut < 2.0 - _SEPARATION_TOLERANCE:
                raise RuntimeError("cut separation stopped before convergence")
            break
        cuts.extend(new_cuts)
        known_cuts.update(new_cuts)
    potential = np.asarray(result.eqlin.marginals, dtype=float)
    if cuts:
        cut_multipliers = np.maximum(0.0, -np.asarray(result.ineqlin.marginals))
    else:
        cut_multipliers = np.zeros(0, dtype=float)
    certificate = _quantized_dual(
        costs,
        edges,
        cuts,
        potential,
        cut_multipliers,
    )
    if certificate["lower_numerator"] > math.ceil(
        (float(result.fun) + 1e-7) * certificate["lower_denominator"]
    ):
        raise RuntimeError("the corrected dual exceeds the primal objective")

    solution = [
        {"edge": [i, j], "value": float(result.x[e])}
        for e, (i, j) in enumerate(edges)
        if result.x[e] > _SEPARATION_TOLERANCE
    ]
    return {
        "potential": potential,
        "objective": float(result.fun),
        "iterations": rounds,
        "cuts": len(cuts),
        "simplex_iterations": simplex_iterations,
        "minimum_cut": minimum_cut,
        "solution": solution,
        **certificate,
    }
