"""Recompute the certificate inequalities from each source matrix."""

from argparse import ArgumentParser
import csv
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from math import lcm
from pathlib import Path

import networkx as nx
import numpy as np
import tsplib95
from scipy.spatial.distance import cdist

from instances import instances, matrix


def check_lp(c, data):
    """Check rational primal feasibility and recompute a dual bound with integers."""
    n = len(c)
    edges = {tuple(row["edge"]): Fraction(row["value"]).limit_denominator(n*n)
             for row in data["solution"]}
    if len(edges) != len(data["solution"]):
        raise ValueError("Repeated edge in the LP solution")
    unit = lcm(*(x.denominator for x in edges.values()))
    graph = nx.Graph()
    graph.add_nodes_from(range(n))
    value = Fraction(0)
    for (a, b), x in edges.items():
        if not 0 <= a < b < n or not 0 < x <= 1:
            raise ValueError("Invalid edge or LP weight")
        graph.add_edge(a, b, weight=int(x * unit))
        value += int(c[a, b]) * x
    if any(d != 2 * unit for _, d in graph.degree(weight="weight")):
        raise ValueError("LP degree failure")
    if nx.stoer_wagner(graph)[0] < 2 * unit:
        raise ValueError("LP subtour failure")
    p = data["potential_numerators"]
    scale = data["lower_denominator"]
    if len(p) != n or type(scale) is not int or scale <= 0 or not all(type(x) is int for x in p):
        raise ValueError("Invalid LP scale or potential")
    dual = 2 * sum(p)
    reduced = {(a, b): scale * int(c[a, b]) - p[a] - p[b]
               for a, b in combinations(range(n), 2)}
    for entry in data["cut_dual"]:
        side = set(entry["vertices"])
        weight = entry["numerator"]
        if not side or not side < set(range(n)) or type(weight) is not int or weight < 0:
            raise ValueError("Invalid cut multiplier")
        dual += 2 * weight
        for a in side:
            for b in set(range(n)) - side:
                reduced[min(a, b), max(a, b)] -= weight
    dual += sum(min(0, r) for r in reduced.values())
    if dual != data["lower_numerator"] or Fraction(dual, scale) > value:
        raise ValueError("LP lower bound failure")
    return value, Fraction(dual, scale)


def check_stars(c, triples, surrogate=None, lengths=None, scale=1):
    """Check every proposed star directly in the two directions with Python integers."""
    pairs = set()
    for a, b, x in triples:
        if not 0 <= a < b < len(c) or x in (a, b) or x not in range(len(c)) or (a, b) in pairs:
            raise ValueError("Invalid edge or star witness")
        pairs.add((a, b))
        for y in set(range(len(c))) - {a, b, x}:
            for i, j in ((x, y), (y, x)):
                gain = int(c[a, b]) + int(c[i, j]) - int(c[a, i]) - int(c[b, j])
                if gain <= 0:
                    raise ValueError("Nonpositive true exchange")
                if surrogate is not None:
                    estimate = (int(surrogate[a, b]) + int(surrogate[i, j])
                                - int(surrogate[a, i]) - int(surrogate[b, j]))
                    if abs(scale * gain - estimate) >= estimate:
                        raise ValueError("Insufficient local margin")
                if lengths is not None and (int(lengths[a, b]) + int(lengths[i, j])
                                           <= scale * (int(c[a, i]) + int(c[b, j]))):
                    raise ValueError("Insufficient projected margin")
    return pairs


def check_tour(path, c, excluded):
    """Compare the eliminated edges with the supplied tour, if one exists."""
    tour_file = path.with_suffix(".opt.tour")
    if not tour_file.exists():
        return None
    order = [v - 1 for v in tsplib95.load(tour_file).tours[0]]
    if sorted(order) != list(range(len(c))):
        raise ValueError("Invalid reference tour")
    total = 0
    for a, b in zip(order, order[1:] + order[:1], strict=True):
        if (min(a, b), max(a, b)) in excluded:
            raise ValueError("A reference tour uses an excluded edge")
        total += int(c[a, b])
    return total


def check_cut(c, record):
    """Check a nontrivial partition and each displayed residual slack."""
    left, right, dirty = record["left"], record["right"], record["dirty"]
    if (sorted(left + right + dirty) != list(range(len(c))) or min(len(left), len(right)) < 3
            or len(dirty) != record["k"]):
        raise ValueError("Invalid cut or dirty set")
    scale = record["scale"]
    if type(scale) is not int or scale <= 0:
        raise ValueError("Invalid cut scale")
    bounds = {}
    for name, p in record["potentials"].items():
        if len(p) != len(c) or not all(type(v) is int for v in p):
            raise ValueError("Invalid cut potential")

        def residual(a, b):
            return scale * int(c[a, b]) - p[a] - p[b]

        l = max(residual(a, b) for a, b in combinations(left, 2))
        r = max(residual(a, b) for a, b in combinations(right, 2))
        h = min(residual(a, b) for a in left for b in right)
        if 2*h - l - r != record["residual_slack"][name]:
            raise ValueError("Incorrect cut slack")
        bounds[name] = (l, r, h)
    l, r, h = bounds["cut_lp"]
    if l + r >= 2*h:
        raise ValueError("The cut LP did not give a strict certificate")
    return l, r, h


def inspect_record(path, record):
    """Produce one summary row and one input for the Lean checks."""
    c = matrix(path)
    if (sha256(path.read_bytes()).hexdigest() != record["sha256"]
            or path.stem != record["name"] or len(c) != record["n"]):
        raise ValueError("Incorrect input file")
    value, lower = check_lp(c, record["held_karp"])
    bounds = check_cut(c, record)
    ceiling = check_stars(c, record["stars"])
    scale = record["scale"]
    counts = {}
    for method, data in record["methods"].items():
        z = np.array(data["coordinates"])
        if z.shape != (len(c), 8) or not np.isfinite(z).all():
            raise ValueError("Invalid retained coordinates")
        s = np.rint(-2 * scale * int(c.max()) * (z @ z.T)).astype(np.int64)
        length = np.minimum(scale * c, np.floor(
            scale * int(c.max()) * cdist(z, z, "sqeuclidean")).astype(np.int64))
        if length.min() < 0 or not np.array_equal(length, length.T):
            raise ValueError("Invalid pair lengths")
        direct = check_stars(c, data["local"], surrogate=s, scale=scale)
        projected = check_stars(c, data["ordinary"], lengths=length, scale=scale)
        if not (direct | projected) <= ceiling:
            raise ValueError("An exclusion exceeds the star ceiling")
        counts[method + "_local"] = len(direct)
        counts[method + "_ordinary"] = len(projected)
    n = len(c)
    edges = n * (n - 1) // 2
    stats = record["sdp"]
    row = {"name": path.stem, "n": n, "k": record["k"], "clean_left": len(record["left"]),
           "clean_right": len(record["right"]), "edges": edges, **counts,
           "ceiling": len(ceiling), "ceiling_pct": round(100 * len(ceiling) / edges, 4),
           "fit_pct": round(100 * counts["fit_local"] / edges, 4),
           "lp_value": str(value), "dual_lower": str(lower),
           "reference_tour": check_tour(path, c, ceiling),
           "width_drop_pct": round(100 * (1-stats["width_after"]/stats["width_before"]), 4),
           "sdp_status": stats["status"], "fit_converged": record["fit"]["converged"],
           **{k + "_slack": v / scale for k, v in record["residual_slack"].items()},
           **{k + "_seconds": round(v, 6) for k, v in record["seconds"].items()}}
    witness = {"name": path.stem, "right": record["right"], "dirty": record["dirty"],
               "scale": scale, "potential": record["potentials"]["cut_lp"],
               "low": bounds[0], "high": bounds[1], "cross": bounds[2],
               "stars": record["stars"]}
    return row, {"name": path.stem, "cost": c.tolist()}, witness


def main():
    """Export the source costs separately from the proposed certificates."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("suite", type=Path)
    parser.add_argument("records", type=Path)
    args = parser.parse_args()
    results, inputs, witnesses = [], [], []
    for path in instances(args.suite):
        record = json.loads((args.records / (path.stem + ".json")).read_text())
        row, source, proposal = inspect_record(path, record)
        results.append(row)
        inputs.append(source)
        witnesses.append(proposal)
    with (args.records / "summary.csv").open("w", newline="", encoding="utf-8") as out:
        writer = csv.DictWriter(out, results[0].keys())
        writer.writeheader()
        writer.writerows(results)
    for data, name in ((inputs, "tables"), (witnesses, "witnesses")):
        (args.records / (name + ".json")).write_text(json.dumps(data), encoding="utf-8")
    print(f"Checked {len(results)} individual cuts and {sum(r['ceiling'] for r in results)} stars.")


if __name__ == "__main__":
    main()
