"""Run the direct certificate searches on the reference TSP suite."""

from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
from time import perf_counter

import numpy as np
from scipy.spatial.distance import cdist
from threadpoolctl import threadpool_limits

from cuts import minimum_cut
from geometry import margin_lp, optimize, retained, signs, spread, star_rows
from held_karp import held_karp
from instances import instances, matrix
from stars import ceiling, local, ordinary


def edge_list(witness):
    """List each excluded edge once with its witness city."""
    i, j = np.nonzero(np.triu(witness >= 0, 1))
    return [[int(a), int(b), int(witness[a, b])] for a, b in zip(i, j, strict=True)]


def cut_slack(c, potential, left, right):
    """Compute the integer residual test with distinct vertices."""
    residual = c - potential[:, None] - potential[None, :]
    within = []
    for side in (left, right):
        table = residual[np.ix_(side, side)]
        within.append(int(table[np.triu_indices(len(side), 1)].max()))
    cross = int(residual[np.ix_(left, right)].min())
    return 2 * cross - sum(within)


def proposal(c, z, scale, mask):
    """Round pair values once. Determine exclusions with integer arithmetic."""
    # Use squared Euclidean coordinates for the local gain test.
    gram = z @ z.T
    s = np.rint((-2 * scale * int(c.max())) * gram).astype(np.int64)
    s = np.triu(s) + np.triu(s, 1).T
    local_edges = edge_list(local(c, s, scale, mask))
    # The ordinary test only requires nonnegative pair lengths and radii.
    length = np.floor(scale * int(c.max()) * cdist(z, z, "sqeuclidean")).astype(np.int64)
    length = np.minimum(np.minimum(length, length.T), scale * c)
    projected_edges = edge_list(ordinary(c, length, scale))
    return {"local": local_edges, "ordinary": projected_edges}


def measure(path):
    """Run exact cut search, linear and semidefinite optimization, and a local fit."""
    raw = matrix(path)
    n = len(raw)
    scale = 1_000_000
    maximum = int(raw.max())
    c = raw / maximum
    start = perf_counter()
    pair = minimum_cut(raw, 8)
    search_end = perf_counter()
    if pair is None:
        raise RuntimeError(f"No cut through eight deletions for {path}")
    left, right = pair
    dirty = sorted(set(range(n)) - set(left) - set(right))
    sign = signs(n, left, right)
    hk = held_karp(raw)
    hk_p = hk.pop("potential") / maximum
    hk_end = perf_counter()
    lp_p, margin = margin_lp(c, sign)
    lp_end = perf_counter()
    mask, city, best = ceiling(raw)
    direct_stars = edge_list(np.where(best > 0, city, -1))
    rows = star_rows(c, city, best)
    stars_end = perf_counter()
    z = retained(c)
    sdp_p, d, stats = spread(c, z)
    basis, _ = np.linalg.qr(np.eye(n)[:, 1:] - np.eye(n)[:, [0]])
    values, vectors = np.linalg.eigh(basis.T @ (np.diag(d) - .5 * c) @ basis)
    shifted = (basis @ vectors[:, -8:]) * np.sqrt(np.maximum(values[-8:] - values[0], 0))
    sdp_end = perf_counter()
    fit_p, fit_d, fitted, loss = optimize(c, .5 * (lp_p + hk_p), d, shifted, sign, margin, rows)
    fit_end = perf_counter()
    potentials = {}
    slacks = {}
    for name, p in (("raw", np.zeros(n)), ("held_karp", hk_p), ("cut_lp", lp_p),
                    ("sdp", sdp_p), ("fit", fit_p)):
        numerators = np.rint(p * (scale * maximum)).astype(np.int64)
        potentials[name] = numerators.tolist()
        slacks[name] = cut_slack(scale * raw, numerators, left, right)
    methods = {}
    for name, data in (("centered", z), ("shifted", shifted), ("fit", fitted)):
        methods[name] = proposal(raw, data, scale, mask)
        methods[name]["coordinates"] = data.tolist()
    end = perf_counter()
    return {
        "name": path.stem, "sha256": sha256(path.read_bytes()).hexdigest(), "n": n,
        "left": sorted(map(int, left)), "right": sorted(map(int, right)),
        "dirty": list(map(int, dirty)), "k": len(dirty), "scale": scale,
        "held_karp": hk, "cut_lp_margin": margin * maximum, "potentials": potentials,
        "residual_slack": slacks, "stars": direct_stars, "methods": methods,
        "sdp": stats, "diagonal": d.tolist(), "fit_diagonal": fit_d.tolist(), "fit": loss,
        "seconds": {"cut": search_end - start, "held_karp": hk_end - search_end,
                    "cut_lp": lp_end - hk_end, "stars": stars_end - lp_end,
                    "sdp": sdp_end - stars_end, "fit": fit_end - sdp_end,
                    "integer_checks": end - fit_end, "total": end - start}
    }


def main():
    """Write a detailed witness record for each input file."""
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("suite", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    with threadpool_limits(1):
        for path in instances(args.suite):
            record = measure(path)
            dest = args.output / (path.stem + ".json")
            dest.write_text(json.dumps(record, allow_nan=False), encoding="utf-8")
            print(path.stem, record["k"], len(record["left"]), len(record["stars"]),
                  len(record["methods"]["fit"]["local"]),
                  round(record["seconds"]["total"], 3), flush=True)


if __name__ == "__main__":
    main()
