"""Verify each decision independently with the input table."""

import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmarks"))
from cuts import violation
from instances import matrix


def independent(c, proposal):
    """Compute the direct exchanges, potential signs and local gains."""
    p = np.array(proposal["p"], dtype=np.int64)
    z = np.array(proposal["z"], dtype=np.int64)
    residual = 1048576*c - p[:, None] - p
    direct, sign, stars = [], [], []
    for cut in proposal["cuts"]:
        labels = np.array(cut)
        left, right = (np.flatnonzero(labels == s) for s in (0, 1))
        if min(len(left), len(right)) < 3 or len(c) - len(left) - len(right) > 3:
            raise ValueError("Invalid cut")
        direct.append(violation(c, left, right) is None)
        clean = np.flatnonzero(labels < 2)
        i, j = (clean[index] for index in np.triu_indices(len(clean), 1))
        sign.append(bool(np.all((residual[i, j] > 0) == (labels[i] != labels[j]))))
    s = -2 * (z @ z.T)
    for a, b, x in proposal["stars"]:
        if len({a, b, x}) != 3:
            raise ValueError("Invalid star")
        y = np.delete(np.arange(len(c)), [a, b, x])
        ok = True
        for i, j in [(a, b), (b, a)]:
            gain = c[i, j] + c[x, y] - c[i, x] - c[j, y]
            approx = s[i, j] + s[x, y] - s[i, x] - s[j, y]
            ok &= bool(np.all(np.abs(1048576*gain - approx) < approx))
        stars.append(ok)
    direction = np.array(proposal["direction"], dtype=object)
    r = -residual + s + 2*np.diag(proposal["d"])
    return dict(accepted=direct, potential=sign, excluded=stars, rayleigh=int(direction @ r @ direction))


if __name__ == "__main__":
    data = json.loads(Path(".lake/matrices.json").read_text())
    direct = json.loads(Path(".lake/direct.json").read_text())
    paths = sorted((Path.cwd().parent / "tsp-verification/road-networks/tsp").glob("*.tsp"))
    for path, table, record in zip(paths, data, direct, strict=True):
        if path.stem != record["name"] or not np.array_equal(matrix(path), table):
            raise ValueError("Source mismatch")
    trials = json.loads(Path(".lake/trials.json").read_text())
    for table, trial in zip(data, trials, strict=True):
        p, d, z = (np.array(trial[k], dtype=np.int64) for k in ("p", "d", "z"))
        residual = p[:, None] + p + 2*np.diag(d) - 1048576*np.array(table) - 2*(z @ z.T)
        _, eig = np.linalg.eigh(residual)
        trial["direction"] = np.rint(eig[:, 0]*10**6).astype(np.int64).tolist()
    Path(".lake/trials.json").write_text(json.dumps(trials))
    comparison = [dict(t, cuts=d["cuts"], stars=[]) for t, d in zip(trials, direct, strict=True)]
    Path(".lake/comparison.json").write_text(json.dumps(comparison))
    for filename in ("trials", "comparison"):
        rows = json.loads(Path(f".lake/{filename}.json").read_text())
        checks = [independent(np.array(c), t) for c, t in zip(data, rows, strict=True)]
        Path(f".lake/{filename}-audit.json").write_text(json.dumps(checks))
        print(filename, {k: (sum(sum(row[k]) for row in checks), sum(len(row[k]) for row in checks))
                         for k in ("accepted", "potential", "excluded")})
