"""Load the held-out tables and time the direct cut search."""

import json
import sys
from pathlib import Path
from time import perf_counter_ns

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmarks"))
from cuts import minimum_cut
from instances import matrix


if __name__ == "__main__":
    paths = sorted((Path.cwd().parent / "tsp-verification/road-networks/tsp").glob("*.tsp"))
    if len(paths) != 15:
        raise ValueError("Expected 15 road tables")
    tables = [matrix(path) for path in paths]
    Path(".lake/matrices.json").write_text(json.dumps([c.tolist() for c in tables]))
    direct = []
    for path, c in zip(paths, tables, strict=True):
        start = perf_counter_ns()
        result = minimum_cut(c, 3)
        elapsed = perf_counter_ns() - start
        labels = np.full(len(c), 2)
        if result is not None:
            left, right = result
            labels[left], labels[right] = 0, 1
        direct.append(dict(name=path.stem, searchNs=elapsed,
                           cuts=[] if result is None else [labels.tolist()]))
    Path(".lake/direct.json").write_text(json.dumps(direct))
