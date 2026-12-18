"""Run direct search only if the network gives no accepted cut."""

import json
import sys
from pathlib import Path
from time import perf_counter_ns

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmarks"))
from cuts import minimum_cut


if __name__ == "__main__":
    tables = json.loads(Path(".lake/matrices.json").read_text())
    with Path(".lake/first.jsonl").open() as stream:
        first = [json.loads(line) for line in stream]
    fallback = []
    for table, (index, _) in zip(tables, first, strict=True):
        if index is not None:
            fallback.append(dict(cuts=[], searchNs=0))
            continue
        c = np.array(table)
        start = perf_counter_ns()
        answer = minimum_cut(c, 3)
        elapsed = perf_counter_ns() - start
        if answer is None:
            fallback.append(dict(cuts=[], searchNs=elapsed))
        else:
            labels = np.full(len(c), 2)
            left, right = answer
            labels[left], labels[right] = 0, 1
            fallback.append(dict(cuts=[labels.tolist()], searchNs=elapsed))
    Path(".lake/fallback.json").write_text(json.dumps(fallback))
