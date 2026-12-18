"""Measure the time from the integer table to the tour for each policy."""

import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from time import perf_counter

import numpy as np
import torch

from graph import Graph
from propose import propose
from solve import solve

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmarks"))
from cuts import minimum_cut, violation


def measure(c, model, folder):
    """Measure the time for all operations after the input table and the network are in memory."""
    start = perf_counter()
    matrix = folder / "cost.json"
    trial = folder / "proposal.json"
    matrix.write_text(json.dumps([c.tolist()]))
    search = 0.
    check = 0.
    decision = None
    rank = None
    attempts = 0
    for method in ([model, None] if model is not None else [None]):
        begin = perf_counter()
        if method is None:
            pair = minimum_cut(c, 3)
            cuts = []
            if pair is not None:
                labels = np.full(len(c), 2)
                labels[pair[0]], labels[pair[1]] = 0, 1
                cuts.append(labels.tolist())
        else:
            cuts = propose(method, c)[3]
        mid = perf_counter()
        search += mid - begin
        trial.write_text(json.dumps([dict(cuts=cuts)]))
        output = subprocess.check_output([".lake/first", matrix, trial])
        index, _ = json.loads(output)
        check += perf_counter() - mid
        attempts += len(cuts) if index is None else index + 1
        if index is not None:
            decision = cuts[index]
            if method is not None:
                rank = index + 1
            break
    if decision is None:
        raise ValueError("No certified cut")
    reduction = perf_counter() - start
    result = solve(c, decision, 30)
    result.update(total=perf_counter()-start, reduction=reduction, check=check, search=search,
                  rank=rank, attempts=attempts, labels=decision)
    sides = [np.flatnonzero(np.array(decision) == s) for s in (0, 1)]
    if min(map(len, sides)) < 3 or decision.count(2) > 3 or violation(c, *sides) is not None:
        raise ValueError("Independent cut test failed")
    return result


if __name__ == "__main__":
    torch.set_num_threads(1)
    network = Graph()
    network.load_state_dict(torch.load(".lake/graph.pt", weights_only=True))
    network.eval()
    warm = np.ones((12, 12), dtype=np.int64) - np.eye(12, dtype=np.int64)
    propose(network, warm)
    solve(warm, None, 30)
    matrices = json.loads(Path(".lake/matrices.json").read_text())
    with TemporaryDirectory(dir=".lake") as temp, Path(".lake/paired.jsonl").open("w") as output:
        for j, i in enumerate(sorted(range(len(matrices)), key=lambda k: len(matrices[k]))):
            costs = np.array(matrices[i])
            methods = [("direct", None), ("hybrid", network)]
            answers = []
            for name, net in methods[::1 if j % 2 == 0 else -1]:
                row = measure(costs, net, Path(temp))
                print(json.dumps(dict(i=i, method=name, **row)), file=output, flush=True)
                print(i, name, row["cost"], row["total"], flush=True)
                if row["cost"] is not None:
                    answers.append(row["cost"])
            if len(set(answers)) > 1:
                raise ValueError("Different tour costs")
