"""Apply the frozen graph network to the held-out integer matrices."""

import json
import sys
from pathlib import Path
from time import perf_counter_ns

import numpy as np
import torch

from graph import Graph

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "benchmarks"))
from stars import ceiling


@torch.inference_mode()
def propose(net, c):
    """Quantize the output before the star tests and decode eight different cuts."""
    start = perf_counter_ns()
    top = int(c.max())
    p, d, z, sides, score, dirty = net(torch.tensor(c/top, dtype=torch.float32))
    z = np.rint(z.double().numpy() * (1024 * np.sqrt(top))).astype(np.int64)
    p = np.rint(p.double().numpy() * (1048576 * top)).astype(np.int64)
    d = np.rint(d.double().numpy() * (1048576 * top)).astype(np.int64)
    cuts, seen = [], set()
    for idx in score.argsort(descending=True, stable=True):
        labels = sides[idx].long().numpy()
        key = (labels ^ labels[0]).tobytes()
        if key in seen:
            continue
        seen.add(key)
        cuts.append(labels.tolist())
        for i in dirty[idx].argsort(descending=True, stable=True).tolist():
            if np.count_nonzero(labels == labels[i]) > 3:
                labels[i] = 2
                cuts.append(labels.tolist())
            if np.count_nonzero(labels == 2) == 3:
                break
        if len(seen) == 8:
            break
    return p, d, z, cuts, perf_counter_ns() - start


def predict(net, c):
    """Select the star with the maximum nominal gain for each edge."""
    p, d, z, cuts, inference = propose(net, c)
    start = perf_counter_ns()
    if np.abs(z).max() >= 2**26:
        raise OverflowError("Coordinates exceed the exact integer range")
    _, city, best = ceiling(-2 * (z @ z.T))
    a, b = np.nonzero(np.triu(best > 0, 1))
    stars = np.column_stack((a, b, city[a, b])).tolist()
    return dict(p=p.tolist(), d=d.tolist(), z=z.tolist(), cuts=cuts, stars=stars,
                inferenceNs=inference, nominationNs=perf_counter_ns() - start)


if __name__ == "__main__":
    torch.set_num_threads(1)
    model = Graph()
    model.load_state_dict(torch.load(".lake/graph.pt", weights_only=True))
    model.eval()
    predict(model, np.ones((12, 12), dtype=np.int64) - np.eye(12, dtype=np.int64))
    data = json.loads(Path(".lake/matrices.json").read_text())
    trials = [predict(model, np.array(c, dtype=np.int64)) for c in data]
    Path(".lake/trials.json").write_text(json.dumps(trials))
