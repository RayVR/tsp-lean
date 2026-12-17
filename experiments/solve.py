"""Measure the time to solve the TSP with and without a certified cut."""

import json
from pathlib import Path
from time import perf_counter

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix, vstack
from scipy.sparse.csgraph import connected_components


def solve(c, cut, budget):
    """Add constraints for disconnected components until the solver finds an optimal tour or stops."""
    start = perf_counter()
    n = len(c)
    i, j = np.triu_indices(n, 1)
    m = len(i)
    degree = coo_matrix((np.ones(2*m), (np.r_[i, j], np.tile(np.arange(m), 2))), (n, m))
    rows = [degree]
    lower, upper = [2]*n, [2]*n
    if cut is not None:
        s = np.asarray(cut)
        rows.append(coo_matrix((s[i]+s[j] == 1).astype(float)))
        lower.append(0)
        upper.append(2)
    rounds = 0
    while (remaining := budget - (perf_counter()-start)) > 0:
        rounds += 1
        result = milp(c[i, j], integrality=1, bounds=Bounds(0, 1),
                      constraints=LinearConstraint(vstack(rows), lower, upper),
                      options={"time_limit": remaining, "mip_rel_gap": 0.})
        if result.status == 1:
            break
        if not result.success:
            raise RuntimeError(result.message)
        active = result.x > .5
        if not np.allclose(result.x, active, atol=1e-5, rtol=0):
            raise ValueError("Nonintegral output")
        a, b = i[active], j[active]
        if not np.all(np.bincount(np.r_[a, b], minlength=n) == 2):
            raise ValueError("Invalid degrees")
        graph = coo_matrix((np.ones(len(a)), (a, b)), (n, n))
        count, component = connected_components(graph, directed=False)
        if count == 1:
            cost = int(c[a, b].sum())
            if abs(result.fun - cost) > 1e-4 or result.mip_dual_bound <= cost-1:
                raise ValueError("Invalid objective or lower bound")
            return dict(cost=cost, edges=np.stack([a, b], axis=1).tolist(), seconds=perf_counter()-start, rounds=rounds)
        for index in range(count if count > 2 else 1):
            part = component == index
            rows.append(coo_matrix((part[i] != part[j]).astype(float)))
            lower.append(2)
            upper.append(np.inf)
    return dict(cost=None, seconds=perf_counter()-start, rounds=rounds)


if __name__ == "__main__":
    data, trials, direct = [json.loads(Path(f".lake/{s}.json").read_text())
                            for s in ("matrices", "trials", "direct")]
    neural, search = [[json.loads(line) for line in Path(f".lake/{s}.jsonl").open()]
                      for s in ("learned-results", "direct-results")]
    for records, key in [(neural, "trials"), (search, "comparison")]:
        independent = json.loads(Path(f".lake/{key}-audit.json").read_text())
        for check, reference in zip(records, independent, strict=True):
            for field, values in reference.items():
                if check[field] != values:
                    raise ValueError(f"Independent check failed for {field}")
    solve(np.ones((6, 6), dtype=np.int64), None, 5)
    with Path(".lake/solutions.jsonl").open("w") as output:
        for k, (table, proposal, found, verdict, baseline) in enumerate(
                zip(data, trials, direct, neural, search, strict=True)):
            valid = [cut for cut, ok in zip(proposal["cuts"], verdict["accepted"], strict=True) if ok]
            best = min(valid, key=lambda s: (s.count(2), -min(s.count(1), s.count(0))), default=None)
            if baseline["accepted"] != [True]:
                raise ValueError("Direct cut failed")
            arms = [("plain", None), ("direct", found["cuts"][0]), ("network", best)]
            result = {"name": found["name"], "cut": best}
            for method, cut in arms[k % 3:] + arms[:k % 3]:
                result[method] = solve(np.array(table), cut, 5)
            costs = {result[s]["cost"] for s, _ in arms} - {None}
            if len(costs) > 1:
                raise ValueError("Different tour costs")
            print(json.dumps(result), file=output, flush=True)
            print(result["name"], [result[s]["cost"] for s, _ in arms], flush=True)
