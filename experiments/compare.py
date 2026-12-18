"""Examine the selected cuts, tours and integer costs after the two runs."""

import json
from pathlib import Path

import networkx as nx


if __name__ == "__main__":
    tables, direct, proposals, checks = [
        json.loads(Path(f".lake/{s}.json").read_text())
        for s in ("matrices", "direct", "trials", "trials-audit")
    ]
    with Path(".lake/paired.jsonl").open() as stream:
        rows = [json.loads(line) for line in stream]
    pairs = {(r["i"], r["method"]): r for r in rows}
    if len(pairs) != len(rows) or len(rows) != 2*len(tables):
        raise ValueError("Missing or duplicate runs")
    for i, (c, base, trial, ref) in enumerate(zip(tables, direct, proposals, checks, strict=True)):
        idx = next((j for j, ok in enumerate(ref["accepted"]) if ok), None)
        costs = set()
        for method in ("direct", "hybrid"):
            row = pairs[i, method]
            first = idx if method == "hybrid" else None
            expected = base["cuts"][0] if first is None else trial["cuts"][first]
            labels = row["labels"]
            if labels != expected or row["rank"] != (None if first is None else first+1):
                raise ValueError("Unexpected cut")
            if row["cost"] is not None:
                tour = nx.Graph()
                tour.add_edges_from(row["edges"])
                if set(tour) != set(range(len(c))) or not nx.is_connected(tour):
                    raise ValueError("Tour does not connect all cities")
                if any(degree != 2 for _, degree in tour.degree) or len(row["edges"]) != len(c):
                    raise ValueError("Invalid tour")
                if sum(labels[a]+labels[b] == 1 for a, b in tour.edges) > 2:
                    raise ValueError("Too many clean crossings")
                if sum(c[a][b] for a, b in tour.edges) != row["cost"]:
                    raise ValueError("Incorrect cost")
                costs.add(row["cost"])
            print(base["name"], method, labels.count(2), row["cost"], row["total"])
        if len(costs) > 1:
            raise ValueError("Different costs")
