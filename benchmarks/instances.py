"""Read the four reference TSP instances and all fifteen road matrices."""

from pathlib import Path

import numpy as np
import tsplib95


def instances(root: Path):
    """Yield the source paths in a fixed order."""
    for name in ("bays29", "swiss42", "gr48", "berlin52"):
        yield root / "tsplib" / "tsp" / (name + ".tsp")
    roads = sorted((root / "road-networks" / "tsp").glob("*.tsp"))
    if len(roads) != 15:
        raise ValueError("Expected 15 road matrices")
    yield from roads


def matrix(path: Path) -> np.ndarray:
    """Read the integer costs in the node order of the source file."""
    problem = tsplib95.load(path)
    cities = list(problem.get_nodes())
    c = np.array([[problem.get_weight(i, j) for j in cities] for i in cities])
    if (problem.type != "TSP" or c.shape != (problem.dimension, problem.dimension)
            or len(set(cities)) != len(cities) or len(cities) < 6
            or not np.issubdtype(c.dtype, np.integer)
            or not np.array_equal(c, c.T) or c.diagonal().any()
            or c.min() < 0 or c.max() >= 2**30):
        raise ValueError(f"Invalid symmetric integer distance table in {path}")
    return c.astype(np.int64)
