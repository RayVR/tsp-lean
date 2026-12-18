"""Check the Heidelberg symmetric tour catalog against all triple projections."""

from collections import Counter
from hashlib import sha256
from io import BytesIO
from itertools import combinations
from pathlib import Path
from string import ascii_uppercase
from sys import stderr

import numpy as np
from triple_hull import triple_program

# https://comopt.ifi.uni-heidelberg.de/software/SMAPO/tsp/tsp.html
TABLES = {
    6: (4, "c54223da52a16bcd3b9196fd0bd0d4277693a0503b103545a75f326d68d9d851"),
    7: (6, "5a966b77b916914c21d10c46c70c87f971c1c7ee8fa4b3f241d4b2bdf7964a3a"),
    8: (24, "700329fa6b1613f9d888e7bf90530730ad7d6ab0e19b2b8ff2b4a63511da7946"),
    9: (192, "194871c5dcddd226c8b65fc360b628a1dc3801e8921a622f2a41d0a4da5a689e"),
    10: (15379, "639d3621b9a40b0179c86f28b5cdb347df52a2700d7cff0dbbd31712a2314565"),
}


def catalog(n):
    """Load the fixed numeric rows in edge order and check the degree row."""
    count, digest = TABLES[n]
    data = Path(f"tsp_{n}.txt").read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected source table for {n} cities.")
    edges = ["".join(e) for e in combinations(ascii_uppercase[:n], 2)]
    header = np.loadtxt(BytesIO(data), dtype=str, skiprows=3, max_rows=1)
    clean = data.translate(bytes.maketrans(b"()", b"  "))
    rows = np.loadtxt(BytesIO(clean), dtype=str, skiprows=6, comments="END")
    if header.tolist() != edges or rows.shape != (count + 1, len(edges) + 3):
        raise ValueError("Invalid edge order or row count.")
    if rows[:, 0].astype(int).tolist() != list(range(count + 1)):
        raise ValueError("Missing row.")
    if rows[:, -2].tolist() != ["=="] + [">="] * count:
        raise ValueError("Unexpected relation.")
    costs, rhs = rows[:, 1:-2].astype(int), rows[:, -1].astype(int)
    if costs[0].tolist() != [int("A" in e) for e in edges] or rhs[0] != 2:
        raise ValueError("Unexpected degree equation.")
    return zip(costs[1:], rhs[1:].tolist(), strict=True)


def emit(n, index, edges, cost, rhs, slack, p, shores, scale):
    """Write the row and its integer lower bound as a Lean theorem."""
    k = f"{n}_{index}"
    matrix = np.zeros((n, n), dtype=int)
    for (i, j), a in zip(edges, cost, strict=True):
        matrix[i, j] = matrix[j, i] = a
    coefficients = ", ".join("!" + str(row) for row in matrix.tolist())
    sets = ", ".join(f"⟨{{{', '.join(map(str, s))}}}, {w}⟩" for s, w in shores)
    numerator = 3 * scale * (rhs + slack)
    if min(p) < 0 or min(cost) < 0 or numerator.denominator != 1:
        raise ArithmeticError("The witness needs nonnegative integer data.")
    print(f"""
def row{k} : Row (Fin {n}) :=
  ⟨![{coefficients}], {rhs}, {slack.numerator}, {slack.denominator}⟩

def witness{k} : Witness (Fin {n}) :=
  ⟨{scale}, fun i j => {scale} * row{k}.coefficient i j, !{list(p)}, [{sets}], {int(numerator)}⟩

theorem bound{k} {{V : Type}} [Fintype V] {{U : V → V → V → ℝ}}
    (hu : TripleWeights U) (e : Fin {n} ≃ V) :
    (row{k}.rhs : ℝ) + row{k}.slackNumerator / row{k}.slackDenominator ≤
      objective (fun i j => (row{k}.coefficient i j : ℝ)) (fun i j => used U (e i) (e j)) := by
  apply bound_relabel hu e witness{k} row{k}
  · apply Witness.valid_of_check
    decide +kernel
  · apply corresponds_of_check
    decide +kernel

#print axioms bound{k}""")


def check(n):
    """Check one LP per class and report the exact minimum slack."""
    edges, _, _, solve = triple_program(n)
    gaps = Counter()
    for index, (cost, rhs) in enumerate(catalog(n), 1):
        value, x, q, p, shores, scale = solve(cost)
        slack = value - rhs
        if slack < 0:
            raise ArithmeticError((n, index, slack, x, q))
        if (slack == 0) != (rhs == 0 and sum(cost) == 1 and min(cost) == 0):
            raise ArithmeticError(f"Unexpected equality at {n} cities, row {index}.")
        gaps[slack] += 1
        if n <= 9:
            emit(n, index, edges, cost, rhs, slack, p, shores, scale)
    print(
        n,
        sum(gaps.values()),
        gaps[0],
        min(g for g in gaps if g),
        max(gaps),
        file=stderr,
    )


if __name__ == "__main__":
    print(
        "import FacetRelabel\nopen FacetCertificate FractionalCuts\nnamespace Catalog"
    )
    for size in TABLES:
        check(size)
    print("end Catalog")
