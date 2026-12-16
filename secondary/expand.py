"""Produce steps.txt from two small integer tables, using only Python integers.
This is a convenient data encoding. The verifier accepts the resulting integers
only after its separate checks. No accuracy assumption on this generator is used.
"""

from fractions import Fraction
from math import isqrt
from pathlib import Path

root = Path(__file__).resolve().parent
N = 1 << 90


def series(a, b):
    t = (a - b) * N // (a + b)
    u = t * t // N
    y = 0
    for j in range(55, 0, -2):
        y = N // j + (y * u) // N
    return 2 * y * t // N


ln2 = series(2, 1)


def log_ratio(a, b):
    k = (a // b).bit_length() - 1
    return k * ln2 + series(a, b << k)


def expand():
    bases = [
        list(map(int, row.split())) for row in (root / "bases.txt").read_text().splitlines()
    ]
    mesh = [row.split() for row in (root / "mesh.txt").read_text().splitlines()]
    points = [Fraction(x) for x, _ in mesh] + [Fraction(2**33)]
    size = max(len(row) for row in bases)
    with (root / "steps.txt").open("w") as dest:
        for (x, r), a, b in zip(mesh, points, points[1:]):
            w = a * b
            v = isqrt(N * N * w.numerator // w.denominator)
            # Reciprocal squares to all sites farther than the current site.
            inv = {
                j: N**3 // (v - j * N) ** 2 if j <= 0 or j * N > 2 * v else 0
                for j in range(-size, size)
            }
            line = []
            for i, *m in bases:
                B = N * 10**15 + sum(y * inv[j - i] for j, y in enumerate(m) if i != j)
                k = log_ratio(B + m[i] * inv[0], B)
                line.append(k)
            print(x, r, *line, file=dest)
    print("Expanded", len(bases), "columns on", len(mesh), "intervals.")


if __name__ == "__main__":
    expand()
