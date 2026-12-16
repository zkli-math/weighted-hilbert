"""Reproduce the two lists printed in anc/pair.py.

This is a way to discover the integers, independent of their verification.
Use the rounded solutions of (8.1) as starting vectors. At the crossing
the two quantities a^2 V - B have opposite signs. Scale one vector to
cancel their sum and round the coordinates to integers.
"""
from fractions import Fraction
from math import isqrt
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "lean" / "tools"))
from make_masses import seed, A, Q, N
sys.path.insert(0, str(root / "anc"))
from pair import forms, U, V


def defect(z):
    _, _, v, b = forms(z)
    return Fraction(A, Q)**2 * v - b


def rounded(z, factor):
    return [(round(x * factor), round(y * factor)) for x, y in z]


def propose():
    u, v = seed(42), seed(43)
    t = -defect(v) / defect(u)
    # Approximate the positive square root from below to 35 places.
    h = isqrt((10**70 * t.numerator) // t.denominator)
    return rounded(u, Fraction(h, N * 10**15)), rounded(v, Fraction(10**20, N))


if __name__ == "__main__":
    u, v = propose()
    if (u, v) != (U, V):
        raise SystemExit("The two lists differ from those in pair.py")
    print("Both integer vectors agree with anc/pair.py.")

