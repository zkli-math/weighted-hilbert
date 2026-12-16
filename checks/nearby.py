"""The signs in the companion note on phases.

Run from the repository with python-flint. Run anc/verify.py first to
establish the crossing box. This calculation does not enter the proof
of the main theorem or the proof of the phase estimate.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "anc"))
from profiles import R, Run, a0, acb


def check(n):
    row = Run(n)
    q = [v * acb(0, -a0 * (R(j) / (n + 1 - j)).log()).exp()
         for j, v in enumerate(row.v, 1)]
    assert all(z.real > R("1.62") for z in q)
    diagonals = [R(0) for _ in q]
    for j, z in enumerate(q):
        for i in range(j):
            d = (q[i].conjugate() * z).imag
            assert d < 0
            if j == i + 1:
                assert d < R("-0.053")
            diagonals[j - i] += 2 * d / ((j - i) * row.M)
    print(n, "first diagonal", diagonals[1])
    total = sum(diagonals)
    print(n, "all diagonals", total)
    assert R("-0.044") < diagonals[1] < R("-0.042")
    if n == 42:
        assert R("-0.62847217794053") < total < R("-0.62847217794051")
    else:
        assert n == 43
        assert R("-0.62629832412760") < total < R("-0.62629832412758")
    return row.slope, total


def main():
    if not __debug__:
        raise RuntimeError("These checks require assertions. Remove -O and PYTHONOPTIMIZE.")
    s, d = check(42)
    t, e = check(43)
    omega = -t / (s - t)
    value = omega*d + (1-omega)*e
    print("Limit for bands of width at least 42", value)
    assert R("-0.627590992681493") < value < R("-0.627590992681492")
    print("All signs and interval bounds passed.")


if __name__ == "__main__":
    main()
