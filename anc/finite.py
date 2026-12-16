"""A direct counterexample to the proposed constant pi.

The file points.txt gives the integer coefficients from the center to
the right endpoint, with the real and imaginary parts in two columns.
No eigenvalue computation is needed. Every operation in the comparison
is on integers or fractions. Python 3.12 or later, with assertions enabled.
"""
from fractions import Fraction
from itertools import accumulate
from pathlib import Path


def right_gaps():
    """Gaps, starting in the middle and proceeding to the right."""
    return (
        [200] * 12 + [1] * 2699 + [230] * 653 + [9200] * 173
        + [120000] * 50 + [1000000] * 17 + [6000000] * 6
        + [26000000] * 2 + [80000000]
    )


def example():
    half = right_gaps()
    gaps = half[::-1] + half
    x = list(accumulate(gaps, initial=0))
    b = [gaps[0]] + list(map(min, gaps, gaps[1:])) + [gaps[-1]]
    file = Path(__file__).with_name("points.txt")
    u = [tuple(map(int, line.split())) for line in file.read_text().splitlines()]
    assert u[0][1] == 0
    u = [(r, -s) for r, s in u[:0:-1]] + u
    assert len(x) == len(b) == len(u) == 7227 and min(b) == 1
    return x, b, u


def atan_sum(d, n):
    """First n terms of the series for arctan(1/d)."""
    return sum(Fraction((-1)**i, (2*i+1)*d**(2*i+1)) for i in range(n))


def main():
    if not __debug__:
        raise RuntimeError("Leave assertions enabled.")
    x, b, u = example()
    # Round each contribution to W up and each contribution to H down.
    W = sum((r*r + s*s + h - 1) // h for (r, s), h in zip(u, b, strict=True))
    H = 0
    for j, (r, s) in enumerate(u):
        for k in range(j+1, len(x)):
            v, w = u[k]
            H += (2*(r*w - s*v)) // (x[k] - x[j])
    assert H == 117107088867325748 and W == 37276343754654882
    lower = Fraction(314159268, 10**8)
    # Machin's formula and the alternating series.
    assert 16*atan_sum(5, 7) - 4*atan_sum(239, 2) < lower
    assert lower * W < H
    print(len(x), "points with integer coordinates and Gaussian integer coefficients")
    print("Lower bound for H", H)
    print("Upper bound for W", W)
    print("H/W > 3.14159268 > pi")


if __name__ == "__main__":
    main()

