"""Second verification of the ordinary table, with no symbolic algebra package."""

from bisect import bisect_right
from math import factorial, gcd, lcm
from fractions import Fraction as Q
from time import monotonic
from stepdata import (
    at,
    area,
    cases,
    D,
    den,
    edges,
    eta,
    inward,
    JD,
    knots,
    n,
    outward,
    prices,
    price_tests,
    rho,
    sig,
    states,
    unit,
    up,
    values,
)

if not __debug__:
    raise RuntimeError("Enable assertions")


# Reconstruct any polynomial of degree <= 6 from its values at 0,...,6.
# Each basis polynomial below is multiplied by 6! to avoid rational numbers.
def basis(i):
    a = [(-1) ** (6 - i) * (factorial(6) // (factorial(i) * factorial(6 - i)))]
    for j in range(7):
        if j != i:
            a = [x - j * y for x, y in zip([0] + a, a + [0])]
    assert all(
        sum(v * t**k for k, v in enumerate(a)) == (720 if i == t else 0) for t in range(7)
    )
    return a


lagrange = [basis(i) for i in range(7)]


def coefficients(samples):
    # Each of the seven rows is a linear form on nine input numbers.
    # Return integer linear forms for its polynomial coefficients.
    common = lcm(*(x.denominator for row in samples for x in row))
    table = [[x.numerator * (common // x.denominator) for x in row] for row in samples]
    for k in range(7):
        row = [sum(lagrange[j][k] * table[j][i] for j in range(7)) for i in range(9)]
        d = gcd(*row)
        if d:
            yield tuple(x // d for x in row)


def segment(x):
    assert 0 <= x <= 1
    return min(bisect_right(knots, x) - 1, len(knots) - 2)


def weights(k, x):
    a, b = knots[k], knots[k + 1]
    assert a <= x <= b
    return (b - x) / (b - a), (x - a) / (b - a)


def certify(l, h):
    mid = (l + h) / 2
    L, U = at(l), at(h)
    r = segment(mid / (1 + mid))
    # H_j uses B_j, except on the flat part of label 1 where B_j=D.
    data = []
    for j in range(n):
        b, c, d = values[j][r], values[j][r + 1], 0
        if states[j][0] == -1 and mid < Q(1, 999):
            b, c, d = 0, 0, D
        data.append((b, c, d, L[j][0], U[j][0], L[j][1], U[j][1]))

    def test(group, mode, param=None):
        # In every test the unknowns are the two right-side values, the two knot
        # values and possible constant of B, then the four chord endpoints of J.
        # mode 'gap' or 'enter': q=1, the transformed argument of P is rational.
        # mode 'slope' or 'knot': p=1, use w=y/param or w=param, respectively.
        # mode 'first': p=1, w=1, and only a first-neighbor budget is needed.
        # mode 'fixed': the right side is an affine function and q=1.
        # mode 'exit' and 'stop': the same as 'slope' and 'knot' without reduction.
        saturated = mode == "gap" and mid > 1 / (1 + param)
        plain = mode in ("first", "fixed")

        def shape(y):
            if saturated:
                return Q(1, 2), 1 / (2 * (1 - y)), 1 - y
            if mode in ("enter", "gap"):
                b = 1 - (1 - param) * y
                return param * y / b, 1 / b, b * b
            if mode in ("slope", "exit"):
                return y / param, 1, 1
            if mode in ("knot", "stop"):
                return param, 1, 1
            assert plain
            return 1, 1, 1

        u = segment(shape(mid)[0])
        samples = []
        for x in range(7):
            V = 1 + x
            y = (l + x * h) / V
            w, pay, extra = shape(y)
            # The multiplier is V^2 (V+Y)^2, with an extra factor for rational P.
            power = 1 if saturated else (2 if mode in ("gap", "enter") else 0)
            mult = V ** (4 + power) * (1 + y) ** 2 * extra
            p0, p1 = (Q(1), y) if plain else weights(u, w)
            b0, b1 = weights(r, y / (1 + y))
            # Mixture y*J_1 - (w-y)*(J_1-J_rho)/(1/rho-1).
            mix = (w - y) / (1 / rho - 1) if mode in ("slope", "knot", "first") else 0
            assert 0 <= mix <= y
            m = mult / unit
            b = -m / (1 + y)
            t = -mult / (V * den)
            samples.append(
                (
                    m * pay * p0,
                    m * pay * p1,
                    b * b0,
                    b * b1,
                    -m,
                    t * (y - mix),
                    t * x * (y - mix),
                    t * mix,
                    t * x * mix,
                )
            )
        forms = list(coefficients(samples))
        for i, j in group:
            if plain:
                p, q = (prices[i] - area[i], 0) if mode == "first" else param
            else:
                p, q = values[i][u], values[i][u + 1]
            b, c, d, r0, r1, s0, s1 = data[j]
            for A0, A1, B0, B1, B2, C0, C1, C2, C3 in forms:
                if (
                    A0 * p
                    + A1 * q
                    + B0 * b
                    + B1 * c
                    + B2 * d
                    + C0 * r0
                    + C1 * r1
                    + C2 * s0
                    + C3 * s1
                    < 0
                ):
                    return False
        return True

    for b, group in cases:
        if not test(group, "gap", b):
            return False
        allowed = [(i, j) for i, j in group if states[j][0] not in up]
        if rho < mid < b and not test(allowed, "first"):
            return False
        if mid < b / 2:
            if not test(allowed, "slope", b):
                return False
            if mid < rho / 2 and not test(allowed, "slope", rho):
                return False
            for k in knots:
                if k <= Q(1, 2) and rho * k < mid < b * k and not test(allowed, "knot", k):
                    return False
    # The four entrance labels.
    for label, p in ((0, sig), (2, rho)):
        group = [(outward[label + 1][0], j) for j in inward[label]]
        if not test(group, "enter", p):
            return False
    if mid < sig and not test([(0, j) for j in inward[1]], "fixed", (D, -100)):
        return False
    group = [(outward[2][0], j) for j in inward[3]]
    if sig < mid < rho and not test(group, "fixed", (JD, 0)):
        return False
    if mid < rho / 2:
        for p in (sig, rho):
            if mid < p / 2 and not test(group, "exit", p):
                return False
        for k in knots:
            if k <= Q(1, 2) and sig * k < mid < rho * k and not test(group, "stop", k):
                return False
    return True


def prove(l, h, depth):
    if certify(l, h):
        return 1, depth
    assert depth < 32, (l, h, float(l))
    s = (l + h) / 2
    a, u = prove(l, s, depth + 1)
    b, v = prove(s, h, depth + 1)
    return a + b, max(u, v)


def main():
    price_tests()
    grid = set(knots + [Q(1, 999)])
    for k in knots:
        if k < 1:
            grid.add(k / (1 - k))
        for c in (rho, eta, sig):
            grid.add(c * k)
            grid.add(k / (c + (1 - c) * k))
    grid.update(1 / (2 * x) for x in edges if x >= Q(1, 2))
    grid = sorted(grid)
    assert grid[0] == 0 and grid[-1] == 1
    cnt = depth = 0
    start = monotonic()
    for i, (l, h) in enumerate(zip(grid, grid[1:])):
        sub, d = prove(l, h, 0)
        cnt += sub
        depth = max(depth, d)
        if i % 100 == 0:
            print(
                i, "of", len(grid) - 1, "elapsed", round(monotonic() - start, 1), flush=True
            )
    print("All ordinary intervals passed.", cnt, "cells, depth", depth, flush=True)


if __name__ == "__main__":
    main()
