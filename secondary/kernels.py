"""Kernel bounds from rational endpoints. All array entries have units 2^-48."""

from interval import Q
from moments import cells, in_I
from math import floor, ceil

U = 2**48
# All v-mesh coordinates are multiples of 1/32.
data = []
for a, b in cells:
    assert (32 * a).denominator == (32 * b).denominator == 1
    data.append((int(32 * a), int(32 * b), in_I(a, b)))


def values(a, b):
    # Floors of U times f(a/b), g(a/b).
    assert b > 0 and a + b > 0
    p = U * b * b
    v = a + b
    return p // (v * v), p * (b - a) // (v * v * v)


def error(y, r, l, num, den):
    # d=num/den is the least argument on the v-cell, y=r_y^2 / 8.
    z = 1 + Q(num, den)
    f = 6 * y * Q((r - l) ** 2, 32**2) / z**4
    return ceil(U * f), ceil(U * f * (3 + abs(z - 1)) / z)


def bounds(v, k, n, h, m):
    # For outward arguments z in [v*k/n, v*h/m], with v in units of 1/32.
    a, b = values(v * k, n)
    c, d = values(v * h, m)
    g = min(b, d)
    if v * k <= 2 * n and v * h >= 2 * m:
        g = (-U) // 27
    return c, a + 1, g, max(b, d) + 1


def vectors(l, r):
    # Low and high weights for f and g, outward and inward. Outward g is
    # shifted by one, which is subtracted back after taking scalar products.
    k, n = l.numerator, 32 * l.denominator
    h, m = r.numerator, 32 * r.denominator
    dto = r * r / 8
    prev = bounds(0, k, n, h, m)
    of, og, inf, ing, red = [], [], [], [], []
    Of, Og, Inf, Ing = [], [], [], []
    for a, b, inside in data:
        nxt = bounds(b, k, n, h, m)
        df, dg = error(dto, b, a, a * k, n)
        for p, q, s, t in (prev, nxt):
            of.append(max(0, p - df))
            Of.append(q + df)
            og.append(max(0, U + s - dg))
            Og.append(U + t + dg)
        for row in (of, Of, og, Og):
            row.append(0)
        prev = nxt
        if 2 * b * h <= m:
            df, dg = error(dto, b, a, -b * h, m)
            for v in (a, b):
                # Both kernels decrease on [-1/2,0].
                x, y = values(-v * k, n)
                s, t = values(-v * h, m)
                inf.append(max(0, x - df))
                ing.append(max(0, y - dg))
                Inf.append(s + 1 + df)
                Ing.append(t + 1 + dg)
            for row in (inf, Inf, ing, Ing):
                row.append(0)
            save = values(-15 * a * k, 16 * n)[0] if inside else 0
            red.extend((save, save, 0))
        else:
            red.extend((0, 0, 0))
            if 2 * a * k < n:
                assert a >= 16
                low = max(Q(0), min(Q(m, 2 * h), Q(b)) - a) / (b - a)
                high = (min(Q(n, 2 * k), Q(b)) - a) / (b - a) if k else Q(1)
                assert 0 <= low <= high <= 1
                f, g = values(-a * k, n)
                inf.extend((0, 0, floor(f * low)))
                ing.extend((0, 0, floor(g * low)))
                Inf.extend((0, 0, ceil(4 * U * high)))
                Ing.extend((0, 0, ceil(12 * U * high)))
            else:
                for row in (inf, Inf, ing, Ing):
                    row.extend((0, 0, 0))
    return (of, og, inf, ing, red), (Of, Og, Inf, Ing)
