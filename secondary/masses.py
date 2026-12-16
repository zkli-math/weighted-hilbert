"""Rational solutions of the unit progression systems. Only integer elimination is used."""

from math import lcm
from interval import a, lam, box, Q, t, mu, S

scale = 10**24
A = int(a * scale)
L = int(lam * scale)
# Diagonal changes of magnitude < 10^-22 throughout this parameter box.
assert max(abs(t.lo * scale - S * A), abs(t.hi * scale - S * A)) * 10**23 < S * scale
assert max(abs(mu.lo * scale - S * L), abs(mu.hi * scale - S * L)) * 10**23 < S * scale


def divide(x, d):
    q, r = divmod(x, d)
    assert r == 0
    return q


def entry(n, F, i, j, shift):
    if j == n:
        return F * scale, 0
    if i == j:
        level = L if n in (42, 43) else 31581133 * 10**17
        return F * (level - shift) - A * (F // (i + 1) + F // (n - i)), 0
    return 0, -scale * (F // (i - j))


def eliminate(n, shift):
    # The final column is the right hand side. Only upper entries are needed.
    F = lcm(*range(1, n + 1))
    T = [
        [entry(n, F, i, j, shift) if j >= i else None for j in range(n + 1)] for i in range(n)
    ]
    prev = 1
    for k in range(n):
        diag, zero = T[k][k]
        assert diag > 0 and zero == 0
        for i in range(k + 1, n):
            x, y = T[k][i]
            for j in range(i, n + 1):
                u, v = T[k][j]
                r, s = T[i][j]
                T[i][j] = (
                    divide(r * diag - x * u - y * v, prev),
                    divide(s * diag - x * v + y * u, prev),
                )
        prev = diag
    return T


def solve(n):
    # Positive definiteness even after subtracting 10^-6 I.
    eliminate(n, scale // 10**6)
    T = eliminate(n, 0)
    det = T[-1][n - 1][0]
    z = [None] * n
    for i in reversed(range(n)):
        r, s = T[i][n]
        r *= det
        s *= det
        for j in range(i + 1, n):
            x, y = T[i][j]
            u, v = z[j]
            r -= x * u - y * v
            s -= x * v + y * u
        z[i] = divide(r, T[i][i][0]), divide(s, T[i][i][0])
    # Verify the original equations without using the triangular factorization.
    F = lcm(*range(1, n + 1))
    assert sum(x * x + y * y for x, y in z) < 400 * det * det
    for i in range(n):
        r = s = 0
        for j, (u, v) in enumerate(z):
            x, y = entry(n, F, i, j, 0)
            r += x * u - y * v
            s += x * v + y * u
        assert (r, s) == (scale * F * det, 0)
    # For the actual solution the change in norm is at most
    # 20*10^-22/(10^-6-10^-22) < 10^-14.
    delta = Q("1e-14")
    if n not in (42, 43):
        assert Q(sum(x for x, y in z), det) + n * delta < (n + 1) * Q(t.lo, S)
    # Bound the squared moduli, using |z_i|/det < 20.
    masses = [Q(x * x + y * y, det * det) for x, y in z]
    assert masses[::-1] == masses
    out = [box(x - 41 * delta, x + 41 * delta) for x in masses]
    assert all(3 * S < x.lo and x.hi < 7 * S for x in out)
    return out


if __name__ == "__main__":
    for n in range(33, 56):
        m = solve(n)
        print(n, m[0], sum(m), flush=True)
