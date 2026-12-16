"""Exact integer signs for eight matrices of orders 43 and 44. Python >= 3.9."""

from math import lcm

Q = 10**100
c = 9644941894941220982833938745136211430401831880125402159945942255087074974499635927027171266050352999
L = 31581133491378037656915644462779165875058433949469487034125973901204150571396395545645739239021536452


def sign(n, a, t):
    D = lcm(*range(1, n + 1))

    def entry(j, k):
        if j == k:
            return (
                (n + 1) * a * D if j == n + 1 else t * D - a * (D // j + D // (n + 1 - j)),
                0,
            )
        return (Q * D, 0) if k == n + 1 else (0, -Q * (D // (j - k)))

    A = [[entry(j, k) if j <= k else None for k in range(1, n + 2)] for j in range(1, n + 2)]
    old = 1
    for k in range(n):
        p, q = A[k][k]
        if p <= 0 or q != 0:
            raise ArithmeticError("leading minor")
        for i in range(k + 1, n + 1):
            x, y = A[k][i]
            for j in range(i, n + 1):
                u, v = A[k][j]
                r, s = A[i][j]
                R, h = divmod(p * r - x * u - y * v, old)
                S, g = divmod(p * s - x * v + y * u, old)
                if h or g:
                    raise ArithmeticError("nonexact division")
                A[i][j] = (R, S)
        old = p
    z, w = A[n][n]
    if w or not z:
        raise ArithmeticError("last determinant")
    return 1 if z > 0 else -1


for n in (42, 43):
    d = (2 * n - 85) * 10**70
    signs = (sign(n, c, L), sign(n, c, L + 1), sign(n, c + d, L), sign(n, c - d, L + 1))
    print(n, signs, flush=True)
    if signs != (-1, 1, 1, -1):
        raise ArithmeticError("wrong signs")
