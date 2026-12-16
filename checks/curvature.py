"""Enclose the coefficient of the quadratic law in Section 10.3.

This optional check uses the enclosures for a and C_* from Section 4.
Only the Python standard library is needed. Run at the repository root

    python3 -BES secondary/hundred.py
    python3 -BES checks/curvature.py

All interval endpoints are integers in multiples of 2^-120. No
floating-point approximation enters a bound or a printed decimal.
"""
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "secondary"))
from interval import Q, S, box, mu, t

ZERO = box(0)
ONE = box(1)


def subtract(z, w):
    return (z[0] - w[0], z[1] - w[1])


def product(z, w):
    a, b = z
    c, d = w
    return (a*c - b*d, a*d + b*c)


def scale(r, z):
    return (r*z[0], r*z[1])


def inner(z, w):
    """Real part of <z,w>."""
    return sum(a*c + b*d for (a, b), (c, d) in zip(z, w, strict=True))


def solve(matrix, rhs):
    """Hermitian elimination, with real pivots and one final column."""
    n = len(rhs)
    A = [row + [y] for row, y in zip(matrix, rhs, strict=True)]
    for k in range(n):
        d, imag = A[k][k]
        assert d.lo > 0 and imag.lo <= 0 <= imag.hi
        # Only the upper triangle is stored after this step. The pivot
        # is real by Hermitian symmetry of each Schur complement.
        inv = d.inv()
        for i in range(k+1, n):
            a, b = A[k][i]
            r = (a*inv, -b*inv)
            for j in range(i, n+1):
                A[i][j] = subtract(A[i][j], product(r, A[k][j]))
    v = [None]*n
    for i in reversed(range(n)):
        z = A[i][n]
        for j in range(i+1, n):
            z = subtract(z, product(A[i][j], v[j]))
        v[i] = scale(A[i][i][0].inv(), z)
    return v


def show(label, x, places=13):
    unit = 10**places

    def decimal(k):
        d, e = divmod(abs(k), unit)
        return ("-" if k < 0 else "") + f"{d}.{e:0{places}d}"

    lo = x.lo * unit // S
    hi = -(-x.hi * unit // S)
    print(label, f"[{decimal(lo)}, {decimal(hi)}]")


def derivatives(n):
    h = [box(Q(1, i+1) + Q(1, n-i)) for i in range(n)]
    matrix = [[(mu-t*h[i], ZERO) if j == i else (ZERO, box(Q(-1, i-j)))
               for j in range(n)] for i in range(n)]
    v = solve(matrix, [(ONE, ZERO)]*n)
    M = inner(v, v)
    d = (inner(v, [scale(r, z) for r, z in zip(h, v)]) - (n+1)) / M
    # If Q(t)v(t)=1 then Q v'=(diag(h)-f'_n)v. Differentiate
    # f'_n=(sum h_i |v_i|^2 - (n+1))/M to see f''_n=2 Re <x,v'>/M.
    x = [scale(r-d, z) for r, z in zip(h, v)]
    dv = solve(matrix, x)
    curvature = 2*inner(x, dv) / M
    assert curvature.lo > 0
    show(f"f'_{n}(a)", d, 16)
    show(f"f''_{n}(a)", curvature)
    return d, curvature


if __name__ == "__main__":
    d, a = derivatives(42)
    e, b = derivatives(43)
    assert d.lo > 0 and e.hi < 0
    omega = -e / (d-e)
    B = omega*a + (1-omega)*b
    leading = (d-e)*(d-e)/(2*B)
    assert Q("0.0000030319292633") < Q(leading.lo, S)
    assert Q(leading.hi, S) < Q("0.0000030319292635")
    show("Optimal proportion", omega)
    show("Second derivative of the balanced average", B)
    show("Coefficient in the loss", leading, 18)

