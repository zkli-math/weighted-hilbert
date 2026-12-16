"""The two progressions. Every operation is an integer operation.

Plain Python suffices. With python-flint installed, fmpz speeds up the
same divisions. The list in algebra.py is used only for the supplementary
isolation of all the roots of the two parameter polynomials.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm
try:
    from flint import fmpz as Integer
except ImportError:
    Integer = int

if not __debug__:
    raise RuntimeError("Leave Python assertions enabled.")

L = Q("3.1581133491378037656915644462779165875058")
c = Q("0.9644941894941220982833938745136211430401")
delta = Q(1, 10**40)
radius = Q(1, 10**35)
anchor = {42: Q(964, 1000), 43: Q(965, 1000)}
lo, hi = Q("3.1581133"), Q("3.1581134")


def exact(a, b):
    x, r = divmod(a, b)
    assert r == 0
    return x


@lru_cache(None)
def signs(n, t, z):
    """Signs of the n+1 leading minors of the bordered form B_n(t,z)."""
    den = lcm(t.denominator, z.denominator)
    T, Z = Integer(int(t*den)), Integer(int(z*den))
    D = Integer(lcm(*range(1, n+1)))
    scale = den*D
    # Only the upper triangle is needed. Each entry is the pair
    # (real part, imaginary part) after clearing denominators.
    b = [[None]*(n+1) for _ in range(n+1)]
    for i in range(n):
        b[i][i] = (Z*D - T*(D//(i+1) + D//(n-i)), 0)
        for j in range(i+1, n):
            b[i][j] = 0, scale//(j-i)
        b[i][n] = scale, 0
    b[n][n] = (n+1)*T*D, 0
    previous = 1
    result = []
    for k in range(n+1):
        p, q = b[k][k]
        assert q == 0 and p != 0
        result.append(1 if p > 0 else -1)
        for i in range(k+1, n+1):
            x, y = b[k][i]
            for j in range(i, n+1):
                # Subtract the product of the conjugate of b[k][i] and b[k][j].
                u, v = b[k][j]
                r, s = b[i][j]
                b[i][j] = (exact(p*r-x*u-y*v, previous),
                           exact(p*s-x*v+y*u, previous))
        previous = p
    return tuple(result)


def comparison(n, t, z):
    """Sign of z-f_n(t). This use requires positive first n minors."""
    row = signs(n,t,z)
    assert row[:-1] == (1,)*n
    return row[-1]


def crossing():
    for n in (42, 43):
        row = (comparison(n, anchor[n], lo),
               comparison(n, c, L), comparison(n, c, L+delta))
        assert row == (1, -1, 1)
        print(n, 'signs at the anchor, lower decimal, upper decimal', row)
    assert anchor[42] < c-radius < c+radius < anchor[43]
    assert L-lo > Q(1, 10**8) and L+delta < hi
    assert radius * Q(1,10**5) == delta
    # Link the exact rational tests to the wider boxes for the upper bound.
    a0 = Q("0.96449418949412209828339387451362114")
    mu0 = Q("3.15811334913780376569156444627791659")
    assert abs(a0-c)+radius < Q("2e-30")
    assert abs(mu0-L)+delta < Q("1e-33")
    print("Passed. L < mu < L+10^-40 and |a-c| < 10^-35.")


def illustration():
    # Check the four rows displayed in the paper, to the nearest unit
    # after centering at 3.158113 and multiplying by 10^9.
    table = {41: (-3457,-2013,-342), 42: (13,349,885),
             43: (1071,349,-199), 44: (27,-1708,-3293)}
    for n,row in table.items():
        for t,r in zip([anchor[42], c, anchor[43]], row):
            z = Q("3.158113") + Q(r,10**9)
            e = Q(1, 2*10**9)
            assert comparison(n,t,z-e) == -1 and comparison(n,t,z+e) == 1
    print("Checked the four illustrated lengths at three parameters.")


if __name__ == "__main__":
    crossing()
    illustration()
