"""Elementary bounds for logarithms, exponentials and pi. No interval package."""

from fractions import Fraction as Q
from math import ceil, exp, expm1, log, log1p

if not __debug__:
    raise RuntimeError("Enable Python assertions")

ONE = 1 << 120
N = 1 << 90


def log12(a, b):
    """Enclose log(a/b) in units 1/ONE when 1 <= a/b <= 2."""
    assert 0 < b <= a <= 2 * b
    u = (a - b) * ONE // (a + b)
    t = u * u // ONE
    v = w = 0
    for j in range(79, 0, -2):
        v = ONE // j + v * t // ONE
        w = -(-ONE // j) - (-(w * (t + 2)) // ONE)
    # t+2 is an upper bound for the squared ratio in units 1/ONE.
    # 2*sum_{j >= 81} (1/3)^j/j < 1/ONE.
    return 2 * u * v // ONE, -(-2 * (u + 1) * w // ONE) + 1


LOG2 = log12(2, 1)


def log_bounds(a, b):
    """Enclose the logarithm of a positive ratio of integers."""
    assert a > 0 and b > 0
    if a < b:
        p, q = log_bounds(b, a)
        return -q, -p
    j = (a // b).bit_length() - 1
    x, y = log12(a, b << j)
    return x + j * LOG2[0], y + j * LOG2[1]


def pi_bounds():
    """Machin's formula and the first omitted term of the arctangent series."""

    def atan(a):
        s = sum(Q((-1) ** i, (2 * i + 1) * a ** (2 * i + 1)) for i in range(32))
        return s, s + Q(1, 65 * a**65)

    x, y = atan(5)
    l, r = atan(239)
    return 16 * x - 4 * r, 16 * y - 4 * l


def stop_bound():
    """Return integer Y with exp(-K/N)+exp(-Y/N)<=1 for every call with K>0."""
    # Entry j in column i bounds B*exp(-j*2^(16i)/N) from above.
    # For the first unit use exp(-1/N)<=N/(N+1). Double exponents by squaring.
    B = 1 << 192
    unit = -(-(B * N) // (N + 1))
    tables = []
    for _ in range(6):
        values = [B]
        for _ in range(16):
            values.extend([-(-(w * unit) >> 192) for w in values])
            unit = -(-(unit * unit) >> 192)
        tables.append(values)
    a, b, c, d, e, f = tables

    def upper(x):
        assert 0 <= x < (1 << 96)
        # No rounding of the six factors before comparing with B^6.
        return (
            a[x & 65535]
            * b[(x >> 16) & 65535]
            * c[(x >> 32) & 65535]
            * d[(x >> 48) & 65535]
            * e[(x >> 64) & 65535]
            * f[x >> 80]
        )

    threshold = B**6

    def stop(k):
        assert k > 0
        # Floating point only suggests a candidate. This integer test is definitive.
        t = k / N
        z = -log(-expm1(-t)) if t < 1 else -log1p(-exp(-t))
        y = ceil(z * 1.0000000000001 * N) + 1024
        assert y > 0 and upper(k) + upper(y) <= threshold, (k, y)
        return y

    return stop
