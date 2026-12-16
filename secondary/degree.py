"""Independent check of Appendix A.1, using integer arithmetic in Python 3.

Polynomials are lists of coefficients in increasing order. The empty list is 0.
No external packages, tables or stored modular factors are needed.
"""

import math
from struct import Struct
from time import monotonic

if not __debug__:
    raise RuntimeError("Leave assertions enabled.")


def prime(p):
    return p >= 2 and all(p % k for k in range(2, math.isqrt(p) + 1))


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def divide(a, b, p):
    a = a.copy()
    assert b and b[-1]
    w = pow(b[-1], -1, p)
    t = [0] * max(0, len(a) - len(b) + 1)
    for i in reversed(range(len(t))):
        q = t[i] = (w * a.pop()) % p
        if q:
            for j, x in enumerate(b[:-1]):
                a[i + j] = (a[i + j] - x * q) % p
    return trim(t), trim(a)


def coprime(a, b, p):
    while b:
        a, b = b, divide(a, b, p)[1]
    return len(a) == 1


def resultant(a, b, p):
    v = 1
    while len(b) > 1:
        m, n = len(a) - 1, len(b) - 1
        r = divide(a, b, p)[1]
        if not r:
            return 0
        if m * n % 2:
            v = -v
        v = v * pow(b[-1], m - len(r) + 1, p) % p
        a, b = b, r
    return v * pow(b[0], len(a) - 1, p) % p


def charpoly(n, p, I, z, parameter=False):
    """Hessenberg form by paired elementary row and column operations."""
    w = pow(n + 1, -1, p)
    b = []
    if parameter:
        # Monic form in the level at a nonzero fixed parameter z.
        a = w * pow(z, -1, p) % p
        for j in range(1, n + 1):
            h = pow(j, -1, p) + pow(n + 1 - j, -1, p)
            row = [(a + (z * h if j == k else I * pow(j-k, -1, p))) % p
                   for k in range(1, n + 1)]
            b.append(row)
    else:
        for j in range(1, n + 1):
            r = j * (n + 1 - j) * w % p
            row = [r * (z if j == k else I * pow((k-j) % p, -1, p)) % p
                   for k in range(1, n + 1)]
            b.append(row + [r])
        b.append([p - w] * n + [0])
    n = len(b) - 1
    for i in range(1, n):
        v = next((j for j in range(i, n + 1) if b[j][i - 1]), None)
        if v is None:
            continue
        if v != i:
            b[i], b[v] = b[v], b[i]
            for r in b:
                r[i], r[v] = r[v], r[i]
        w = pow(b[i][i - 1], -1, p)
        for j in range(i + 1, n + 1):
            m = w * b[j][i - 1] % p
            if m:
                b[j] = [(a - m * c) % p for a, c in zip(b[j], b[i])]
                for r in b:
                    r[i] = (r[i] + m * r[j]) % p
    assert all(not any(r[: max(i - 1, 0)]) for i, r in enumerate(b))
    # Leading determinants of X I - b, expanded along the last column.
    polys = [[1]]
    for i in range(n + 1):
        f = [0] + polys[i]
        w = 1
        for j in range(i, -1, -1):
            v = w * b[j][i] % p
            for k, u in enumerate(polys[j]):
                f[k] -= v * u
            if j:
                w = w * b[j][j - 1] % p
        polys.append([x % p for x in f])
    return polys[-1]


def interpolate(p, I, parameter):
    """Lagrange interpolation including a check at one extra point."""
    assert prime(p) and p > 1892 and (1 + I * I) % p == 0

    def value(z):
        a = charpoly(42, p, I, z, parameter)
        b = charpoly(43, p, I, z, parameter)
        scale = pow(z, 84, p) if parameter else 1
        return resultant(a, b, p) * scale % p

    def eval_at(h, y):
        s = 0
        for a in reversed(h):
            s = (s * y + a) % p
        return s

    start = 1 if parameter else 0
    pts = [z * z % p for z in range(start, start + 946)]
    whole = [1]
    for u in pts:
        whole = [(a - u * b) % p for a, b in zip([0] + whole, whole + [0])]
    G = [0] * 946
    for z, y in enumerate(pts, start):
        v = [1]
        for k in range(945, 0, -1):
            v.append((whole[k] + y * v[-1]) % p)
        v.reverse()
        assert (whole[0] + y * v[0]) % p == 0
        factor = value(z) * pow(eval_at(v, y), -1, p) % p
        G = [a + factor * b for a, b in zip(G, v)]
    G = [a % p for a in G]
    assert G[-1] and eval_at(G, (start + 946)**2) == value(start + 946)
    assert coprime(G, trim([j * x % p for j, x in enumerate(G)][1:]), p)
    norm = -G[0] * pow(G[-1], -1, p) % p
    print(p, "constant, leading coefficient, root product", G[0], G[-1], norm, flush=True)
    return G, norm


def xp(exponent, q, p):
    """X^exponent modulo q, with a fixed reciprocal polynomial.

    Each coefficient in a convolution is below the packing radix 2^64.
    The quotient of a product T of degree less than 2m by q is the part
    at degrees >= 2m of T*floor(X^(2m)/q), shifted down by 2m.
    """
    m = len(q) - 1
    assert m >= 2 and (m + 1) * p * p < 2**64
    inv = divide([0] * (2 * m) + [1], q, p)[0]
    width = 64 * m
    mask = (1 << width) - 1
    fmt = Struct("<%dQ" % m)

    def pack(a):
        return int.from_bytes(fmt.pack(*a), "little")

    def block(t):
        return fmt.unpack((t & mask).to_bytes(8 * m, "little"))

    def normalize(t):
        return pack([x % p for x in block(t)])

    # The high product needs all of inv. For the low product discard the leading term of q.
    left = pack(inv[:m]) + (inv[m] << width)
    right = pack(q[:m])

    def reduce(t):
        high = normalize(t >> width)
        quotient = normalize((high * left) >> width)
        corr = quotient * right
        return pack([(x - y) % p for x, y in zip(block(t), block(corr))])

    x = 1 << 64
    v = 1
    for bit in bin(exponent)[2:]:
        v = reduce(v * v)
        if bit == "1":
            v = reduce(v * x)
    return trim(list(block(v)))


def subtract_x(t, p):
    t = list(t) + [0, 0]
    t[1] = (t[1] - 1) % p
    return trim(t)



def check(parameter):
    p, I = 8513, 1203
    print("parameter" if parameter else "level", flush=True)
    G, product = interpolate(p, I, parameter)
    assert (G[0], G[-1], len(G)) == ((2772, 7735, 946) if parameter else (1243, 2801, 946))
    d = 2 * 3**3 * 5 * 7
    R = [0] * (d + 1)
    R[::2] = G
    for q in (2, 3, 5, 7):
        assert prime(q)
        assert coprime(R, subtract_x(xp(p**(d // q), R, p), p), p)
        print("gcd is constant at", d // q, flush=True)
    assert xp(p**d, R, p) == [0, 1]
    print("The polynomial is irreducible of degree", d, flush=True)


if __name__ == "__main__":
    start = monotonic()
    check(False)
    check(True)
    print("All checks passed in", round(monotonic() - start, 1), "seconds.")
