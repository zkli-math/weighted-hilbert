"""Unit profiles and piecewise integration by the first-order Taylor formula."""

from math import sumprod
from interval import I, Q, S, box, error
from masses import solve

V = 2**18
edges = sorted(
    {Q(k, 32) for k in range(32)}
    | {Q(k, 2) for k in range(1, 65)}
    | {Q((32 + k) * 2**j, 32) for k in range(32) for j in range(18)}
    | {Q(V)}
)
cells = list(zip(edges, edges[1:]))
assert len(cells) == 608


def in_I(a, b):
    return Q(3, 8) <= a < b <= Q(1, 2) or Q(25, 32) <= a < b <= 16


assert {Q(3, 8), Q(1, 2), Q(25, 32), Q(16)} <= set(edges)


def later(masses, v, skip, order):
    # B_i = 1 + sum_{k<0 or k>skip} m_{i+k}/(v-k)^2, with missing sites omitted.
    # B'_i and B''_i use respectively 2/(k-v)^3 and 6/(k-v)^4.
    n = len(masses)
    lo = [m.lo for m in masses]
    hi = [m.hi for m in masses]
    inv = [1 / (k - v) if k < 0 or k > skip else I(0) for k in range(1 - n, n)]
    power = [x * x for x in inv]
    terms = []
    for p in range(order + 1):
        low = [x.lo for x in power]
        high = [x.hi for x in power]
        row = []
        for i in range(n):
            # Only the cubic changes sign. Its negative entries are those left of i.
            m0 = lo if p != 1 else hi[:i] + lo[i:]
            m1 = hi if p != 1 else lo[:i] + hi[i:]
            d = n - 1 - i
            x = I(sumprod(m0, low[d : d + n]) // S, -(-sumprod(m1, high[d : d + n]) // S))
            row.append(1 + x if p == 0 else (2 * x if p == 1 else 6 * x))
        terms.append(row)
        if p < order:
            power = [a * b for a, b in zip(power, inv)]
    return zip(*terms)


def at_center(v, m, b, g, smooth):
    if smooth:
        u = m / b
        w = v * v + u
        return w.log(), (2 * v - u * (g / b)) / w
    u = m / (b * v * v)
    return (1 + u).log(), -u / (1 + u) * (2 / v + g / b)


def second(v, m, b, g, h, smooth):
    z = g / b
    if smooth:
        u = m / b
        w = v * v + u
        r = (2 * v - u * z) / w
        return (2 + u * (2 * z * z - h / b)) / w - r * r
    u = m / (b * v * v)
    r = u / (1 + u)
    d = 2 / v + z
    return r * (2 / (v * v) + z * z - h / b + (1 - r) * d * d)


def primitive(x):
    if x.hi == 0:
        return I(0), I(0)
    t = x.log()
    return 2 * x * (1 - t), x * x * (box(Q(1, 2)) - t)


def limits(masses, l, h):
    assert l >= Q(1, 2)
    j = int(2 * l)
    assert j >= len(masses) - 1 or 2 * h <= j + 1
    v = box(l, h)
    return [(1 + m / (v * v * b)).log() for m, (b,) in zip(masses, later(masses, v, j, 0))]


def moments(masses):
    n = len(masses)
    rows = [[] for i in range(n)]
    A = [I(0)] * n
    C = [I(0)] * n
    gain = [I(0)] * n
    for l, r in cells:
        j = int(2 * l)
        assert j >= n - 1 or 2 * r <= j + 1
        v = box(l, r)
        z = box((l + r) / 2)
        h = box((r - l) / 2)
        h2 = h * h
        h3 = h * h2
        center = later(masses, z, j, 1)
        whole = later(masses, v, j, 2)
        xl, xr = box(l), box(r)
        left = right = I(0)
        if l < 1:
            a, b = primitive(xl)
            c, d = primitive(xr)
            left = (xr * (c - a) - (d - b)) / (2 * h)
            right = ((d - b) - xl * (c - a)) / (2 * h)
        for i, (m, p, q) in enumerate(zip(masses, center, whole)):
            u, d = at_center(z, m, *p, l < 1)
            s = second(v, m, *q, l < 1)
            # Linear weights (1 +/- (v-z)/h)/2 are nonnegative.
            mid = u * h + s * h3 / 6
            x = left + mid - d * h2 / 3
            y = right + mid + d * h2 / 3
            assert x.lo > 0 and y.lo > 0
            cut = I(0) if l < Q(1, 2) else 2 * h * (1 + m / (v * v * q[0])).log()
            rows[i].extend((x, y, cut))
            A[i] += x + y
            C[i] += xl * x + xr * y
            if in_I(l, r):
                gain[i] += (x + y) / box(max(1, r) ** 2)
    # Conditions for the outward saving and the small-argument expansion.
    M = sum(masses)
    c = Q(n - 1, 2)
    loss = I(0)
    for i, m in enumerate(masses):
        j = n - 1 - i
        if i < n - 1:
            assert (5 * gain[i] / 2 - box(Q(3, 4))).lo > 0
        a = A[i] + A[j] + 2 * m / V + error(2 * m * M / (3 * V**3))
        b = 2 * (C[j] - C[i]) + error(2 * m * M / V**2)
        w = i - c
        t = box(w) * b
        loss += box((1 + c) ** 2 - Q("3.03") * w * w) * a - box(Q("3.11")) * I(
            max(abs(t.lo), abs(t.hi))
        )
    loss -= box(Q("0.038")) * M * M
    assert loss.lo > 500 * S, (n, loss)
    print("Length", n, "exterior lower bound", loss.lo // S, flush=True)
    return rows


if __name__ == "__main__":
    for n in [55, 42, 33]:
        rows = moments(solve(n))
        print(len(rows), len(rows[0]))
