"""All strings other than the regular ones. Check both orientations of each list.
The exponents are specified by positive integers whose sizes, order, and
costs are checked here. No accuracy of the proposals is assumed.
"""

from functools import lru_cache
from itertools import product
from bisect import bisect_right
from pathlib import Path
from time import monotonic
from flint import arb, ctx, fmpq as Q, fmpq_poly as poly, fmpz_mat
from propose import expand

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
root = Path(__file__).resolve().parent
start = monotonic()
ctx.prec = 112
U = 10**13
N = 2**90
rho, sig, eta = Q(23, 32), Q(3, 16), Q(15, 16)
T = Q(99215055, 10**7)
D = Q(60600957202895, U)
one = Q(1)
beta = 1 / rho - 1
eps, M = Q(1, 2**22), Q(2**33)
alpha, delta = Q(31121, 10000), Q(6, 100)

# A nonzero mark is a gap number starting at one.
needed = set()
for r in range(1, 63):
    for l, h in product(range(4), repeat=2):
        if r == 1 and l % 2 and h % 2:
            continue
        gaps = range(1, r) if 33 <= r <= 55 and l == h == 0 else [0]
        needed.update((r, l, h, g) for g in gaps)
data = iter((root / "rows.txt").read_text().splitlines())
knots = list(map(Q, next(data).split()))
assert knots == sorted(set(knots)) and knots[0] == 0 and knots[-1] == Q(1, 2)
cap, P = [], []
for a in range(4):
    m, *z = next(data).split()
    cap.append(Q(m) / U)
    P.append([Q(int(w), U) for w in z])
assert cap[0] == D and min(cap) > 0 and min(P[0]) == max(P[0]) == D
end = P
P = []
rev = []
prices = []
spec = []
n = int(next(data))
for i in range(n):
    j, t, *p = map(int, next(data).split())
    rev.append(j)
    prices.append(Q(t, U))
    P.append([Q(k, U) for k in p])
    spec.append([list(map(int, next(data).split())) for _ in range(2)])
assert next(data, None) is None
P.extend(end)
assert n == 4977 and len(needed) == 1954
for i, j in enumerate(rev):
    assert 0 <= j < n and rev[j] == i and prices[i] + prices[j] <= 2 * T

# The four extra rows allow arbitrary joins. F has q=1, B has p=1.
# h ^ 1 is the label across the cut from h. Include both natural ends too.
# An odd label forces the ratio on the nearest internal gap at that site to be one.
F, B = set(), set()
ends = [set() for _ in range(4)]


def rays(rows, l, h, g):
    s = rows[-1]
    ends[h].add(s)
    assert P[s] == P[n + h]
    t = rev[s]
    lo, hi = (Q(0), sig) if h < 2 else (sig, rho)
    (B if h % 2 else F).add((n + (h ^ 1), t, lo, hi))
    for k, (i, j) in enumerate(zip(rows, rows[1:]), 1):
        b = eta if g == k else one
        if k == 1 and l % 2:
            assert b == one
            F.add((i, j, one, one))
        else:
            F.add((i, j, rho, b))
        if not (k == len(rows) - 1 and h % 2):
            B.add((i, j, rho, b))


for line in (root / "lists.txt").read_text().splitlines():
    r, l, h, g, *rows = map(int, line.split())
    needed.remove((r, l, h, g))
    assert len(rows) == r and min(rows) >= 0 and max(rows) < n
    if r == 62:
        assert rows[30] == rows[31]
    rays(rows, l, h, g)
    rays([rev[i] for i in rows[::-1]], h, l, r - g if g else 0)
assert not needed
assert all(ends)
assert all(ends[j].isdisjoint(ends[k]) for j in range(4) for k in range(j))
assert all(r > 0 for r in prices)
print(n, "rows,", len(F), "tests with q=1,", len(B), "tests with p=1", flush=True)
F, B = sorted(F), sorted(B)

# Linear pieces for the unmodified functions P and Z. The larger value
# on ends of type 1 is used only on the left of an inequality.
lines = []
for p in P:
    assert len(p) == len(knots) and p[0] == D and min(p) > 0
    pieces = []
    for x, y, a, b in zip(knots, knots[1:], p, p[1:]):
        d = (b - a) / (y - x)
        assert (1 - x) * d <= a
        pieces.append((a - d * x, d))
    lines.append(pieces)


def affine(i, x):
    assert 0 <= x <= Q(1, 2)
    return lines[i][min(len(knots) - 2, bisect_right(knots, x) - 1)]


# Compute the proposed integer step heights and enclose all the integrals A.
v, col, base = zip(*expand())
edges = list(map(Q, v)) + [M]
assert edges == sorted(set(edges)) and edges[0] == eps
steps = list(zip(edges, edges[1:]))
assert len(steps) == 1812
print(len(steps), "steps", flush=True)


def upper(x):
    return Q(int((x * N).upper().ceil().unique_fmpz()), N)


def ceil(x):
    return -((-x.numerator) // x.denominator)


tailA = (
    alpha * eps / (1 - alpha * eps**2)
    + (2 + upper(arb(delta * M**2).log())) / M
    + 1 / (3 * delta * M**3)
)
tailJ = eps * (2 + upper(arb(1 / (alpha * eps**2)).log())) * (1 + 1 / (1 - eps) ** 2) + 5 / (
    delta * M
)
weights = [ceil(N * (1 / x - 1 / y)) for x, y in steps]


def profile(c, *w):
    assert 0 <= c < len(base[0]) and 0 <= min(col) <= max(col) < len(w)
    k = [u[c] * w[j] // U for u, j in zip(base, col)]
    assert 0 < min(k) and max(k) <= 64 * N
    return k


def cost(H):
    return tailA + upper(
        sum(-a * (-(-arb(k) / N).expm1()).log() for a, k in zip(weights, H)) / N
    )


lengths = [(y - x) * 2**42 / N for x, y in steps]


def area(H):
    return [ceil(k * w) for k, w in zip(H, lengths)]


A, C = [], []
mass = fmpz_mat(2 * n, len(steps))
for i, (s, t) in enumerate(spec):
    a, b = profile(*s), profile(*t)
    assert all(k >= l for k, l in zip(a, b))
    for j in range(4):
        if i in ends[j]:
            assert a == b
    A.append(cost(a))
    C.append(cost(b))
    for k, (x, y) in enumerate(zip(area(a), area(b))):
        mass[i, k] = x
        mass[i + n, k] = y
del base
allow = [t - a for t, a in zip(prices, A)] + cap
for h in range(4):
    for i in ends[h]:
        assert cap[h] <= allow[i]


@lru_cache(16)
def J(y):
    # In both terms the integral is divided by the full step length.
    def integrate(u, cut):
        vals = []
        for a, b in steps:
            c = min(cut, b)
            z = (c - a) / ((b - a) * (1 + u * a) * (1 + u * c)) if c > a else 0
            vals.append(ceil(2**32 * z))
        return (mass * fmpz_mat([vals]).transpose()).entries()

    a = integrate(y, M)
    b = integrate(-y, 1 / (2 * y) if y else M)
    return [Q(a[j % n] + b[rev[j % n] + (j // n) * n], 2**74) + tailJ for j in range(2 * n)]


j1 = J(one)
for i, j, l, h in F:
    s = j1[j] + P[j][-1] / 2
    if i >= n:
        assert h * s < allow[i]
    else:
        for p in {l, h}:
            assert (1 / p - 1) / beta * (C[i] - A[i]) + p * s < allow[i]
print("All fixed comparisons passed", flush=True)
ranges = {(a, b) for i, j, a, b in B}


def cell(a, b):
    # The midpoint x determines which pieces meet this open interval.
    # Check their one-sided limits too. The value at the downward jump
    # is supplied by the piece to the left.
    # Set y=Y/V with Y=a+bX, V=1+X. D0 below is the common denominator.
    x = (a + b) / 2
    V, Y = poly([1, 1]), poly([a, b])
    Z = V + Y
    D0 = V**2 * Z**2
    scale = V * Z**2
    f = [poly([u, v]) for u, v in zip(J(a), J(b))]
    total, gain = [], []
    for j in range(n):
        c, d = affine(j, x / (1 + x))
        bound = D * D0 if j in ends[1] and x < Q(1, 999) else (c * Z + d * Y) * V**3
        total.append(bound + Y * f[j] * Z**2)
        gain.append((f[j] - f[n + j]) * Z**2 / beta)

    def ok(p):
        return all(k >= 0 for k in p.coeffs())

    for i, j, l, h in F:
        # q=1, take the largest w up to 1/2.
        if x < 1 / (1 + h):
            c, d = affine(i, h * x / (1 - (1 - h) * x))
            u = V - (1 - h) * Y
            slack = (c * u + d * h * Y) * V * D0 - u**2 * total[j]
        else:
            slack = P[i][-1] * V * D0 - 2 * (V - Y) * total[j]
        if not ok(slack):
            return ("forward", i, j)
    # p=1, use the two ends and all intervening knots in w.
    active = {
        (l, h): [(k, z) for k, z in enumerate(knots) if l * z < x < h * z] for l, h in ranges
    }
    for i, j, l, h in B:

        def test(W, p):
            return ok(p - total[j] + (W - Y) * gain[j])

        if l < x < h and not test(V, allow[i] * D0):
            return ("first", i, j)
        for q in {l, h}:
            if x < q / 2:
                c, d = affine(i, x / q)
                if not test(Y / q, (c * V + d * Y / q) * scale):
                    return ("tail", i, j, q)
        for k, z in active[l, h]:
            if not test(z * V, P[i][k] * D0):
                return ("knot", i, j, z)
    return None


def prove(a, b, d=0):
    bad = cell(a, b)
    if bad is None:
        return 1
    assert d < 30, (float(a), float(b), bad)
    z = (a + b) / 2
    return prove(a, z, d + 1) + prove(z, b, d + 1)


grid = {1 / (2 * v) for v in edges if v >= Q(1, 2)}
grid.add(Q(1, 999))
for h in [one, rho, sig, eta]:
    grid.add(h)
    for z in knots:
        grid.update((z / (1 - z), h * z, z / (h + (1 - h) * z)))
grid = sorted(grid)
assert grid[0] == 0 and grid[-1] == 1
print(len(grid) - 1, "initial intervals", flush=True)
total = 0
for i, (a, b) in enumerate(zip(grid, grid[1:]), 1):
    total += prove(a, b)
    if i % 100 == 0:
        print(i, "intervals in", round(monotonic() - start, 1), "seconds", flush=True)
print("All tabulated cases passed on", total, "intervals.", flush=True)
