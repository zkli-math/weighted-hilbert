"""Read an arbitrary witness. Generate rows by placing an actual mark in each position."""

import sys
from pathlib import Path
from math import floor, ceil
from fractions import Fraction as Q
from itertools import product
from functools import lru_cache
from array import array
from arith import ONE, N, log_bounds, stop_bound, pi_bounds
from dot import prepare

root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / "anc"


def rows(name):
    with (root / name).open() as file:
        for row in file:
            yield row.split()


if not __debug__:
    raise RuntimeError("Enable assertions")
unit = 10**13
rho, sig, eta = Q(23, 32), Q(3, 16), Q(15, 16)
E = Q(1, 2**22)
M = 2**33
alpha, beta = Q("3.1121"), Q("0.06")
A = 2**42
B = 2**32
den = A * B


def code(n, d, j):
    if n >= 61 and d >= 30:
        return 60
    if d >= 4:
        return d
    return (d, -1 - d, 61 + d, -5 - d)[j]


def reverse(s):
    a, b, e = s
    return b, a, -e


sites = set()
pairs = set()
for n in range(1, 63):
    for l, r in product(range(4), repeat=2):
        if n == 1 and l % 2 and r % 2:
            continue
        marks = [None]
        if 33 <= n <= 55:
            marks = list(range(n - 1))
            if l:
                marks.append(-1)
            if r:
                marks.append(n - 1)
        for mark in marks:
            seq = []
            for j in range(n):
                s = 0 if mark is None else (1 if j <= mark else -1)
                seq.append((code(n, n - 1 - j, r), code(n, j, l), s))
            sites.update(seq)
            pairs.update(zip(seq, seq[1:]))

states = sorted(sites)
ix = {s: i for i, s in enumerate(states)}
rev = [ix[reverse(s)] for s in states]
assert all((reverse(t), reverse(s)) in pairs for s, t in pairs)
pairs = sorted((ix[s], ix[t]) for s, t in pairs)
n = len(states)
assert (n, len(pairs)) == (4977, 6415)
ends = (0, -1, 61, -5)
up = (-1, -5)
outward = [[i for i, s in enumerate(states) if s[0] == a] for a in ends]
inward = [[rev[i] for i in u] for u in outward]
unmarked = [(i, j) for i, j in pairs if states[i][2] == states[j][2]]
marked = [(i, j) for i, j in pairs if states[i][2] != states[j][2]]
cases = [(Q(1), unmarked), (eta, marked)]

z = rows("rule.txt")
v = next(z)
T = Q(v[0])
J0, JU, JD = map(int, v[1:])
D = 60600957202895
assert min(J0, JU, JD) > 0 and T == Q("9.9215055")
knots = [Q(x) for x in next(z)] + [Q(1)]
assert knots[0] == 0 and knots[-2] == Q(1, 2)
assert all(x < y for x, y in zip(knots, knots[1:]))
prices = []
values = []
for s in states:
    v = [int(x) for x in next(z)]
    assert tuple(v[:3]) == s and v[3] > 0
    prices.append(v[3])
    p = v[4:] + [v[-1]]
    assert min(p) > 0 and p[0] == D and len(p) == len(knots)
    for x, y, a, b in zip(knots, knots[1:], p, p[1:]):
        assert (b - a) * (1 - x) <= a * (y - x)
    values.append(p)
assert next(z, None) is None
assert all(prices[i] + prices[rev[i]] <= 2 * T * unit for i in range(n))
for group in outward:
    assert all(values[i] == values[group[0]] for i in group)
assert set(values[outward[0][0]]) == {D}
# Use the same parameter box as the first verification.
amin = Q("0.96449418949412209828339387451362114") - Q("2e-30")
amax = amin + Q("4e-30")
mumin = Q("3.15811334913780376569156444627791659") - Q("1e-33")
assert 2 * pi_bounds()[0] * amin > Q(D, unit)
tau = Q("3.1581133")
assert tau < mumin and 2 * amax * T < Q(D, unit) * tau
print(n, "rows and", len(pairs), "ordered pairs from explicit placements.", flush=True)


def integral_bound(u):
    return Q(log_bounds(u.numerator, u.denominator)[1], ONE)


origin = E * (2 + integral_bound(1 / (alpha * E**2)))
overhead = ceil(den * (origin * (1 + 1 / (1 - E) ** 2) + 5 / (beta * M)))
endA = (
    alpha * E / (1 - alpha * E**2)
    + (2 + integral_bound(beta * M * M)) / M
    + 1 / (3 * beta * M**3)
)


def read_steps():
    edges = []
    block = []
    columns = None
    for v in rows("steps.txt"):
        edges.append(Q(v[0]))
        g = int(v[1])
        assert g >= 0
        block.append(g)
        if columns is None:
            columns = [[] for _ in v[2:]]
        assert len(v) == 2 + len(columns)
        for i, w in enumerate(v[2:]):
            columns[i].append(int(w))
    edges.append(Q(M))
    assert edges[0] == E and all(x < y for x, y in zip(edges, edges[1:]))
    stop = stop_bound()
    delta = [ceil(N * (1 / x - 1 / y)) for x, y in zip(edges, edges[1:])]
    steps = [A * (y - x) / N for x, y in zip(edges, edges[1:])]
    area = []
    mass = []
    cold = []
    for i, v in enumerate(rows("weights.txt")):
        c, *w = map(int, v)
        assert 0 <= c < len(columns) and len(w) > max(block)
        h = [x * w[g] // unit for x, g in zip(columns[c], block)]
        assert min(h) > 0 and max(h) <= 64 * N
        if i < n:
            cold.append((c, w))
        else:
            j, t = cold[i - n]
            assert all(v0 <= a * t[g] // unit for v0, a, g in zip(h, columns[j], block))
        bound = endA + Q(sum(s * stop(x) for s, x in zip(delta, h)), N**2)
        area.append(ceil(unit * bound))
        mass.append(array("q", (ceil(x * s) for x, s in zip(h, steps))))
        if (i + 1) % 2000 == 0:
            print("Profiles", i + 1, flush=True)
    assert len(mass) == 2 * n
    print("All", len(area), "profiles and stopping costs checked.", flush=True)
    return edges, area, prepare(mass)


edges, area, dot = read_steps()


@lru_cache(12)
def at(z):
    """Return upper bounds in units 1/den for both alternatives in J."""
    cut = 1 / (2 * z) if z else M
    left = []
    right = []
    for a, b in zip(edges, edges[1:]):
        right.append(ceil(B / ((1 + z * a) * (1 + z * b))))
        if a >= cut:
            left.append(0)
        else:
            c = min(b, cut)
            left.append(ceil(B * (c - a) / ((1 - z * a) * (1 - z * c) * (b - a))))
    out, inn = dot([right, left])
    return [
        (out[i] + inn[r] + overhead, out[i] + inn[r + n] + overhead)
        for i, r in enumerate(rev)
    ]


def price_tests():
    v = at(Q(1))
    # B(1)=P(1/2)/2 in units of 1/unit.
    cost = [Q(v[i][0] * unit, den) + Q(values[i][-1], 2) for i in range(n)]
    for s, p in ((0, J0), (2, JU)):
        assert max(cost[i] for i in inward[s]) < p
    minimum = 10**100
    for g, pay in zip(outward, (D, sig * J0, JD, rho * JU)):
        for j in g:
            minimum = min(minimum, prices[j] - pay - area[j])
    for b, group in cases:
        for i, j in group:
            if b == 1:
                minimum = min(minimum, prices[i] - area[i] - cost[j])
            if states[i][1] not in up:
                for x in (rho, b):
                    t = (1 / x - 1) / (1 / rho - 1)
                    minimum = min(
                        minimum, prices[i] - (1 - t) * area[i] - t * area[i + n] - x * cost[j]
                    )
    assert minimum > 0
    print(
        "Fixed comparisons passed. Remaining allowance exceeds",
        floor(minimum),
        "units of 10^-13.",
        flush=True,
    )


if __name__ == "__main__":
    price_tests()
