"""Regular strings. Check both entrances, the tails and each ordered pair of neighbors."""

import time
from bisect import bisect_left, bisect_right
from pathlib import Path

from profiles import (
    D,
    Q,
    R,
    Run,
    V,
    arb_mat,
    ball,
    err,
    eta,
    interval,
    tau,
    mesh,
    pi,
    sigma,
)


def ygrid():
    # Divide each dyadic interval from 1 to 256 in the reciprocal coordinate.
    g, mm = 512, 256
    return sorted(
        {Q(0), Q(1, 200), Q(1)}
        | {Q(1, k) for k in range(1, 65)}
        | {Q(g, (g + j) * 2**a) for a in range(8) for j in range(g)}
        | {Q(k, 256 * mm) for k in range(mm + 1)}
    )


def supp(a, b):
    return (Q(3, 8) <= a and b <= Q(1, 2)) or (Q(25, 32) <= a and b <= 16)


factor = R(5) / 2
correction = R(3) / 4


def weights(edges, grid):
    # For the two functions f=1/(1+z)^2 and g=(1-z)/(1+z)^3
    # use the chord with the second derivative bound on each v-cell.
    def fg(z):
        u = 1 / (1 + z)
        return u * u, (1 - z) * u * u * u

    L = []
    H = []
    cut = []
    comp = []
    # Form one column for each kernel component at each y interval.
    cells = [(a, b, ball(a), ball(b)) for a, b in zip(edges, edges[1:])]
    zero = R(0)
    adj = ball(eta)
    for l, r in zip(grid, grid[1:]):
        y = interval(l, r)
        out = [[], [], [], []]
        inn = [[], [], [], []]
        partial = [[], []]
        lower = []
        for a, b, v, w in cells:
            z = y * v
            z1 = y * w

            def add(row, z, z1, d):
                f0, g0 = fg(z)
                f1, g1 = fg(z1)
                e = ((w - v) * y) ** 2 / 8
                df = err(6 * e / (1 + d) ** 4)
                dg = err(6 * e * (3 + abs(d)) / (1 + d) ** 5)
                row[0].append(f0 + df)
                row[1].append(f1 + df)
                row[2].append(g0 + dg)
                row[3].append(g1 + dg)

            add(out, z, z1, v * ball(l))
            if 2 * b * r <= 1:
                add(inn, -z, -z1, -w * ball(r))
            else:
                for row in inn:
                    row.append(zero)
            if 2 * a * l < 1 and 2 * b * r > 1:
                assert a >= Q(1, 2)
                h0 = max(Q(0), min(1 / (2 * r), b) - a)
                h1 = max(Q(0), min(1 / (2 * l) if l else b, b) - a)
                width = interval(h0, h1)
                u = interval(-Q(1, 2), -a * l)
                p, q = fg(u)
                partial[0].append(width * p)
                partial[1].append(width * q)
            else:
                partial[0].append(zero)
                partial[1].append(zero)
            lower.append(
                (1 - adj * v * ball(l)) ** -2 if supp(a, b) and 2 * b * r <= 1 else zero
            )
        for q in (out, inn):
            L.extend([q[0], q[2]])
            H.extend([q[1], q[3]])
        cut.extend(partial)
        comp.append(lower)
    return tuple(arb_mat(u).transpose() for u in (L, H, cut, comp))


def integrals(obj, grid, mat):
    # J, derivative E of y J, and savings from the inward adjustment.
    L, H, C, J = mat
    G = (obj.left * L + obj.right * H).transpose().tolist()
    part = (obj.limits * C).transpose().tolist()
    T = ((obj.left + obj.right) * J).transpose().tolist()
    results = []
    for k, (l, r) in enumerate(zip(grid, grid[1:])):
        if not l:
            boundary = [R(0, 8 * m * ball(r)) for m in obj.m]
        else:
            v = interval(1 / (2 * r), 1 / (2 * l))
            j = int(1 / r)
            assert 1 / l <= j + 1 or j >= obj.n - 1
            f = obj.formula(v, 1 / (2 * r))
            if j == 1:
                f = [t - 2 * v.log() for t in f]
            boundary = [4 * v * t for t in f]
        a = []
        for i in obj.r:
            u = obj.n - 1 - i
            h = G[4 * k][i] + G[4 * k + 2][u] + part[2 * k][u] + R(0, 5 * obj.m[i] / V)
            b = (
                G[4 * k + 1][i]
                + G[4 * k + 3][u]
                + part[2 * k + 1][u]
                - boundary[u]
                + R(0, 13 * obj.m[i] / V)
            )
            # Lower bound on the inward reduction at the preceding gap.
            save = factor * T[k][u]
            a.append((h, b, save))
        results.append(a)
    return results


# At an entrance the unscaled assignments give stronger conditions.
raw = [w.split() for w in Path(__file__).with_name("rows.txt").read_text().splitlines()[:5]]
T = Q(99215055, 10**7)
J0 = Q(raw[2][0]) / (10**13 * sigma)
knots = [Q(k) for k in raw[0]]
Z = [Q(int(z), 10**13) for z in raw[2][1:]]
assert ball(Z[0]) < D and D / ball(Z[0]) * ball(T) < pi * tau


def incoming(y):
    w = min(Q(1, 2), sigma * y / (1 - (1 - sigma) * y))
    j = min(bisect_right(knots, w) - 1, len(knots) - 2)
    return Z[j] + (Z[j + 1] - Z[j]) * (w - knots[j]) / (knots[j + 1] - knots[j])


def arguments(grid):
    table = []
    for k, (l, r) in enumerate(zip(grid, grid[1:])):
        y = interval(l, r)
        f = bisect_right(grid, l / (1 + l)) - 1
        e = bisect_left(grid, r / (1 + r)) - 1
        low = None
        if l >= Q(1, 200):
            low = min(incoming(l), incoming(r))
            for z, w in zip(Z, knots):
                if l < w / (sigma + (1 - sigma) * w) < r:
                    low = min(low, z)
            low = ball(low / (1 - (1 - sigma) * l))
        table.append((l, r, y, 1 / (1 + y), f, e, low))
    return table


def sweep(obj, table, rows, edges):
    # Before the pass at zero-based i, old holds P_{i+1} - D and its derivative.
    # The update computes P_i for i>0. The last pass computes B_1.
    margins = [R(100)] * 6

    def check(k, delta):
        assert delta > R(1) / 10**6, (obj.n, k, delta)
        margins[k] = min(margins[k], delta.lower())

    old = [(R(0), R(0))] * len(table)
    for i in reversed(obj.r):
        new = []
        for k, (_, r, y, c, f, e, low) in enumerate(table):
            j, g, save = rows[k][i]
            # Unite all intervals that meet the new argument in their interiors.
            assert 0 <= f <= e < len(table)
            off, der = old[f]
            for m in range(f + 1, e + 1):
                off = off.union(old[m][0])
                der = der.union(old[m][1])
            der = g - (D + off) * c * c + der * c * c * c
            off = y * (j - D * c) + off * c
            assert D + off > 0
            new.append((off, der))
            if i:
                check(0, D + off - (1 - y) * der + correction)
                check(1, der + save)
                if r == 1:
                    check(2, D + off - R("5.5"))
            elif low is not None:
                check(3, low - D - off)
                if r == 1:
                    check(4, ball(J0) - D - off)
        old = new
    for i in range(obj.n - 1):
        gain = factor * sum(
            (obj.left[i, k] + obj.right[i, k]) / ball(max(Q(1), b)) ** 2
            for k, (a, b) in enumerate(zip(edges, edges[1:]))
            if supp(a, b)
        )
        check(5, gain - correction)
    # Conservative rational bounds quoted in Appendix C, in printed order here.
    bounds = (2100,140,350,15,6000,2400)
    assert all(x > R(k)/10000 for x,k in zip(margins,bounds))
    print("Margins", obj.n, *(round(float(a), 7) for a in margins), flush=True)


def main():
    start = time.monotonic()
    runs = [Run(n) for n in range(33, 56)]
    # The limiting weighted share in Section 10.2, before rounding either slope.
    slopes = {obj.n: obj.slope for obj in runs if obj.n in (42, 43)}
    share = -slopes[43] / (slopes[42] - slopes[43])
    assert ball(Q("0.5946437364")) < share < ball(Q("0.5946437365"))
    print("Weighted share at length 42", share, flush=True)
    edges = mesh()
    grid = ygrid()
    print("v intervals", len(edges) - 1, "y intervals", len(grid) - 1, flush=True)
    assert len(edges) == 609 and len(grid) == 4353
    assert {Q(3,8), Q(1,2), Q(25,32), Q(16)} <= set(edges)
    assert {Q(1,200),Q(0),Q(1)} <= set(grid)
    assert sigma/(199+sigma) < Q(1,1000)
    table = arguments(grid)
    # Cost of changing the exponent on its two intervals of support.
    assert 16 * (R(6) / 5).log() * (R(2) / 3 + R(32) / 25 - R(1) / 16) < R("5.4964")
    for obj in runs:
        obj.moments(edges)
        print("Exterior margin, lower bound", obj.n, obj.exterior(), flush=True)
        obj.rows = []
    for k in range(0, len(grid) - 1, 100):
        sub = grid[k : k + 101]
        mat = weights(edges, sub)
        for obj in runs:
            obj.rows += integrals(obj, sub, mat)
        if k % 500 == 0:
            print("Grid", k, "elapsed", round(time.monotonic() - start, 1), flush=True)
    print(
        "Order of margins: upper derivative, lower derivative, P(1), two entrances, outward saving"
    )
    for obj in runs:
        assert len(obj.rows) == len(table)
        sweep(obj, table, obj.rows, edges)
    print("All regular strings passed", flush=True)


if __name__ == "__main__":
    main()
