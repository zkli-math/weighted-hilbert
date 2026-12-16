"""Enclose the regular-run calculation, without FLINT, at every y."""

from pathlib import Path
from time import monotonic
from bisect import bisect_left, bisect_right
from array import array
import sys
from interval import I, Q, box, S, D, error
from kernels import U, vectors
from moments import V, solve, limits, moments
from dot import prepare

if not __debug__:
    raise RuntimeError("Enable assertions")
root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / "anc"
with (root / "rule.txt").open() as z:
    top = z.readline().split()
    T = Q(top[0])
    L0 = Q(int(top[1]), 10**13)
    knots = list(map(Q, z.readline().split()))
    line = next(v.split() for v in z if v.split()[0] == "-1")
    poly = [Q(int(v), 10**13) for v in line[4:]]
    knots.append(Q(1))
    poly.append(poly[-1])
assert len(poly) == len(knots) and poly[0] == Q("6.0600957202895") and T == Q("9.9215055")
assert box(poly[0]).hi < D.lo


def entrance(l, r):
    s = Q(3, 16)
    a = s * l / (1 - (1 - s) * l)
    b = s * r / (1 - (1 - s) * r)
    if r <= Q(1, 200):
        assert b <= Q(1, 1000)
        return None
    assert l >= Q(1, 200)

    def f(x):
        j = min(len(knots) - 2, bisect_right(knots, x) - 1)
        t = (x - knots[j]) / (knots[j + 1] - knots[j])
        assert 0 <= t <= 1
        return (1 - t) * poly[j] + t * poly[j + 1]

    low = min([f(a), f(b)] + [p for k, p in zip(knots, poly) if a <= k <= b])
    return box(low / (1 - (1 - s) * l))


grid = sorted(
    {Q(i, 65536) for i in range(257)}
    | {Q(512, i * 2**j) for i in range(512, 1024) for j in range(8)}
    | {Q(1, 200)}
    | {Q(1, j) for j in range(1, 65)}
)
assert len(grid) == 4353 and grid[0] == 0 and grid[-1] == 1


def tiny_arguments():
    b = Q(1, 70)
    assert Q(27, 227) ** 2 < b
    assert (3 - b) / (1 - b) < Q("3.03")
    assert (3 + b) / (1 - b) ** 2 < Q("3.11")
    assert (1 + 10 * b + 5 * b * b) / (1 - b) ** 4 < Q("1.22")
    assert Q(20, 3) * Q("1.22") / 216 < Q(".038")
    upper = sum((-1) ** (i + 1) * Q(1, i * 5**i) for i in range(1, 16))
    assert 16 * upper * (Q(2, 3) + Q(32, 25) - Q(1, 16)) < Q("5.4964")


class Model:
    def __init__(self, n, lower, upper):
        self.n = n
        self.m = solve(n)
        self.base = len(lower)
        self.shift = []
        for row in moments(self.m):
            a = array("q", [v.lo * U // S for v in row])
            b = array("q", [-(-v.hi * U // S) for v in row])
            assert min(a) >= 0
            lower.append(a)
            upper.append(b)
            self.shift.append(((sum(a) - sum(a[2::3])) * U, (sum(b) - sum(b[2::3])) * U))
        self.history = {}
        self.first = 0
        self.margins = [100 * S] * 5

    def check(self, j, x):
        self.margins[j] = min(self.margins[j], x.lo)
        assert x.lo * 10**6 > S, (self.n, j, x)

    def advance(self, k, g, lower, upper):
        l, r, y, c, f, e, low = g
        a, b, h, q, red = lower
        A, B, H, Q1 = upper
        n = self.n
        if l == 0:
            boundary = [error(8 * m * box(r)) for m in self.m]
        else:
            v, w = 1 / (2 * r), 1 / (2 * l)
            boundary = [4 * box(v, w) * z for z in limits(self.m, v, w)]
        while self.first < f:
            del self.history[self.first]
            self.first += 1
        new = [None] * (n + 1)
        new[n] = (I(0), I(0))
        self.history[k] = new
        # new[i] is P_{i-1}-D and its derivative, or H_0-D at i=0.
        for i in reversed(range(n)):
            j = n - 1 - i
            x = self.base + i
            z = self.base + j
            d0, d1 = self.shift[i]
            scale = S // (U * U)
            J = I((a[x] + h[z]) * scale, (A[x] + H[z]) * scale) + error(5 * self.m[i] / V)
            E = (
                I((b[x] + q[z] - d1) * scale, (B[x] + Q1[z] - d0) * scale)
                - boundary[j]
                + error(13 * self.m[i] / V)
            )
            save = I(red[z] * scale) * 5 / 2
            t, d = self.history[f][i + 1]
            for h0 in range(f + 1, e + 1):
                u, v = self.history[h0][i + 1]
                t = t.hull(u)
                d = d.hull(v)
            off = y * (J - D * c) + t * c
            der = E - (D + t) * c * c + d * c * c * c
            new[i] = off, der
            P = D + off
            if i:
                self.check(0, P - (1 - y) * der + box(Q(3, 4)))
                self.check(1, der + save)
                if r == 1:
                    self.check(2, P - box(Q(11, 2)))
            elif low is not None:
                self.check(3, low - P)
                if r == 1:
                    self.check(4, box(L0) - P)


def main(lengths=range(33, 56)):
    tiny_arguments()
    assert S % (U * U) == 0
    start = monotonic()
    lower, upper = [], []
    models = [Model(n, lower, upper) for n in lengths]
    lo, hi = prepare(lower), prepare(upper)
    del lower, upper
    for a in range(0, len(grid) - 1, 16):
        info = []
        lower = []
        upper = []
        for k in range(a, min(len(grid) - 1, a + 16)):
            l, r = grid[k : k + 2]
            f = bisect_right(grid, l / (1 + l)) - 1
            e = bisect_left(grid, r / (1 + r)) - 1
            assert 0 <= f <= e <= k
            y = box(l, r)
            info.append((l, r, y, 1 / (1 + y), f, e, entrance(l, r)))
            L, H = vectors(l, r)
            lower.extend(L)
            upper.extend(H)
        bot, top = lo(lower), hi(upper)
        for j, g in enumerate(info):
            for model in models:
                model.advance(a + j, g, bot[5 * j : 5 * j + 5], top[4 * j : 4 * j + 4])
        if a % 256 == 0:
            print(
                "Cells through",
                a + len(info),
                "elapsed",
                round(monotonic() - start, 1),
                flush=True,
            )
    for model in models:
        print(
            model.n,
            "lower margins in millionths",
            *[10**6 * v // S for v in model.margins],
            flush=True,
        )
    print(
        "All regular tests passed at",
        len(models),
        "lengths in",
        round(monotonic() - start, 1),
        "seconds.",
    )


if __name__ == "__main__":
    main()
