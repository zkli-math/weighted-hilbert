"""Unit progression profiles and two moments on each integration cell. Real and complex enclosures use python-flint."""

from fractions import Fraction as Q

from flint import acb, acb_mat, arb_mat, ctx
from flint import arb as R
from flint import arb_series as series

if not __debug__:
    raise RuntimeError("Run without -O.")
ctx.prec = 112
ctx.cap = 9


def ball(x):
    return R(x.numerator) / x.denominator


def interval(a, b):
    return ball(a).union(ball(b))


def err(x):
    return R(0, x.abs_upper())


# Form the enclosures directly from the rational tests.
from crossing import L, c, delta, radius
pi = R.pi()
lam = interval(L, L+delta)
tau = ball(Q("3.1581133"))
assert tau < lam
a0 = interval(c-radius, c+radius)
D = 2 * pi * a0
eta = Q(15, 16)
sigma = Q(3, 16)
V = 2**18


class Run:
    """All right-facing exponents of one regular string, indexed from 0."""
    def __init__(self, n):
        ctx.prec = 112
        assert 33 <= n <= 55
        self.n = n
        self.r = range(n)
        level = lam if n in (42, 43) else tau

        def entry(i, j):
            if i != j:
                return acb(0, R(-1) / (i - j))
            return level - a0 * (R(1) / (i + 1) + R(1) / (n - i))

        A = acb_mat([[entry(i, j) for j in self.r] for i in self.r])
        for k in range(1, n + 1):
            assert acb_mat([[A[i, j] for j in range(k)] for i in range(k)]).det().real > 0
        u = A.solve(acb_mat([[1] for _ in self.r]))
        if n not in (42, 43):
            assert sum(u[j, 0].real for j in self.r) < (n + 1) * a0
        self.m = [abs(u[j, 0]) ** 2 for j in self.r]
        # A slope of the supporting curve at the crossing. The sum of the
        # solution is known analytically at the two critical lengths.
        if n in (42, 43):
            slope = (sum(x*(R(1)/(i+1)+R(1)/(n-i))
                         for i,x in enumerate(self.m)) - (n+1))/sum(self.m)
            if n == 42:
                assert R('0.000868') < slope < R('0.000869')
            else:
                assert R('-0.001275') < slope < R('-0.001274')
            self.slope = slope
            print("Length", n, "slope", slope, flush=True)
        assert all(3 < t < 7 for t in self.m)
        self.M = sum(self.m)
        self.v = [u[j, 0] for j in self.r]

    def formula(self, v, left):
        """K+2 log v for left<1, K otherwise. Use the smooth piece just right of left."""
        m = self.m
        skip = int(2 * left)
        inv = {
            j: 1 / ((v - j) * (v - j)) for j in range(1 - self.n, self.n) if j < 0 or j > skip
        }
        vv = v * v
        result = []
        for i in self.r:
            B = 1 + sum(m[j] * inv[j - i] for j in self.r if j < i or j > i + skip)
            if left < 1:
                result.append((vv + m[i] / B).log())
            else:
                result.append((1 + m[i] / (vv * B)).log())
        return result

    def moments(self, edges):
        """Integrate K against the two linear interpolation weights on every cell."""
        ctx.prec = 112
        ctx.cap = 9  # Retain the coefficient bounding the eighth-order remainder.

        def logpart(x):
            if x == 0:
                return R(0), R(0)
            t = x.log()
            return 2 * x * (1 - t), x * x * (R(1) / 2 - t)

        L = []
        H = []
        limits = []
        for a, b in zip(edges, edges[1:]):
            j = int(2 * a)
            assert 2 * b <= j + 1 or j >= self.n - 1
            v, w = ball(a), ball(b)
            c, h = (v + w) / 2, (w - v) / 2
            coeff = self.formula(series([c, 1]), a)
            bound = self.formula(series([interval(a, b), 1]), a)
            if j < 2:
                p, q = logpart(v)
                r, s = logpart(w)
                add0 = r - p
                add1 = s - q - c * add0
            else:
                add0 = add1 = R(0)
            left = []
            right = []
            if a >= Q(1, 2):
                sub = 2 * interval(a, b).log() if j < 2 else 0
                limits.append([v[0] - sub for v in bound])
            else:
                limits.append([R(0)] * self.n)
            for i, t in enumerate(coeff):
                rem = err(bound[i][8] * 2 * h**9 / 9)
                m0 = (
                    add0
                    + sum(t[k] * 2 * h ** (k + 1) / (k + 1) for k in range(0, 8, 2))
                    + rem
                )
                m1 = (
                    add1
                    + sum(t[k] * 2 * h ** (k + 2) / (k + 2) for k in range(1, 8, 2))
                    + h * rem
                )
                left.append((m0 - m1 / h) / 2)
                right.append((m0 + m1 / h) / 2)
            L.append(left)
            H.append(right)
        self.limits = arb_mat(limits).transpose()
        self.left = arb_mat(L).transpose()
        self.right = arb_mat(H).transpose()

    def exterior(self):
        """One interval for s = t**2 in the comparison in Appendix C.2."""
        c = R(self.n + 1) / 2
        s = interval(Q(0), Q(1, 216**2))
        E = sum(v.real for v in self.v)
        A, B, J, U = (R(0) for _ in range(4))
        for j, v in enumerate(self.v, 1):
            w = j - c
            z = w**2 * s
            assert z < 1
            q = 1 / (1 - z)
            A += q * v.real
            B += w * q * v.imag
            J += w**2 * (3 - z) * q**2 * v.real
            U += w * q**2 * v.imag
        N = J - (E + s * J) * B + 2 * U * A
        margin = (R(241)/250 * (self.n + 1) * (c**2 + self.M)
                  - (N + self.M**2 / 108)).lower()
        assert margin > 500
        return margin


def mesh():
    N = 32
    return sorted(
        {Q(j, N) for j in range(N)}
        | {Q(j, 2) for j in range(2, 65)}
        | {Q((N + j) * 2**k, N) for j in range(N) for k in range(18)}
        | {Q(V)}
    )


if __name__ == "__main__":
    for n in range(33, 56):
        print("Exterior margin, lower bound", n, Run(n).exterior(), flush=True)
    print("PASS Appendix C.2 only. Use verify.py to check the entire paper.")
