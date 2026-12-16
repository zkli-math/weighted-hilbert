"""Closed real intervals with integer endpoints in units of 2^-120."""

from arith import ONE as S, log_bounds, Q, pi_bounds


class I:
    __slots__ = ("lo", "hi")

    def __init__(self, l, h=None):
        self.lo = l
        self.hi = l if h is None else h
        assert self.lo <= self.hi

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, y):
        if isinstance(y, int):
            return I(self.lo + y * S, self.hi + y * S)
        return I(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        if isinstance(y, int):
            if y >= 0:
                return I(self.lo * y, self.hi * y)
            return I(self.hi * y, self.lo * y)
        a, b, c, d = self.lo, self.hi, y.lo, y.hi
        if a >= 0 and c >= 0:
            return I(a * c // S, -(-b * d // S))
        t = a * c, a * d, b * c, b * d
        return I(min(t) // S, -(-max(t) // S))

    __rmul__ = __mul__

    def inv(self):
        assert self.lo * self.hi > 0
        return I(S * S // self.hi, -(-S * S // self.lo))

    def __truediv__(self, y):
        if isinstance(y, int):
            assert y > 0
            return I(self.lo // y, -(-self.hi // y))
        return self * y.inv()

    def __rtruediv__(self, y):
        return y * self.inv()

    def log(self):
        return I(log_bounds(self.lo, S)[0], log_bounds(self.hi, S)[1])

    def hull(self, y):
        return I(min(self.lo, y.lo), max(self.hi, y.hi))

    def __repr__(self):
        return "[" + str(self.lo / S) + ", " + str(self.hi / S) + "]"


def box(l, h=None):
    if h is None:
        h = l
    assert l <= h
    return I((S * l.numerator) // l.denominator, -(-(S * h.numerator) // h.denominator))


def error(y):
    e = max(abs(y.lo), abs(y.hi))
    return I(-e, e)


# These wider intervals contain the enclosures proved by hundred.py.
a = Q("0.96449418949412209828339387451362114")
lam = Q("3.15811334913780376569156444627791659")
mu = box(lam - Q("1e-33"), lam + Q("1e-33"))
t = box(a - Q("2e-30"), a + Q("2e-30"))
D = 2 * box(*pi_bounds()) * t
