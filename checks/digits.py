"""Enclose the answer to a requested number of decimal places.

This stand-alone experiment uses Python integers only. The search is
Newton's method with rounded entries. Its output is untrusted. Four
integer sign tests at the proposed parameter certify the enclosure.
See docs/digits.md for the proof and the relation with the Lean code.

Try python3 checks/digits.py 100 or python3 checks/digits.py 300.
"""
from argparse import ArgumentParser
from math import lcm

D = lcm(*range(1, 44))
LENGTHS = (42, 43)


def nearest(a, b):
    if b <= 0:
        raise ArithmeticError("Expected a positive divisor")
    return (a + b//2) // b


def trial(n, t, x, q):
    """Approximate solution of (8.1) with parameter t/q, level x/q."""
    def entry(i, j):
        if j == n:
            return D*q, 0
        if i == j:
            return D*x - t*(D//(i+1) + D//(n-i)), 0
        return 0, -q*(D//(i-j))

    a = [[entry(i, j) for j in range(n+1)] for i in range(n)]
    for k in range(n):
        p, _ = a[k][k]
        for i in range(k+1, n):
            r, s = a[k][i]
            for j in range(i, n+1):
                u, v = a[k][j]
                f, g = a[i][j]
                a[i][j] = f - nearest(r*u+s*v, p), g - nearest(r*v-s*u, p)

    z = [None]*n
    for i in reversed(range(n)):
        p, _ = a[i][i]
        f, g = a[i][n]
        f *= q
        g *= q
        for j in range(i+1, n):
            u, v = a[i][j]
            r, s = z[j]
            f -= u*r - v*s
            g -= u*s + v*r
        z[i] = nearest(f, p), nearest(g, p)
    return z


def equation(n, t, x, q):
    z = trial(n, t, x, q)
    m = [r*r+s*s for r, s in z]
    a = D*sum(m)
    b = sum(w*(D//(i+1)+D//(n-i)) for i, w in enumerate(m)) - (n+1)*q*q*D
    c = D*q*q*(sum(r for r, _ in z) - (n+1)*t)
    return a, b, c


def propose(places, extra):
    q = 10**(places+extra)
    t = nearest(q*96449419, 10**8)
    x = nearest(q*315811335, 10**8)
    for _ in range(8 + (places+extra).bit_length()):
        a, b, c = equation(42, t, x, q)
        u, v, w = equation(43, t, x, q)
        det = b*u - a*v
        dt = nearest(a*w-c*u, det)
        dx = nearest(b*w-c*v, det)
        t += dt
        x += dx
        if max(abs(dt), abs(dx)) < 10**9:
            lo = (x // 10**extra) * 10**extra
            return t, lo, lo + 10**extra, q
    raise ArithmeticError("No stable proposal")


def truncate(a, b):
    return a // b if a >= 0 else -((-a)//b)


def sign_test(n, t, x, q, positive):
    """Strict upper or lower test. Mirrors Pencil.start, reduceAt and verify."""
    scale = (n+1)*t

    def entry(i, j):
        re = -q*q*D
        if i == j:
            re += scale*(D*x - t*(D//(i+1) + D//(n-i)))
        im = -scale*q*(D//(i-j)) if i != j else 0
        return re, im

    a = [[entry(i, j) for j in range(n)] for i in range(n)]
    for k in reversed(range(1, n)):
        p, s = a[k][k]
        if p <= 0 or s:
            return False
        shift = -2*k if positive else 2*k
        for i in range(k):
            r, s = a[k][i]
            for j in range(i+1):
                u, v = a[k][j]
                f, g = a[i][j]
                a[i][j] = (f - truncate(r*u+s*v, p) + (shift if i == j else 0),
                           g - truncate(r*v-s*u, p))
    r, s = a[0][0]
    return s == 0 and (r > 0 if positive else r < 0)


def verified(t, lo, hi, q):
    """Use the two anchor comparisons from Section 4 as well."""
    if not (q > 0 and 964*q < 1000*t < 965*q and 31581133*q < 10**7*lo < 10**7*hi):
        return False
    if not sign_test(42, 964*10**37, 31581133*10**33, 10**40, True):
        return False
    if not sign_test(43, 965*10**37, 31581133*10**33, 10**40, True):
        return False
    return all(sign_test(n, t, lo, q, False) and sign_test(n, t, hi, q, True)
               for n in LENGTHS)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("places", nargs="?", default=100, type=int)
    args = parser.parse_args()
    d = args.places
    if d < 8:
        parser.error("Use at least eight places to separate the result from the two anchors.")
    for extra in (20, 40, 80):
        t, lo, hi, q = propose(d, extra)
        if verified(t, lo, hi, q):
            print("All six integer tests passed.")
            print("T =", t, "\nL =", lo, "\nU =", hi, "\nQ =", q)
            print("L/Q < C_* < U/Q, with U/Q - L/Q = 10^(-%s)." % d)
            digits = str(lo // 10**extra)
            print(digits[0] + "." + digits[1:] + "...")
            return
    raise ArithmeticError("No enclosure certified. Try more guard digits.")


if __name__ == "__main__":
    main()
