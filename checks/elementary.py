"""Rational cross-check of the short calculations in the elementary 3.19 proof.

No grid for J is needed. The integrations and analytic inequalities are
proved in the text. Only bounds for constants and a polynomial identity
are checked here. Run with plain Python, without optimization flags.
"""
from fractions import Fraction as Q
from math import comb, lcm

if not __debug__:
    raise RuntimeError("Run without -O or PYTHONOPTIMIZE.")


def log_part(x, upper):
    assert 1 <= x <= 2
    w = (x - 1) / (x + 1)
    v = 2 * sum(w ** (2*j+1) / (2*j+1) for j in range(12))
    return v + w**25 if upper else v


def log(x, upper=False):
    x = Q(x)
    if x < 1:
        return -log(1/x, not upper)
    n = 0
    while x > 2:
        x /= 2
        n += 1
    return log_part(x, upper) + n * log_part(Q(2), upper)


def arctan_recip(x, n):
    return sum(Q((-1)**j, (2*j+1)*x**(2*j+1)) for j in range(n))


def check():
    pi, Pi = Q("3.14159265"), Q("3.14159266")
    assert pi < 16*arctan_recip(5, 8) - 4*arctan_recip(239, 3)
    assert Pi > 16*arctan_recip(5, 9) - 4*arctan_recip(239, 2)
    r, R = Q("1.73205080"), Q("1.73205081")
    assert r*r < 3 < R*R

    data = [2766, 2403, 2104, 1833, 1567, 1296, 1010, 709, 399, 111]
    total = Q(0)
    for i, c in enumerate(data):
        t = Q(i*i+(i+1)**2, 200)
        # Round down on the inside before taking the outer logarithm.
        h = (t*t-3*log(t, True)) * 10**10
        assert log(Q(h.numerator // h.denominator, 10**10)) > Q(c, 1000)
        total += Q((2*i+1)*c, 10**5)
    assert total == Q("0.94342")
    assert 4-2*total+Q(8,15)-Q(2,25)*(Q(1,9)+Q(6,49)+Q(18,125)) < Q("2.6165")
    assert 2*log(Q(18,49),True)+2*Pi/(3*r)+Q(10,7)*log(6,True) < Q("1.766")
    print("Ten midpoint bounds and the two bounds for A passed.")

    d = log(Q(49,31),True)
    assert d < Q(1,2)
    lo, hi = pi*r/6, Pi*R/6
    p = list(map(Q, ["5.605", "-5.201", "3.2542", "-2/3", "-0.1594",
                     "0", "-0.0126", "0", "-0.0024"]))
    assert Q(10,3)+d+2*hi < p[0]
    assert -3*(Q(1,2)+pi**2/8) < p[1]
    assert p[3] == -Q(2,3)
    for j in range(1,5):
        lo, hi = 3*(Q(1,2*j-1)-hi), 3*(Q(1,2*j-1)-lo)
        b = (d+2*hi)/(2*j+1) + Q(3,(2*j-1)**2)-Q(1,2*j-3)
        assert Q(2*j+1,4**j)*b < p[2*j]
    print("The bounds on the coefficients of J passed.")

    # Compute (1+X)^9 times the difference after y=X/(1+X).
    coeffs = [Q("5.635")] + [Q(0)]*9
    for i, c in enumerate(p):
        coeffs[i] -= c
        coeffs[i+1] -= c
    square = [Q(1,7),-Q(9,8),Q(1)]
    for j, a in enumerate(square):
        for k, b in enumerate(square):
            coeffs[j+k] -= a*b
    out = [sum(comb(9-j, k-j)*coeffs[j] for j in range(k+1)) for k in range(10)]
    D = lcm(*(q.denominator for q in out))
    assert min(out) > 0
    print("Power coefficients with common denominator",D)
    print([int(c*D) for c in out])
    assert Q("2.6165")+Q("1.766")+Q("5.635") < Q("10.018") < Q("3.19")*pi
    print("The final polynomial and the comparison with 3.19 passed.")


if __name__ == "__main__":
    check()
