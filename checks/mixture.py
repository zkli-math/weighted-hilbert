"""Independent check of the limiting proportions in Section 10.2.

The only external input to this short calculation is the box for
the minimizer and the value in Section 4. To check the box first,
run python3 -BES secondary/hundred.py.
"""
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "secondary"))
from masses import solve, S, Q


def bounds(x, y, places=14):
    # Print enclosing decimals by rounding the endpoints outwards.
    unit = 10**places

    def decimal(k):
        a, b = divmod(k, unit)
        return f"{a}.{b:0{places}d}"

    assert 0 < x <= y
    left = x.numerator * unit // x.denominator
    right = -(-y.numerator * unit // y.denominator)
    return f"[{decimal(left)}, {decimal(right)}]"


def speed(n):
    # Return bounds for the absolute value of the derivative.
    m = solve(n)
    end = [Q(1, i+1) + Q(1, n-i) for i in range(n)]
    lo = sum(h * x.lo for h, x in zip(end, m)) - (n+1)*S
    hi = sum(h * x.hi for h, x in zip(end, m)) - (n+1)*S
    if n == 43:
        lo, hi = -hi, -lo
    assert 0 < lo <= hi
    a = lo / sum(x.hi for x in m)
    b = hi / sum(x.lo for x in m)
    print("length", n, "slope", "+" if n == 42 else "-", bounds(a, b))
    return a, b


p, P = speed(42)
q, Qmax = speed(43)
lo, hi = q / (P+q), Qmax / (p+Qmax)
print("share at length 42", bounds(lo, hi, 12))
assert Q("0.5946437364") < lo <= hi < Q("0.5946437365")

