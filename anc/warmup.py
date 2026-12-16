"""The scalar calculation for the one-profile bound. Only Python's integers and fractions are used."""

from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Please leave assertions enabled.")


def L(y):
    # Upper bound for log y on [1,2] from the series for twice arctanh.
    z = (y - 1) / (y + 1)
    assert 0 <= z <= Q(1, 3)
    return 2 * sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(6)) + z**13


def log(x):
    assert x >= 1
    n = 0
    while x > 2:
        n += 1
        x /= 2
    y = (n * L(Q(2)) + L(x)) * 10**16
    return Q(-(-y.numerator // y.denominator), 10**16)


t = [Q(2) ** j * (1 + Q(i, 8)) for j in range(-8, 8) for i in range(8)] + [Q(256)]
v = [x * x / 2 for x in t]
assert v[0] == Q(1, 2**17) and v[-1] == 2**15 and L(Q(2)) < Q("0.7")
assert v[0] + (3 + 30 * Q(".7")) / v[-1] < Q(".001")
assert 5 * v[0] * (3 + 34 * Q(".7")) + 5 / v[-1] < Q(".00125")
u = []
A = Q(".001")
for i in range(128):
    x = (t[i] + t[i + 1]) / 2
    if x < 1:
        g = x**4 * (830 + 400 * x**4 + 300 * x**8) / 1000
    else:
        g = (215 + 311 * x**3 + 37 * x**4) / 1000
    l, r = v[i], v[i + 1]
    A += (1 / l - 1 / r) * log(1 + g)
    u.append((l, r, log(1 + 1 / g)))
assert A < Q("4.311")


def J(y):
    total = Q(".00125")
    for l, r, k in u:
        total += k * (r - l) / ((1 + y * l) * (1 + y * r))
        b = min(r, 1 / (2 * y)) if y else r
        if b > l:
            total += k * (b - l) / ((1 - y * l) * (1 - y * b))
    return total


grid = sorted({Q(i, 16) for i in range(17)} | {1 / (2 * r) for r in v if 2 * r >= 1})
values = {y: J(y) for y in grid}
B = max(
    values[y] * (1 + l / 2 + r / 2) ** 2 / (1 + l + r - y)
    for l, r in zip(grid, grid[1:])
    for y in [l, r]
)
assert B < Q("5.707")
pi_low = 16 * sum(Q((-1) ** k, (2 * k + 1) * 5 ** (2 * k + 1)) for k in range(4)) - Q(
    4, 239
)
assert pi_low > Q("3.1415")
assert Q("4.311") + Q("5.707") < Q("3.19") * Q("3.1415")
print(len(u), "steps and", len(grid), "endpoints. All comparisons passed.")
print("A < 4.311 and B < 5.707, giving the strict upper bound 3.19.")
