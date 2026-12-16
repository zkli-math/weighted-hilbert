"""Check both degree assertions in Appendix A by a single prime.

Requires python-flint. No factorization or numerical root finder is used.
"""
from math import isqrt
from flint import nmod_mat, nmod_poly


def monic_pencil(n, p, I):
    """Return the monic normalization of P_n(z,t) as a polynomial in t."""
    b = pow(n + 1, -1, p)
    r = [j * (n + 1 - j) * b % p for j in range(1, n + 1)]
    B = nmod_mat([
        [0 if j == k else -r[j] * I * pow(j - k, -1, p) % p for k in range(n)]
        + [r[j]] for j in range(n)
    ] + [[p - b] * n + [0]], p)

    def at(z):
        for j in range(n):
            B[j, j] = r[j] * z % p
        return B.charpoly()
    return at


def monic_level(n, p, I):
    """Return P_n(X,t)/((n+1)t) as a polynomial in X at nonzero t."""
    h = [(pow(j, -1, p) + pow(n+1-j, -1, p)) % p for j in range(1, n+1)]
    A = nmod_mat([[0 if j == k else I * pow(j-k, -1, p) % p
                   for k in range(n)] for j in range(n)], p)
    ones = nmod_mat([[1]*n for _ in range(n)], p)

    def at(t):
        for j in range(n):
            A[j, j] = t * h[j] % p
        return (A + pow((n+1)*t, -1, p) * ones).charpoly()
    return at


def interpolate(p, I, parameter=False):
    """The even polynomial in z equals G(z^2). Use Newton interpolation."""
    build = monic_level if parameter else monic_pencil
    A, B = [build(n, p, I) for n in (42, 43)]

    def value(z):
        r = int(A(z).resultant(B(z)))
        # The two leading coefficients contribute z^(43+42).
        # The specialization at zero removes one power.
        return r * pow(z, 84, p) % p if parameter else r

    start = 1 if parameter else 0
    Y = nmod_poly([0, 1], p)
    G = nmod_poly([], p)
    V = nmod_poly([1], p)
    for z in range(start, start+946):
        y = z*z % p
        a = (value(z) - int(G(y))) * pow(int(V(y)), -1, p) % p
        G += a * V
        V *= Y - y
    assert G.degree() == 945
    assert int(G((start+946)**2 % p)) == value(start+946)
    return G


def check(p, I, parameter=False):
    if not __debug__:
        raise RuntimeError("Leave assertions enabled.")
    assert p > 1892 and all(p % j for j in range(2, isqrt(p) + 1))
    assert (I*I + 1) % p == 0
    print("parameter" if parameter else "level", flush=True)
    G = interpolate(p, I, parameter)
    print(p, I, int(G[0]), int(G[945]), flush=True)
    if (p, I) == (8513, 1203):
        assert (int(G[0]), int(G[945])) == ((2772, 7735) if parameter else (1243, 2801))
    X = nmod_poly([0, 1], p)
    R = G(X**2)
    d = 1890
    assert R.degree() == d and d == 2 * 3**3 * 5 * 7
    for q in (2, 3, 5, 7):
        assert R.gcd(X.pow_mod(p ** (d // q), R) - X).degree() == 0
        print("gcd is constant at", d // q, flush=True)
    assert X.pow_mod(p**d, R) == X
    print("The modular polynomial is irreducible of degree", d, flush=True)


if __name__ == "__main__":
    check(8513, 1203)
    check(8513, 1203, parameter=True)
