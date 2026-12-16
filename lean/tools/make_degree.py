"""Find a finite-field witness for the degree proof.

The Lean checker takes the two candidate progression vectors as input.
Search and interpolation do not enter the trusted calculation.
"""
from math import factorial
from pathlib import Path
from time import monotonic
from flint import nmod_mat, nmod_poly
import sys

lean = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(lean.parent / 'anc'))
from degree import interpolate

D = 1890


def rows(n, p):
    m = pow(n+1, -1, p)
    r = [i * (n+1-i) * m % p for i in range(1, n+1)] + [0]
    P = nmod_mat([
        [0 if i == j else r[i] * pow(i-j, -1, p) % p for j in range(n)]
        + [r[i]] for i in range(n)
    ] + [[m]*n+[0]], p)
    return r, P


def pair(p, I, R):
    """Compute the eigenvector at x modulo R using successive powers.

    For y=(u_i v_j), the two equations imply
      x (r_i-s_j) y_ij = I (P y - y Q^t)_ij.
    Exclude the corner with i=42 and j=43. Its equation L(y)=0
    determines its value from L(xy)=0. This gives a linear map M on
    the remaining entries. For the monic R, the polynomial quotient
    of R(x) by x-M applied to the first coordinate gives a null vector
    at x by the recurrence in the loop below.
    """
    r, P = rows(42, p)
    s, Q = rows(43, p)
    Q = Q.transpose()
    n, m = 42, 43
    a, b = pow(n+1, -1, p), pow(m+1, -1, p)
    c = pow(n*a-m*b, -1, p)
    row = [i*(m+1)+m for i in range(n)]
    col = [n*(m+1)+j for j in range(m)]
    inv = [I * pow(u-v, -1, p) % p for u in r for v in s if u or v]
    assert len(inv) == D+1

    def step(v):
        W = nmod_mat(n+1, m+1, v+[0], p)
        next_v = [int(x)*w % p for x, w in zip((P*W-W*Q).entries(), inv)]
        L = a*sum(next_v[k] for k in row) - b*sum(next_v[k] for k in col)
        delta = -c*L % p
        for k in row+col:
            next_v[k] = (next_v[k]+delta) % p
        return next_v, delta*pow(I, -1, p) % p

    v = [1]+[0]*D
    coord = []
    for i in range(D-1, -1, -1):
        w, corner = step(v)
        coord.append([v[k] for k in row+col]+[corner])
        w[0] = (w[0]+int(R[i])) % p
        v = w
    assert not any(v)
    U = [nmod_poly(list(t), p) for t in zip(*reversed(coord))]
    g, inv, rem = U[-1].xgcd(R)
    assert g.is_one()
    U = [u*inv % R for u in U[:-1]]
    u, v = U[:42], U[42:]
    x = nmod_poly([0, 1], p)
    t = sum(u)*(-I*a % p)
    for w in [u, v]:
        n = len(w)
        assert not ((n+1)*t+I*sum(w))
        r, _ = rows(n, p)
        for j in range(n):
            total = sum(w[k]*pow(j-k, -1, p) for k in range(n) if k != j)
            assert ((x*r[j]-t)*w[j] - (total+1)*(I*r[j] % p)) % R == 0
    return [x, t] + U


def coords(f, d):
    a = list(map(int, f))
    assert len(a) <= d
    return a + [0]*(d-len(a))


def convert(p, R, polynomials):
    """Represent everything in F_p[y]/(y^D-c), y^p=zeta*y."""
    x = nmod_poly([0, 1], p)
    assert (p-1) % D == 0
    for a in range(1000):
        c = int(R(-a % p))
        zeta = pow(c, (p-1)//D, p)
        if c and all(pow(zeta,D//q,p) != 1 for q in (2, 3, 5, 7)):
            break
    else:
        raise ValueError("found no suitable c")
    assert pow(zeta,D,p)==1
    print('translate', a, 'c', c, 'zeta', zeta, flush=True)
    y = (x+a).pow_mod((p**D-1)//((p-1)*D), R)
    assert y.pow_mod(D,R) == c
    L = [coords(nmod_poly([1],p),D)]
    u = y
    for k in range(1,D):
        L.append(coords(u,D))
        u = u*y%R
    assert u == c
    P = nmod_mat(L,p).transpose()
    V = nmod_mat([coords(f,D) for f in polynomials],p).transpose()
    W = P.solve(V)
    assert P*W == V
    w = [list(map(int, a)) for a in W.transpose().tolist()]
    assert w[0][1]
    return c,zeta,w


def construct(p, I):
    start = monotonic()
    G = interpolate(p,I)
    x = nmod_poly([0,1],p)
    R = G(x**2)*pow(int(G[D//2]), -1, p)
    print('interpolated in', round(monotonic()-start,1), flush=True)
    polys = pair(p,I,R)
    print('found both vectors in', round(monotonic()-start,1), flush=True)
    assert (p-1)%D == 0
    c,zeta,W = convert(p,R,polys)
    print('converted to binomial basis in', round(monotonic()-start,1), flush=True)
    return p, I, c, zeta, W


dest = lean / 'WeightedHilbert' / 'DegreeSeed.lean'


def encode(a):
    assert len(a)==1890 and all(0 <= x < 2**32 for x in a)
    parts=[]
    for j in range(0,len(a),12):
        w=sum(x << (32*i) for i,x in enumerate(a[j:j+12]))
        parts.append('0x%096x' % w)
    return 'spread (words [\n    '+',\n    '.join(parts)+']) 11'



if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    p, I, c, r, (Z, t, *U) = construct(196321861, 53408186)
    assert len(U)==85
    T=[-x*(43*44*factorial(42)) % p for x in t]

    with dest.open('w') as out:
        def show(*args):print(*args,file=out)
        show("""import Init

/-!
# Data for the algebraic degree

Each of the 87 lists contains the proposed coefficients in ascending
order, twelve per hexadecimal word, with the lowest index on the right.
We insert zero padding to use 160-bit digits in the integer products.
No property of the data, or of these decoding functions, is assumed.
Generation is described in tools/make_degree.py.
-/
namespace WeightedHilbert.Degree.Seed

def words : List Nat → Nat
  | [] => 0
  | h::t => h + words t * 2^384

def spread (a : Nat) : Nat → Nat
  | 0 => a
  | k+1 =>
    let n := 2^k
    let base := 2^(32*n)
    let wide := 2^(160*n)
    let pattern := (base-1)*((2^327680-1)/(wide^2-1))
    spread ((a &&& pattern) + wide*((a/base) &&& pattern)) k
""")
        for name,typ,val in [('p','Nat',p),('imaginary','Int',I),('c','Nat',c),('omega','Nat',r)]:
            show('def %s : %s := %d' % (name,typ,val))
        for nam,ar in [('level', Z),('parameter',T)] + [(f'u{i}',x) for i,x in enumerate(U[:42])]+[(f'v{i}',x) for i,x in enumerate(U[42:])]:
            show(f'\ndef {nam} : Nat := '+encode(ar))
        for letter,n in [('u',42),('v',43)]:
            show(f'\ndef {letter} : Option (Fin {n}) → Nat')
            show('  | none => 1')
            show('  | some i => (['+', '.join(f'{letter}{i}' for i in range(n))+'] : List Nat).getD i.val 0')
        show('\nend WeightedHilbert.Degree.Seed')
    print(dest.name,dest.stat().st_size)
