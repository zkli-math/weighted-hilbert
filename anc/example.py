"""The twenty-site calculation. This uses only Python fractions."""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run without -O.")

r = [-10, -4,   2,   7,  11,  14,  16, 18, 19, 20]
s = [-10,-16, -18, -17, -15, -13, -10, -8, -5, -2]
r = r + r[::-1]
s = s + [-x for x in s[::-1]]
n = len(r)
m = [x*x+y*y for x,y in zip(r,s)]
W = sum(m)
H = sum(Q(2*(r[j]*s[k]-s[j]*r[k]), k-j)
        for k in range(n) for j in range(k))
K = sum((Q(1,j+1)+Q(1,n-j))*m[j] for j in range(n))
B = Q(sum(r)**2+sum(s)**2, n+1)
assert (W,H,K,B) == (6766, Q(255333391727,14549535),
                     Q(125132991883,58198140), Q(11532,7))
print("W =", W, " H =", H, " K =", K, " B =", B)
for t in (Q("3.15007"),Q("3.15008")):
    assert t*W > H
    assert ((t*W-H)**2 < 4*K*B) if t == Q("3.15007") else ((t*W-H)**2 > 4*K*B)
print("3.15007 < (H + 2 sqrt(K B))/W < 3.15008.")
