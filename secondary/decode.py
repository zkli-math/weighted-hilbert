"""Reconstruct the two coordinate labels at each site, and verify lists.txt.

In a long string the same middle site can be used repeatedly. In a short one
with two zero end labels a marked gap matters only for lengths 33 through 55.
The independent arithmetic program uses a *larger* family of marks.
The temporary files below are for use by that program.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

HERE = Path(__file__).resolve().parent
source = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE.parent / 'anc'
out = Path(sys.argv[2]) if len(sys.argv) > 2 else None
labels = (0, -1, 61, -5)

def code(c, d, n):
    if n > 60 and d >= 30:
        return 60
    if d >= 4:
        return d
    return labels[c] + (-d if c % 2 else d)

def all_cases():
    for n in range(1,63):
        for l,r in product(range(4),repeat=2):
            if n == 1 and l % 2 and r % 2:
                continue
            vary = 33 <= n <= 55 and l == r == 0
            for gap in range(1,n) if vary else [0]:
                yield (n,l,r,gap)

# Index the directed rows by the two distances and the side of the mark.
seen, states = set(), {}
for line in (source/'lists.txt').read_text().splitlines():
    n, left, right, gap, *ids = map(int,line.split())
    key = (n,left,right,gap)
    assert key not in seen and len(ids) == n
    seen.add(key)
    if n == 62:
        assert ids[30] == ids[31]
    for j, num in enumerate(ids):
        mark = 0
        if 33 <= n <= 55:
            assert gap or left or right
            mark = (1 if j < gap else -1) if gap else (1 if right else -1)
        x = (code(right,n-1-j,n),code(left,j,n),mark)
        a,b,s = x
        assert states.setdefault(num,x) == x

assert seen == set(all_cases()) and len(seen) == 1954
lines = iter((source/'rows.txt').read_text().splitlines())
knots = next(lines)
ends = [list(map(Q,next(lines).split())) for _ in labels]
D,J0,JD,JU = [e[0] for e in ends]
J0,JU = J0*16/3, JU*32/23
assert D == 60600957202895 and all(x.denominator == 1 for x in (J0,JU,JD))
count = int(next(lines))
assert count == 4977
rows = []
weights = [[],[]]
for i in range(count):
    rev,*row = map(int,next(lines).split())
    assert 0 <= rev < count
    rows.append((rev,row))
    for w in weights:
        w.append(next(lines))
assert next(lines,None) is None
for i,(rev,_) in enumerate(rows):
    assert rows[rev][0] == i
    if i in states:
        a,b,s = states[i]
        assert states.setdefault(rev,(b,a,-s)) == (b,a,-s)
assert set(states) == set(range(count))
assert [states[i] for i in range(count)] == sorted(set(states.values()))
for i,(rev,row) in enumerate(rows):
    a,b,s = states[i]
    if a in labels:
        assert row[1:] == ends[labels.index(a)][1:]
        assert weights[0][i] == weights[1][i]

if out is not None:
    with (out/'rule.txt').open('w') as f:
        print(Q('9.9215055'),J0,JU,JD,file=f)
        print(knots,file=f)
        for i,(_,row) in enumerate(rows):
            print(*states[i],*row,file=f)
    with (out/'weights.txt').open('w') as f:
        for line in weights[0]+weights[1]:
            print(line,file=f)
print("Reconstructed the coordinate labels and checked all 1954 lists and 4977 rows.")
