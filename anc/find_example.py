"""Optional numerical search for the example at the end of Section 4.3.

Needs NumPy. Does not write any files. The proof uses the distributed
integers and the separate verification in anc/finite.py. The vector
found here is allowed to depend on the linear algebra library in use.
"""
from pathlib import Path
import numpy as np

from finite import right_gaps


def find(gaps, level=3.14159268, center=10**8):
    # Give the middle point coordinate zero. Use the points to the right.
    x = np.cumsum(gaps, dtype=float)
    h = np.sqrt(np.minimum(gaps, gaps[1:] + gaps[-1:]))
    # Let r and s be real and imaginary parts divided by center * h.
    # On the left the imaginary parts change sign. For a = level,
    # a*r = B.T @ s, a*s = B @ r + h/x, by the stationarity equations.
    B = x[:, None] - x
    np.fill_diagonal(B, np.inf)
    np.reciprocal(B, out=B)
    B += 1 / (x[:, None] + x)
    B *= h[:, None]
    B *= h

    # Eliminate the real parts to obtain one real system.
    G = -(B @ B.T)
    G.flat[::len(x) + 1] += level**2
    z = np.linalg.solve(G, h / x)
    r = np.rint(center * h * (B.T @ z))
    s = np.rint(center * level * h * z)
    return [(center, 0)] + list(zip(map(int, r), map(int, s), strict=True))


if __name__ == "__main__":
    u = find(right_gaps())
    data = Path(__file__).with_name("points.txt")
    ref = [tuple(map(int, line.split())) for line in data.read_text().splitlines()]
    different = sum(p != q for p, q in zip(u, ref, strict=True))
    print("NumPy", np.__version__)
    print("Center and right half,", len(u), "rows")
    print("Rows differing from points.txt after rounding:", different)
    if different:
        print("Numerical search only. Use anc/finite.py for the proof.")

