"""Check the points in the Section 4 graph using exact arithmetic.

Run with --svg to regenerate figures/crossing.svg for the README.
Run with --tex for the two lists of coordinates used by TikZ.
Neither picture is an input to the proof.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "anc"))
from crossing import c, comparison

Y = {
    42: (13, 38, 66, 95, 126, 160, 195, 232, 271, 311, 349, 354,
         399, 445, 494, 544, 596, 650, 706, 764, 824, 885),
    43: (1071, 990, 910, 833, 757, 683, 611, 541, 473, 406, 349, 342,
         279, 219, 160, 103, 48, -5, -56, -106, -153, -199)
}
T = [Q("0.964") + Q(j, 20000) for j in range(21)]
T.insert(10, c)


def verify():
    for n, row in Y.items():
        assert len(row) == len(T)
        for t, y in zip(T, row):
            z = Q("3.158113") + Q(y, 10**9)
            h = Q(1, 2*10**9)
            assert comparison(n, t, z-h) == -1
            assert comparison(n, t, z+h) == 1
        print(f"All {len(row)} rounded ordinates verified for n = {n}.")


def x(t):
    return float(1000*t-964)


def tex():
    for n, row in Y.items():
        print(n, " ".join(f"({x(t):.6f},{y})" for t, y in zip(T, row)))


def svg():
    # The points and labels are in SVG coordinates, with y increasing downwards.
    X = lambda t: 106+650*x(t)
    Z = lambda y: 281-.2*y
    lines = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 850 385" role="img" aria-labelledby="title desc">',
        '<title id="title">How the two lengths determine the minimum</title>',
        '<desc id="desc">Near t = 0.964494, the increasing test for length 42 crosses the decreasing test for length 43. Their maximum is smallest at this crossing.</desc>',
        '<rect width="850" height="385" fill="#fbfaf7" rx="8"/>',
        '<g font-family="system-ui, sans-serif" font-size="16" fill="#163856">',
        '<text x="49" y="36" font-size="18">10⁹ (fₙ(t) − 3.158113)</text>',
    ]
    for y in [0, 500, 1000]:
        lines.append(f'<path d="M 106 {Z(y)} H 756" fill="none" stroke="#c9ced0"/>')
        lines.append(f'<text x="90" y="{Z(y)+5}" text-anchor="end">{y}</text>')
    xc = X(c)
    lines.append(f'<path d="M {xc} {Z(349)} V 331" stroke="#718290" stroke-dasharray="4 4"/>')
    lines.append('<path d="M 106 56 V 331 H 756" stroke="#718290" fill="none"/>')
    for n, color, dash in [(42, "#00565d", ""), (43, "#923810", ' stroke-dasharray="10 6"')]:
        coords = " ".join(f"{X(t):.4f},{Z(y):.3f}" for t, y in zip(T, Y[n]))
        lines.append(f'<polyline fill="none" stroke="{color}" stroke-width="3.2"{dash} points="{coords}"/>')
        lines.append(f'<text x="766" y="{Z(Y[n][-1])+5}" fill="{color}" font-weight="600">n = {n}</text>')
    lines.append(f'<circle cx="{xc}" cy="{Z(349)}" r="6.3" stroke="#fbfaf7" stroke-width="2" fill="#163856"/>')
    lines.append(f'<text x="{xc}" y="138" text-anchor="middle">minimum of the maximum</text>')
    lines.append(f'<path d="M {xc} 150 V {Z(349)-13}" stroke="#163856" stroke-width="1.25"/>')
    for pos, s in [(106, "0.964"), (xc, "a ≈ 0.964494"), (756, "0.965")]:
        lines.append(f'<text x="{pos}" y="359" text-anchor="middle">{s}</text>')
    lines.extend(['<text x="792" y="359" font-style="italic">t</text>', '</g>', '</svg>'])
    (ROOT / "figures" / "crossing.svg").write_text("\n".join(lines)+"\n", encoding="utf-8")


if __name__ == "__main__":
    verify()
    if "--tex" in sys.argv:
        tex()
    if "--svg" in sys.argv:
        svg()
