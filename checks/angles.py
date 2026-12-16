"""Generate the illustration in the phase note for n = 42.

Run python checks/angles.py --tex for the TikZ coordinates or pass
--svg to regenerate the figure in the guide. The illustration is
independent of all the sign tests in nearby.py.
"""
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "anc"))
from profiles import R, Run, a0, acb


def arguments():
    v = Run(42).v
    q = [z*acb(0, -a0*(R(j)/(43-j)).log()).exp() for j, z in enumerate(v, 1)]
    result = []
    for seq in (v, q):
        y = []
        for z in seq:
            w = z.arg()
            k = round(10000*float(w))
            if not abs(w - R(k)/10000) < R(1)/20000:
                raise ArithmeticError("uncertain rounding of angle")
            y.append(k/10000)
        result.append(y)
    return result


def picture(rows):
    def x(j): return 82 + 15.6*(j-1)
    def y(t): return 207 - 45*t
    lines = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 850 425" role="img" aria-labelledby="head desc">',
        '<title id="head">The effect of the logarithmic phase correction at length 42</title>',
        '<desc id="desc">The original angles increase from about minus pi to pi. The corrected angles decrease from 0.506 to minus 0.506.</desc>',
        '<rect width="850" height="425" fill="#fbfaf7" rx="8"/>',
        '<g font-family="system-ui,sans-serif" font-size="16" fill="#163856">',
        '<text x="38" y="35" font-size="18">Argument in radians</text>',
    ]
    for k in range(-3, 4):
        ys = y(k)
        ink = "#8c989c" if k == 0 else "#d5d9d9"
        lines += [f'<path d="M 76 {ys} H 730" stroke="{ink}"/>',
                  f'<text x="62" y="{ys+5}" text-anchor="end">{str(k).replace("-", "−")}</text>']
    for j in (1, 7, 14, 21, 28, 35, 42):
        lines += [f'<text x="{x(j):.1f}" y="375" text-anchor="middle">{j}</text>']
    lines += ['<text x="402" y="406" text-anchor="middle">Position in the block</text>']
    for row, color, label in zip(rows, ("#923810", "#00565d"), ("arg vⱼ", "arg qⱼ")):
        line = ' '.join(f'{x(j):.1f},{y(t):.3f}' for j,t in enumerate(row,1))
        lines += [f'<polyline points="{line}" stroke="{color}" stroke-width="2" fill="none"/>']
        for j, t in enumerate(row,1):
            lines.append(f'<circle cx="{x(j):.1f}" cy="{y(t):.3f}" r="3" fill="{color}"/>')
        lines += [f'<text x="747" y="{y(row[-1])+5:.2f}" font-size="18" fill="{color}">{label}</text>']
    lines += ['</g>', '</svg>']
    return '\n'.join(lines) + '\n'


if __name__ == "__main__":
    rows = arguments()
    if "--tex" in sys.argv:
        for row in rows:
            print(" ".join(f"({j},{t:.4f})" for j,t in enumerate(row,1)))
    if "--svg" in sys.argv:
        (root / "figures" / "angles.svg").write_text(picture(rows), encoding="utf-8")
    print("All 84 angles enclosed to the nearest 0.0001 radian.")
