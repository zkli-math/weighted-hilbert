"""Build the rational partition for the ordinary rows from Appendix D.4.

The three rounds of bisections record where the independent calculation
in secondary/ordinary.py subdivided its cells. Each index here is zero
based in the list at the beginning of that round. Lean checks coverage
of the full interval and every comparison for the resulting partition.
"""
from fractions import Fraction as Q
from pathlib import Path

lean = Path(__file__).resolve().parents[1]
data = lean.parent / "anc"
refine = (
    (334, 336, 345, 347, 356, 365, 371, 378, 386, 390, 400, 409, 427, 444,
     451, 464, 467, 469, 476, 489, 499, 501, 503, 511, 518, 527, 532, 537,
     538, 546, 551, 556, 560, 561, 563, 581, 601, 623, 639, 644, 649, 652,
     673, 690, 726, 1011, 1604),
    (566, 567, 575, 576, 616, 617, 637, 638, 1651),
    (1660,),
)


def partition():
    with (data / "rows.txt").open() as f:
        knots = [Q(x) for x in f.readline().split()]
    with (data / "mesh.txt").open() as f:
        edges = [Q(line.split()[0]) for line in f] + [Q(2**33)]
    grid = {Q(1, 999)}
    for h in (Q(1), Q(23, 32), Q(15, 16), Q(3, 16)):
        grid.add(h)
        for x in knots:
            grid.add(x / (1-x))
            grid.add(h*x)
            grid.add(x / (h+(1-h)*x))
    grid.update(1 / (2*x) for x in edges if x >= Q(1, 2))
    ordered = sorted(grid)
    if len(ordered) != 1606 or ordered[0] != 0 or ordered[-1] != 1:
        raise ArithmeticError("Unexpected initial grid")
    for indices in refine:
        ordered = sorted(ordered + [(ordered[i]+ordered[i+1])/2 for i in indices])
    return ordered


if __name__ == "__main__":
    text = "".join(f"{x.numerator} {x.denominator}\n" for x in partition())
    (lean / "WeightedHilbert" / "Data" / "ordinary.txt").write_text(text)

