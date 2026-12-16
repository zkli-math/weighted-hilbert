"""Regenerate proposed Lean data without touching the checked source files.

All proposals are verified separately by the Lean theorems. This script
compares bytes to help reproduce the construction of the proposed inputs.
The degree stage uses python-flint. --basic skips that one stage.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from shutil import copyfile
from subprocess import run
from sys import executable
from tempfile import TemporaryDirectory


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--basic", action="store_true", help="Skip the FLINT degree generator.")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[1]
    jobs = [
        ("make_grid.py", "WeightedHilbert/Data/ordinary.txt"),
        ("make_ends.py", "Arithmetic/TabEnds.lean"),
        ("make_example.py", "WeightedHilbert/ExampleData.lean"),
        ("make_cells.py", "WeightedHilbert/CellSeeds.lean"),
        ("make_pair_data.py", "WeightedHilbert/PairData.lean"),
        ("make_masses.py", "Arithmetic/RegularSeeds.lean"),
    ]
    if not args.basic:
        jobs.append(("make_degree.py", "WeightedHilbert/DegreeSeed.lean"))
    with TemporaryDirectory() as folder:
        stage = Path(folder)
        (stage / "anc").mkdir()
        lean = stage / "lean"
        (lean / "tools").mkdir(parents=True)
        for f in ("mesh.txt", "rows.txt", "pair.py", "degree.py", "finite.py", "points.txt", "algebra.py", "crossing.py"):
            copyfile(root / "anc" / f, stage / "anc" / f)
        for script, target in jobs:
            program = lean / "tools" / script
            copyfile(root / "lean" / "tools" / script, program)
            out = lean / target
            out.parent.mkdir(parents=True, exist_ok=True)
            run([executable, "-Bu", program], cwd=stage, check=True)
            outputs = [target]
            if script == "make_example.py":
                outputs.append("WeightedHilbert/ExampleCosts.lean")
            for filename in outputs:
                before = (root / "lean" / filename).read_bytes()
                after = (lean / filename).read_bytes()
                if before.replace(b"\r\n", b"\n") != after.replace(b"\r\n", b"\n"):
                    raise SystemExit("Regenerated file differs from " + filename)
                print(sha256(before).hexdigest(), filename, flush=True)
        run([executable, "-Bu", root / "checks" / "make_pair.py"], cwd=stage, check=True)
        print("All selected data agree.")


if __name__ == "__main__":
    main()
