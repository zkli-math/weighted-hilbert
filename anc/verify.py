"""Reproduce the numerical parts of the preprint, without a numerical search.

python3 verify.py --quick   Check the short examples and locate the crossing.
python3 verify.py           Check the entire proof in a fresh temporary folder.

No network access is used. Enable assertions. The full check requires
python-flint. Run with --help to see separate groups of checks.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from subprocess import run
from sys import executable, version
from tempfile import TemporaryDirectory
from time import monotonic

parts = dict(examples=['finite.py','example.py','pair.py','warmup.py'], crossing=['crossing.py'],
             algebra=['algebra.py'], degree=['degree.py'],
             regular=['regular.py'], table=['tabulated.py'])
data = ['bases.txt','mesh.txt','lists.txt','rows.txt']
modules = ['crossing.py','propose.py','profiles.py']


def main():
    if not __debug__:
        raise RuntimeError("Do not use -O or PYTHONOPTIMIZE.")
    parser = ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--quick", action="store_true", help="Examples, two-list lower bound and crossing signs")
    group.add_argument("--only", choices=tuple(parts), help="Run just this part")
    args = parser.parse_args()
    selected = (['examples','crossing'] if args.quick else
                [args.only] if args.only else list(parts))
    jobs = [test for part in selected for test in parts[part]]
    inputs = set(jobs)
    if 'examples' in selected:
        inputs.add('points.txt')
    if 'algebra' in selected:
        inputs.add('crossing.py')
    print("Python",version.split()[0],flush=True)
    if set(selected) & {'regular','table','degree'}:
        import flint
        print("python-flint", flint.__version__, flush=True)
    if set(selected) & {'regular','table'}:
        inputs.update(modules+data)
    root = Path(__file__).resolve().parent
    begin = monotonic()
    with TemporaryDirectory() as name:
        copy = Path(name)
        for file in sorted(inputs):
            blob = (root / file).read_bytes()
            (copy / file).write_bytes(blob)
            print(sha256(blob).hexdigest(),file,flush=True)
        for test in jobs:
            print("\nRunning",test,flush=True)
            start = monotonic()
            run([executable, "-Bu", test],cwd=copy,check=True)
            print("Passed",test,"in",round(monotonic()-start,1),"seconds",flush=True)
    print("\nPASS", ", ".join(selected),"in",round(monotonic()-begin,1),"seconds.",flush=True)
    if args.only or args.quick:
        print("Partial run. Use verify.py without arguments for the whole calculation.")


if __name__ == "__main__":
    main()
