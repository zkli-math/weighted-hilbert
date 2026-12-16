"""Second computation of the main bound. The optional algebraic corollary is separate. Stock Python 3.12 or newer.

python3 verify.py
python3 verify.py --fast    # Optional C compiler with 128-bit integer support
Pass the main proof's anc directory as the last argument to override discovery.
"""

import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time


def main():
    if not __debug__ or sys.version_info < (3, 12):
        raise RuntimeError("Run Python 3.12 or newer with assertions enabled.")
    tools = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--fast", action="store_true", help="Compile dot.c locally for scalar products."
    )
    parser.add_argument("inputs", nargs="?", type=Path, default=tools.parents[0] / "anc")
    args = parser.parse_args()
    proof = args.inputs.resolve()
    env = dict(os.environ)
    env["LOCAL_DOT"] = "yes" if args.fast else "no"
    start = time.monotonic()
    print(
        "Python",
        sys.version.split()[0],
        "with",
        "C dot products" if args.fast else "standard library dot products",
        flush=True,
    )
    with tempfile.TemporaryDirectory() as tmp:
        dest = Path(tmp)
        for f in (
            "rows.txt", "lists.txt", "mesh.txt", "bases.txt",
        ):
            shutil.copyfile(proof / f, dest / f)
        for f in tools.iterdir():
            if f.suffix in (".py", ".c"):
                shutil.copyfile(f, dest / f.name)
        for f in ("decode.py", "hundred.py", "expand.py", "ordinary.py", "regular.py"):
            then = time.monotonic()
            print("\nStarting", f, flush=True)
            args = [".", "."] if f == "decode.py" else ["."]
            subprocess.run([sys.executable, "-BESu", f, *args], cwd=dest, env=env, check=True)
            if f == "expand.py":
                print(
                    "steps.txt",
                    hashlib.sha256((dest / "steps.txt").read_bytes()).hexdigest(),
                    flush=True,
                )
            print(f, "passed in", round(time.monotonic() - then, 1), "seconds", flush=True)
    print(
        "All integer checks passed in",
        round(time.monotonic() - start, 1),
        "seconds",
        flush=True,
    )


if __name__ == "__main__":
    main()
