"""Scalar products of signed integer vectors. Optionally use the 15-line C loop."""

import os
import sys
from array import array
from math import sumprod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")
fast = os.environ.get("LOCAL_DOT") == "yes"
if fast:
    import ctypes as c
    import subprocess
    import tempfile

    folder = tempfile.TemporaryDirectory()
    lib = Path(folder.name) / "dot.so"
    mode = "-dynamiclib" if sys.platform == "darwin" else "-shared"
    subprocess.run(
        [
            "cc",
            "-O3",
            "-std=c11",
            mode,
            "-fPIC",
            str(Path(__file__).with_suffix(".c")),
            "-o",
            str(lib),
        ],
        check=True,
    )
    dot = c.CDLL(str(lib)).dot
    dot.argtypes = [c.c_size_t] * 3 + [c.c_void_p] * 3
    dot.restype = None


def prepare(rows):
    n = len(rows)
    d = len(rows[0])
    assert n and 0 < d <= 4096 and all(len(y) == d for y in rows)

    def pack(data):
        z = array("q")
        for y in data:
            assert len(y) == d
            z.extend(y)
        assert z.itemsize == 8 and max(z) < 2**57 and min(z) > -(2**57)
        return z

    if fast:
        # In particular, an absolute sum is below 4096*2^114 = 2^126.
        a = pack(rows)

        def multiply(right):
            m = len(right)
            b = pack(right)
            h = array("Q", [0]) * (2 * n * m)
            assert h.itemsize == 8
            dot(n, m, d, a.buffer_info()[0], b.buffer_info()[0], h.buffer_info()[0])

            def decode(k):
                z = h[2 * k] + (h[2 * k + 1] << 64)
                return z - (1 << 128) if z >= 1 << 127 else z

            return [[decode(k) for k in range(j * n, (j + 1) * n)] for j in range(m)]
    else:

        def multiply(right):
            return [[sumprod(v, w) for v in rows] for w in right]

    return multiply
