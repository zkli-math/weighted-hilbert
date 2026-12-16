"""Compare files to the SHA-256 manifest in a fresh project download.

This only reads the named files. It does not check the mathematics, detect
additional files, or authenticate the origin of the manifest.
"""
from hashlib import sha256
from pathlib import Path, PurePosixPath
import re


def check(root):
    manifest = (root / "SHA256SUMS").read_text(encoding="utf-8")
    seen = set()
    bad = []
    for number, line in enumerate(manifest.splitlines(), 1):
        match = re.fullmatch(r"([a-f0-9]{64})  ([a-zA-Z0-9_./-]+)", line)
        if match is None:
            raise SystemExit(f"Bad record at line {number}")
        digest, name = match.groups()
        rel = PurePosixPath(name)
        if (rel.is_absolute() or not rel.parts or ".." in rel.parts or
                rel.as_posix() != name or name in seen or name == "SHA256SUMS"):
            raise SystemExit(f"Unexpected name at line {number}")
        seen.add(name)
        f = root.joinpath(*rel.parts)
        if f.resolve() != f or not f.is_file():
            bad.append("Missing or indirect path " + name)
        elif sha256(f.read_bytes()).hexdigest() != digest:
            bad.append("Different contents " + name)
    if bad:
        raise SystemExit("\n".join(bad))
    required = {
        "hilbert.tex", "hilbert.pdf", "README.md", "anc/verify.py",
        "lean/WeightedHilbert/Announcement.lean", "lean/lean-toolchain",
    }
    if not required <= seen:
        raise SystemExit("The project manifest is incomplete.")
    print(f"All {len(seen)} files in SHA256SUMS match.")


if __name__ == "__main__":
    check(Path(__file__).resolve().parents[1])
