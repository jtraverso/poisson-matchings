#!/usr/bin/env python3
"""Check every file in the extracted dated Poisson distribution."""
import hashlib
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "04_integrity/manifest_sha256.txt"


def main():
    expected = {}
    for line in (ROOT / MANIFEST).read_text().splitlines():
        digest, name = line.split("  ", 1)
        relative = PurePosixPath(name)
        if (name in expected or relative.is_absolute() or ".." in relative.parts
                or "\\" in name or relative.as_posix() != name):
            raise ValueError("Invalid manifest entry: " + name)
        expected[name] = digest
    actual = {}
    for path in ROOT.rglob("*"):
        if "__pycache__" in path.parts:
            continue
        if path.is_symlink():
            raise ValueError("Unexpected symlink: " + str(path))
        if path.is_file() and path.relative_to(ROOT).as_posix() != MANIFEST:
            actual[path.relative_to(ROOT).as_posix()] = hashlib.sha256(path.read_bytes()).hexdigest()
    if actual != expected:
        missing = sorted(set(expected) - set(actual))
        extra = sorted(set(actual) - set(expected))
        changed = sorted(name for name in expected.keys() & actual.keys() if expected[name] != actual[name])
        raise ValueError(f"Integrity mismatch: missing={missing}, extra={extra}, changed={changed}")
    print(f"PASS: {len(expected)} files match the frozen distribution manifest")


if __name__ == "__main__":
    main()
