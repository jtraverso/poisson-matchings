#!/usr/bin/env python3
"""Cross-check exact bisection against the independent 105-place contact certificate."""
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path


SOURCE = Path(__file__).resolve().parents[1] / "supplements" / "common-mean"


def output(script, *args):
    return subprocess.check_output(
        [sys.executable, str(SOURCE / script), *args], text=True
    )


def main():
    certificate = output("verify.py", "--digits", "105")
    endpoints = re.search(r"^(\d+)/10\^105 < theta < (\d+)/10\^105$", certificate, re.MULTILINE)
    if endpoints is None:
        raise ValueError("the independent verifier did not print the mass enclosure")
    left, right = (Fraction(int(n), 10**105) for n in endpoints.groups())
    assert right - left == Fraction(1, 10**105)

    for steps in (0, 25, 100):
        lines = output("bisect.py", "--steps", str(steps)).splitlines()
        bounds = {label: Fraction(value) for label, value in (line.split(" = ") for line in lines)}
        assert bounds["lower"] < left < right < bounds["upper"]
        assert bounds["upper"] - bounds["lower"] == bounds["width"]
        assert bounds["width"] == Fraction(1, 10**12 * 2**steps)
        print(f"PASS {steps} steps: exact width and enclosure of the 105-place certificate")


if __name__ == "__main__":
    main()
