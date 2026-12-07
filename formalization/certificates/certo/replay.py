"""Regenerate and check the Certo-Math certificates using Certo 0.40.0."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
# Nonlinear certificates have a hand-checked Lean reconstruction; linear cases
# name the module containing the exact theorem emitted by Certo.
CASES = (
    ("eight_residual_tuned", "eight_residual_tuned", "617876cad2239a53", "ResidualTuning.lean"),
    ("profile_secant", "profile_secant", "0e6323ef251fc5f1", None),
    ("eight_edge_chord", "eight_edge_chord", "3940f138ec151d75", "CertoArithmetic.lean"),
    ("eight_two_secant_low", "eight_two_secant_low", "b818e95705eebd6c", "ClosureUpper.lean"),
    ("eight_two_secant_high", "eight_two_secant_high", "2e0c0d2583e5e8c4", "ClosureUpper.lean"),
    ("three_classes", "three_classes", "2d5ee3bb46d4954d", None),
    ("eight_obstruction", "eight_linear", "9c79ae46e7692426", "CertoArithmetic.lean"),
    ("eight_deficit_margin", "eight_deficit_margin", "390a0cd67622a239", "CertoArithmetic.lean"),
)


def run(tool, args):
    result = subprocess.run([tool, *args], cwd=ROOT, text=True, capture_output=True)
    if result.returncode != 0:
        raise RuntimeError(result.stdout + result.stderr)
    return result.stdout.strip()


def check(tool, cert, digest):
    status = run(tool, ["verify", "--oneline", str(cert)])
    if status.split("\t")[:4] != ["valid", "complete", "farkas", digest]:
        raise RuntimeError(status)
    return status


def main():
    executable = os.environ.get("CERTO_BIN", "certo")
    discovered = shutil.which(executable)
    if discovered is None:
        raise RuntimeError(f"Certo executable not found: {executable}")
    tool = str(Path(discovered).resolve())
    version = run(tool, ["--version"])
    if not version.startswith("certo 0.40.0 "):
        raise RuntimeError(f"Expected Certo 0.40.0, found {version}")
    print(version)
    with tempfile.TemporaryDirectory() as working:
        for spec, name, digest, lean_module in CASES:
            stored = ROOT / "certs" / f"{name}.json"
            print(check(tool, stored, digest))
            rebuilt = Path(working) / f"{name}.json"
            args = ["farkas", "--self-check", "--oneline", "--cert", str(rebuilt)]
            if lean_module is None:
                args.append("--nonlinear")
            args.append(str(Path("specs") / f"{spec}.py"))
            run(tool, args)
            check(tool, rebuilt, digest)
            print(f"regenerated {spec}: {digest}")

            if lean_module is not None:
                exported = Path(working) / f"{spec}.lean"
                theorem = f"certo_{spec}"
                run(tool, ["export", "--lean", "--theorem", theorem, "--out", str(exported),
                           str(stored)])
                marker = f"theorem {theorem} "
                _, found, body = exported.read_text().partition(marker)
                module = ROOT.parents[1] / "Poisson" / lean_module
                if not found or marker + body.strip() not in module.read_text():
                    raise RuntimeError(f"Certo's linear Lean export differs for {theorem}")
                print("exact Lean export matched: " + theorem)


if __name__ == "__main__":
    main()
