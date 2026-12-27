"""Check the frozen verifier, constants, stdout and all four self-test outcomes."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[2]
script = root / "verify_erdos7.py"
receipt = json.loads((root / "gate0_receipt.json").read_text())


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def run(*args, expected=0):
    result = subprocess.run([sys.executable, str(script), *args],
                            cwd=root, stdout=subprocess.PIPE, timeout=10)
    print(result.stdout.decode(), end="")
    check(result.returncode == expected, f"{args}: unexpected exit {result.returncode}")
    return result.stdout


check(hashlib.sha256(script.read_bytes()).hexdigest() == receipt["script_sha256"],
      "Verifier differs from the frozen script")
with tempfile.TemporaryDirectory() as directory:
    regenerated = Path(directory) / "constants.json"
    output = run("--write-constants", str(regenerated))
    check(hashlib.sha256(output).hexdigest() == receipt["stdout_sha256"],
          "Verifier output differs from the frozen receipt")
    check(regenerated.read_bytes() == (root / "constants.json").read_bytes(),
          "Regenerated constants differ")
check(b"CONTROL_OK" in run("--self-test"), "Missing positive control")
for fault in ("corner_a3", "witness_formula", "density"):
    check(b"VIOLATION:" in run("--plant", fault, expected=10),
          f"Missing violation for {fault}")
print("Gate 0 replay passed")
