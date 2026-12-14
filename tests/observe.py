#!/usr/bin/env python3
"""Exercise the terminal observer independently of a source-language frontend."""
from pathlib import Path
import subprocess
import tempfile

qsym = Path(__file__).resolve().parents[1] / "build/qsym"
law = "addD(scaleD(1/4,δ(0)),scaleD(1/2,δ(3)))"


def observe(*args, error=None):
    p = subprocess.run([qsym, "observe", *args], text=True, capture_output=True, timeout=30)
    if error:
        assert p.returncode and not p.stdout and error in p.stderr, p
    else:
        assert p.returncode == 0, p
        if "--lean" in args:
            assert "Check the certificate with Lean" in p.stderr, p
        else:
            assert not p.stderr, p
    return p.stdout.strip()


assert observe(law) == "1/3·δ(0)[x]+2/3·δ(3)[x]"
assert observe("--expectation", law) == "2"
assert observe("δ((true,false))") == "δ(true,false)[x]"
retry = "μ(d:Distribution(ℕ)). 1/2·δ(0)+1/2·bindD(d,λ(x:ℕ).δ(x+1))"
assert observe(retry) == "∑(i:ℕ). (1/2)^(i+1)·δ(i)[x]"
assert observe("--expectation", retry) == "1"
toggle = "(μ(k:𝔹→Distribution(𝔹)). λ(x:𝔹). 1/3·δ(x)+2/3·k(¬x))(false)"
assert observe(toggle) == "3/5·δ(false)[x]+2/5·δ(true)[x]"
assert observe("--expectation", toggle) == "2/5"
unit = "weightD(λ(x:ℝ).[0≤x∧x≤1],lebesgueD())"
square = f"bindD({unit},λ(x:ℝ).δ(x*x))"
assert observe("--expectation", square) == "1/3"
observe(error="usage")
observe("--lean", "--expectation", law, error="file name")
observe("--expectation", "--expectation", law, error="duplicate")
observe("--unknown", law, error="unknown")
observe(law, law, error="usage")
observe("δ(x)", error="closed expression")
observe("bindD(δ(x),λ(y:ℝ).δ(false))", error="closed expression")
observe("1+2", error="distribution expression")
observe("lebesgueD()", error="terminal observation")

with tempfile.TemporaryDirectory() as directory:
    proof = Path(directory) / "Observation.lean"
    assert observe("--lean", proof, law) == observe(law)
    code = proof.read_text(encoding="utf-8")
    for name in ("original", "answer", "displayed"):
        assert f"noncomputable def {name} " in code
    assert "#qsym_check_axioms reported" in code and "theorem expected " not in code
    assert observe("--lean", proof, "--expectation", law) == "2"
    code = proof.read_text(encoding="utf-8")
    assert "#qsym_check_axioms expected" in code
    observe("--lean", proof, "--expectation", "δ((true,false))", error="expectation")
    observe("--lean", proof, "--lean", proof, law, error="duplicate")
    assert proof.read_text(encoding="utf-8") == code

    assert observe("--lean", proof, toggle) == observe(toggle)
    assert "Probe.BindingCertificate.reduction" in proof.read_text(encoding="utf-8")

    assert observe("--lean", proof, "--expectation", square) == "1/3"
    assert "#qsym_check_axioms expected" in proof.read_text(encoding="utf-8")

    for empty in ("zeroD(ℕ)", "scaleD(0,δ((true,false)))"):
        assert observe(empty) == "0"
        assert observe("--lean", proof, empty) == "0"
        code = proof.read_text(encoding="utf-8")
        assert "Distribution.TotalEq" in code and "#qsym_check_axioms reported" in code
        observe("--lean", proof, "--expectation", empty, error="expectation")
        assert proof.read_text(encoding="utf-8") == code

print("Terminal observation checks passed.")
