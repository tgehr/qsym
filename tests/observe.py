#!/usr/bin/env python3
"""Exercise the terminal observer independently of a source-language frontend."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("--verify", action="store_true", help="run Lean on every successful export")
parser.add_argument("--lake", default="lake")
parser.add_argument("--lean", help="Lean with a preconfigured module path")
options = parser.parse_args()
root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "tools"))
from export_audit import FORBIDDEN  # noqa: E402

qsym = root / "build/qsym"
tactics = []  # the queries whose certificate still runs a tactic
law = "addD(scaleD(1/4,δ(0)),scaleD(1/2,δ(3)))"


def observe(*args, error=None):
    p = subprocess.run([qsym, "observe", *args], text=True, capture_output=True, timeout=30)
    if error:
        assert p.returncode and not p.stdout and error in p.stderr, p
    else:
        assert p.returncode == 0, p
        if "--lean" in args:
            assert "Check the certificate with Lean" in p.stderr, p
            if FORBIDDEN.search(Path(args[args.index("--lean") + 1]).read_text(encoding="utf-8")):
                tactics.append(args[-1])
            if options.verify:
                path = args[args.index("--lean") + 1]
                checker = [options.lean] if options.lean else [options.lake, "env", "lean"]
                checked = subprocess.run([*checker, path], cwd=root / "lean",
                                         text=True, capture_output=True, timeout=240)
                if checked.returncode:
                    raise AssertionError((args, checked.stdout[-2500:], checked.stderr[-2500:]))
                print("Verified", args[-1], flush=True)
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

# A pointwise zero weight still demands a defined payload and every other
# density factor. Scaling an infinite mass by zero is a different operation.
zero_density = "weightD(λ(t:ℝ).0,lebesgueD())"
observe(f"bindD({zero_density},λ(x:ℝ).δ(1/x))", error="terminal observation")
observe(f"weightD(λ(x:ℝ).1/x,{zero_density})", error="terminal observation")
observe(f"bindD({zero_density},λ(x:ℝ).(-1)·δ(true))", error="terminal observation")
observe(f"addD((-1)·δ((1:ℝ)),{zero_density})", error="terminal observation")
observe("integralD(λ(x:ℝ).0·δ(1/x))", error="terminal observation")
observe("0·lebesgueD()", error="terminal observation")
# An outer zero cannot make an infinite inner integral finite.
observe(f"bindD({zero_density},λ(x:ℝ).bindD(lebesgueD(),λ(y:ℝ).δ(x*y)))",
        error="terminal observation")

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
    # The program is written with the names of its operations.
    assert observe("--lean", proof, "bindD(addD(δ((1:ℕ)),δ((3:ℕ))),λ(i:ℕ).δ(if i<2 then 2*i else i sub 1))") == "δ(2)[x]"
    assert "maskN (ltN (useVar x) (nat 2)) (nat 2 * useVar x)" in proof.read_text(encoding="utf-8")
    assert observe("--lean", proof, "--expectation", law) == "2"
    observe("--lean", proof, "--expectation", "δ((true,()))", error="expectation")
    observe("--lean", proof, "--lean", proof, law, error="duplicate")
    assert proof.read_text(encoding="utf-8") == code

    # All surviving rows return the same point. Conditioning can
    # cancel a transcendental mass, but the raw law must retain it.
    lifetime = "weightD(λ(t:ℝ).[0≤t]*exp(-t),lebesgueD())"
    nested = (f"bindD({lifetime},λ(x:ℝ).bindD({lifetime},λ(y:ℝ)."
              "if 1<x then if 2<y then δ(7/2:ℝ) else zeroD(ℝ) else zeroD(ℝ)))")
    assert observe("--lean", proof, nested) == "δ(7/2)[x]"
    assert observe("--nonormalize", "--lean", proof, nested) == "exp(-3)·δ(7/2)[x]"
    # A folded evidence product must validate the inverse root's domain.
    scaled = ("bindD(weightD(λ(t:ℝ).[0≤t]*exp(-t)/sqrt(2*π),lebesgueD()),"
              "λ(t:ℝ).if 1<t then δ(3:ℝ) else zeroD(ℝ))")
    assert observe("--lean", proof, scaled) == "δ(3)[x]"
    assert observe("--nonormalize", "--lean", proof, scaled) == "sqrt(2·π)⁻¹·exp(-1)·δ(3)[x]"
    assert observe("--lean", proof, "δ(log(2:ℝ))") == "δ(log(2))[x]"
    # An exceptional value on a null row can be ignored for total
    # observations. A whole interval or an undefined row cannot.
    almost = f"bindD({unit},λ(x:ℝ).if x=0 then δ(x) else δ((-1:ℝ)))"
    assert observe("--lean", proof, almost) == "δ(-1)[x]"
    # The uniform partition now accounts for the exceptional endpoint, and
    # integrals do for an unbounded draw. Exercise the general support proof on
    # the same row with a weight that has no elementary antiderivative.
    assert "Uniform.Cuts.Image.report" in proof.read_text()
    assert observe("--lean", proof, almost.replace(unit, lifetime)) == "δ(-1)[x]"
    assert "Distribution.Cells.report" in proof.read_text()
    gamma = "weightD(λ(t:ℝ).[0≤t]*t^(1/2)*exp(-t),lebesgueD())"
    assert observe("--lean", proof, almost.replace(unit, gamma)) == "δ(-1)[x]"
    assert "Distribution.PointRow.normalized" in proof.read_text()
    assert observe(almost.replace("x=0", "x<1/2")) != "δ(-1)[x]"
    observe(almost.replace("δ(x)", "δ(1/x)"), error="terminal observation")

    # The point is independent of the draw but depends on the kernel
    # argument. Evidence is discarded only when normalization is requested.
    d = "weightD(λ(t:ℝ).[0≤t∧t≤3],lebesgueD())"
    constant = f"λ(n:ℕ).bindD({d},λ(t:ℝ).δ(n+1))"
    assert observe("--lean", proof, constant) == "λ(n:ℕ). δ(n+1)[x]"
    assert observe("--nonormalize", "--lean", proof, constant) == "λ(n:ℕ). 3·δ(n+1)[x]"
    observe(f"λ(n:ℕ).bindD({d},λ(t:ℝ).δ(n sub 1))", error="terminal observation")
    observe("λ(n:ℕ).bindD(lebesgueD(),λ(t:ℝ).δ(n))", error="terminal observation")

    # A real-valued bind on an interval first becomes a pushforward,
    # whose chart retains the same mass for a constant image.
    graph = f"λ(n:ℕ).bindD({d},λ(t:ℝ).δ((n:ℝ)))"
    assert observe("--lean", proof, graph) == "λ(n:ℕ). δ(n:ℝ)[x]"
    assert "Distribution.constantPushforward" in proof.read_text()
    image = "λ(n:ℕ).pushforwardOnD(λ(t:ℝ).0≤t∧t≤3,λ(t:ℝ)."
    assert observe("--nonormalize", "--lean", proof, image + "(n,n+1))") == "λ(n:ℕ). 3·δ(n,n+1)[x]"
    observe(image + "n sub 1)", error="terminal observation")

    # The discarded source has no fixed finite size. The real-valued
    # continuation uses graph binding and requires its total-test bridge.
    draw = ("(μ(f:ℕ→Distribution(ℕ)).λ(n:ℕ).if n≤1 then δ(n) else "
            "addD(scaleD(1/2,bindD(f(n sub 1),λ(x:ℕ).δ(2*x))),"
            "scaleD(1/2,bindD(f(n sub 2),λ(x:ℕ).δ(2*x)))))(n)")
    kernel = f"λ(n:ℕ).bindD({draw},λ(x:ℕ).δ((n:ℝ)))"
    assert observe("--lean", proof, kernel) == "λ(n:ℕ). δ(n:ℝ)[x]"
    assert "SourceMass.BindingCertificate" in proof.read_text()

    # A Lebesgue-null observation has defined zero evidence. Its normalized
    # answer is empty even if a literal zero tree was never constructed.
    null = f"bindD({unit},λ(t:ℝ).if t≠0 then zeroD(ℝ) else δ(t))"
    assert observe("--lean", proof, null) == "0"
    assert "Distribution.normalizeAgainst" in proof.read_text()
    observe("--expectation", null, error="terminal observation")
    observe("addD(δ(true),scaleD(-1,δ(false)))", error="terminal observation")

    # The same draw determines both sides of this comparison. Its
    # success set is countable, but the test still demands the payload
    # at each selected point. A pair of discrete expressions can agree
    # on an entire interval.
    lattice = (f"bindD({unit},λ(x:ℝ).if sin(x)=π*floor(x*x) then "
               "δ(δ(x)) else δ(zeroD(ℝ)))")
    assert observe("--markers", "--lean", proof, lattice) == "0"
    assert "Distribution.NullProjection.realDensity" in proof.read_text()
    assert observe("--markers", "--error", lattice) == "1"
    observe("--markers", lattice.replace("δ(δ(x))", "δ(δ(1/x))"), error="terminal observation")
    pair = ("bindD(weightD(λ(x:ℝ).[0≤x∧x≤2],lebesgueD()),"
            "λ(x:ℝ).if x=floor(x) then δ(δ((x,true))) else δ(zeroD(ℝ×𝔹)))")
    assert observe("--markers", "--nonormalize", "--lean", proof, pair) == "0"
    assert "Distribution.NullProjection.finish" in proof.read_text()
    assert observe("--markers", "--nonormalize", "--error", pair) == "2"
    plateau = lattice.replace("sin(x)=π*floor(x*x)", "floor(x)=floor(x)")
    assert observe("--markers", plateau) == "[0≤x∧x≤1]·λ[x]"

    # Nonrational projections need both the scalar reduction and a proof
    # of definedness. A total probability alone does not imply either.
    transform = "bindD(weightD(λ(t:ℝ).exp(-t^2)/sqrt(π),lebesgueD()),λ(x:ℝ).δ(erfc(2*x+1)))"
    assert observe("--lean", proof, "--expectation", transform) == "erfc(1/5·sqrt(5))"
    assert "AverageDomain.BindingCertificate" in proof.read_text()

    # Score the original joint law. These pushforwards need no density
    # formula or enumeration. A cast applies to the selected coordinate.
    projected = f"bindD({unit},λ(x:ℝ).δ(((x,),true)))"
    assert observe("--lean", proof, "--expectation", projected) == "((1/2,),1)"
    assert "Moment1.BindingCertificate" in proof.read_text()
    checked = f"bindD({unit},λ(x:ℝ).δ(δ((x,2*x))))"
    assert observe("--lean", proof, "--markers", "--expectation", checked) == "(1/2,1)"
    partial = f"bindD({unit},λ(x:ℝ).1/2·δ((x,x*x)))"
    assert observe("--lean", proof, "--nonormalize", "--expectation", partial) == "(1/4,1/6)"

    # The mass is 3/4, so each coordinate has the same normalizing factor.
    pair = "addD(scaleD(1/4,δ((true,false))),scaleD(1/2,δ((false,true))))"
    assert observe("--lean", proof, "--expectation", pair) == "(1/3,2/3)"
    code = proof.read_text(encoding="utf-8")
    assert "∀ i : Fin 2, Distribution.ConditionalMean" in code and "#qsym_check_axioms expected" in code
    mixed_pair = "addD(δ((true,(-3:ℤ),(1/3:ℚ))),δ((false,(1:ℤ),(2/3:ℚ))))"
    assert observe("--lean", proof, "--expectation", mixed_pair) == "(1/2,-1,1/2)"
    vector = "addD(δ((false,true,false,true,true)),δ((true,true,false,true,false)))"
    assert observe("--lean", proof, "--expectation", vector) == "(1/2,1,0,1,1/2)"

    # The density is identically zero. Test direct observation, a real
    # pushforward, a product-valued continuation and an integral of rows.
    before_null = len(tactics)
    null_real = f"bindD({zero_density},λ(x:ℝ).δ(x))"
    nested = f"bindD({zero_density},λ(x:ℝ).bindD({zero_density},λ(y:ℝ).δ(x*y+y^2)))"
    assert observe("--lean", proof, "--expectation", f"{nested}+3·δ((5:ℝ))") == "5"
    assert observe("--lean", proof, zero_density) == "0"
    assert observe("--lean", proof, f"2·δ((3:ℝ))+{null_real}") == "δ(3)[x]"
    null_pair = f"bindD({zero_density},λ(x:ℝ).δ((x,x)))"
    joint = f"{null_pair}+2·δ((1:ℝ),(3:ℝ))"
    assert observe("--lean", proof, "--expectation", joint) == "(1,3)"
    assert observe("--lean", proof, "integralD(λ(x:ℝ).0·δ(true))+2·δ(false)") == "δ(false)[x]"

    # Defined guards can select between total kernels on a null row.
    # Strict operations in the predicate or either continuation still matter.
    guarded_coin = (f"bindD({zero_density},λ(x:ℝ)."
                    "if 0≤x∧x≤1 then (1-x)·δ(false)+x·δ(true) else δ(true))")
    assert observe("--lean", proof, guarded_coin) == "0"
    assert "Distribution.NullRows.branch" in proof.read_text(encoding="utf-8")
    assert observe("--lean", proof, f"bindD({zero_density},λ(x:ℝ)."
                   "if x<2 then (2-x)·δ(true) else δ(false))") == "0"
    observe(f"bindD({zero_density},λ(x:ℝ).if x<2 then δ(1/x) else δ(x))",
            error="terminal observation")
    observe(f"bindD({zero_density},λ(x:ℝ).if 1/x<2 then δ(true) else δ(false))",
            error="terminal observation")

    # A singleton has zero Lebesgue measure, but a strict test can still
    # fail there. The guard must constrain this very integration variable.
    singleton = ("bindD(weightD(λ(x:ℝ).(1+x^2)*exp(-x^2),lebesgueD()),"
                 "λ(x:ℝ).if x=3 then δ((x+1,x^2)) else zeroD(ℝ×ℝ))")
    assert observe("--lean", proof, singleton) == "0"
    guarded = ("bindD(weightD(λ(x:ℝ).exp(-x^2)/sqrt(2*π),lebesgueD()),"
               "λ(x:ℝ).if x=0 then δ(x) else zeroD(ℝ))")
    assert observe("--lean", proof, "--expectation", f"addD({guarded},3·δ((4:ℝ)))") == "4"
    observe("bindD(lebesgueD(),λ(x:ℝ).if x=0 then δ(1/x) else zeroD(ℝ))",
            error="terminal observation")
    observe("bindD(weightD(λ(x:ℝ).1/(x-2),lebesgueD()),λ(x:ℝ).if x=0 then δ(x) else zeroD(ℝ))",
            error="terminal observation")
    observe("bindD(lebesgueD(),λ(x:ℝ).bindD(lebesgueD(),λ(y:ℝ).if x=0 then δ(y) else zeroD(ℝ)))",
            error="terminal observation")

    # Finite images are null without enumerating the index or assuming
    # injectivity. Every row must remain defined, even on the image.
    grid = ("bindD(lebesgueD(),λ(x:ℝ).rangeD(97,λ(i:ℕ)."
            "scaleD(1/97,if x=((i:ℤ)-4:ℝ) then δ(x) else zeroD(ℝ))))")
    assert observe("--lean", proof, grid) == "0"
    repeated = "bindD(lebesgueD(),λ(x:ℝ).rangeD(97,λ(i:ℕ).if x=0 then δ(i) else zeroD(ℕ)))"
    assert observe("--lean", proof, repeated) == "0"
    mixed_grid = ("integralD(λ(x:ℝ).rangeD(70,λ(i:ℕ)."
                  "if x=(i:ℝ) then δ(true) else zeroD(𝔹)))+δ(false)")
    assert observe("--lean", proof, mixed_grid) == "δ(false)[x]"
    observe("bindD(lebesgueD(),λ(x:ℝ).rangeD(97,λ(i:ℕ).if x=0 then δ(1/x) else zeroD(ℝ)))",
            error="terminal observation")
    observe("bindD(lebesgueD(),λ(x:ℝ).rangeD(41,λ(i:ℕ)."
            "scaleD(1/x,if x=0 then δ(i) else zeroD(ℕ))))", error="terminal observation")

    # Transfer an unnormalized moment through both addition and scaling.
    projected = "bindD(lebesgueD(),λ(x:ℝ).if 3=x then δ(x) else zeroD(ℝ))"
    scaled = f"2·({projected}+3·δ((5:ℝ)))"
    assert observe("--nonormalize", "--expectation", "--lean", proof, scaled) == "30"
    assert len(tactics) == before_null, tactics[before_null:]

    assert observe("--lean", proof, toggle) == observe(toggle)
    assert "Probe.BindingCertificate.reduction" in proof.read_text(encoding="utf-8")

    # A recursive step may return from a nested branch, or choose
    # between two recursive calls before reaching the next entry point.
    for body, result in (
        ("1/4·δ(true)+3/4·(2/3·k(¬x)+1/3·δ(x))", "2/3·δ(true)[x]+1/3·δ(false)[x]"),
        ("if x then δ(false) else 1/2·(2/3·k(true)+1/3·k(false))+1/2·δ(true)",
         "3/5·δ(true)[x]+2/5·δ(false)[x]"),
    ):
        kernel = f"(μ₀(k:𝔹→Distribution(𝔹)). λ(x:𝔹). {body})(false)"
        assert observe("--lean", proof, kernel) == result
        assert "#qsym_check_axioms reported" in proof.read_text(encoding="utf-8")

    assert observe("--lean", proof, "--expectation", square) == "1/3"
    assert "#qsym_check_axioms expected" in proof.read_text(encoding="utf-8")

    # Map a predicate through a guarded point, retaining the atom at
    # the threshold and the continuous branch on the same source.
    mapped = (f"bindD({unit},λ(x:ℝ).bindD(if x<1/3 then δ((1:ℝ)) else δ(x),"
              "λ(y:ℝ).δ(1≤y)))")
    assert observe(mapped) == "1/3·δ(true)[x]+2/3·δ(false)[x]"
    assert observe("--expectation", "--lean", proof, mapped) == "1/3"
    restricted = f"bindD({unit},λ(x:ℝ).scaleD([0≤x∧x≤3/4]*(1/2:ℝ),δ(2*x)))"
    assert observe(restricted) == "([0≤x∧x≤3/2]·(2/3))·λ[x]"
    assert observe("--expectation", "--lean", proof, restricted) == "3/4"
    shifted = f"bindD({unit},λ(x:ℝ).bindD(δ(x*(x+1)),λ(y:ℝ).δ(y)))"
    assert observe("--expectation", "--lean", proof, shifted) == "5/6"

    # The first output is constant. The second reverses the input,
    # while the last two are identical conditional point masses.
    curve = f"bindD({unit},λ(t:ℝ).δ(((3:ℝ),1-2*t,t,t)))"
    assert observe(curve) == ("([-1≤x₂∧x₂≤1]·(1/2))·δ(3)[x₁]·λ[x₂]"
                              "·δ(-x₂·(1/2)+1/2)[x₃]·δ(-x₂·(1/2)+1/2)[x₄]")
    assert observe("--expectation", "--lean", proof, curve) == "(3,0,1/2,1/2)"

    # The positive likelihood is nested on one path and multiplied on
    # the other. The proof still uses the full, nonrational evidence.
    weighted = ("addD(scaleD(3*exp(-1/2),scaleD(1/sqrt(2*π),δ((1:ℤ)))),"
                "scaleD(exp(-1/2)/sqrt(2*π),δ((-3:ℤ))))")
    assert observe(weighted) == "3/4·δ(1)[x]+1/4·δ(-3)[x]"
    assert observe("--lean", proof, "--expectation", weighted) == "0"
    assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))
    assert "#qsym_check_axioms expected" in proof.read_text(encoding="utf-8")
    # Distinct positive factors need the full normalizer.
    unequal = "addD(scaleD(exp(1),δ(true)),scaleD(exp(2),δ(false)))"
    assert observe("--lean", proof, unequal) == (
        "((exp(1)+exp(2))⁻¹·exp(1))·δ(true)[x]+((exp(1)+exp(2))⁻¹·exp(2))·δ(false)[x]")
    observe(unequal.replace("exp(2)", "-exp(2)"), error="terminal observation")
    for invalid in ("-exp(1)", "1/sqrt(0)", "sqrt(-1)"):
        observe(f"scaleD({invalid},δ(true))", error="terminal observation")

    # Testing the zero branch does not evaluate the test on the missing
    # point. The outer function argument is still present under the sum.
    bounded = "sumD(λ(i:ℕ).if i≤2 then δ(i) else zeroD(ℕ))"
    assert observe("--lean", proof, bounded) == "1/3·δ(0)[x]+1/3·δ(1)[x]+1/3·δ(2)[x]"
    guarded = ("bindD(sumD(λ(i:ℤ).if -2≤i∧i≤2 then δ(i) else zeroD(ℤ)),"
               "λ(j:ℤ).if j=0 then δ(true) else δ(false))")
    assert observe("--lean", proof, guarded) == "1/5·δ(true)[x]+4/5·δ(false)[x]"
    assert "#qsym_check_axioms reported" in proof.read_text(encoding="utf-8")
    interval = "sumD(λ(i:ℤ).if -2≤i∧i≤1 then δ(i) else zeroD(ℤ))"
    assert observe("--lean", proof, "--expectation", interval) == "-1/2"
    observe("sumD(λ(i:ℕ).if i<3 then δ((1/(i-1):ℝ)) else zeroD(ℝ))",
            error="terminal observation")

    prior = "weightD(λ(t:ℝ).exp(-(t-1)^2/4)/sqrt(4*π),lebesgueD())"
    drift = "weightD(λ(t:ℝ).exp(-(t-x)^2/6)/sqrt(6*π),lebesgueD())"
    # The series normalize their evidence before applying an affine map.
    # With ratio zero only the n = 0 term survives, including in a marked law.
    for flags, series, result, mean in (
        ((), "sumD(λ(n:ℕ).scaleD(5*(2/3)^n,δ(1+2*n)))",
         "∑(i:ℕ). 1/3·(2/3)^i·δ(1+2·i)[x]", "5"),
        (("--markers",), "sumD(λ(n:ℕ).scaleD((0:ℝ)^n,δ(δ(n+7))))",
         "δ(7)[x]", "7"),
        ((), "sumD(λ(n:ℕ).scaleD(3*(1/2)^n/tgamma(n+1),δ(n)))",
         "∑(i:ℕ). exp(-1/2)·(1/2)^i/i!·δ(i)[x]", "1/2"),
        ((), "sumD(λ(n:ℕ).scaleD((1/2)^n/tgamma((1:ℝ)+(n:ℝ)),δ(n)))",
         "∑(i:ℕ). exp(-1/2)·(1/2)^i/i!·δ(i)[x]", "1/2"),
        ((), "sumD(λ(n:ℕ).scaleD(3*(1/2)^n*tgamma(n+3)/tgamma(1+n),δ(2+4*n)))",
         "∑(i:ℕ). 1/8·choose(i+2,i)·(1/2)^i·δ(2+4·i)[x]", "14"),
        (("--markers",), "sumD(λ(n:ℕ).scaleD(exp(-4)*4^n/tgamma(1+n),δ(δ(3*n+5))))",
         "∑(i:ℕ). exp(-4)·4^i/i!·δ(5+3·i)[x]", "17"),
        ((), "sumD(λ(n:ℕ).scaleD(0^n/tgamma(1+n),δ(n)))", "δ(0)[x]", "0"),
        # Several rates, exponents that are affine in the index, and points
        # in other carriers.
        ((), "sumD(λ(n:ℕ).scaleD(3*(1/2)^n*(1/3)^(2*n+1),δ(n)))",
         "∑(i:ℕ). 17/18·(1/18)^i·δ(i)[x]", "1/17"),
        ((), "sumD(λ(n:ℕ).scaleD((n+1)*(1/2)^n,δ(3-2*(n:ℤ))))",
         "∑(i:ℕ). 1/4·(i+1)·(1/2)^i·δ(3-2·i)[x]", "-1"),
        ((), "sumD(λ(n:ℕ).scaleD((1/2)^n*(choose(n+3,n):ℝ),δ((n:ℝ)/2-1)))",
         "∑(i:ℕ). 1/16·choose(i+3,i)·(1/2)^i·δ(-1+1/2·i)[x]", "1"),
        ((), "sumD(λ(n:ℕ).scaleD((1/2)^n*prodN(n,λ(j:ℕ).((3/2:ℝ)+j)/((1+j):ℝ)),δ(n)))",
         "∑(i:ℕ). (1/2)^(3/2)·(1/2)^i·(∏(j<i). (3/2+j)/(1+j))·δ(i)[x]", "3/2"),
        (("--nonormalize",), "sumD(λ(n:ℕ).scaleD(sqrt(2)*exp(-1)*(1/2)^n/tgamma(1+n),δ(n)))",
         "∑(i:ℕ). sqrt(2)·exp(-1)·(1/2)^i/i!·δ(i)[x]", "1/2·sqrt(2)·exp(-1/2)"),
        # A check of a symbolic rate is the only failure.
        (("--markers",), "λ(l:ℝ).if 0≤l then sumD(λ(n:ℕ).scaleD(exp(-l)*l^n/(prodN(n,λ(j:ℕ).j+1):ℝ),δ(δ(3+2*n)))) else δ(zeroD(ℕ))",
         "λ(l:ℝ). [0≤l]·∑(i:ℕ). exp(-l)·l^i/i!·δ(3+2·i)[x]", "λ(l:ℝ). if 0≤l then 3+2·l else ⊥"),
        # Fixed points: maps on the way back, and arguments on the way down.
        ((), "μ₀(d:Distribution(ℝ)). 1/2·δ(7:ℝ)+1/2·bindD(bindD(d,λ(x:ℝ).δ(x/2)),λ(x:ℝ).δ(x-3))",
         "∑(i:ℕ). (1/2)^(i+1)·δ(13·(1/2)^i-6)[x]", "8/3"),
        (("--nonormalize",), "(μ₀(k:ℕ→Distribution(ℝ)).λ(x:ℕ).1/6·δ(x:ℝ)+2/3·k(x+2))(4)",
         "∑(i:ℕ). 1/6·(2/3)^i·δ(4+2·i)[x]", "4"),
        ((), "μ(d:Distribution(ℤ)). 1/2·δ((1:ℤ))+1/2·bindD(d,λ(x:ℤ).δ(-x))",
         "2/3·δ(1)[x]+1/3·δ(-1)[x]", "1/3"),
        # An index that is tested. The certificate does not grow with a bound.
        ((), "sumD(λ(n:ℕ).scaleD(1/2*(1/2)^n,if 2≤n∧n<5 then δ(3*n) else zeroD(ℕ)))",
         "∑(i:ℕ). [i<3]·4/7·(1/2)^i·δ(6+3·i)[x]", "54/7"),
        (("--markers", "--nonormalize"), "sumD(λ(n:ℕ).scaleD(1/3*(2/3)^n,if 1000≤n∧n<3000 then δ(δ(n)) else zeroD(Distribution(ℕ))))",
         "∑(i:ℕ). [i<2000]·1/3·(2/3)^1000·(2/3)^i·δ(1000+i)[x]", "(2/3)^1000·(1-(2/3)^2000)·(1002-2000·(2/3)^2000/(1-(2/3)^2000))"),
        (("--nonormalize",), "sumD(λ(n:ℕ).scaleD(1/2*(1/2)^n,if n<5 then δ((3:ℝ,n≠0)) else zeroD(ℝ×𝔹)))",
         "1/2·δ(3,false)[x]+15/32·δ(3,true)[x]", "(93/32,15/32)"),
        # One result is left on finitely many parts of the numbers, or of the
        # pairs of them.
        ((), "sumD(λ(n:ℕ).scaleD(1/2*(1/2)^n,if n<2 then δ(n) else δ(2)))",
         "1/2·δ(0)[x]+1/4·δ(1)[x]+1/4·δ(2)[x]", "3/4"),
        ((), "sumD(λ(i:ℕ).scaleD(1/2*(1/2)^i,sumD(λ(j:ℕ).scaleD(1/3*(2/3)^j,"
             "if i<j then δ((1:ℤ)) else if i=j then δ((0:ℤ)) else δ((-1:ℤ))))))",
         "1/4·δ(-1)[x]+1/4·δ(0)[x]+1/2·δ(1)[x]", "1/4"),
        (("--markers",), "sumD(λ(i:ℕ).scaleD(1/2*(1/2)^i,sumD(λ(j:ℕ).scaleD(1/3*(2/3)^j,"
                         "if i+j<4 then δ(δ((2*j<i,i=j))) else δ(zeroD(𝔹^2))))))",
         "97/324·δ(false,false)[x]+2/9·δ(false,true)[x]+7/48·δ(true,false)[x]", "(189/865,288/865)"),
        # A number that is only compared, with weights that depend on a parameter.
        (("--markers",), "λ(p:ℝ).if 0<p∧p≤1 then sumD(λ(n:ℕ).scaleD(p*(1-p)^n,"
                         "if 3≤n then δ(δ((2*p+1)/p)) else zeroD(Distribution(ℝ)))) else δ(zeroD(ℝ))",
         "λ(p:ℝ). [0<p∧p<1]·δ((2·p+1)·p⁻¹)[x]", "λ(p:ℝ). [0<p∧p<1]·(2+p⁻¹)"),
        (("--markers",), "λ(p:ℝ).if 0<p∧p≤1 then sumD(λ(n:ℕ).scaleD(p*(1-p)^n,if 2≤n∧n<5 then "
                         "if p^4+10*p^2=5*p^3+9*p-3 then δ(zeroD(ℝ)) else δ(δ((4*p^2-11*p+9)/(p^2-3*p+3))) else zeroD(Distribution(ℝ)))) else δ(zeroD(ℝ))",
         "λ(p:ℝ). [0<p∧p<1]·δ((4·p^2-11·p+9)·(p^2-3·p+3)⁻¹)[x]", "λ(p:ℝ). [0<p∧p<1]·(4·p^2-11·p+9)·(p^2-3·p+3)⁻¹"),
        (("--markers",), "λ(p:ℝ).if 0<p∧p<1 then sumD(λ(n:ℕ).scaleD(p*(1-p)^n,if n<2 then δ(δ((n:ℝ)*p)) else δ(δ(-p)))) else δ(zeroD(ℝ))",
         "λ(p:ℝ). [0<p∧p<1]·(p·δ(0)[x]+(-p^2+p)·δ(p)[x]+(p^2-2·p+1)·δ(-p)[x])", "λ(p:ℝ). [0<p∧p<1]·(-2·p^3+3·p^2-p)"),
        # Sums of independent indices.
        ((), "sumD(λ(i:ℕ).scaleD((1/2)^i,sumD(λ(j:ℕ).scaleD(3*(2/3)^j,δ(2+3*(j+i))))))",
         "∑(i:ℕ). ((2/3)^(i+1)-(1/2)^(i+1))·δ(2+3·i)[x]", "11"),
        ((), "scaleD(1/3,sumD(λ(i:ℕ).scaleD((i+1)*(1/2)^i,sumD(λ(j:ℕ).scaleD(3*(1/2)^j,δ(((i+j:ℕ):ℤ)-4))))))",
         "∑(i:ℕ). 1/8·choose(i+2,i)·(1/2)^i·δ(-4+i)[x]", "-1"),
        (("--markers", "--nonormalize"), "sumD(λ(i:ℕ).scaleD(exp(-1)*2^i/tgamma(1+i),sumD(λ(j:ℕ).scaleD(3^j/tgamma(1+j),δ(δ(i+j))))))",
         "∑(i:ℕ). exp(-1)·5^i/i!·δ(i)[x]", "5·exp(4)"),
        # Normal draws: conditional means, observations, branches and failures.
        ((), f"bindD({prior},λ(x:ℝ).bindD({drift},λ(y:ℝ).δ(x+y)))",
         "(sqrt(22·π)⁻¹·exp(-1/22·(x-2)^2))·λ[x]", "2"),
        (("--nonormalize",), f"bindD({prior},λ(x:ℝ).bindD({drift},λ(y:ℝ).scaleD(exp(-(4-y)^2/6)/sqrt(6*π),δ(x+y))))",
         "(1/78·sqrt(39)·π⁻¹·exp(-9/16)·exp(-4/39·(x-37/8)^2))·λ[x]", "37/32·sqrt(π)⁻¹·exp(-9/16)"),
        ((), f"bindD({prior},λ(x:ℝ).addD(scaleD(1/3,δ((0:ℝ))),scaleD(2/3,bindD(bindD({drift},λ(y:ℝ).δ(2*y-x)),λ(z:ℝ).δ(z+1)))))",
         "1/3·δ(0)[x]+(sqrt(7·π)⁻¹·(1/3)·exp(-1/28·(x-2)^2))·λ[x]", "4/3"),
        (("--markers",), f"addD(scaleD(1/4,δ(zeroD(ℝ))),scaleD(3/4,bindD({prior},λ(x:ℝ).scaleD(3*exp(-(1-x)^2/2),δ(δ(sqrt(2)*x))))))",
         "((3/26·sqrt(3)-1/26)·sqrt(6·π)⁻¹·(9/2)·sqrt(3)·exp(-3/8·(x-sqrt(2))^2))·λ[x]", "sqrt(2)"),
        ((), f"addD(scaleD(1/2,bindD({prior},λ(x:ℝ).scaleD(exp(-x^2),δ(x)))),scaleD(1/2,δ((3:ℝ))))",
         "(1/5·sqrt(5)·exp(-1/5)+1)⁻¹·δ(3)[x]+((1/5·sqrt(5)·exp(-1/5)+1)⁻¹·sqrt(5·π)⁻¹·(1/2)·sqrt(5)·exp(-5/4·(x-1/5)^2-1/5))·λ[x]", "(1/25·sqrt(5)·exp(-1/5)+3)/(1/5·sqrt(5)·exp(-1/5)+1)"),
        ((), f"bindD({prior},λ(x:ℝ).scaleD(densityAtD(bindD({prior},λ(z:ℝ).δ(3*x-2*z)),(4:ℝ)),δ(π-x)))",
         "(sqrt(13·π)⁻¹·(13/4)·exp(-13/16·(x-π+22/13)^2))·λ[x]", "-22/13+π"),
        # A width that only bounds of its roots show to be positive.
        ((), f"bindD({prior},λ(x:ℝ).δ(sqrt(2)*x-sqrt(3)*x+x))",
         "(sqrt((8·sqrt(2)-8·sqrt(3)-8·sqrt(6)+24)·π)⁻¹·exp(-(1/16·sqrt(2)+1/16·sqrt(3)+1/16·sqrt(6)+3/16)·(x-sqrt(2)+sqrt(3)-1)^2))·λ[x]", "1+sqrt(2)-sqrt(3)"),
        # Branches of one law, whose weights are not rational.
        ((), f"bindD({prior},λ(x:ℝ).addD(scaleD(2/5,bindD(weightD(λ(t:ℝ).exp(-(t-x)^2),lebesgueD()),λ(y:ℝ).δ(x))),scaleD(3/5,δ(x))))",
         "(sqrt(4·π)⁻¹·exp(-1/4·(x-1)^2))·λ[x]", "1"),
        # Rows of them: entries that are drawn, points, branches and failures.
        (("--nonormalize",), f"bindD({prior},λ(x:ℝ).bindD({drift},λ(y:ℝ).scaleD(exp(-(4-y)^2/6),δ((y,x)))))",
         "(1/12·sqrt(6)·π⁻¹·exp(-9/16)·exp(-1/3·(x₂-7/4)^2-1/3·(x₁-x₂·(1/2)-2)^2))·λ[x₁]·λ[x₂]", "(23/32·sqrt(6)·exp(-9/16),7/16·sqrt(6)·exp(-9/16))"),
        ((), f"bindD({prior},λ(x:ℝ).bindD({drift},λ(y:ℝ).δ((x+y,x-y,3-x))))",
         "(1/12·sqrt(6)·π⁻¹·exp(-1/4·(x₃-2)^2-1/6·(x₁+2·x₃-6)^2))·λ[x₁]·δ(-x₁-2·x₃+6)[x₂]·λ[x₃]", "(2,0,2)"),
        (("--markers",), f"bindD({prior},λ(x:ℝ).addD(scaleD(1/4,δ(zeroD(ℝ×ℝ))),scaleD(3/4,bindD({drift},λ(y:ℝ).addD(scaleD(1/3,δ(δ((x,(0:ℝ))))),scaleD(2/3,δ(δ((x,y)))))))))",
         "(1/8·sqrt(π)⁻¹·exp(-1/4·(x₁-1)^2))·λ[x₁]·δ(0)[x₂]+(1/24·sqrt(6)·π⁻¹·exp(-1/4·(x₁-1)^2-1/6·(-x₁+x₂)^2))·λ[x₁]·λ[x₂]", "(1,2/3)"),
        ((), f"bindD({prior},λ(x:ℝ).addD(scaleD(1/2,scaleD(exp(-x^2),δ((x,sqrt(2)*x)))),scaleD(1/2,δ(((3:ℝ),(4:ℝ))))))",
         "((1/5·sqrt(5)·exp(-1/5)+1)⁻¹·sqrt(5·π)⁻¹·(1/2)·sqrt(5)·exp(-5/4·(x₁-1/5)^2-1/5))·λ[x₁]·δ(x₁·sqrt(2))[x₂]+(1/5·sqrt(5)·exp(-1/5)+1)⁻¹·δ(3)[x₁]·δ(4)[x₂]", "((1/25·sqrt(5)·exp(-1/5)+3)/(1/5·sqrt(5)·exp(-1/5)+1),(1/25·sqrt(10)·exp(-1/5)+4)/(1/5·sqrt(5)·exp(-1/5)+1))"),
    ):
        assert observe(*flags, series) == result
        assert observe(*flags, "--lean", proof, "--expectation", series) == mean
        code = proof.read_text(encoding="utf-8")
        assert "#qsym_check_axioms reported" in code and "#qsym_check_axioms expected" in code
    assert observe("sumD(λ(n:ℕ).scaleD((1/2)^n,δ(n)))") == observe(retry)
    for invalid in ("(1:ℝ)^n", "(3/2)^n", "(-1/2)^n", "(-2)^n/tgamma(1+n)"):
        observe(f"sumD(λ(n:ℕ).scaleD({invalid},δ(n)))", error="terminal observation")

    # The total mass is two. Check the conditional mean, including
    # the actual score conversion on each countably supported carrier.
    for value, expected in (("i", "1"), ("(i:ℤ)-3", "-2"), ("(i:ℚ)/3", "1/3"), ("i=3", "1/16")):
        series = f"sumD(λ(i:ℕ).scaleD((1/2)^i,δ({value})))"
        assert observe("--lean", proof, "--expectation", series) == expected
        assert "#qsym_check_axioms expected" in proof.read_text(encoding="utf-8")

    for extra in (retry, "δ((true,false))", "δ(scaleD(1/3,δ(true)))", "δ(zeroD(ℕ))"):
        assert observe("--lean", proof, extra) == observe(extra)

    for empty in ("zeroD(ℕ)", "scaleD(0,δ((true,false)))",
                  "sumD(λ(i:ℕ).if i<0 then δ(i) else zeroD(ℕ))"):
        assert observe(empty) == "0"
        assert observe("--lean", proof, empty) == "0"
        code = proof.read_text(encoding="utf-8")
        assert "Distribution.TotalEq" in code and "#qsym_check_axioms reported" in code
        observe("--lean", proof, "--expectation", empty, error="expectation")
        assert proof.read_text(encoding="utf-8") == code

    # Ignoring a draw keeps its mass. It is unsafe to erase a divergent
    # source even with a closed result and a constant continuation.
    discarded = "bindD(weightD(λ(t:ℝ).[0≤t∧t≤2]*1,lebesgueD()),λ(t:ℝ).δ(4))"
    assert observe("--lean", proof, discarded) == "δ(4)[x]"
    assert observe("--lean", proof, "--nonormalize", discarded) == "2·δ(4)[x]"
    assert observe("--lean", proof, "--nonormalize", "--expectation", discarded) == "8"
    observe("bindD(lebesgueD(),λ(t:ℝ).δ(4))", error="terminal observation")

    # A failing branch keeps its marker under the same transformation.
    marked_constant = ("bindD(weightD(λ(t:ℝ).[0≤t∧t≤2]*1,lebesgueD()),λ(t:ℝ)."
                       "addD(scaleD(1/4,δ(zeroD(ℕ))),scaleD(3/4,δ(δ(4)))))")
    assert observe("--markers", "--lean", proof, "--nonormalize", marked_constant) == "3/2·δ(4)[x]"
    assert observe("--markers", "--lean", proof, "--expectation", marked_constant) == "4"
    assert observe("--markers", "--lean", proof, "--nonormalize", "--expectation", marked_constant) == "6"

    # The uniform can be the outer draw. Its lower bound and the normal
    # mean are both negative fractions, and the two means cancel.
    mixed = ("bindD(weightD(λ(t:ℝ).[-1/2≤t∧t≤3/2]*(1/2:ℝ),lebesgueD()),λ(x:ℝ)."
             "bindD(weightD(λ(t:ℝ).exp(-(t+1/2)^2)/sqrt(π),lebesgueD()),λ(y:ℝ).δ(y+x)))")
    assert observe("--lean", proof, mixed) == "(1/4·erf(x+1)+1/4·erf(-x+1))·λ[x]"
    assert "Distribution.Cells.report" in proof.read_text(encoding="utf-8")
    assert observe("--lean", proof, "--expectation", mixed) == "0"
    assert "#qsym_check_axioms expected" in proof.read_text(encoding="utf-8")

    # Densities that are integrals over the other draws, with a mean, with
    # failures, with a point, and with a mass that is not rational.
    product = f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).bindD({unit},λ(w:ℝ).δ(x*y+w))))"
    assert observe(product) == "([0<x∧x<1]·(-x·log(x)+x)+[1<x∧x≤2]·(x·log(x-1)-x-log(x-1)+2))·λ[x]"
    assert observe("--lean", proof, "--expectation", product) == "3/4"
    code = proof.read_text(encoding="utf-8")
    assert "Distribution.Cells.mean" in code and "#qsym_check_axioms reported" in code
    failing = f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).if x*y<1/2 then δ(δ(x+y)) else δ(zeroD(ℝ))))"
    assert observe("--markers", "--error", failing) == "-1/2·log(2)+1/2"
    assert observe("--markers", "--lean", proof, failing) == (
        "([0≤x∧x<1]·x+[1≤x∧x<sqrt(2)]·(-x+2)+[sqrt(2)≤x∧x≤3/2]·(-x-sqrt(x^2-2)+2))·λ[x]")
    assert "Distribution.Cells.marked_report" in proof.read_text(encoding="utf-8")
    pointed = f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).if x*y<1/2 then δ(x+y) else δ(3:ℝ)))"
    assert observe("--lean", proof, "--expectation", pointed) == "-3/2·log(2)+9/4"
    half = "bindD(weightD(λ(t:ℝ).exp(-t^2/2),lebesgueD()),λ(x:ℝ).if x<0 then δ(0:ℝ) else δ(x))"
    assert observe("--lean", proof, half) == "([0≤x]·(sqrt(2·π)⁻¹·exp(-1/2·x^2)))·λ[x]+(1/2)·δ(0)[x]"
    inverse = f"bindD(weightD(λ(t:ℝ).[1≤t∧t≤2]*t⁻¹,lebesgueD()),λ(x:ℝ).bindD({unit},λ(y:ℝ).δ(x+y)))"
    assert observe("--lean", proof, inverse) == (
        "(([1≤x∧x<2]·log(x)+[2≤x∧x≤3]·(log(2)-log(x-1)))·log(2)⁻¹)·λ[x]")

    # The mean is known where the density is not elementary, or where a result
    # grows faster than every power outside of the weights.
    normal = "weightD(λ(t:ℝ).exp(-t^2/2)/sqrt(2*π),lebesgueD())"
    for law, mean in (
        (f"bindD({normal},λ(x:ℝ).bindD({normal},λ(y:ℝ).δ((x+y)*x)))", "1"),
        (f"bindD({unit},λ(x:ℝ).δ(exp(x)))", "e-1"),
        ("bindD(weightD(λ(t:ℝ).[0≤t]*exp(-t),lebesgueD()),λ(x:ℝ).δ([0≤x]*exp(-x)))", "1/2"),
    ):
        assert observe("--lean", proof, "--expectation", law) == mean
        code = proof.read_text(encoding="utf-8")
        assert "Distribution.Cells.mean" in code and "QSym.Moment" not in code
        assert "#qsym_check_axioms expected" in code

    rate = "weightD(λ(t:ℝ).[0≤t]*exp(-t),lebesgueD())"
    for law, mean, by in (
        # For every value of the draws before, the integral of the absolute value exists.
        (f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).if 0<x∧0<y then δ(log(x)-log(y)) else zeroD(ℝ)))", "0", "mean"),
        (f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).if 0<x∧x<y then δ(1/y) else zeroD(ℝ)))", "2", "mean"),
        (f"bindD({unit},λ(x:ℝ).bindD({rate},λ(y:ℝ).if x<1/2 then δ(exp(x-y)) else zeroD(ℝ)))", "exp(1/2)-1", "mean"),
        # The integral over the draws is not elementary, but the density is known.
        (f"bindD({normal},λ(x:ℝ).bindD({normal},λ(y:ℝ).δ(sqrt(x^2+y^2))))", "sqrt(2)⁻¹·sqrt(π)", "spread_mean"),
        (f"bindD({rate},λ(x:ℝ).bindD({rate},λ(y:ℝ).if 0<x∧0<y then δ(x/(x+y)) else zeroD(ℝ)))", "1/2", "spread_mean"),
        (f"bindD({rate},λ(x:ℝ).if 0<x then if x<1 then δ(3:ℝ) else δ(sqrt(x)) else zeroD(ℝ))",
         "-1/2·sqrt(π)·erf(1)+1/2·sqrt(π)-2·exp(-1)+3", "spread_mean"),
    ):
        assert observe("--lean", proof, "--expectation", law) == mean, observe("--expectation", law)
        code = proof.read_text(encoding="utf-8")
        assert f"Distribution.Cells.{by} " in code and not FORBIDDEN.search(code)

    # Finitely many results of draws, each with an integral for its part of the mass.
    for law, finite, mean in (
        (f"bindD({normal},λ(x:ℝ).bindD({normal},λ(y:ℝ).δ(x<y)))", "1/2·δ(true)[x]+1/2·δ(false)[x]", "1/2"),
        (f"bindD({rate},λ(x:ℝ).bindD({unit},λ(y:ℝ).δ(x<y)))", "exp(-1)·δ(true)[x]+(-exp(-1)+1)·δ(false)[x]", "exp(-1)"),
        (f"bindD({rate},λ(x:ℝ).δ(1<x))", "exp(-1)·δ(true)[x]+(-exp(-1)+1)·δ(false)[x]", "exp(-1)"),
        (f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).δ(x*y<1/2)))",
         "(1/2·log(2)+1/2)·δ(true)[x]+(-1/2·log(2)+1/2)·δ(false)[x]", "1/2·log(2)+1/2"),
        (f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).δ(x^2+y^2<1)))",
         "(1/4·π)·δ(true)[x]+(-1/4·π+1)·δ(false)[x]", "1/4·π"),
        (f"bindD({normal},λ(x:ℝ).if x<0 then δ(1:ℕ) else if x<1 then δ(2:ℕ) else δ(3:ℕ))",
         "1/2·δ(1)[x]+(1/2·erf(sqrt(2)⁻¹))·δ(2)[x]+(-1/2·erf(sqrt(2)⁻¹)+1/2)·δ(3)[x]", "-1/2·erf(sqrt(2)⁻¹)+2"),
        (f"bindD({normal},λ(x:ℝ).bindD({normal},λ(y:ℝ).δ((x<y,0<x))))",
         "1/8·δ(true,true)[x]+3/8·δ(true,false)[x]+3/8·δ(false,true)[x]+1/8·δ(false,false)[x]", "(1/2,1/2)"),
        (f"bindD({normal},λ(x:ℝ).bindD({normal},λ(y:ℝ).δ(0<x∧x<2*y)))",
         "(-π⁻¹·(1/2)·atan(1/2)+1/4)·δ(true)[x]+(π⁻¹·(1/2)·atan(1/2)+3/4)·δ(false)[x]", "-π⁻¹·(1/2)·atan(1/2)+1/4"),
        (f"bindD({rate},λ(x:ℝ).if x<1 then δ(π) else δ(3:ℝ))",
         "exp(-1)·δ(3)[x]+(-exp(-1)+1)·δ(π)[x]", "-exp(-1)·π+3·exp(-1)+π"),
    ):
        for flags, name in (((), "choice"), (("--nonormalize",), "choice_raw")):
            assert observe("--lean", proof, *flags, law) == finite, observe(law)
            code = proof.read_text(encoding="utf-8")
            assert f"Distribution.Cells.{name} " in code and not FORBIDDEN.search(code)
            assert observe("--lean", proof, "--expectation", *flags, law) == mean, observe("--expectation", law)
            assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))
    failing = f"bindD({rate},λ(x:ℝ).if x<1 then δ(zeroD(ℕ)) else δ(δ([x<2]:ℕ)))"
    assert observe("--lean", proof, "--markers", failing) == "exp(-2)·δ(0)[x]+(-exp(-2)+exp(-1))·δ(1)[x]"
    assert "Distribution.Cells.marked_choice " in proof.read_text(encoding="utf-8")
    assert observe("--markers", "--error", failing) == "-exp(-1)+1"
    assert observe("--lean", proof, "--markers", "--expectation", failing) == "-exp(-1)+1"
    assert "Distribution.Cells.marked_choice_mean " in proof.read_text(encoding="utf-8")

    # A program that reads real numbers has a law for every case of these.
    rated = "weightD(λ(t:ℝ).[0≤t]*p*exp(-p*t),lebesgueD())"
    gauss = "weightD(λ(t:ℝ).exp(-(t-m)^2/(2*v))/sqrt(2*π*v),lebesgueD())"
    for law, shown, mean in (
        ("λ(p:ℝ).if 0≤p∧p≤1 then addD(scaleD(p,δ(1:ℕ)),scaleD(1-p,δ(0:ℕ))) else zeroD(ℕ)",
         "λ(p:ℝ). [0≤p∧p≤1]·((-p+1)·δ(0)[x]+p·δ(1)[x])", "λ(p:ℝ). [0≤p∧p≤1]·p"),
        (f"λ(p:ℝ).bindD({unit},λ(x:ℝ).δ(x<p))",
         "λ(p:ℝ). [0<p∧p<1]·(p·δ(true)[x]+(-p+1)·δ(false)[x])+[1≤p]·δ(true)[x]+[p≤0]·δ(false)[x]",
         "λ(p:ℝ). [0<p∧p<1]·p+[1≤p]"),
        (f"λ(p:ℝ).bindD({unit},λ(x:ℝ).if x<p then δ((1:ℝ)) else δ(x))",
         "λ(p:ℝ). [0<p∧p<1]·([p≤x∧x≤1]·λ[x]+p·δ(1)[x])+[1≤p]·δ(1)[x]+[p≤0]·[0≤x∧x≤1]·λ[x]",
         "λ(p:ℝ). [0<p∧p<1]·(-1/2·p^2+p+1/2)+[1≤p]+[p≤0]·1/2"),
        ("λ(a:ℝ).λ(b:ℝ).weightD(λ(t:ℝ).[a≤t∧t≤b],lebesgueD())",
         "λ(a:ℝ). λ(b:ℝ). [a<b]·([a≤x∧x≤b]·(-a+b)⁻¹)·λ[x]", "λ(a:ℝ). λ(b:ℝ). [a<b]·(a·(1/2)+b·(1/2))"),
        # One value of a parameter can have a law of its own.
        (f"λ(m:ℝ).λ(v:ℝ).if v=0 then δ(m) else if 0<v then {gauss} else zeroD(ℝ)",
         "λ(m:ℝ). λ(v:ℝ). [v=0]·δ(m)[x]+[0<v]·(sqrt(2·v·π)⁻¹·exp(-v⁻¹·(1/2)·(-m+x)^2))·λ[x]", "λ(m:ℝ). λ(v:ℝ). [0≤v]·m"),
        (f"λ(p:ℝ).if 0<p then bindD({rated},λ(x:ℝ).bindD({rate},λ(y:ℝ).δ(x+y))) else zeroD(ℝ)",
         "λ(p:ℝ). [0<p∧p≠1]·([0≤x]·(p·(-p+1)⁻¹·exp(-p·x)+p·(p-1)⁻¹·exp(-x)))·λ[x]+[p=1]·([0≤x]·(x·exp(-x)))·λ[x]",
         "λ(p:ℝ). [0<p∧p≠1]·(1+p⁻¹)+[p=1]·2"),
        (f"λ(p:ℝ).bindD({unit},λ(x:ℝ).δ((x<p,x<1/2)))",
         "λ(p:ℝ). [1/2<p∧p<1]·(1/2·δ(true,true)[x]+(p-1/2)·δ(true,false)[x]+(-p+1)·δ(false,false)[x])"
         "+[1≤p]·(1/2·δ(true,true)[x]+1/2·δ(true,false)[x])"
         "+[0<p∧p≤1/2]·(p·δ(true,true)[x]+(-p+1/2)·δ(false,true)[x]+1/2·δ(false,false)[x])"
         "+[p≤0]·(1/2·δ(false,true)[x]+1/2·δ(false,false)[x])",
         "λ(p:ℝ). [0<p∧p<1]·(p,1/2)+[1≤p]·(1,1/2)+[p≤0]·(0,1/2)"),
    ):
        for flags, answer in (((), shown), (("--expectation",), mean)):
            assert observe("--lean", proof, *flags, law) == answer, observe(*flags, law)
            code = proof.read_text(encoding="utf-8")
            assert ".within reached" in code and not FORBIDDEN.search(code)
    # The successful law and its scalar score share a symbolic failure test.
    for ty in ("𝔹", "ℕ", "ℤ", "ℚ", "ℝ"):
        value, mean = ("true", "[n=0]") if ty == "𝔹" else (f"3:{ty}", "[n=0]·3")
        source = f"λ(n:ℕ). if n=0 then δ(δ({value})) else δ(zeroD({ty}))"
        assert observe("--markers", "--expectation", "--lean", proof, source) == "λ(n:ℕ). " + mean
    symbolic = "λ(n:ℕ).λ(m:ℕ). if n=0 then δ(δ(m+3)) else δ(zeroD(ℕ))"
    assert observe("--markers", "--expectation", "--lean", proof, symbolic) == "λ(n:ℕ). λ(m:ℕ). ([n=0]·(m+3):ℝ)"
    mixture = "λ(n:ℕ). if n=0 then addD(scaleD(1/3,δ(δ(3:ℝ))),scaleD(2/3,δ(δ(8:ℝ)))) else δ(zeroD(ℝ))"
    assert observe("--markers", "--nonormalize", "--lean", proof, mixture) == "λ(n:ℕ). [n=0]·(1/3·δ(3)[x]+2/3·δ(8)[x])"
    assert observe("--markers", "--expectation", "--lean", proof, mixture) == "λ(n:ℕ). [n=0]·(19/3)"

    # Everything fails where the parameter is not valid, and there is no mean without a success.
    flip = "λ(p:ℝ).if 0≤p∧p≤1 then addD(scaleD(p,δ(δ(1:ℕ))),scaleD(1-p,δ(zeroD(ℕ)))) else δ(zeroD(ℕ))"
    for flags, answer in (
        ((), "λ(p:ℝ). [0≤p∧p≤1]·p·δ(1)[x]"),
        (("--error",), "λ(p:ℝ). [0≤p∧p≤1]·(-p+1)+[p<0∨1<p]"),
        (("--expectation",), "λ(p:ℝ). [0<p∧p≤1]"),
        (("--nonormalize", "--expectation"), "λ(p:ℝ). [0≤p∧p≤1]·p"),
    ):
        assert observe("--lean", proof, "--markers", *flags, flip) == answer, observe("--markers", *flags, flip)
        assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))

    # It can have no value for some of them, or nothing is known there.
    for law, shown, mean, error in (
        (f"λ(m:ℝ).λ(v:ℝ).{gauss}", "λ(m:ℝ). λ(v:ℝ). guard(0<v,(sqrt(2·v·π)⁻¹·exp(-v⁻¹·(1/2)·(-m+x)^2))·λ[x])",
         "λ(m:ℝ). λ(v:ℝ). guard(0<v,m)", "λ(m:ℝ). λ(v:ℝ). guard(0<v,0)"),
        ("λ(a:ℝ).λ(b:ℝ).weightD(λ(t:ℝ).[a≤t∧t≤b]/(b-a),lebesgueD())", "λ(a:ℝ). λ(b:ℝ). guard(a≠b,[a<b]·([a≤x∧x≤b]·(-a+b)⁻¹)·λ[x])",
         "λ(a:ℝ). λ(b:ℝ). guard(a≠b,[a<b]·(a·(1/2)+b·(1/2)))", "λ(a:ℝ). λ(b:ℝ). guard(a≠b,[b<a])"),
        ("λ(p:ℝ).δ(1/p)", "λ(p:ℝ). guard(p≠0,δ(p⁻¹)[x])", "λ(p:ℝ). guard(p≠0,p⁻¹)", "λ(p:ℝ). guard(p≠0,0)"),
        ("λ(p:ℝ).guard(0≤p∧p≤1,addD(scaleD(p,δ(true)),scaleD(1-p,δ(false))))", "λ(p:ℝ). guard(0≤p∧p≤1,p·δ(true)[x]+(-p+1)·δ(false)[x])",
         "λ(p:ℝ). guard(0≤p∧p≤1,p)", "λ(p:ℝ). guard(0≤p∧p≤1,0)"),
        ("λ(l:ℝ).weightD(λ(t:ℝ).[0≤t]*exp(-t/l)/l,lebesgueD())", "λ(l:{l:ℝ | 0<l}). ([0≤x]·(l⁻¹·exp(-x·l⁻¹)))·λ[x]",
         "λ(l:{l:ℝ | 0<l}). l", "λ(l:{l:ℝ | 0<l}). 0"),
        ("λ(l:ℝ).weightD(λ(t:ℝ).[0≤t]*exp(-l*t),lebesgueD())", "λ(l:{l:ℝ | 0<l}). ([0≤x]·(l·exp(-l·x)))·λ[x]",
         "λ(l:{l:ℝ | 0<l}). l⁻¹", "λ(l:{l:ℝ | 0<l}). 0"),
    ):
        arguments = re.match(r"(λ\(\w:ℝ\)\.)+", law).group()
        marked = f"{arguments}bindD({law[len(arguments):]},λ(x:{'𝔹' if 'true' in law else 'ℝ'}).δ(δ(x)))"
        for flags, program, answer in (((), law, shown), (("--expectation",), law, mean), (("--markers",), marked, shown), (("--markers", "--error"), marked, error)):
            assert observe("--lean", proof, *flags, program) == answer, observe(*flags, program)
            code = proof.read_text(encoding="utf-8")
            assert not FORBIDDEN.search(code)
            assert ("(valid : " in code) == ("{" in answer)
    three = "λ(p:ℝ).λ(q:ℝ).addD(scaleD(p,δ((1:ℝ))),addD(scaleD(q,δ((2:ℝ))),scaleD(1-p-q,δ((3:ℝ)))))"
    assert observe(three) == "λ(p:{p:ℝ | 0≤p}). λ(q:{q:ℝ | 0≤q∧p+q≤1}). p·δ(1)[x]+q·δ(2)[x]+(-p-q+1)·δ(3)[x]"
    late = "λ(p:ℝ).bindD(weightD(λ(t:ℝ).[0≤t∧t≤p]/p,lebesgueD()),λ(x:ℝ).if 1<x then δ(δ(x)) else δ(zeroD(ℝ)))"
    assert observe("--markers", "--error", late) == "λ(p:ℝ). guard(p≠0,[p<1]+[1≤p]·p⁻¹)"
    # A weight can vanish, or stand on a part that does nothing.
    waiting = "λ(p:ℝ).λ(q:ℝ).bindD(weightD(λ(t:ℝ).[0≤t]*q*exp(-q*t),lebesgueD()),λ(x:ℝ).if p<x then δ(δ(x<q)) else δ(zeroD(𝔹)))"
    assert observe("--markers", "--error", waiting) == "λ(p:ℝ). λ(q:{q:ℝ | 0≤q}). [0<p∧0<q]·(-exp(-p·q)+1)+[q=0]"
    coin = "λ(p:ℝ).bindD(addD(scaleD(p,δ((1:ℝ))),scaleD(1-p,δ((0:ℝ)))),λ(x:ℝ).if x<p+1 then δ(x-p) else zeroD(ℝ))"
    assert observe(coin) == "λ(p:{p:ℝ | p≤1}). [0<p]·(p·δ(-p+1)[x]+(-p+1)·δ(-p)[x])+[-1<p∧p≤0]·δ(-p)[x]"

    # Normal draws are compared in other coordinates.
    later = "weightD(λ(t:ℝ).exp(-(t-1)^2/2)/sqrt(2*π),lebesgueD())"
    for law, density, mean in (
        (f"bindD({normal},λ(x:ℝ).bindD({later},λ(y:ℝ).if x<y then δ(x+y) else zeroD(ℝ)))",
         "(sqrt(π)⁻¹·(1/2)·exp(-1/4·(x-1)^2))·λ[x]", "1"),
        (f"bindD({normal},λ(x:ℝ).bindD({later},λ(y:ℝ).if x<y then δ(y-x) else zeroD(ℝ)))",
         "([0≤x]·((erf(1/2)+1)⁻¹·sqrt(π)⁻¹·exp(-1/4·(x-1)^2)))·λ[x]",
         "(erf(1/2)+1+2·sqrt(π)⁻¹·exp(-1/4))·(erf(1/2)+1)⁻¹"),
        (f"bindD({normal},λ(x:ℝ).bindD({later},λ(y:ℝ).if x<y then δ(x) else δ(y)))",
         "((sqrt(2·π)⁻¹·(-1/2·erf((x-1)·(1/2)·sqrt(2))+1/2)·exp(-1/2·x^2))"
         "+(sqrt(2·π)⁻¹·(-1/2·erf(x·(1/2)·sqrt(2))+1/2)·exp(-1/2·(x-1)^2)))·λ[x]",
         "-1/2·erf(1/2)+1/2-sqrt(π)⁻¹·exp(-1/4)"),
    ):
        assert observe(law) == density, observe(law)
        assert observe("--lean", proof, "--expectation", law) == mean, observe("--expectation", law)
        code = proof.read_text(encoding="utf-8")
        assert "Distribution.Cells.mean" in code and "(.line " in code and not FORBIDDEN.search(code)

    # The partial sums take the places of the draws from ranges.
    for n, density in ((4, "((1/12·x^3+x·(1/2))·erf(x·(1/2))+(1/3·x^3-3·x^2+11·x-15)·erf(-x·(1/2)+3/2)-"),
                       (6, "((1/240·x^5+1/12·x^3+x·(1/4))·erf(x·(1/2))-(1/16·x^5-5/4·x^4")):
        total = "+".join(f"u{i}" for i in range(n))
        law = f"weightD(λ(t:ℝ).exp(-(t-({total}))^2/4),lebesgueD())"
        for i in reversed(range(n)):
            law = f"bindD({unit},λ(u{i}:ℝ).{law})"
        assert observe("--lean", proof, law).startswith(density), observe(law)
        code = proof.read_text(encoding="utf-8")
        assert code.count("(.line ") >= 2*n-1 and not FORBIDDEN.search(code)
        assert observe("--expectation", law) == f"{n//2}"

    # Results that are not a line in any of the draws are solved for one. A
    # result has to be defined everywhere.
    for law, density in (
        (f"bindD({normal},λ(x:ℝ).δ(x^2))", "([0<x]·((sqrt(x)·sqrt(2·π))⁻¹·exp(-x·(1/2))))·λ[x]"),
        (f"bindD({normal},λ(x:ℝ).bindD({normal},λ(y:ℝ).δ(x^2+y^2)))", "([0≤x]·(1/2·exp(-x·(1/2))))·λ[x]"),
        (f"bindD({normal},λ(x:ℝ).bindD({normal},λ(y:ℝ).δ(sqrt(x^2+y^2))))", "([0≤x]·(x·exp(-1/2·x^2)))·λ[x]"),
        (f"bindD({normal},λ(x:ℝ).δ(exp(x)))", "([0<x]·((x·sqrt(2·π))⁻¹·exp(-1/2·log(x)^2)))·λ[x]"),
        (f"bindD({unit},λ(x:ℝ).if x=0 then zeroD(ℝ) else δ(1/x))", "([1≤x]·(x^2)⁻¹)·λ[x]"),
        (f"bindD({unit},λ(x:ℝ).if 0<x then δ(-log(x)) else δ(0:ℝ))", "([0≤x]·exp(-x))·λ[x]"),
        (f"bindD({unit},λ(x:ℝ).if 0<x∧x<1 then δ(log(x/(1-x))) else δ(0:ℝ))", "(((exp(x)+1)^2)⁻¹·exp(x))·λ[x]"),
        (f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).δ((x-y)^2)))", "([0<x∧x≤1]·(-1+sqrt(x)⁻¹))·λ[x]"),
        (f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).if x+y=0 then δ(0:ℝ) else δ(x/(x+y))))",
         "([0≤x∧x<1/2]·(((x-1)^2)⁻¹·(1/2))+[1/2≤x∧x≤1]·((x^2)⁻¹·(1/2)))·λ[x]"),
        (f"bindD({rate},λ(x:ℝ).δ(1/(1+exp(-x))))", "([1/2≤x∧x≤1]·(x^2)⁻¹)·λ[x]"),
        # Here the weight is a multiple of the slope of the result.
        (f"bindD({normal},λ(x:ℝ).δ(erf(x/sqrt(2))))", "([-1≤x∧x≤1]·(1/2))·λ[x]"),
        (f"bindD({normal},λ(x:ℝ).δ(erfc(x/sqrt(2))/2))", "[0≤x∧x≤1]·λ[x]"),
        ("bindD(weightD(λ(t:ℝ).((1+t^2)*π)⁻¹,lebesgueD()),λ(x:ℝ).δ(atan(x)))", "([-1/2·π≤x∧x≤1/2·π]·π⁻¹)·λ[x]"),
        ("bindD(weightD(λ(t:ℝ).[0≤t∧t≤1]*(3*t^2+1)/2,lebesgueD()),λ(x:ℝ).δ(x^3+x))", "([0≤x∧x≤2]·(1/2))·λ[x]"),
        # The result is a line in y, but it is solved for x.
        (f"bindD(weightD(λ(t:ℝ).exp(-t^2),lebesgueD()),λ(x:ℝ).bindD({unit},λ(y:ℝ).δ(erf(x)+y)))",
         "([-1≤x∧x<0]·(x·(1/2)+1/2)+[0≤x∧x<1]·(1/2)+[1≤x∧x≤2]·(-x·(1/2)+1))·λ[x]"),
        (f"bindD(weightD(λ(t:ℝ).exp(-t^2),lebesgueD()),λ(x:ℝ).bindD({unit},λ(y:ℝ).if y<1/3 then δ(erf(x)) else δ(3:ℝ)))",
         "([-1≤x∧x≤1]·(1/6))·λ[x]+(2/3)·δ(3)[x]"),
        ("bindD(weightD(λ(t:ℝ).[-1≤t∧t≤2]*exp(t^2),lebesgueD()),λ(x:ℝ).δ(erfi(x)))",
         "([-erfi(1)≤x∧x≤erfi(2)]·((1/2·erfi(1)+1/2·erfi(2))⁻¹·(1/2)))·λ[x]"),
        # Products with the exponential integral or Bessel functions.
        (f"bindD({rate},λ(x:ℝ).bindD({rate},λ(y:ℝ).bindD({rate},λ(z:ℝ).δ((x+y)*z))))", "([0<x]·(2·besselK(1,2·sqrt(x))·sqrt(x)))·λ[x]"),
        (f"bindD({unit},λ(x:ℝ).bindD({rate},λ(y:ℝ).δ(x*y)))", "([0<x]·E1(x))·λ[x]"),
        # Other integrals that are known over a half-line.
        (f"bindD({normal},λ(x:ℝ).bindD({normal},λ(y:ℝ).δ(x^2-y^2)))",
         "([0<x]·(besselK(0,x·(1/2))·π⁻¹·(1/2))+[x<0]·(besselK(0,-x·(1/2))·π⁻¹·(1/2)))·λ[x]"),
        (f"bindD({rate},λ(v:ℝ).bindD({normal},λ(x:ℝ).if v<0 then δ(0:ℝ) else δ(sqrt(v)*x)))",
         "([x<0]·(sqrt(2)⁻¹·exp(x·sqrt(2)))+[0≤x]·(sqrt(2)⁻¹·exp(-x·sqrt(2))))·λ[x]"),
        (f"bindD({unit},λ(v:ℝ).bindD({normal},λ(x:ℝ).δ(v*x^2)))",
         "([0<x]·(erf(sqrt(2)⁻¹·sqrt(x))+(sqrt(x)·sqrt(π))⁻¹·sqrt(2)·exp(-x·(1/2))-1))·λ[x]"),
        # Products, and selections of one of the draws.
        (f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).δ(x*(1+y)+x*y)))",
         "([0≤x∧x<1]·(1/2·log(3))+[1≤x∧x≤3]·(1/2·log(3)-1/2·log(x)))·λ[x]"),
        (f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).bindD({unit},λ(z:ℝ).δ(y-x*z))))",
         "([-1≤x∧x<0]·(-x·log(-x)+x+1)+[0≤x∧x<1]·(x·log(-x+1)-x-log(-x+1)+1))·λ[x]"),
        (f"bindD({normal},λ(x:ℝ).bindD(weightD(λ(t:ℝ).exp(-(t-x)^2/2),lebesgueD()),λ(y:ℝ).if x<y then δ(y) else δ(x)))",
         "(sqrt(π)⁻¹·(1/4)·exp(-1/4·x^2)·erf(x·(1/2))+sqrt(π)⁻¹·(1/4)·exp(-1/4·x^2)+sqrt(2·π)⁻¹·(1/2)·exp(-1/2·x^2))·λ[x]"),
        ("bindD(weightD(λ(t:ℝ).exp(-(t-1)^2/4),lebesgueD()),λ(x:ℝ).if 2*x≤3 then δ(2*x+1) else δ(2-3*x))",
         "([-5/2≤x∧x≤4]·(sqrt(π)⁻¹·(1/4)·exp(-1/16·(x-3)^2))"
         "+[x<-5/2]·(sqrt(π)⁻¹·(1/4)·exp(-1/16·(x-3)^2)+sqrt(π)⁻¹·(1/6)·exp(-1/36·(x+1)^2)))·λ[x]"),
        ("bindD(weightD(λ(t:ℝ).exp(-abs(t-3)/2)/4,lebesgueD()),λ(x:ℝ).δ([x<3]*exp((x-3)/2)/2+[3≤x]*(1-exp(3-x)/2)))",
         "([0≤x∧x<1/2]+[1/2≤x∧x<1]·(sqrt(-2·x+2)⁻¹·(1/2)))·λ[x]"),
    ):
        assert observe("--lean", proof, law) == density, observe(law)
        code = proof.read_text(encoding="utf-8")
        assert "Distribution.Cells.report" in code and not FORBIDDEN.search(code)
    observe(f"bindD({unit},λ(x:ℝ).δ(1/x))", error="terminal observation")

    # Powers with any exponents, and other functions that logarithms give. A
    # weight can be positive because of a condition in front of it only.
    open_ = "weightD(λ(t:ℝ).[0<t∧t<1],lebesgueD())"
    for law, density, mean in (
        (f"bindD({unit},λ(x:ℝ).if 0≤x then δ(x^(1/3)) else δ(0:ℝ))", "([0≤x∧x≤1]·(3·x^2))·λ[x]", "3/4"),
        (f"bindD({unit},λ(x:ℝ).δ((x-1/2)^3))", "([0<x∧x≤1/8]·(1/3·x^(-2/3))+[-1/8≤x∧x<0]·(1/3·(-x)^(-2/3)))·λ[x]", "0"),
        (f"bindD({unit},λ(x:ℝ).δ((x+1)^5))", "([1≤x∧x≤32]·(1/5·x^(-4/5)))·λ[x]", "21/2"),
        (f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).δ(cbrt(x-y))))", "([-1≤x∧x<0]·(3·x^5+3·x^2)+[0≤x∧x≤1]·(-3·x^5+3·x^2))·λ[x]", None),
        (f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).if 0<x+y then δ((x+y)^(1/3)) else δ(0:ℝ)))",
         "([0≤x∧x<1]·(3·x^5)+[1≤x∧x≤2^(1/3)]·(-3·x^5+6·x^2))·λ[x]", "9/7·2^(1/3)-9/14"),
        (f"bindD({unit},λ(x:ℝ).δ(exp2(x)))", "([1≤x∧x≤2]·(x·log(2))⁻¹)·λ[x]", "log(2)⁻¹"),
        (f"bindD({unit},λ(x:ℝ).if 0<x+1 then δ(log10(x+1)) else δ(0:ℝ))", "([0≤x∧x≤log(10)⁻¹·log(2)]·(10^x·log(10)))·λ[x]",
         "(2·log(2)-1)·log(10)⁻¹"),
        (f"bindD({unit},λ(x:ℝ).δ(sign(x-1/3)*x))", "([-1/3≤x∧x≤0]+[1/3≤x∧x≤1])·λ[x]", "7/18"),
        (f"bindD({normal},λ(x:ℝ).δ(x^3))", "([0<x]·(sqrt(2·π)⁻¹·(1/3)·x^(-2/3)·exp(-1/2·x^(2/3)))"
         "+[x<0]·(sqrt(2·π)⁻¹·(1/3)·(-x)^(-2/3)·exp(-1/2·(-x)^(2/3))))·λ[x]", "0"),
        (f"bindD({unit},λ(x:ℝ).if 0≤x∧x≤1 then scaleD(x,δ(x^2)) else zeroD(ℝ))", "[0≤x∧x≤1]·λ[x]", "1/2"),
        # For some of the parameters there is no mean.
        (f"λ(a:ℝ).guard(0<a,bindD({open_},λ(x:ℝ).if 0<x then δ(x^(-1/a)) else δ(0:ℝ)))",
         "λ(a:ℝ). guard(0<a,([1≤x]·(a·x^(-a-1)))·λ[x])", "λ(a:{a:ℝ | 1<a}). a·(a-1)⁻¹"),
        (f"λ(a:ℝ).guard(0<a,bindD({rate},λ(x:ℝ).if 0<x then δ(x^(1/a)) else δ(0:ℝ)))",
         "λ(a:ℝ). guard(0<a,([0<x]·(a·x^(a-1)·exp(-x^a)))·λ[x])", None),
        ("λ(a:ℝ).weightD(λ(t:ℝ).if 0<t∧t<1 then t^a else 0,lebesgueD())",
         "λ(a:{a:ℝ | -1<a}). ([0<x∧x≤1]·((a+1)·x^a))·λ[x]", "λ(a:{a:ℝ | -1<a}). (a+1)·(a+2)⁻¹"),
    ):
        assert observe("--lean", proof, law) == density, observe(law)
        assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))
        if mean is not None:
            assert observe("--expectation", "--lean", proof, law) == mean, observe("--expectation", law)
            assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))

    # Observed values: a weight is the density of a law at a number. This law can
    # have a draw between numbers that depend on others, and there can be a path
    # of weight zero. Weights can have roots in them, or signs that take a proof.
    seen = "λ(t:ℝ).δ(δ(t))"
    between = (f"bindD(if x≤2*x then if x=2*x then δ(δ(x)) else bindD(weightD(λ(t:ℝ).[x≤t∧t≤2*x]/(2*x-x),lebesgueD()),{seen})"
               " else δ(zeroD(ℝ)),λ(d:Distribution(ℝ)).d)")
    for flags, law, density, mean in (
        ((), f"bindD({unit},λ(x:ℝ).scaleD(densityAtD({between},2/3),δ(x)))", "([1/3≤x∧x≤2/3]·(x⁻¹·log(2)⁻¹))·λ[x]", "(3·log(2))⁻¹"),
        ((), f"bindD({unit},λ(x:ℝ).if 0<x then scaleD(densityAtD(bindD(weightD(λ(t:ℝ).[0≤t]*x*exp(-x*t),lebesgueD()),λ(t:ℝ).δ(2*t+1)),5),δ(x)) else zeroD(ℝ))",
         "([0≤x∧x≤1]·(4·x·(-3·exp(-2)+1)⁻¹·exp(-2·x)))·λ[x]", "(-5·exp(-2)+1)·(-3·exp(-2)+1)⁻¹"),
        ((), f"bindD({unit},λ(x:ℝ).scaleD(densityAtD(weightD(λ(t:ℝ).[t≤x]*2*t,lebesgueD()),1/2),δ(x)))", "([1/2≤x∧x≤1]·2)·λ[x]", "3/4"),
        (("--markers",), f"bindD({normal},λ(x:ℝ).addD(scaleD(0,δ(zeroD(ℝ))),scaleD(densityAtD(bindD({normal},λ(v:ℝ).δ(x+v+3)),6),"
         f"bindD({normal},λ(y:ℝ).δ(δ(x+y))))))", "(sqrt(3·π)⁻¹·exp(-1/3·(x-3/2)^2))·λ[x]", "3/2"),
        ((), "bindD(weightD(λ(t:ℝ).exp(-t^2/(2*sqrt(2)))/sqrt(2*sqrt(2)*π),lebesgueD()),λ(x:ℝ).scaleD(exp(-(x-1)^2/6),δ(x)))",
         "(sqrt(π)⁻¹·sqrt(1/6+sqrt(2)⁻¹·(1/2))·exp((-1/6-sqrt(2)⁻¹·(1/2))·(x-3/7·sqrt(2)+2/7)^2))·λ[x]", "3/7·sqrt(2)-2/7"),
        ((), "scaleD(1/(erf(1)-erf(-1/2)),bindD(weightD(λ(t:ℝ).exp(-t^2/4)/sqrt(4*π),lebesgueD()),λ(x:ℝ).if -1≤x∧x≤2 then δ(x) else zeroD(ℝ)))",
         "([-1≤x∧x≤2]·(((erf(1)+erf(1/2))·sqrt(π))⁻¹·exp(-1/4·x^2)))·λ[x]", "2·(-exp(-1)+exp(-1/4))·((erf(1)+erf(1/2))·sqrt(π))⁻¹"),
    ):
        for kind, shown in ((), density), (("--expectation",), mean):
            assert observe(*flags, *kind, "--lean", proof, law) == shown, observe(*flags, *kind, law)
            assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))

    triple = f"bindD({unit},λ(a:ℝ).bindD({unit},λ(b:ℝ).bindD({unit},λ(c:ℝ).δ(c+a+b))))"
    assert observe(triple) == ("([0≤x∧x≤3]·(1/2·x^2)+[1≤x∧x≤3]·(-3/2·(x-1)^2)"
                               "+[2≤x∧x≤3]·(3/2·(x-2)^2))·λ[x]")
    assert observe("--lean", proof, "--expectation", triple) == "3/2"
    code = proof.read_text(encoding="utf-8")
    for name in ("reported", "conserved", "expected"):
        assert f"#qsym_check_axioms {name}" in code

    # Markers are opt-in. An ordinary nested distribution is returned intact.
    assert observe("δ(δ(3))") == "δ(δ(3))[x]"
    assert observe("δ(0)") == "δ(0)[x]"
    assert observe("--lean", proof, "δ(zeroD(ℕ))") == "δ(Λ(x:ℕ). 0)[x]"
    assert observe("--markers", "δ(zeroD(ℕ))") == "0"
    assert observe("--markers", "δ(δ(3))") == "δ(3)[x]"
    # Nested laws are terminal values, including subprobability measures.
    # --markers decodes exactly one layer, even for deeper Dirac towers.
    layers = "1/5·δ(δ(1/2·δ(3)+1/4·δ(4)+1/4·δ(3)))+1/10·δ(δ(δ(8)))"
    assert observe("--lean", proof, layers) == (
        "2/3·δ(δ(3/4·δ(3)+1/4·δ(4)))[x]+1/3·δ(δ(δ(8)))[x]")
    assert "Distribution.ViewNormalized" in proof.read_text(encoding="utf-8")
    assert observe("--markers", "--nonormalize", "--lean", proof, layers) == (
        "1/5·δ(3/4·δ(3)+1/4·δ(4))[x]+1/10·δ(δ(8))[x]")
    assert observe("--markers", "δ(δ(1·δ(δ(4))))") == "δ(δ(δ(4)))[x]"
    marked_values = "1/8·δ(δ(δ(9)))+1/4·δ(zeroD(Distribution(ℕ)))"
    assert observe("--markers", "--lean", proof, marked_values) == "1/3·δ(δ(9))[x]"
    assert observe("--markers", "--error", marked_values) == "2/3"
    # A checked point can be a first-class function. Proving its outer
    # marker succeeded says nothing about the body at a particular input.
    closure = "δ(δ(λ(t:ℝ).δ(t)))"
    assert observe("--markers", "--lean", proof, closure) == "δ(λ(t:ℝ). δ(t))[x]"
    assert observe("--markers", "--nonormalize", closure) == "δ(λ(t:ℝ). δ(t))[x]"
    assert observe("--markers", "--error", "δ(zeroD(Empty))") == "1"
    assert observe("--markers", "--lean", proof, "δ(zeroD(Empty))") == "0"
    # The closure exists in every case. Its body may be a subprobability
    # law, a defined zero measure, or undefined even at weight zero.
    compact = "δ(λ(t:ℝ).0·δ(1)+1/3·δ(2)+1/6·δ(2))"
    assert observe("--nonormalize", "--lean", proof, compact) == (
        "δ(λ(x:ℝ). Λ(x1:ℕ). 1/2·δ(2)[x1])[x]")
    assert observe("--lean", proof, "δ(λ(t:ℝ).0·δ(2))") == "δ(λ(x:ℝ). Λ(x1:ℕ). 0)[x]"
    assert observe("--lean", proof, "δ(λ(t:ℝ).δ((2:ℝ))+0·δ(1/0))") == (
        "δ(λ(t:ℝ). undefined(Distribution(ℝ)))[x]")
    assert observe("--markers", "--lean", proof, "δ(δ(λ(t:ℝ).1·δ(δ(3))+0·δ(zeroD(ℕ))))") == (
        "δ(λ(x:ℝ). δ(δ(3)))[x]")
    # Even a draw whose value is ignored contributes its mass. The law
    # being returned keeps its own carrier and normalization.
    source = "weightD(λ(u:ℝ).[0≤u∧u≤3],lebesgueD())"
    inner = "weightD(λ(v:ℝ).[1≤v∧v≤2],lebesgueD())"
    constant_law = f"bindD({source},λ(x:ℝ).δ({inner}))"
    value = "δ(Λ(v:ℝ). [1≤v∧v≤2]·λ[v])[x]"
    assert observe("--lean", proof, constant_law) == value
    assert observe("--nonormalize", "--lean", proof, constant_law) == "3·" + value
    observe(f"bindD({source},λ(x:ℝ).δ(δ(x)))", error="terminal observation")
    observe("--markers", "δ(3)", error="markers")
    observe("--error", "δ(δ(3))", error="markers")
    observe("--markers", "--error", "--expectation", "δ(δ(3))", error="expectation")
    marked = "addD(scaleD(1/4,δ(δ(5))),scaleD(1/2,δ(zeroD(ℕ))))"
    assert observe("--markers", marked) == "1/3·δ(5)[x]"
    assert observe("--markers", "--error", marked) == "2/3"
    assert observe("--markers", "--nonormalize", "--error", marked) == "1/2"
    assert observe("--markers", "--expectation", marked) == "5"
    assert observe("--markers", "--nonormalize", "--expectation", "--lean", proof, marked) == "5/4"
    assert "Distribution.RawIntegral " in proof.read_text(encoding="utf-8")
    # Statistics can succeed without a finite law. Only genuine markers
    # allow a mass deficit to be read as a probability of failure.
    marked_series = "addD(δ(zeroD(ℕ)),sumD(λ(i:ℕ).scaleD((1/2)^i,δ(δ(i)))))"
    assert observe("--markers", "--error", marked_series) == "1/3"
    assert observe("--markers", "--expectation", "--lean", proof, marked_series) == "1"
    code = proof.read_text(encoding="utf-8")
    assert "#qsym_check_axioms reportedError" in code and "#qsym_check_axioms expected" in code
    for invalid in ("δ(scaleD(1/2,δ(true)))",
                    "δ(addD(scaleD(1/2,δ(false)),scaleD(1/2,δ(true))))",
                    "sumD(λ(i:ℕ).scaleD((1/2)^i,δ(scaleD(1/2,δ(i)))))"):
        observe("--markers", "--error", "--lean", proof, invalid, error="markers")
        observe("--markers", "--nonormalize", "--expectation", invalid, error="markers")
        assert proof.read_text(encoding="utf-8") == code
    # On a continuous mixture, applications of the terminal score at
    # fixed points are real coefficients. The off-support arm must still
    # be accounted for, as must a marker for a failed draw.
    mixture = (f"bindD({unit},λ(x:ℝ).if 0≤x∧x≤1 then "
               "addD(scaleD(x^2,δ((3:ℕ))),scaleD(1-x^2,δ((2:ℕ)))) else δ((7:ℕ)))")
    assert observe("--lean", proof, mixture) == "2/3·δ(2)[x]+1/3·δ(3)[x]"
    assert "Cylinder.prune" in proof.read_text(encoding="utf-8")
    assert observe("--expectation", mixture) == "7/3"
    marked_mix = (f"bindD({unit},λ(x:ℝ).if 0≤x∧x≤1 then "
                  "addD(scaleD(x^2,δ(δ((3:ℝ)))),scaleD(1-x^2,δ(zeroD(ℝ)))) else δ(δ((7:ℝ))))")
    assert observe("--lean", proof, "--markers", marked_mix) == "1/3·δ(3)[x]"
    assert observe("--markers", "--error", marked_mix) == "2/3"
    assert observe("--markers", "--expectation", marked_mix) == "3"
    successful_mix = f"bindD({marked_mix},λ(d:Distribution(ℝ)).d)"
    assert observe("--lean", proof, "--nonormalize", successful_mix) == "1/3·δ(3)[x]"
    # A score applied to the integration variable is not a constant.
    varying = f"bindD({unit},λ(x:ℝ).if 0≤x∧x≤1 then δ(x*x) else δ((7:ℝ)))"
    assert observe(varying) == "([0<x∧x≤1]·(sqrt(x)⁻¹·(1/2)))·λ[x]"

    # The final score need only be total on reals. Its integral on
    # an arbitrary distribution in the outer carrier can be partial.
    flat = ("bindD((μ₀(k:𝔹→Distribution(Distribution(ℝ))).λ(b:𝔹)."
            "if b then 1/3·δ(zeroD(ℝ))+2/3·δ(δ((8:ℝ))) else "
            "3/4·(1/2·(1/2·k(false)+1/2·k(true))+1/2·δ(δ((3:ℝ)))))(false),"
            "λ(d:Distribution(ℝ)).d)")
    assert observe(flat) == "3/4·δ(3)[x]+1/4·δ(8)[x]"
    assert observe("--nonormalize", flat) == "6/13·δ(3)[x]+2/13·δ(8)[x]"
    for flags, value in (([], "17/4"), (["--nonormalize"], "34/13")):
        assert observe("--lean", proof, *flags, "--expectation", flat) == value
        code = proof.read_text(encoding="utf-8")
        assert "Reported.flat_" in code and "#qsym_check_axioms expected" in code
    gap = "scaleD(2-sqrt(3),δ((7:ℝ)))"
    assert observe("--lean", proof, "--expectation", gap) == "7"
    assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))
    assert observe(gap) == "δ(7)[x]"
    observe("scaleD(1-sqrt(3),δ(2))", error="terminal observation")
    assert observe("--lean", proof, "δ(sqrt(2))") == "δ(sqrt(2))[x]"
    assert "#qsym_check_axioms reported" in proof.read_text(encoding="utf-8")

    # The rounds of a loop move its state by normal draws, and so does the loop.
    draw = "weightD(λ(t:ℝ).exp(-(t-{0})^2/4)/sqrt(4*π),lebesgueD())"
    down = "λ(n:ℕ).(μ₀(k:(ℕ×ℝ)→Distribution(ℝ)).λ(s:ℕ×ℝ).if get(s,0)=0 then {0} else {1})(n,1)"
    up = "λ(n:ℕ).(μ(k:(ℤ×ℝ)→Distribution(ℝ)).λ(s:ℤ×ℝ).if get(s,0)<n then {1} else {0})(0:ℤ,0:ℝ)"
    for law, density, mean in (
        (down.format("δ(get(s,1))", f"bindD({draw.format('(2*get(s,1)+1)')},λ(y:ℝ).k(get(s,0) sub 1,y))"),
         "if n=0 then δ(1)[x] else (sqrt(π·(4/3·4^n-4/3))⁻¹·exp(-(x-(2^(n+1)-1))^2/(4/3·4^n-4/3)))·λ[x]", "2^(n+1)-1"),
        # Two draws in a round, where the second one reads the first, and one at the end.
        (up.format(draw.format("(get(s,1)+3)"), f"bindD({draw.format('1')},λ(y:ℝ).bindD({draw.format('y')},λ(z:ℝ).k(get(s,0)+1,get(s,1)+z/2)))"),
         "(sqrt(π·(2·n+4))⁻¹·exp(-(x-(1/2·n+3))^2/(2·n+4)))·λ[x]", "1/2·n+3"),
    ):
        assert observe("--lean", proof, law) == "λ(n:ℕ). " + density, observe(law)
        assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))
        assert observe("--lean", proof, "--expectation", law) == "λ(n:ℕ). " + mean, observe("--expectation", law)
        assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))

    # A point-valued recursive kernel should specialize at a literal
    # before simplifying the unrestricted scalar recurrence. The
    # intermediate lambdas also exercise guards on partial arguments.
    def recurrence(limit, left, right):
        return ("(μ₀(f:ℕ→Distribution(ℕ)).λ(n:ℕ)."
                f"if n≤{limit} then δ(n) else "
                "bindD((λ(i:ℕ).f(i))(n sub 1),λ(a:ℕ)."
                "bindD((λ(j:ℕ).f(j))(n sub 2),λ(b:ℕ)."
                f"δ({left}*a+{right}*b))))")
    for bound, u, v, end in ((1, 1, 1, 1000), (2, 1, 1, 1000), (1, 2, 1, 160), (1, 1, 2, 160)):
        prev, cur = bound - 1, bound
        for _ in range(bound, end):
            prev, cur = cur, u * cur + v * prev
        assert observe("--lean", proof, recurrence(bound, u, v) + f"({end})") == f"δ({cur})[x]"
        assert "#qsym_check_axioms reported" in proof.read_text(encoding="utf-8")
    observe(recurrence(1, 1, 1) + "(0 sub 1)", error="terminal observation")

    # A checked subtraction can project to a partial scalar operation only
    # when the rejection guard is its domain. Keep a stricter guard live.
    def checked_bind(term, name, body):
        return (f"bindD({term},λ(m:Distribution(ℕ)).if massD(m)=0 "
                f"then δ(zeroD(ℕ)) else bindD(m,λ({name}:ℕ).{body}))")

    def checked_call(offset, lower):
        step = f"(if {lower}≤n then δ(δ(n sub {offset})) else δ(zeroD(ℕ)))"
        return checked_bind(step, "i", "f(i)")

    def checked_recurrence(end, lower):
        right = checked_bind(checked_call(2, lower), "b", "δ(δ(a+b))")
        body = checked_bind(checked_call(1, 1), "a", right)
        return ("(μ₀(f:ℕ→Distribution(Distribution(ℕ))).λ(n:ℕ)."
                f"if n≤1 then δ(δ(n)) else {body})({end})")

    prev, cur = 0, 1
    for _ in range(160):
        prev, cur = cur, prev + cur
    assert observe("--markers", "--lean", proof, checked_recurrence(160, 2)) == f"δ({prev})[x]"
    assert "Recursion.function_checked_at" in proof.read_text(encoding="utf-8")
    assert observe("--markers", "--error", checked_recurrence(3, 3)) == "1"
    assert observe("--markers", checked_recurrence(0, 3)) == "δ(0)[x]"

    # The choice of each draw stands in the source of a map, and the sum adds
    # draws whose number is random.
    idle = f"bindD({unit},λ(u:ℝ).addD(scaleD(2/3,δ(0*u)),scaleD(1/3,δ(u))))"
    three = f"bindD({idle},λ(x:ℝ).bindD({idle},λ(y:ℝ).bindD({idle},λ(z:ℝ).δ(x+y+z))))"
    assert observe("--lean", proof, "--expectation", three) == "1/2"
    code = proof.read_text(encoding="utf-8")
    assert "Draws.component" in code and not FORBIDDEN.search(code)
    assert observe(three).startswith("8/27·δ(0)[x]+(4/9·[0≤x∧x≤1]+")

    # Reports that contain the report of a part take its terms: a law with
    # a factor, a row with one entry, and a law that is returned.
    pair = f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).δ(x+y)))"
    marked = f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).δ(δ(x+y))))"
    returned = f"δ(δ(addD(scaleD(1/3,{marked}),scaleD(2/3,δ(δ((7:ℝ)))))))"
    density = "([0≤x∧x≤2]·x+[1≤x∧x≤2]·(-2·(x-1)))·λ[x]"
    for flags, source, law in (
            ((), f"scaleD(1/3,{pair})", "([0≤x∧x<1]·x+[1≤x∧x≤2]·(-x+2))·λ[x]"),
            ((), f"scaleD(1/3,{unit})", "[0≤x∧x≤1]·λ[x]"),
            ((), f"bindD({pair},λ(x:ℝ).δ(((x,):ℝ^1)))", "([0≤x∧x<1]·x+[1≤x∧x≤2]·(-x+2))·λ[x]"),
            (("--markers", "--nested"), returned, f"δ(Λ(x:ℝ). 1/3·{density}+2/3·δ(7)[x])[x]")):
        assert observe(*flags, "--lean", proof, source) == law
        assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))
    # A returned law can have normal parts beside points and uniform draws.
    for source, law in (
            (f"addD(scaleD(1/3,bindD({prior},λ(x:ℝ).bindD({drift},λ(y:ℝ).δ(δ(x+y))))),scaleD(2/3,δ(δ((7:ℝ)))))",
             "1/3·(sqrt(22·π)⁻¹·exp(-1/22·(x-2)^2))·λ[x]+2/3·δ(7)[x]"),
            (f"addD(scaleD(1/3,bindD({prior},λ(x:ℝ).δ(δ(1-x)))),scaleD(2/3,bindD({unit},λ(x:ℝ).δ(δ(x)))))",
             "1/3·(sqrt(4·π)⁻¹·exp(-1/4·x^2))·λ[x]+2/3·[0≤x∧x≤1]·λ[x]"),
            (f"bindD({prior},λ(x:ℝ).scaleD(exp(-x^2),δ(δ(1-x))))",
             "(1/2·sqrt(π)⁻¹·exp(-1/5)·exp(-5/4·(x-4/5)^2))·λ[x]")):
        assert observe("--markers", "--nested", "--lean", proof, f"δ(δ({source}))") == f"δ(Λ(x:ℝ). {law})[x]"
        assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))
    # An interval with two inverse branches. Both images contribute
    # between -2 and 0, but only the second one contributes above 0.
    # Check the composite polynomial, rather than a particular syntax for
    # a sum of squares. A mixed term need not be a centered product.
    def two_normals(body):
        return f"bindD({normal},λ(x:ℝ).bindD({normal},λ(y:ℝ).δ({body})))"

    assert observe("--lean", proof, two_normals("(x+y)^2+(x-y)^2")) == (
        "([0≤x]·(1/4·exp(-x·(1/4))))·λ[x]")
    assert "Distribution.Cells.report" in proof.read_text()
    for law, density, theorem in (
        (two_normals("x*y"), "(if x≠0 then besselK(0,abs(x))/π else 0)·λ[x]", "normals"),
        (two_normals("x*(x+y)"),
         "(if x≠0 then exp(x)·besselK(0,sqrt(2)·abs(x))/π else 0)·λ[x]", "normals"),
        (f"bindD({unit},λ(x:ℝ).bindD({normal},λ(y:ℝ).δ((2*x-1)*y+3)))",
         "(if x≠3 then E1((x-3)^2/2)/sqrt(8·π) else 0)·λ[x]", "scaled"),
    ):
        assert observe("--lean", proof, law) == density
        code = proof.read_text()
        assert "PairTransport." + theorem in code and not FORBIDDEN.search(code)
    for other in ("(x+y)^2+x^2", "x^2+x*y+y^2", "(x+2)*(y+3)"):
        observe(two_normals(other), error="terminal observation")

    # Both exponential arguments must depend on disjoint coordinates.
    exps = f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).δ(exp(2*x)+exp(1-3*y))))"
    assert observe("--lean", proof, exps).endswith("/6/x else 0)·λ[x]")
    assert "LogConvolution.axis" in proof.read_text()
    observe(exps.replace("1-3*y", "x+y"), error="terminal observation")

    folded_cubic = "bindD(weightD(λ(x:ℝ).[0≤x∧x≤2]*(1/2),lebesgueD()),λ(x:ℝ).δ(x^3-3*x))"
    assert observe("--lean", proof, folded_cubic) == (
        "(1/2·(if -2<x∧x<0 then 1/(3-12·sin(asin(1/2·x)/3)^2) else 0)"
        "+1/2·(if -2<x∧x<2 then 1/(12·cos(acos(1/2·x)/3)^2-3) else 0))·λ[x]")
    code = proof.read_text(encoding="utf-8")
    assert "ImageDensity.Chart.join" in code and not FORBIDDEN.search(code)

    # The entries of a row that a loop writes, each of them a sum of draws.
    row, size, at = "(ℕ×(ℕ→ℝ))", "get(get(s,1),0)", "floorN((get(s,0):ℝ))"
    store = (f"k(((get(s,0)+1,({size},λ(j:ℕ).guard(j<{size},if j={at} then u+v "
             f"else get(get(s,1),1)(j)))):(ℤ×{row})))")
    rows = (f"λ(n:ℕ).(μ₀(k:(ℤ×{row})→Distribution(Distribution({row}))).λ(s:(ℤ×{row}))."
            f"if get(s,0)<((n:ℕ):ℤ) then bindD({unit},λ(u:ℝ).bindD({unit},λ(v:ℝ)."
            f"if {at}<{size} then {store} else δ(zeroD({row})))) else δ(δ(get(s,1))))"
            "((((0:ℕ):ℤ),(n,λ(j:ℕ).guard(j<n,(0:ℝ)))))")
    assert observe("--markers", "--lean", proof, rows) == (
        "λ(n:ℕ). ∏(i<n). (([0≤x[i]∧x[i]<1]·x[i]+[1≤x[i]∧x[i]≤2]·(-x[i]+2))·λ[x[i]])")
    code = proof.read_text(encoding="utf-8")
    assert "Rows.Fills.loop" in code and "Returns.marked_image_normalized" in code and not FORBIDDEN.search(code)
    assert observe("--markers", "--lean", proof, "--expectation", rows) == "λ(n:ℕ). [1 for i in 0..n]"
    code = proof.read_text(encoding="utf-8")
    claim = code.split("theorem expected ", 1)[1].split(" :=\n", 1)[0]
    assert "Distribution.Rows.place" in claim and not FORBIDDEN.search(code)
    # A function that writes an entry behind the row that it returned for the
    # number below. The probabilities depend on the place. A row without draws.
    bits = "(ℕ×(ℕ→𝔹))"
    longer = (f"δ((get(r,0)+1,λ(i:ℕ).guard(i<get(r,0)+1,if i<get(r,0) then get(r,1)(i) else {{}})))")
    headed = (f"λ(n:ℕ).(μ₀(k:ℕ→Distribution({bits})).λ(m:ℕ).if m=0 then δ(((0:ℕ),λ(i:ℕ).undefined(𝔹))) else "
              f"bindD(k(m sub 1),λ(r:{bits}).addD(scaleD((1/3:ℝ)^m,{longer.format('true')}),"
              f"scaleD(1-(1/3:ℝ)^m,{longer.format('false')}))))(2*n)")
    short = ("addD(scaleD(1/5,δ(((0:ℕ),λ(i:ℕ).undefined(ℕ)))),scaleD(4/5,addD("
             "scaleD(5/8,δ(((2:ℕ),λ(i:ℕ).guard(i<2,1)))),scaleD(3/8,δ(((2:ℕ),λ(i:ℕ).guard(i≤1,3*i)))))))")
    shared = "λ(n:ℕ).bindD(addD(scaleD(1/3,δ((1:ℤ))),scaleD(2/3,δ((4:ℤ)))),λ(k:ℤ).δ((n,λ(i:ℕ).guard(i<n,k))))"
    for flags, source, shown in (
            ((), headed, "λ(n:ℕ). ∏(i<2·n). ((-1/3·(1/3:ℝ)^i+1)·δ(0)[x[i]]+(1/3·(1/3:ℝ)^i)·δ(1)[x[i]])"),
            (("--expectation",), headed, "λ(n:ℕ). [1/3·(1/3:ℝ)^i for i in 0..2·n]"),
            (("--nonormalize",), "λ(n:ℕ).δ((n,λ(i:ℕ).guard(i<n,2*i+1)))", "λ(n:ℕ). δ([2·i+1 for i in 0..n])[x]"),
            # One of finitely many rows: of different lengths, or with one value everywhere.
            ((), short, "1/5·δ()[x]+3/10·δ(0,3)[x]+1/2·δ(1,1)[x]"),
            ((), shared, "λ(n:ℕ). 1/3·δ([1 for i in 0..n])[x]+2/3·δ([4 for i in 0..n])[x]"),
            (("--expectation",), shared, "λ(n:ℕ). [3 for i in 0..n]"),
            (("--nonormalize", "--expectation"), shared, "λ(n:ℕ). [3 for i in 0..n]")):
        assert observe(*flags, "--lean", proof, source) == shown, observe(*flags, source)
        assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))

    # Rows and numbers that are independent have the product of their laws. One
    # loop can fill several rows. What is not returned is left out.
    whole = "(ℕ×(ℕ→ℤ))"
    state = f"ℕ×{row}×{whole}"
    write = lambda value, old: f"(n,λ(i:ℕ).guard(i<n,if i=get(s,0) then {value} else get({old},1)(i)))"
    rounds = lambda type, result: (
        f"(μ₀(k:{state}→Distribution({type})).λ(s:{state}).if get(s,0)<n then "
        f"bindD(addD(scaleD(1/3,δ((1:ℤ))),scaleD(2/3,δ((0:ℤ)))),λ(b:ℤ).bindD({unit},λ(u:ℝ)."
        f"k((get(s,0)+1,{write('i+2*u', 'get(s,1)')},{write('b', 'get(s,2)')})))) else δ({result}))"
        "((0,(n,λ(i:ℕ).undefined(ℝ)),(n,λ(i:ℕ).undefined(ℤ))))")
    pair = "λ(n:ℕ)." + rounds(f"{row}×{whole}", "(get(s,1),get(s,2))")
    alone = "λ(n:ℕ)." + rounds(whole, "get(s,2)")
    beside = f"λ(n:ℕ).bindD({rounds(row, 'get(s,1)')},λ(r:{row}).bindD({unit},λ(p:ℝ).δ((r,p))))"
    # The rows can be behind numbers that are the same in all results, and
    # there can be a program behind a loop that does not draw anything.
    counted = "λ(n:ℕ)." + rounds(f"ℕ×({row}×{whole})", "(get(s,0),(get(s,1),get(s,2)))")
    behind = f"λ(n:ℕ).bindD({rounds(row, 'get(s,1)')},λ(r:{row}).δ(r))"
    marked = (f"λ(n:ℕ).bindD({rounds(f'Distribution({row})', 'δ(get(s,1))')},λ(d:Distribution({row}))."
              f"if massD(d)=0 then δ(zeroD({row})) else bindD(d,λ(r:{row}).δ(δ(r))))")
    for flags, source, shown in (
            (("--expectation",), counted, "λ(n:ℕ). ([i+1 for i in 0..n],[1/3 for i in 0..n])"),
            ((), behind, "λ(n:ℕ). ∏(i<n). (([i≤x[i]∧x[i]≤i+2]·(1/2))·λ[x[i]])"),
            (("--expectation",), behind, "λ(n:ℕ). [i+1 for i in 0..n]"),
            (("--markers",), marked, "λ(n:ℕ). ∏(i<n). (([i≤x[i]∧x[i]≤i+2]·(1/2))·λ[x[i]])"),
            ((), pair, "λ(n:ℕ). ∏(i<n). ((([i≤get(x,0)[i]∧get(x,0)[i]≤i+2]·(1/2))·λ[get(x,0)[i]])"
                       "·(2/3·δ(0)[get(x,1)[i]]+1/3·δ(1)[get(x,1)[i]]))"),
            (("--expectation",), pair, "λ(n:ℕ). ([i+1 for i in 0..n],[1/3 for i in 0..n])"),
            ((), alone, "λ(n:ℕ). ∏(i<n). (2/3·δ(0)[x[i]]+1/3·δ(1)[x[i]])"),
            ((), beside, "λ(n:ℕ). (∏(i<n). (([i≤get(x,0)[i]∧get(x,0)[i]≤i+2]·(1/2))·λ[get(x,0)[i]]))"
                         "·([0≤get(x,1)∧get(x,1)≤1]·λ[get(x,1)])"),
            (("--nonormalize", "--expectation"), beside, "λ(n:ℕ). ([i+1 for i in 0..n],1/2)")):
        assert observe(*flags, "--lean", proof, source) == shown, observe(*flags, source)
        assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))

    # Loops that read a row that was drawn: finitely many states, a walk above
    # a barrier, a word, numbers, joined rows, and a row that gets shorter.
    chance = lambda n: (f"(μ₀(k:ℕ→Distribution({bits})).λ(m:ℕ).if m=0 then δ(((0:ℕ),λ(i:ℕ).undefined(𝔹))) else "
                        f"bindD(k(m sub 1),λ(r:{bits}).addD(scaleD(1/3,{longer.format('true')}),"
                        f"scaleD(2/3,{longer.format('false')}))))({n})")
    drawn = lambda rest: f"λ(n:ℕ).bindD({chance('n')},λ(q:{bits}).{rest})"
    joined = lambda rest: (f"λ(n:ℕ).λ(m:ℕ).bindD({chance('n')},λ(x:{bits}).bindD({chance('m')},λ(y:{bits})."
                           "bindD(δ((get(x,0)+get(y,0),λ(i:ℕ).guard(i<get(x,0)+get(y,0),if i<get(x,0) then "
                           f"get(x,1)(i) else get(y,1)(i sub get(x,0))))),λ(q:{bits}).{rest})))")
    rounds = lambda type, yes, no, last: (
        f"(μ(k:ℕ×ℤ→Distribution(Distribution({type}))).λ(s:ℕ×ℤ).if get(s,0)<get(q,0) then "
        f"if get(q,1)(get(s,0)) then {yes} else {no} else δ(δ({last})))(((0:ℕ),(0:ℤ)))")
    go = lambda value: f"k((get(s,0)+1,{value}))"
    twice = rounds("𝔹", f"if get(s,1)=1 then δ(δ(true)) else {go('(1:ℤ)')}", go("(0:ℤ)"), "false")
    above = rounds("𝔹", go("get(s,1)+1"), f"if get(s,1)=0 then δ(δ(false)) else {go('get(s,1)-1')}", "true")
    count = rounds("ℤ", go("get(s,1)+1"), go("get(s,1)"), "get(s,1)")
    word = ("(μ(k:ℕ→Distribution(Distribution(𝔹))).λ(s:ℕ).if s+3≤get(q,0) then if get(q,1)(s)∧¬get(q,1)(s+1)∧"
            "get(q,1)(s+2) then δ(δ(true)) else k(s+1) else δ(δ(false)))((0:ℕ))")
    rest = (f"(μ(k:{bits}→Distribution(Distribution(𝔹))).λ(s:{bits}).if get(s,0)=0 then δ(δ(false)) else "
            "if get(s,1)(0) then δ(δ(true)) else k((get(s,0) sub 1,λ(i:ℕ).guard(i<get(s,0) sub 1,get(s,1)(i+1)))))(q)")
    truth = lambda mean: f"(1-{mean})·δ(0)[x]+{mean}·δ(1)[x]"
    states = lambda n: f"get(((2,1,0),(2,0,1),(0,0,3))^{n}@(0,0,1),0)/3^{n}"
    for source, law, average in (
            (drawn(twice), truth(states("n")), states("n")),
            (drawn(above).replace("1/3", "1/2").replace("2/3", "1/2"), truth("choose(n,divN(n,2))/2^n"), "choose(n,divN(n,2))/2^n"),
            (drawn(word), truth("get(((2,1,0,0),(0,1,2,0),(2,0,0,1),(0,0,0,3))^n@(0,0,0,1),0)/3^n"),
             "get(((2,1,0,0),(0,1,2,0),(2,0,0,1),(0,0,0,3))^n@(0,0,0,1),0)/3^n"),
            (drawn(rest), truth("get(((2,1),(0,3))^n@(0,1),0)/3^n"), "get(((2,1),(0,3))^n@(0,1),0)/3^n"),
            (drawn(count), "∑(k:ℕ). [k≤n]·choose(n,k)·(1/3)^k·(2/3)^(n-k)·δ(k)[x]", "1/3·n"),
            (joined(count), "∑(k:ℕ). [k≤n+m]·choose(n+m,k)·(1/3)^k·(2/3)^(n+m-k)·δ(k)[x]", "1/3·(n+m)"),
            (joined("δ(δ(q))"), "∏(i<n+m). (2/3·δ(0)[x[i]]+1/3·δ(1)[x[i]])", "[1/3 for i in 0..n+m]"),
            # The loop can be over, or do nothing that matters.
            (drawn("δ(δ(true))"), "δ(1)[x]", "1"),
            (drawn("δ(δ((-1/3:ℝ)))"), "δ(-1/3)[x]", "-1/3")):
        parameters = "λ(n:ℕ). λ(m:ℕ). " if "λ(m:ℕ).bindD" in source else "λ(n:ℕ). "
        for flags, shown in (((), law), (("--nonormalize",), law), (("--expectation",), average)):
            assert observe("--markers", *flags, "--lean", proof, source) == parameters + shown, observe("--markers", *flags, source)
            assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))

    # A row with a literal length is not written out if it is long, or if its
    # law is a product.
    fixed = lambda length, rest: f"bindD({chance(length)},λ(q:{bits}).{rest})"
    for source, law, average in (
            (fixed("1000", count), "∑(k:ℕ). [k≤1000]·choose(1000,k)·(1/3)^k·(2/3)^(1000-k)·δ(k)[x]", "1000/3"),
            (fixed("30", twice), "13397386067968/205891132094649·δ(0)[x]+192493746026681/205891132094649·δ(1)[x]",
             "192493746026681/205891132094649"),
            (fixed("5", "δ(δ(q))"), "∏(i<5). (2/3·δ(0)[x[i]]+1/3·δ(1)[x[i]])", "[1/3 for i in 0..5]")):
        for flags, shown in (((), law), (("--expectation",), average)):
            assert observe("--markers", *flags, "--lean", proof, source) == shown, observe("--markers", *flags, source)
            code = proof.read_text(encoding="utf-8")
            assert len(code) < 200000 and not FORBIDDEN.search(code)

    # The largest or the smallest one of several numbers that are drawn: the
    # loop goes down or up, or the rounds are written out. The first number can
    # have another law or be a constant.
    larger, smaller = "if {0}<y then y else {0}", "if {0}<y then {0} else y"
    normal = lambda m, v: f"weightD(λ(t:ℝ).exp(-(t-{m})^2/(2*{v}))/sqrt(2*π*{v}),lebesgueD())"
    broad = "weightD(λ(t:ℝ).[(-3)≤t∧t≤5]/8,lebesgueD())"
    falling = lambda draw, rule, start, n: (
        "(μ₀(k:ℕ×ℝ→Distribution(ℝ)).λ(s:ℕ×ℝ).if get(s,0)=0 then δ(get(s,1)) else "
        f"bindD({draw},λ(y:ℝ).k((get(s,0) sub 1,{rule.format('get(s,1)')}))))(({n},{start}))")
    rising = lambda draw, rule, start, n: (
        f"(μ₀(k:ℤ×ℝ→Distribution(Distribution(ℝ))).λ(s:ℤ×ℝ).if get(s,0)<{n} then "
        f"bindD({draw},λ(y:ℝ).k((get(s,0)+1,{rule.format('get(s,1)')}))) else δ(δ(get(s,1))))(((0:ℤ),{start}))")
    begin = lambda draw, rest: f"bindD({draw},λ(z:ℝ).{rest})"
    once = lambda draw, start, rest: f"bindD({draw},λ(y:ℝ).bindD(if {start}<y then δ(y) else δ({start}),λ(z:ℝ).{rest}))"
    for flags, source, law, average in (
            ((), begin(broad, falling(broad, larger, "z", "37")), "([-3≤x∧x≤5]·(19/4·(x·(1/8)+3/8)^37))·λ[x]", "187/39"),
            (("--markers",), "λ(n:ℕ)." + begin(unit, rising(unit, smaller, "z", "n")),
             "λ(n:ℕ). ([0≤x∧x≤1]·((n+1)·(-x+1)^n))·λ[x]", "λ(n:ℕ). 1/(n+2)"),
            ((), begin(normal("(-1)", "2"), falling(normal("(-1)", "2"), larger, "z", "2")),
             "(3·sqrt(4·π)⁻¹·(1/2·erf((x+1)·(1/4)·sqrt(4))+1/2)^2·exp(-1/4·(x+1)^2))·λ[x]", "-1+3/2·sqrt(2·π⁻¹)"),
            # A constant can be left with a chance.
            ((), "λ(n:ℕ)." + falling(unit, larger, "(0:ℝ)", "n"), "λ(n:ℕ). ([0≤x∧x≤1]·(n·x^(n-1)))·λ[x]+[n=0]·δ(0)[x]", "λ(n:ℕ). 1-1/(n+1)"),
            (("--markers",), rising(unit, larger, "(1/2:ℝ)", "3"), "([1/2<x∧x≤1]·(3·x^2))·λ[x]+1/8·δ(1/2)[x]", "49/64"),
            (("--markers",), "λ(n:ℕ)." + rising(broad, smaller, "(1:ℝ)", "n"),
             "λ(n:ℕ). ([-3≤x∧x<1]·(n/8·(-x·(1/8)+5/8)^(n-1)))·λ[x]+(1/2)^n·δ(1)[x]", "λ(n:ℕ). -3+8/(n+1)·(1-(1/2)^(n+1))"),
            ((), falling(unit, larger, "(3:ℝ)", "7"), "δ(3)[x]", "3"),
            # Rounds that are written out.
            ((), once(unit, "(0:ℝ)", once(unit, "z", once(unit, "z", "δ(z)"))), "([0≤x∧x≤1]·(3·x^2))·λ[x]", "3/4"),
            ((), begin(normal("0", "1"), falling(normal("1", "2"), larger, "z", "20")),
             "((sqrt(2·π)⁻¹·(1/2·erf((x-1)·(1/4)·sqrt(4))+1/2)^20·exp(-1/2·x^2))+(20·sqrt(4·π)⁻¹·(1/2·erf((x-1)·(1/4)·sqrt(4))+1/2)^19"
             "·(1/2·erf(x·(1/2)·sqrt(2))+1/2)·exp(-1/4·(x-1)^2)))·λ[x]", None)):
        for extra in ((), ("--nonormalize",)):
            assert observe(*flags, *extra, "--lean", proof, source) == law, observe(*flags, *extra, source)
            assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))
        if average is not None:
            assert observe(*flags, "--expectation", "--lean", proof, source) == average, observe(*flags, "--expectation", source)
            assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))
    # Where something is lost it is not the smallest number.
    assert observe(f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).if x<y then δ(x) else zeroD(ℝ)))") == "([0≤x∧x≤1]·(-2·x+2))·λ[x]"
    assert observe("--nonormalize", f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).if x<y then δ(x) else zeroD(ℝ)))") == "([0≤x∧x≤1]·(-x+1))·λ[x]"
    assert observe("--nonormalize", f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).if x<y then δ(x) else δ(y)))") == "([0≤x∧x≤1]·(2·(-x+1)))·λ[x]"

    # Loops with finitely many states. A number that is kept is on one side of a
    # third, and parts of a state can change with the number of the round. Rounds
    # can return a result or fail, and other programs can go on with a result.
    looped = lambda state, result, body, first: f"(μ₀(k:{state}→Distribution({result})).λ(s:{state}).{body})({first})"
    drawing = lambda x, rest: f"bindD({unit},λ({x}:ℝ).{rest})"
    coin = lambda yes, no: f"bindD(addD(scaleD(1/3,δ(true)),scaleD(2/3,δ(false))),λ(b:𝔹).if b then {yes} else {no})"
    flipping = lambda result, value: drawing("x", looped("ℕ×𝔹×ℝ", result, f"if get(s,0)=0 then δ({value}) else if get(s,2)<1/3 then " +
        drawing("y", "k((get(s,0) sub 1,¬get(s,1),y))") + " else k((get(s,0) sub 1,get(s,1),get(s,2)))", "(12,false,x)"))
    third = lambda result, value, last: looped("ℕ×ℕ", result, "if get(s,0)<20 then " +
        coin(f"if get(s,1)=2 then {value} else k((get(s,0)+1,get(s,1)+1))", "k((get(s,0)+1,0))") + f" else {last}", "(0,0)")
    for flags, source, law, average in (
            ((), flipping("𝔹", "get(s,1)"), "132860/531441·δ(true)[x]+398581/531441·δ(false)[x]", "132860/531441"),
            ((), flipping("ℝ", "[get(s,1)]*(9/2)"), "398581/531441·δ(0)[x]+132860/531441·δ(9/2)[x]", "66430/59049"),
            ((), looped("ℤ×ℕ", "ℕ", "if get(s,0)<500 then " + coin("k((get(s,0)+1,floorN(get(s,0))+1))", "k((get(s,0)+1,2*floorN(get(s,0))))") + " else δ(get(s,1))", "(3,0)"),
             "1/3·δ(500)[x]+2/3·δ(998)[x]", "832"),
            ((), third("ℕ", "δ(7)", "δ(get(s,1))"),
             "1451788672/3486784401·δ(0)[x]+6138880/43046721·δ(1)[x]+56770624/1162261467·δ(2)[x]+1367434577/3486784401·δ(7)[x]", "10409915063/3486784401"),
            (("--markers",), third("Distribution(ℕ)", "δ(zeroD(ℕ))", "δ(δ(get(s,1)))"),
             "1451788672/3486784401·δ(0)[x]+6138880/43046721·δ(1)[x]+56770624/1162261467·δ(2)[x]", "13091766/33114841"),
            ((), f"bindD({third('ℕ', 'zeroD(ℕ)', 'δ(get(s,1))')},λ(r:ℕ).{drawing('u', 'δ(u+r)')})",
             "([0≤x∧x<1]·(22684198/33114841)+[1≤x∧x<2]·(7769520/33114841)+[2≤x∧x≤3]·(2661123/33114841))·λ[x]", "59298373/66229682")):
        assert observe(*flags, "--lean", proof, source) == law, observe(*flags, source)
        code = proof.read_text(encoding="utf-8")
        assert "Chained.loop" in code and not FORBIDDEN.search(code)
        assert observe(*flags, "--expectation", "--lean", proof, source) == average, observe(*flags, "--expectation", source)
        assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))

    # Sums of draws and of programs that test a draw have one step function,
    # beside points and failures.
    low = f"bindD({unit},λ(x:ℝ).if x<1/2 then δ(x) else zeroD(ℝ))"
    high = f"bindD({unit},λ(x:ℝ).if x<1/2 then δ(1+2*x) else δ((3:ℝ)))"
    checked = f"bindD({unit},λ(x:ℝ).if x<1/4 then δ(zeroD(ℝ)) else δ(δ(2*x)))"
    twice = f"addD(bindD({unit},λ(x:ℝ).δ(δ(x))),scaleD(3,bindD({unit},λ(x:ℝ).δ(δ(x+1)))))"
    for flags, source, law, average in (
            ((), f"addD(scaleD(1/2,{low}),scaleD(1/2,{unit}))", "(4/3·[0≤x∧x<1/2]+2/3·[1/2≤x∧x≤1])·λ[x]", "5/12"),
            ((), f"addD(scaleD(1/4,{low}),scaleD(3/4,{high}))", "(2/7·[0≤x∧x<1/2]+3/7·[1≤x∧x<2])·λ[x]+3/7·δ(3)[x]", "55/28"),
            (("--nonormalize",), f"addD(scaleD(1/4,{low}),scaleD(3/4,{high}))",
             "(1/4·[0≤x∧x<1/2]+3/8·[1≤x∧x<2])·λ[x]+3/8·δ(3)[x]", "55/32"),
            (("--markers",), checked, "1/2·[1/2≤x∧x≤2]·λ[x]", "5/4"),
            (("--markers", "--nonormalize"), twice, "([0≤x∧x≤1]+3·[1≤x∧x≤2])·λ[x]", "5")):
        assert observe(*flags, "--lean", proof, source) == law, observe(*flags, source)
        assert observe(*flags, "--expectation", "--lean", proof, source) == average, observe(*flags, "--expectation", source)
        assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))
    assert observe("--markers", "--error", checked) == "1/4"
    assert observe("--markers", "--nested", "--lean", proof, f"δ(δ({twice}))") == (
        "δ(Λ(x:ℝ). ([0≤x∧x≤1]+3·[1≤x∧x≤2])·λ[x])[x]")
    assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))

    # Draws whose densities are polynomials between affine bounds: tests,
    # absolute values, weights, bounds that depend on other draws, laws of an
    # intermediate program, and results of exact sorts.
    wide = "weightD(λ(t:ℝ).[abs(t)≤2]*abs(t),lebesgueD())"
    after = "weightD(λ(t:ℝ).[x≤t∧t≤x+1],lebesgueD())"
    inner = f"bindD({unit},λ(y:ℝ).if x+y<1/2 then δ(zeroD(ℝ)) else δ(δ(y-x)))"
    outer = ("λ(m:Distribution(ℝ)).if massD(m)=0 then δ(zeroD(ℝ)) else "
             "bindD(m,λ(z:ℝ).if z<0 then δ(δ((0:ℝ))) else δ(δ(z)))")
    for flags, source, law, average in (
            ((), f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).if y<1/2 then δ(abs(x-y)) else δ(1+x)))",
             "([0≤x∧x<1]·(-x+1)+[1≤x∧x≤2]·(1/2))·λ[x]", "11/12"),
            (("--nonormalize",), f"bindD({wide},λ(x:ℝ).bindD({unit},λ(y:ℝ).scaleD([x<y],δ(x+2*y))))",
             "([-2≤x∧x<0]·(-1/4·x^2+1)+[0≤x∧x<2]·(5/18·x^2-x+1)+[2≤x∧x≤3]·(-2/9·x^2+x-1))·λ[x]", "-1/3"),
            (("--markers",), f"bindD({unit},λ(x:ℝ).bindD({inner},{outer}))",
             "([0≤x∧x<1/2]·(-x·(1/2)+3/4)+[1/2≤x∧x≤1]·(-x+1))·λ[x]+7/16·δ(0)[x]", "5/28"),
            ((), f"bindD({unit},λ(x:ℝ).bindD({after},λ(y:ℝ).δ((x+y<1,2*x<y,[y<1]:ℕ))))",
             "1/6·δ(true,true,1)[x]+1/12·δ(true,false,1)[x]+1/4·δ(false,true,0)[x]"
             "+1/12·δ(false,true,1)[x]+1/4·δ(false,false,0)[x]+1/6·δ(false,false,1)[x]", "(1/4,1/2,1/2)")):
        assert observe(*flags, "--lean", proof, source) == law, observe(*flags, source)
        assert observe(*flags, "--expectation", "--lean", proof, source) == average, observe(*flags, "--expectation", source)
        assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))

    # Rows of numbers from such draws: some entries have a joint density, and
    # the others are points that depend on them.
    both = f"bindD({unit},λ(x:ℝ).bindD({unit},λ(y:ℝ).BODY))"
    for flags, source, law, average in (
            ((), f"bindD({unit},λ(x:ℝ).δ(((3:ℝ),1-2*x,x)))",
             "([-1≤x₂∧x₂≤1]·(1/2))·δ(3)[x₁]·λ[x₂]·δ(-x₂·(1/2)+1/2)[x₃]", "(3,0,1/2)"),
            ((), both.replace("BODY", "if x<y then δ((x,y,x+y)) else δ((y,x,x+y))"),
             "([0≤x₁∧x₁≤x₂∧x₂≤1]·2)·λ[x₁]·λ[x₂]·δ(x₁+x₂)[x₃]", "(1/3,2/3,1)"),
            (("--nonormalize",), both.replace("BODY", "scaleD([x+y≤1]*x,δ((x+y,x-y)))"),
             "([x₁≤1∧-x₁≤x₂∧x₂≤x₁]·(x₁·(1/4)+x₂·(1/4)))·λ[x₁]·λ[x₂]", "(1/8,1/24)"),
            (("--markers",), both.replace("BODY", "if x+y<1/2 then δ(zeroD(ℝ^2)) else if x<1/2 then δ(δ((x,y))) else δ(δ(((1:ℝ),(2:ℝ))))"),
             "[0≤x₁∧x₁≤1/2∧-x₁+1/2≤x₂∧x₂≤1]·λ[x₁]·λ[x₂]+1/2·δ(1)[x₁]·δ(2)[x₂]", "(29/42,59/42)")):
        assert observe(*flags, "--lean", proof, source) == law, observe(*flags, source)
        assert observe(*flags, "--expectation", "--lean", proof, source) == average, observe(*flags, "--expectation", source)
        assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))

    # Two changes of coordinates, each of which has to cite its own map.
    moved = f"bindD(addD(scaleD(1/4,δ((0:ℝ))),scaleD(3/4,δ((1:ℝ)))),λ(m:ℝ).bindD({unit},λ(x:ℝ).δ(m+x-2)))"
    assert observe("--lean", proof, moved) == "(1/4·[-2≤x∧x≤-1]+3/4·[-1≤x∧x≤0])·λ[x]"
    code = proof.read_text(encoding="utf-8")
    steps = [line for line in code.splitlines() if "GraphFibre.affine_chart_rule" in line]
    assert len(steps) == 2 and all(f"(affine{i}_" in line for i, line in enumerate(steps))

    # The normalizer has a negative coefficient, 1 - exp(-1)/2.
    restricted = "weightD(λ(x:ℝ).[x<1]*exp(-abs(x))/2,lebesgueD())"
    assert observe("--lean", proof, restricted) == "([exp(-1)≠2∧x<1]·((-1/2·exp(-1)+1)⁻¹·(1/2)·exp(-abs(x))))·λ[x]"
    code = proof.read_text(encoding="utf-8")
    assert "RealTerm.positive_of_equal" in code and not FORBIDDEN.search(code)
    # Where a condition is on a path, the weights are positive in a cell.
    laplace = "weightD(λ(x:ℝ).exp(-abs(x))/2,lebesgueD())"
    conditioned = f"bindD({laplace},λ(x:ℝ).if x<1 then δ(x) else zeroD(ℝ))"
    assert observe("--lean", proof, conditioned) == "(([0≤x∧x≤1]·exp(-x)+[x<0]·exp(x))·(-exp(-1)+2)⁻¹)·λ[x]"
    conditioned = f"bindD({rate},λ(x:ℝ).bindD({rate},λ(y:ℝ).if x+y<1 then δ(x+y) else zeroD(ℝ)))"
    assert observe("--lean", proof, conditioned) == "([0≤x∧x≤1]·(x·(-2·exp(-1)+1)⁻¹·exp(-x)))·λ[x]"
    code = proof.read_text(encoding="utf-8")
    assert "(.summed (.moments" in code and "⟨true, [" in code

    # Loops with a counted number of rounds: a walk on the integers, coins that
    # are sums of real draws, and rounds that can fail for some of the parameters.
    walk = ("λ(n:ℕ).(μ(k:ℕ×ℤ→Distribution(ℤ)).λ(s:ℕ×ℤ).if get(s,0)=0 then δ(get(s,1)) else "
            "addD(scaleD(1/2,k(get(s,0) sub 1,get(s,1)-1)),scaleD(1/2,k(get(s,0) sub 1,get(s,1)+1))))(n,0)")
    darts = ("λ(n:ℕ).(μ(k:ℕ×ℕ→Distribution(ℕ)).λ(s:ℕ×ℕ).if get(s,0)=0 then δ(get(s,1)) else "
             f"bindD({unit},λ(u:ℝ).bindD({unit},λ(v:ℝ).k(get(s,0) sub 1,get(s,1)+[u*u+v*v<1]))))(n,0)")
    coins = ("λ(n:ℕ).λ(p:ℝ).(μ(k:ℕ×ℕ→Distribution(Distribution(ℕ))).λ(s:ℕ×ℕ).if get(s,0)=0 then δ(δ(get(s,1))) else "
             "if 0≤p∧p≤1 then addD(scaleD(1-p,k(get(s,0) sub 1,2*get(s,1))),scaleD(p,k(get(s,0) sub 1,2*get(s,1)+1))) else δ(zeroD(ℕ)))(n,1)")
    # The coin and the new number are drawn by programs of their own, and a round
    # does not have the mass one.
    def drawn(source, type_, name, body):
        return (f"bindD({source},λ(d:Distribution({type_})).if massD(d)=0 then δ(zeroD(ℕ)) else bindD(d,λ({name}:{type_}).{body}))")
    staged = ("λ(n:ℕ).λ(p:ℝ).(μ(k:ℕ×ℕ→Distribution(Distribution(ℕ))).λ(s:ℕ×ℕ).if get(s,0)=0 then δ(δ(get(s,1))) else " +
              drawn(drawn("if 0≤p∧p≤1 then addD(scaleD(1-p/2,δ(δ(false))),scaleD(p,δ(δ(true)))) else δ(zeroD(𝔹))",
                          "𝔹", "h", "δ(δ(get(s,1)+([h]:ℕ)))"), "ℕ", "y", "k(get(s,0) sub 1,y)") + ")(n,5)")
    for flags, source, law, average in (
            ((), walk, "λ(n:ℕ). ∑(k:ℕ). choose(n,k)·(1/2)^n·δ(-n+2·k)[x]", "λ(n:ℕ). 0"),
            (("--markers",), staged,
             "λ(n:ℕ). λ(p:ℝ). [0≤p∧p≤1]·(∑(k:ℕ). [k≤n]·choose(n,k)·(2·p·(p+2)⁻¹)^k·((-p+2)·(p+2)⁻¹)^(n-k)·δ(5+k)[x])+[p<0∨1<p]·[n=0]·δ(5)[x]",
             "λ(n:ℕ). λ(p:ℝ). [0≤p∧p≤1]·(5+2·p·(p+2)⁻¹·n)+[p<0∨1<p]·[n=0]·5"),
            (("--nonormalize",), darts, "λ(n:ℕ). ∑(k:ℕ). [k≤n]·choose(n,k)·(1/4·π)^k·(-1/4·π+1)^(n-k)·δ(k)[x]", "λ(n:ℕ). 1/4·π·n"),
            (("--markers",), coins,
             "λ(n:ℕ). λ(p:ℝ). [0≤p∧p≤1]·(∑(k:ℕ). [k<2^n]·p^popcount(k)·(-p+1)^(n-popcount(k))·δ(2^n+k)[x])+[p<0∨1<p]·[n=0]·δ(1)[x]",
             "λ(n:ℕ). λ(p:ℝ). [0≤p∧p≤1]·(2^n+p·(2^n-1))+[p<0∨1<p]·[n=0]")):
        assert observe(*flags, "--lean", proof, source) == law, observe(*flags, source)
        assert observe(*flags, "--expectation", "--lean", proof, source) == average, observe(*flags, "--expectation", source)
        assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))
    assert observe("--markers", "--error", "--lean", proof, coins) == "λ(n:ℕ). λ(p:ℝ). [p<0∨1<p]·[0<n]"
    assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))

    # Sums over a range with binomial weights are such loops, and tests of the
    # parameters can stand in front of them.
    def kernel(weight, value, n="n"):
        return f"rangeD({n}+1,λ(i:ℕ).scaleD((choose({n},i):ℝ)*{weight},δ({value})))"
    biased, binomial = "p^i*(1-p)^(n sub i)", "∑(k:ℕ). [k≤n]·choose(n,k)·p^k·(-p+1)^(n-k)·δ(k)[x]"
    down = ("(μ(k:ℕ×ℤ→Distribution(ℤ)).λ(s:ℕ×ℤ).if get(s,0)=0 then δ(get(s,1)) else "
            "addD(scaleD(1/2,k(get(s,0) sub 1,get(s,1)-1)),scaleD(1/2,k(get(s,0) sub 1,get(s,1)+1))))(n,0)")
    for flags, source, law, average, error in (
            ((), "λ(n:ℕ).λ(p:ℝ)." + kernel(biased, "i"), "λ(n:ℕ). λ(p:{p:ℝ | 0≤p∧p≤1}). " + binomial, "λ(n:ℕ). λ(p:ℝ). p·n", None),
            ((), "λ(n:ℕ)." + kernel("(1/2)^(2*n)", "2*i", "2*n"), "λ(n:ℕ). ∑(k:ℕ). choose(2·n,k)·(1/2)^(2·n)·δ(2·k)[x]", "λ(n:ℕ). 2·n", None),
            ((), "λ(n:ℕ).λ(m:ℕ)." + kernel("(1/3)^(1+(n+m))", "i", "(1+(n+m))"), "λ(n:ℕ). λ(m:ℕ). ∑(k:ℕ). choose(n+m+1,k)·(1/2)^(n+m+1)·δ(k)[x]", "λ(n:ℕ). λ(m:ℕ). 1/2·(n+m+1)", None),
            (("--nonormalize",), "λ(n:ℕ)." + kernel("2^i", "(i:ℤ)-3"), "λ(n:ℕ). ∑(k:ℕ). choose(n,k)·2^k·δ(-3+k)[x]", "λ(n:ℕ). 3^n·(-3+2/3·n)", None),
            ((), f"λ(n:ℕ).λ(p:ℝ).if 0<p then {down} else zeroD(ℤ)", "λ(n:ℕ). λ(p:ℝ). [0<p]·∑(k:ℕ). choose(n,k)·(1/2)^n·δ(-n+2·k)[x]", "λ(n:ℕ). λ(p:ℝ). 0", None),
            (("--markers",), "λ(n:ℕ).λ(p:ℝ).if p<0∨1<p then δ(zeroD(ℕ)) else " + kernel(biased, "δ(i)"),
             "λ(n:ℕ). λ(p:ℝ). [0≤p∧p≤1]·" + binomial, "λ(n:ℕ). λ(p:ℝ). [0≤p∧p≤1]·p·n", "λ(n:ℕ). λ(p:ℝ). [p<0∨1<p]")):
        assert observe(*flags, "--lean", proof, source) == law, observe(*flags, source)
        assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))
        assert observe(*flags, "--expectation", "--lean", proof, source) == average, observe(*flags, "--expectation", source)
        assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))
        if error is not None:
            assert observe(*flags, "--error", "--lean", proof, source) == error, observe(*flags, "--error", source)
            assert not FORBIDDEN.search(proof.read_text(encoding="utf-8"))

# Every certificate is a term.
assert not tactics, tactics
print("Terminal observation checks passed.")
