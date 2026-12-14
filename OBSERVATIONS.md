# Observing a closed distribution

Use `qsym observe [--expectation] [--lean FILE] EXPRESSION` to query a closed qsym distribution. For example, the two atoms below have total mass 3/4. Normalizing gives probabilities 1/3 and 2/3 and an expectation of 2.

```sh
law='addD(scaleD(1/4,δ(0)),scaleD(1/2,δ(3)))'
build/qsym observe "$law"
# 1/3·δ(0)[x]+2/3·δ(3)[x]
build/qsym observe --expectation --lean build/Observation.lean "$law"
# 2
(cd lean && lake env lean ../build/Observation.lean)
```

The generated file starts with `original`, `answer` and any terminal values.
Run Lean to check it. Both `make verify` and `make verify-full` exercise the
standalone observation proofs. To run just this group after building QSym,
use `python3 tests/observe.py --verify`.

For a finite result of an unbounded loop, `Probe.BindingCertificate` can
certify the action of the kernel on an arbitrary test function. This
justifies the law without replacing the kernel inside another expression.

```sh
build/qsym observe '(μ(k:𝔹→Distribution(𝔹)). λ(x:𝔹). 1/3·δ(x)+2/3·k(¬x))(false)'
# 3/5·δ(false)[x]+2/5·δ(true)[x]
```

`--expectation` can succeed when the full density remains unresolved.
In that case the certificate contains evidence and moment reductions and
an `expected` theorem. No `displayed` density or `reported` theorem is
asserted. For example, the second moment of a uniform draw on [0,1] is 1/3.

```sh
build/qsym observe --expectation 'bindD(weightD(λ(x:ℝ).[0≤x∧x≤1],lebesgueD()),λ(x:ℝ).δ(x*x))'
```

An unsupported observation or expectation returns an error without writing
a certificate. A literal zero law has no conditional expectation. A zero
law returned as a value still has its outer point mass.
