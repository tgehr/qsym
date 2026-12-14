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

The optional Lean file contains the original expression, the simplified answer, the displayed law and a proof relating them. Run Lean to check the file. An unsupported observation or expectation returns an error without writing a certificate.
