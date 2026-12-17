# QSym

QSym simplifies typed symbolic expressions and distributions. Run
`build/qsym` for the REPL. Use `:type EXPR` to inspect an expression and
`:lean FILE` to export the last simplification for checking with Lean.
See [Observing a closed distribution](OBSERVATIONS.md) for queries about
masses, probabilities and expectations.

## Finite products

`∏(i<n). f(i)` multiplies the factors with natural indices from zero up
to but excluding `n`. The length can be symbolic. Use `∏(a≤i<b). f(i)`
for integer indices starting at `a`. The bounds are evaluated outside
the scope of `i`. The corresponding function forms are `prodN(n,f)`
and `prodN(a,b,f)`.

```text
∏(i<5). (i+1)
120

∏(-1≤i<2). (i+3)
24

λ(n:ℕ). λ(x:ℝ). ∏(i<n). x
λ(n:ℕ). λ(x:ℝ). x^n
```

A numeric product over an empty or reversed range returns one. A
nonempty product requires every factor to be defined, even after a zero.
The explicit finite domains `∏(i:{j∈ℕ|j<n}). f(i)` and
`∏(i:{j∈ℤ|a≤j<b}). f(i)` denote the same two ranges.

When each factor is a distribution, the product draws one value per
index in increasing order. For example, the following expression draws
ten independent fair bits.

```text
∏(i<10). (1/2·δ(false)+1/2·δ(true))
```

The result has type `Distribution(ℕ×(ℕ→𝔹))`. Each draw contains a length
and a lookup function indexed from zero. Repeated lookups at the same
position return the same bit. Out-of-bounds lookups are undefined. The
empty product returns a point mass at the empty row.
