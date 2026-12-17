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

## Finite-state observations

`qsym automaton` computes the probability of acceptance after independent
draws of a bit. The default length is symbolic `n`. The default bias is
`1/2`, where `--bias p` sets the probability of drawing a one. For example,
the overlapping occurrences in `10101` count as one successful search.

```sh
qsym automaton --contains 101 --length 5
qsym automaton --contains 101 --length 10000 --lean Long.lean
qsym automaton --contains 101 --bias 1/3
```

The first command prints

```text
p[r] = (1-P)·δ(0)[r]+P·δ(1)[r]
P = 11/32
```

An explicit transition table can describe any deterministic machine on bits.
States are numbered from zero. Each row gives the destinations for zero and
one in that order. The machine starts in state zero unless `--start` is set.
Acceptance depends on the final state only. Specify accepting states as a
comma-separated list, or `--accept ''` for the empty set.

```sh
# Equivalent to --contains 101
qsym automaton --table '0,1;2,1;0,3;3,3' --accept 3 --length 5
# Odd parity of the number of ones
qsym automaton --table '0,1;1,0' --accept 1 --length n --lean Parity.lean
```

The symbolic result uses the integer transition matrix raised to the input
length, applied to the indicator vector of accepting states, projected at
the initial state and divided by the common denominator raised to the same
length. The CLI accepts up to 128 states (127 pattern bits), an unsigned
64-bit length or `n`, and a rational bias between zero and one. When an exact
fraction would exceed the computation budget, the same exact matrix
expression retains the requested numeric exponent. Check the exported
certificate with Lean before relying on the result.
