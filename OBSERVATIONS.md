# Observing a closed distribution

Use `qsym observe [--markers [--nested]] [--nonormalize] [--expectation | --error] [--lean FILE] EXPRESSION` to query a closed qsym distribution. For example, the two atoms below have total mass 3/4. Normalizing gives probabilities 1/3 and 2/3 and an expectation of 2.

```sh
law='addD(scaleD(1/4,δ(0)),scaleD(1/2,δ(3)))'
build/qsym observe "$law"
# 1/3·δ(0)[x]+2/3·δ(3)[x]
build/qsym observe --expectation --lean build/Observation.lean "$law"
# 2
(cd lean && lake env lean ../build/Observation.lean)
```

A closed function with scalar arguments can also be observed pointwise.
The generated proof applies the original function to typed arguments of the
environment and quantifies over that environment. If a continuation ignores
a draw, its source still contributes to the mass. For example,

```sh
kernel='λ(n:ℕ).bindD(weightD(λ(t:ℝ).[0≤t∧t≤3],lebesgueD()),λ(t:ℝ).δ(n+1))'
build/qsym observe "$kernel"                # λ(n:ℕ). δ(n+1)[x]
build/qsym observe --nonormalize "$kernel"  # λ(n:ℕ). 3·δ(n+1)[x]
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
In that case the certificate has an `expected` theorem. No `displayed` density
or `reported` theorem is asserted. For example, the second moment of a uniform
draw on [0,1] is 1/3. For draws of real numbers Lean integrates the results as
it does for [densities](#densities-with-integrals). For other laws the
certificate contains reductions of the evidence and of the moment.

```sh
build/qsym observe --expectation 'bindD(weightD(λ(x:ℝ).[0≤x∧x≤1],lebesgueD()),λ(x:ℝ).δ(x*x))'
```

For a numeric vector or tuple, qsym integrates each coordinate against
the same joint law. For instance, replacing `δ(x*x)` above by `δ((x,x*x))`
gives `(1/2,1/3)`. The certificate has one moment reduction per coordinate.
The theorem quantifies over all coordinates, including those in nested
products. The conditional mean divides by successful mass. With
`--nonormalize` each coordinate is the raw integral.

An unsupported observation or expectation returns an error without writing
a certificate. A literal zero law has no conditional expectation. A zero
law returned as a value still has its outer point mass.

When an evidence computation proves the total mass is zero, the normalized
query returns an empty success law and unit error probability. Its theorem
checks the mass and the result of `Distribution.normalizeAgainst`. This
convention gives no rewrite for the unnormalized kernel or for a mean.

## Checked computations and raw integrals

A checked kernel of type `Distribution(Distribution(A))` emits a Dirac on
success and the zero distribution on a failed check. Rejection emits no
outer point. Use `--markers` only for kernels with this encoding. Otherwise
a distribution returned as a value keeps its outer Dirac.

```sh
law='addD(scaleD(1/4,δ(δ(5))),scaleD(1/2,δ(zeroD(ℕ))))'
build/qsym observe --markers "$law"                            # 1/3·δ(5)[x]
build/qsym observe --markers --error "$law"                    # 2/3
build/qsym observe --markers --expectation "$law"              # 5
build/qsym observe --markers --nonormalize --error "$law"      # 1/2
build/qsym observe --markers --nonormalize --expectation "$law" # 5/4
```

Normalization uses the mass of all terminating paths for the law and
failure share, and only successful paths for the conditional mean. With
`--nonormalize`, weights, error mass and score integrals are computed
before division. Numeric products use one score per component.

When the successful paths have zero mass, cancellation between signed
weights can still leave a nonempty law. For checked kernels,
the observer can certify an empty law by integrating the nonnegative
success count of the last continuous draw against Lebesgue measure,
independently of its density. This integral must be defined and zero for
every choice of the preceding draws. The payload must be defined even on
a null set of successful paths.

## First-class finite distributions

An outer draw can return several different laws. Observe each inner law
at its original mass, including repeated points and empty laws. For example,

```sh
build/qsym observe '2·δ(1/4·δ(3)+1/4·δ(3))+δ(δ(8))'
# 2/3·δ(1/2·δ(3))[x]+1/3·δ(δ(8))[x]
```

The Lean relation `ViewNormalized` iterates `lawView` once per returned
distribution. Each view records every integral against a total real score
of the next view. The innermost view is the scalar itself. This justifies
collecting equal atoms in the terminal result without substituting a
different presentation into a higher-order function.

`--markers` decodes just the outer computation. A frontend that encodes
every returned law using markers can request `nestedMarkers` explicitly, as
`--markers --nested` does on the command line.
The displayed law omits success markers at a level only when all its
positive-weight branches succeed. The Lean display restores those markers
with `Distribution.successes`. A failure in a returned law stays in that law.

An unused draw still contributes its mass. For a constant continuation,
qsym proves both the mass of the discarded source and the definedness
of the returned point. The point may depend on a kernel argument or be a
measure itself. Constant pushforwards use the same observation, with the
mass obtained directly from the parameter domain. With `--nonormalize`,
the mass is visible as the outer coefficient. A checked draw lifted by the continuation
`λ(x:ℝ).δ(δ(x))` is represented by `Distribution.tagSuccess` in Lean.

For a returned function, `kernelView` observes the output law at every
argument. In particular, the function returning a defined zero measure
differs from one returning an undefined value. A constant finite body can
be collected without conditioning or evaluating it at a chosen argument.

A frontend representing an array by a length and a partial lookup can
explicitly request `rowReport`. Its key lists the optional results of the
lookup at indices below the given length. This observation preserves the
length, order and all entries, and ignores behavior outside the array.
It accepts a finite table only when every in-bounds lookup reduces to a
value. For example, `(2,λ(i:ℕ).i)` and `(2,λ(i:ℕ).if i<2 then i else 9)`
denote the same row in this view. They remain distinct function-valued
points in the original measure.

The finite observer can also handle free scalar parameters supplied by
a frontend. Conditional means use the mass of the successful paths as
the denominator. Raw moments keep the original weights.

When the remaining integral tests only fixed outcomes, a second
reduction treats the score at each outcome as a real parameter. For
example, integrating `x²·f(3) + (1−x²)·f(2)` from zero to one gives
`f(3)/3 + 2·f(2)/3`. Lean checks that substituting the values of every
total score recovers the original integral. This argument requires closed
outcomes. An application such as `f(x)` stays inside the integral.

## Other observations

For a finite terminal observation, qsym can apply an arbitrary score to
a guarded sum or a recursive kernel. The resulting linear combination
determines the weights. The proof includes that score reduction. A common
positive scalar may cancel from a normalized result while remaining
visible in the evidence proof. In particular, zero and undefined factors
do not justify cancellation. Continuous convolution proofs specify their
class of test functions and check unit mass separately.

A moment certificate establishes an integral identity. In particular,
for a signed input it does not establish that the given weights form a
probability measure. The probability interpretation assumes nonnegative
input weights.

For a kernel returning a measure, ordinary observation preserves the outer
Dirac. An explicit `bindD(d,λ(m:Distribution(ℝ)).m)` instead requests the
mixture of the returned measures. When the outer law has a score reduction,
qsym can test each finite inner measure against the requested final score.
The argument uses partial scores on the outer carrier. Only total final
scores pass through the change of real coordinates. See
[the Lean proof](lean/QSym/FlatObservation.lean).

## Bounded draws

A program can draw real numbers with piecewise polynomial weights that bound
every draw, test them with affine conditions, choose between branches, fail,
and return expressions that are affine in the draws on every branch. This
includes absolute values, minima and maxima. For example,

```sh
build/qsym observe 'bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(x:ℝ).bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(y:ℝ).if y<1/2 then δ(abs(x-y)) else δ(1+x)))'
# ([0≤x∧x<1]·(-x+1)+[1≤x∧x≤2]·(1/2))·λ[x]
```

The certificate has the program as data. One coordinate of every result is
the number that is returned. The space of the others is cut into cells on
which all conditions are decided and every draw is between two affine
expressions in the draws outside of it. The certificate names the cells. Lean
integrates the polynomials on them and compares the sum with the density that
is shown, which is such a program, too.

Truth values and numbers of exact sorts make a finite law. The observation
`δ((x<y,x+y<1))` of the same draws gives 1/4 for each of its four values.

A row of such numbers has a joint density. The first entries that move
independently of each other are its coordinates. The others are points that
depend on them:

```sh
build/qsym observe 'bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(x:ℝ).bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(y:ℝ).if x<y then δ((x,y,x+y)) else δ((y,x,x+y))))'
# ([0≤x₁∧x₁≤x₂∧x₂≤1]·2)·λ[x₁]·λ[x₂]·δ(x₁+x₂)[x₃]
```

The density is one polynomial on each of the regions that are shown. Branches
that return the same expressions have common cells. If there are too many of
these, their densities are added up as they are.

For two coordinates and a constant density on each cell, the same tree
gives the probability below both thresholds. Each vertical strip contributes
the difference between two integrated positive parts, one for each edge.
Different strips can have different weights. Lean checks their order, the
weight on every open strip and zero density outside the tree. A failed draw
contributes only to the mass used for normalization. For example, with two
independent unit uniform draws conditioned on `y ≤ x`, writing
`d = max(0,x)-max(0,x-1)`, the joint CDF is
`2·d·max(0,y)-max(0,y)^2+max(0,y-d)^2`.

## Distances in rectangles

The distance between two independent uniform points in the same rectangle
has a density on the interval from zero to the diagonal. The formula
subtracts a circular segment when the radius passes each side length.
The observation checks the polynomial under the square root after
substituting intermediate results. The four coordinates may arrive in
any of the three pair orders. A separate integral gives the mean, also
available as a raw first moment.

## Normal draws

A program can draw real numbers with exponentials of quadratic expressions
as weights, multiply by such factors, choose between branches, fail, and
return expressions that are affine in the draws. Its law is a sum of normal
laws and points. For example,

```sh
build/qsym observe 'bindD(weightD(λ(t:ℝ).exp(-t^2/2),lebesgueD()),λ(x:ℝ).scaleD(exp(-(3-x)^2/2),δ(2*x)))'
# (sqrt(4·π)⁻¹·exp(-1/4·(x-3)^2))·λ[x]
```

With `--nonormalize` the evidence stays as a factor, here √π·exp(-9/4). The
certificate has the program as data. Lean completes the square in every draw,
from the inside out, in one computation on polynomials, and compares the
normal laws that are left. Where at most one draw moves the result, the
statement holds for every total test. Two such draws are one normal law only
for tests that do not depend on the order of the integrals. The statement is
then about bounded measurable tests, with a theorem of its own for the mean.

Rows have such reports, too. The entries are drawn one after the other, and
those that depend on the others are points:

```sh
build/qsym observe 'bindD(weightD(λ(t:ℝ).exp(-t^2/2),lebesgueD()),λ(x:ℝ).bindD(weightD(λ(t:ℝ).exp(-(t-x)^2/2),lebesgueD()),λ(y:ℝ).δ((x,y,x+y))))'
# (1/2·π⁻¹·exp(-1/2·x₁^2-1/2·(-x₁+x₂)^2))·λ[x₁]·λ[x₂]·δ(x₁+x₂)[x₃]
```

The certificate has the law that is shown as a second program, and Lean
computes the centres of the entries and the slopes of the draws for both. In
other rows, such as (x+y,x-y), no entry belongs to a single draw. The laws
are then compared by their covariances, which give a normal law of rows for
bounded measurable tests: a finite measure is determined by its projections
on lines.

### Ratios and the mean of a probability law

For independent centered normal draws X, Y, Z, W of variances v/2, v/2,
v, v, the sum X+Y is independent of X−Y. This gives a radial density
for c(X+Y)/((X−Y)²+Z²+W²) when v is positive and c is nonzero. With
three independent centered draws of the same positive variance, dividing
their sample mean by its estimated standard error gives Student's t law
with two degrees of freedom. Both observations preserve the failure
marker until the proof of zero failure probability.

For these two ratios the normalized `--expectation` certificate proves
`LawMean` on the successful source. Lean proves unit mass, convergence
of the integrals of x on [−n,n], and convergence of the integrals of
|x| there to a finite real number. Every bounded integral is checked
in source order. Absolute convergence rules out a principal value.

This distinction matters when some earlier draws coincide. A later
integral of the unbounded score can diverge for those inputs, even
though the probability of drawing them is zero. The output law still
has a finite mean. `--nonormalize` continues to require the strict raw
integral and does not use this argument.

## Densities with integrals

Products and quotients of draws, sums of a normal and a uniform draw, and
other expressions have a density that is an integral over the draws but one.
Weights can have exponentials, logarithms, roots and other functions in them,
and draws need no bounds:

```sh
build/qsym observe 'bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(x:ℝ).bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(y:ℝ).δ(x*y)))'
# ([0<x∧x≤1]·-log(x))·λ[x]
build/qsym observe 'bindD(weightD(λ(t:ℝ).[0≤t]*exp(-t^2),lebesgueD()),λ(x:ℝ).bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(y:ℝ).δ(x+y)))'
# ([0≤x∧x<1]·erf(x)+[1≤x]·(erf(x)+erf(-x+1)))·λ[x]
```

The certificate has the program as data and a tree for every integral. A tree
cuts the range of a variable into cells on which all conditions are decided,
and has an antiderivative on each of them. Lean differentiates it, compares
the derivative with the function that is integrated, and takes the values or
limits at the ends. Signs that this needs are read from the form of an
expression. Where they are not evident, a note gives an equal expression that
has the sign by its form.

A law is divided by its total mass, which must not be zero. For a condition such
as x < y between two draws this is not evident from the number. It is enough
then that the weights are positive on one of the cells:

```sh
build/qsym observe 'bindD(weightD(λ(t:ℝ).[0≤t]*exp(-t),lebesgueD()),λ(x:ℝ).bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(y:ℝ).if x<y then δ(x+y) else zeroD(ℝ)))'
# ([0≤x∧x<1]·(e-exp(-x·(1/2)+1))+[1≤x∧x≤2]·(-exp(-x·(1/2)+1)+exp(-x+2)))·λ[x]
```

An integral can be elementary in other coordinates only. So a line in the draws,
such as the difference that a condition compares, can take the place of one of
them. This is how normal draws are compared:

```sh
build/qsym observe 'bindD(weightD(λ(t:ℝ).exp(-t^2/2),lebesgueD()),λ(x:ℝ).bindD(weightD(λ(t:ℝ).exp(-(t-1)^2/2),lebesgueD()),λ(y:ℝ).if x<y then δ(x+y) else zeroD(ℝ)))'
# (sqrt(π)⁻¹·(1/2)·exp(-1/4·(x-1)^2))·λ[x]
```

Partial sums take the places of draws from ranges if they are only added to
another draw. Then every integral is one of a function of a single variable, and
the density of a sum of seven such draws and a normal one can be found.

A result that is a line in one of the draws is solved for it. Other results
are solved on ranges on which they are rising or falling, such as squares,
reciprocals, roots, exponentials, logarithms and absolute values of lines and
of each other:

```sh
build/qsym observe 'bindD(weightD(λ(t:ℝ).exp(-t^2/2),lebesgueD()),λ(x:ℝ).bindD(weightD(λ(t:ℝ).exp(-t^2/2),lebesgueD()),λ(y:ℝ).δ(sqrt(x^2+y^2))))'
# ([0≤x]·(x·exp(-1/2·x^2)))·λ[x]
build/qsym observe 'bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(x:ℝ).if x=0 then zeroD(ℝ) else δ(1/x))'
# ([1≤x]·(x^2)⁻¹)·λ[x]
```

Powers with any exponents, cube roots and logarithms to other bases are read as
exponential functions and logarithms. The exponent can be a parameter:

```sh
build/qsym observe 'bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(x:ℝ).δ((x-1/2)^3))'
# ([0<x∧x≤1/8]·(1/3·x^(-2/3))+[-1/8≤x∧x<0]·(1/3·(-x)^(-2/3)))·λ[x]
build/qsym observe 'λ(a:ℝ).guard(0<a,bindD(weightD(λ(t:ℝ).[0<t∧t<1],lebesgueD()),λ(x:ℝ).if 0<x then δ(x^(-1/a)) else δ(0:ℝ)))'
# λ(a:ℝ). guard(0<a,([1≤x]·(a·x^(-a-1)))·λ[x])
```

A weight can be the density of a law at a number, which is how an observed value
of a continuous variable is written. This law can have one draw whose bounds
depend on others, points beside the number, and choices between such laws. The
conditions that it depends on are cases of the report:

```sh
build/qsym observe 'bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(x:ℝ).if 0<x then scaleD(densityAtD(weightD(λ(t:ℝ).[x≤t∧t≤2*x]/x,lebesgueD()),2/3),δ(x)) else zeroD(ℝ))'
# ([1/3≤x∧x≤2/3]·(x⁻¹·log(2)⁻¹))·λ[x]
```

A result must be defined everywhere, so the reciprocal needs the condition
although x=0 has the probability zero. The certificate has both directions for
every range. Lean checks that they are inverse to each other and differentiates
the way back.

No way back is needed if the weight is a multiple of the slope of the result. So
a distribution function of a draw has a uniform law:

```sh
build/qsym observe 'bindD(weightD(λ(t:ℝ).exp(-t^2/2),lebesgueD()),λ(x:ℝ).δ(erf(x/sqrt(2))))'
# ([-1≤x∧x≤1]·(1/2))·λ[x]
```

A result such as `erf(x)+y` is a line in the draw `y`, but the integral over `x`
is not elementary then. So it is solved for `x`.

Two expressions are equal if their difference is zero with the functions in
the place of variables. The certificate names the functions, and rules for
those that are products or sums of others. Lean computes the difference at one
point only, whose coordinates are so large that every coefficient has its own
digits.

The integrals for many products are not elementary. Certificates have two more
families of functions for them, the exponential integral `E1`, which is an
antiderivative of `-exp(-x)/x`, and the modified Bessel functions `besselK(n,x)`.
Lean knows the integral of `x^(p·n-1)·exp(-(a·x^p+b/x^p))` over all positive
numbers. A tree can use it in a range that is infinite in one direction, beside
an antiderivative of the rest:

```sh
build/qsym observe 'bindD(weightD(λ(t:ℝ).exp(-t^2/2),lebesgueD()),λ(x:ℝ).bindD(weightD(λ(t:ℝ).exp(-t^2/2),lebesgueD()),λ(y:ℝ).δ(x*y)))'
# ([0<x]·(besselK(0,x)·π⁻¹)+[x<0]·(besselK(0,-x)·π⁻¹))·λ[x]
build/qsym observe 'bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(x:ℝ).bindD(weightD(λ(t:ℝ).[0≤t]*exp(-t),lebesgueD()),λ(y:ℝ).δ(x*y)))'
# ([0<x]·E1(x))·λ[x]
```

Some more integrals of this kind are known, with half of a whole number as `n`,
with a root of a quadratic function beside `exp(-a·x^2)`, and with an error
function beside it. These are for draws with a random variance, for differences
of squares, and for sectors:

```sh
build/qsym observe 'bindD(weightD(λ(t:ℝ).[0≤t]*exp(-t),lebesgueD()),λ(v:ℝ).bindD(weightD(λ(t:ℝ).exp(-t^2/2),lebesgueD()),λ(x:ℝ).if v<0 then zeroD(ℝ) else δ(sqrt(v)*x)))'
# ([x<0]·(sqrt(2)⁻¹·exp(x·sqrt(2)))+[0≤x]·(sqrt(2)⁻¹·exp(-x·sqrt(2))))·λ[x]
build/qsym observe 'bindD(weightD(λ(t:ℝ).exp(-t^2/2),lebesgueD()),λ(x:ℝ).bindD(weightD(λ(t:ℝ).exp(-t^2/2),lebesgueD()),λ(y:ℝ).δ(0<x∧x<2*y)))'
# (-π⁻¹·(1/2)·atan(1/2)+1/4)·δ(true)[x]+(π⁻¹·(1/2)·atan(1/2)+3/4)·δ(false)[x]
```

There is no such report when an integral is not known, as for a product of
normal draws whose means are not zero. The mean can be known all the same:

```sh
build/qsym observe --expectation 'bindD(weightD(λ(t:ℝ).exp(-(t-1)^2/2),lebesgueD()),λ(x:ℝ).bindD(weightD(λ(t:ℝ).exp(-(t-x)^2/2),lebesgueD()),λ(y:ℝ).δ(x*y)))'
# 2
```

It can also be the other way around. Then the mean is found from the density:

```sh
build/qsym observe --expectation 'bindD(weightD(λ(t:ℝ).exp(-t^2/2),lebesgueD()),λ(x:ℝ).bindD(weightD(λ(t:ℝ).exp(-t^2/2),lebesgueD()),λ(y:ℝ).δ(sqrt(x^2+y^2))))'
# sqrt(2)⁻¹·sqrt(π)
```

A result can have both signs. So the certificate also shows that the integral
of its absolute value over every draw exists, whatever the draws before it are.
There are several ways. The draws are between polynomials in the ones before
them, and the result is bounded on bounded sets. Or they have the moments that
the result needs. Or there is a tree for a function that is not smaller, up to a
factor that does not depend on the draw. This tree can have cases for the draws
before, and a result such as x/(x+y) for positive draws is not larger than one.

## Finitely many results of draws

Results can also be truth values, natural numbers, integers, rational numbers,
real constants and tuples of them. Then the law is finite, whatever the draws are:

```sh
build/qsym observe 'bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(x:ℝ).bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(y:ℝ).δ(x^2+y^2<1)))'
# (1/4·π)·δ(true)[x]+(-1/4·π+1)·δ(false)[x]
build/qsym observe --expectation 'bindD(weightD(λ(t:ℝ).[0≤t]*exp(-t),lebesgueD()),λ(x:ℝ).bindD(weightD(λ(t:ℝ).exp(-t^2/2)/sqrt(2*π),lebesgueD()),λ(y:ℝ).δ(x<y)))'
# 1/2·exp(1/2)·erf(sqrt(2)⁻¹)-1/2·exp(1/2)+1/2
```

The certificate has the program as data and a list of the results. Each of them
has trees for the integrals of the weights that lead to it, and its part of the
mass. A mean is the sum of these parts times the values of the results.

## Programs with real parameters

A function of real numbers that returns a distribution is observed for all of
its arguments. What is found can depend on conditions on them:

```sh
build/qsym observe 'λ(p:ℝ).bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(x:ℝ).δ(x<p))'
# λ(p:ℝ). [0<p∧p<1]·(p·δ(true)[x]+(-p+1)·δ(false)[x])+[1≤p]·δ(true)[x]+[p≤0]·δ(false)[x]
build/qsym observe 'λ(a:ℝ).λ(b:ℝ).weightD(λ(t:ℝ).[a≤t∧t≤b],lebesgueD())'
# λ(a:ℝ). λ(b:ℝ). [a<b]·([a≤x∧x≤b]·(-a+b)⁻¹)·λ[x]
build/qsym observe 'λ(p:ℝ).if 0<p then bindD(weightD(λ(t:ℝ).[0≤t]*p*exp(-p*t),lebesgueD()),λ(x:ℝ).bindD(weightD(λ(t:ℝ).[0≤t]*exp(-t),lebesgueD()),λ(y:ℝ).δ(x+y))) else zeroD(ℝ)'
# λ(p:ℝ). [0<p∧p≠1]·([0≤x]·(p·(-p+1)⁻¹·exp(-p·x)+p·(p-1)⁻¹·exp(-x)))·λ[x]+[p=1]·([0≤x]·(x·exp(-x)))·λ[x]
```

The conditions are those of the program and the signs that a report needs. Every
case has its own report. It is about the parts of the program that are reached,
and a parameter that can only have one value there is replaced by it. If a
polynomial in one parameter is zero only for rational numbers, its sign is asked
for by comparing the parameter with these. Where there is no mass, the law is
empty, everything has failed, and the mean is zero.

A program can have no value for some of the arguments, as it takes the inverse of
zero or the root of a negative number. Then there is no law, either, which is what
`guard` says. If nothing is found for some of the arguments, such as those with
negative weights or an infinite mass, the report is only on the other ones. They
are the domain of the function that is shown, and an assumption in the certificate:

```sh
build/qsym observe 'λ(m:ℝ).λ(v:ℝ).weightD(λ(t:ℝ).exp(-(t-m)^2/(2*v))/sqrt(2*π*v),lebesgueD())'
# λ(m:ℝ). λ(v:ℝ). guard(0<v,(sqrt(2·v·π)⁻¹·exp(-v⁻¹·(1/2)·(-m+x)^2))·λ[x])
build/qsym observe 'λ(a:ℝ).λ(b:ℝ).weightD(λ(t:ℝ).[a≤t∧t≤b]/(b-a),lebesgueD())'
# λ(a:ℝ). λ(b:ℝ). guard(a≠b,[a<b]·([a≤x∧x≤b]·(-a+b)⁻¹)·λ[x])
build/qsym observe 'λ(l:ℝ).weightD(λ(t:ℝ).[0≤t]*exp(-l*t),lebesgueD())'
# λ(l:{l:ℝ | 0<l}). ([0≤x]·(l·exp(-l·x)))·λ[x]
build/qsym observe --expectation 'λ(a:ℝ).guard(0<a,bindD(weightD(λ(t:ℝ).[0<t∧t<1],lebesgueD()),λ(x:ℝ).if 0<x then δ(x^(-1/a)) else δ(0:ℝ)))'
# λ(a:{a:ℝ | 1<a}). a·(a-1)⁻¹
```

An integral has a value only if its integrand has one for all numbers. This is why
the second program has none for `a=b`, although a single number has no weight.

In the certificate the conditions and what follows from them are data. So the
computations are not about real numbers, and Lean does each of them once.
[CellCases.lean](lean/QSym/CellCases.lean) puts the cases together.

## Differentiating an observation

Use `derivR(f)` for the signed derivative of a function `f : ℝ → ℝ`.
The function can compute an observation, such as the first moment of a
distribution that varies with its argument.

```text
derivR(λ(t:ℝ).massD(weightD(λ(y:ℝ).y,δ(t^3))))
λ(t:ℝ). 3·t^2
```

The [Lean semantics](lean/QSym/Derivative.lean) requires a neighbourhood
where the function is defined and a two-sided derivative at the query.
For instance, `(derivR(λ(t:ℝ).if t<0 then -t else t))(0)` is
`undefined(ℝ)`. For piecewise polynomials, qsym checks both slopes and
the value at the query against the two adjacent pieces. Unsolved
queries retain `derivR`.

## Uniform samples mapped through a polynomial

For a uniform draw on [0, 2], the map x³ − 3x decreases on [0, 1]
and increases on [1, 2]. Its density on (−2, 0) receives contributions
from both intervals. Above 0 only the increasing branch contributes.

```sh
build/qsym observe --lean Cubic.lean 'bindD(weightD(λ(x:ℝ).[0≤x∧x≤2]*(1/2),lebesgueD()),λ(x:ℝ).δ(x^3-3*x))'
```

`ImageDensity.Chart.join` combines two adjacent source intervals using
their lengths as weights. It proves the law on bounded measurable tests
and combines the CDFs even when the output intervals overlap. Each leaf
checks its own inverse and orientation. The cubic observer uses exact
rational coefficients and requires the scale of the depressed cubic to be
rational. Otherwise it leaves the input to the other observers.

## Repeated independent draws

A loop with a counted number of rounds can keep a number, which goes on as
`m·x+a` or as `m·x+b` in every round, or the loop fails. What a round draws does
not matter otherwise, so the two ways can be the faces of a coin or an event of
real draws. The number is a natural number, an integer, a fraction or a real one:

```sh
build/qsym observe 'λ(n:ℕ).(μ(k:ℕ×ℤ→Distribution(ℤ)).λ(s:ℕ×ℤ).if get(s,0)=0 then δ(get(s,1)) else addD(scaleD(1/2,k(get(s,0) sub 1,get(s,1)-1)),scaleD(1/2,k(get(s,0) sub 1,get(s,1)+1))))(n,0)'
# λ(n:ℕ). ∑(k:ℕ). choose(n,k)·(1/2)^n·δ(-n+2·k)[x]
```

With m = 1 the paths on which the second way was taken k times end at the same
number, and there are `choose(n,k)` of them. This is zero for k > n. Otherwise a
path is a binary number k < 2^n, whose bits say which way was taken, and its
probability is `p^popcount(k)·(1-p)^(n-popcount(k))`. Both functions are available
for natural numbers.

The notation `radix(m,n,k)` means the sum of m^j over the bits j < n of k that are
set. The bit of weight 1 is bit 0. A loop that starts with s ends with
`s·m^n+a·(m^n-1)/(m-1)+(b-a)·radix(m,n,k)`, and `radix(2,n,k)` is k. In general there
are gaps between these numbers. The proof is about the bits, and it is the same for
every program: the certificate only says what one round is, and what the first and
the last numbers are. [RoundLaws.lean](lean/QSym/RoundLaws.lean) has these theorems.

If there are more ways to go on there is no such law, but the mean of the number
follows from its mean after one round. A loop without any rounds does not look at the
probabilities. So one whose rounds all fail for some of the parameters still has a
result for n = 0.

A sum over a range whose weights are `choose(n,i)·a^i·b^(n-i)`, with a factor `c^n` or
without, is such a loop: it counts how many of n coins fall on one side. A test of the
parameters can stand in front of a loop, if everything fails without it or if there is
nothing. It becomes a condition on the law, the mean and the share of the failures.
[RoundKernels.lean](lean/QSym/RoundKernels.lean) has both.

```sh
build/qsym observe --markers 'λ(n:ℕ).λ(p:ℝ).if 0≤p∧p≤1 then rangeD(n+1,λ(i:ℕ).scaleD((choose(n,i):ℝ)*p^i*(1-p)^(n sub i),δ(δ(i)))) else δ(zeroD(ℕ))'
# λ(n:ℕ). λ(p:ℝ). [0≤p∧p≤1]·∑(k:ℕ). [k≤n]·choose(n,k)·p^k·(-p+1)^(n-k)·δ(k)[x]
```

Real-valued retries with a constant shift give a geometric series of
point masses. For instance, stopping at 7 with probability 1/2 and adding
one after each retry gives `∑(i:ℕ). (1/2)^(i+1)·δ(7+i)[r]`. Real lattice
membership also checks the direction and spacing of the progression.

A program can test a geometric index before it returns a point. With the
test `1000≤i∧i<1500` one part of the series is left, and neither the work
nor the certificate grows with the bounds. If a program returns finitely
many points its law is finite, also for two indices, as in `δ(2*j<i)`. There
the first index has finitely many rows of its own. Behind them each of its
remainders modulo a small number is one case, in which lines such as
j = 3·t+1 divide the second index. A certificate lists these lines.

The weights can depend on parameters if the index is only compared. The sum is
divided where a comparison changes. The numbers between two such places have
one mass together, and the program behind them is read once:

```sh
build/qsym observe --markers 'λ(p:ℝ).if 0<p∧p≤1 then sumD(λ(n:ℕ).scaleD(p*(1-p)^n,if 3≤n then δ(δ((2*p+1)/p)) else zeroD(Distribution(ℝ)))) else δ(zeroD(ℝ))'
# λ(p:ℝ). [0<p∧p<1]·δ((2·p+1)·p⁻¹)[x]
```

The point can also depend on the sum of several independent indices. The
sum of draws with rates 1/2 and 2/3 has the law
`∑(i:ℕ). ((2/3)^(i+1)-(1/2)^(i+1))·δ(i)[r]`, and the rates of Poisson draws
add up. Such a report compares the program with one series. The program has
every integral that this series has, its mass and its mean among them. For a
test that changes sign the sum over several indices can also have a value
where the single series does not converge, and the report leaves that open.

## The largest or the smallest number

A loop can draw a number in every round and keep the largest one, or the smallest one.
The numbers are uniform between two rational bounds, or they have a normal law. There can
be a parameter for how many there are. The first one comes from a draw of its own, which
can have another law, or it is a constant. Then the constant can be left with a
probability:

```sh
build/qsym observe 'λ(n:ℕ).(μ₀(k:ℕ×ℝ→Distribution(ℝ)).λ(s:ℕ×ℝ).if get(s,0)=0 then δ(get(s,1)) else bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(y:ℝ).k((get(s,0) sub 1,if get(s,1)<y then y else get(s,1)))))((n,1/2))'
# λ(n:ℕ). ([1/2<x∧x≤1]·(n·x^(n-1)))·λ[x]+(1/2)^n·δ(1/2)[x]
```

The rounds can also be written out one after the other, and the loop can count up. There
is a mean for all uniform numbers. For normal numbers there is one if two or three of them
are drawn from the same law and nothing else is compared with them.

What a function of the last number is worth is found one round after the other in
[Folds.lean](lean/QSym/Folds.lean). A certificate says that the loop does such a round for
every number that it can keep. [Extremes.lean](lean/QSym/Extremes.lean) has the densities
and the means.

## Loops with finitely many states

If it is written out how many rounds there are, a loop can draw anything in its rounds, as
long as this only leads to finitely many states. A state consists of truth values and
numbers, which can also change with the number of the round, as `2*i+1` does. Real numbers
that were drawn before can be kept if they are only compared with constants. Then there is
a state for every side on which they can be:

```sh
build/qsym observe 'bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(x:ℝ).(μ₀(k:ℕ×𝔹×ℝ→Distribution(𝔹)).λ(s:ℕ×𝔹×ℝ).if get(s,0)=0 then δ(get(s,1)) else if get(s,2)<1/3 then bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(y:ℝ).k((get(s,0) sub 1,¬get(s,1),y))) else k((get(s,0) sub 1,get(s,1),get(s,2))))((12,false,x)))'
# 132860/531441·δ(true)[x]+398581/531441·δ(false)[x]
```

A round can return a result or fail, and programs can stand in front of the loop and behind
it. There can be up to 1000 rounds and 64 states. The certificate says for each state what a
round draws there, and where this leads. The weights after the last round are natural
numbers over one denominator, which Lean finds by computation.
[Chains.lean](lean/QSym/Chains.lean) has the theorem.

## Rows that a loop fills

A loop can write one entry of a row in every round, append one, or be a function
that appends an entry to the row that it returned for the number below. If this
entry can depend on the number of the round, but not on the entries before, the row
has independent entries. What a round draws is a program of its own. An entry can
have finitely many values or a density, and its law and its mean are found as those
of any other program:

```sh
build/qsym observe 'λ(n:ℕ).(μ₀(k:ℕ×(ℕ×(ℕ→ℝ))→Distribution(ℕ×(ℕ→ℝ))).λ(s:ℕ×(ℕ×(ℕ→ℝ))).if get(s,0)<n then bindD(weightD(λ(u:ℝ).[0≤u∧u≤1],lebesgueD()),λ(u:ℝ).k((get(s,0)+1,(n,λ(i:ℕ).guard(i<n,if i=get(s,0) then i+2*u else get(get(s,1),1)(i)))))) else δ(get(s,1)))((0,(n,λ(i:ℕ).undefined(ℝ))))'
# λ(n:ℕ). ∏(i<n). (([i≤x[i]∧x[i]≤i+2]·(1/2))·λ[x[i]])
```

With `--expectation` this is `[i+1 for i in 0..n]`. A loop can keep other numbers beside
the row, which every round changes in the same way. In round i they are `s+c·i`, `s·c^i`
or `s^(c^i)`. Rounds can fail for a marked law, and lost rounds only change the mass. A
row without draws is `δ([v for i in 0..n])`, where v can depend on i.

A round can write entries of several rows if they do not depend on each other, and a
program can return several rows and numbers that are independent. Then its law is the
product of theirs. What is not returned is left out.

```sh
build/qsym observe 'λ(n:ℕ).(μ₀(k:ℕ×(ℕ×(ℕ→ℝ))×(ℕ×(ℕ→ℤ))→Distribution((ℕ×(ℕ→ℝ))×(ℕ×(ℕ→ℤ)))).λ(s:ℕ×(ℕ×(ℕ→ℝ))×(ℕ×(ℕ→ℤ))).if get(s,0)<n then bindD(addD(scaleD(1/3,δ((1:ℤ))),scaleD(2/3,δ((0:ℤ)))),λ(b:ℤ).bindD(weightD(λ(u:ℝ).[0≤u∧u≤1],lebesgueD()),λ(u:ℝ).k((get(s,0)+1,(n,λ(i:ℕ).guard(i<n,if i=get(s,0) then i+2*u else get(get(s,1),1)(i))),(n,λ(i:ℕ).guard(i<n,if i=get(s,0) then b else get(get(s,2),1)(i))))))) else δ((get(s,1),get(s,2))))((0,(n,λ(i:ℕ).undefined(ℝ)),(n,λ(i:ℕ).undefined(ℤ))))'
# λ(n:ℕ). ∏(i<n). ((([i≤get(x,0)[i]∧get(x,0)[i]≤i+2]·(1/2))·λ[get(x,0)[i]])·(2/3·δ(0)[get(x,1)[i]]+1/3·δ(1)[get(x,1)[i]]))
```

The certificate does not grow with the number of rounds. It says what the law of entry i
is, what one round does, and what the first and the last states are.
[RowLoop.lean](lean/QSym/RowLoop.lean) has the theorems on such loops. A loop is a limit:
[LoopBody.lean](lean/QSym/LoopBody.lean) shows that it does not change any more once a test
of it has a value, as the law of a body only puts the laws of its calls together. By
[RowLaw.lean](lean/QSym/RowLaw.lean) the independent product of the laws is that of the
row, for all tests if the entries have finitely many values, and for bounded measurable
tests otherwise. [SourceLaw.lean](lean/QSym/SourceLaw.lean) does the same for all that a
program draws.

A program can also return one of finitely many rows. Short ones are written out, and they can
have different lengths. A row whose length depends on parameters, or a long one, can have one
value at all places, which is drawn before:

```sh
build/qsym observe 'λ(n:ℕ).bindD(addD(scaleD(1/3,δ((1:ℤ))),scaleD(2/3,δ((4:ℤ)))),λ(k:ℤ).δ((n,λ(i:ℕ).guard(i<n,k))))'
# λ(n:ℕ). 1/3·δ([1 for i in 0..n])[x]+2/3·δ([4 for i in 0..n])[x]
```

A row is a pair of its length and a function that is not defined behind the end. If the
function goes on there, the pair is no row, and there is no such report.

## Loops that read a row

A loop can read a row that was drawn before it, one entry in every round. If it only
remembers one of finitely many things, it is an automaton that reads the entries. Its law is
a power of a matrix, where the exponent is the length of the row. This loop looks for two
entries in a row that are true:

```sh
build/qsym observe --markers 'λ(n:ℕ).bindD((μ₀(k:ℕ→Distribution(ℕ×(ℕ→𝔹))).λ(m:ℕ).if m=0 then δ((0,λ(i:ℕ).undefined(𝔹))) else bindD(k(m sub 1),λ(r:ℕ×(ℕ→𝔹)).bindD(addD(scaleD(1/3,δ(true)),scaleD(2/3,δ(false))),λ(b:𝔹).δ((get(r,0)+1,λ(i:ℕ).guard(i<get(r,0)+1,if i<get(r,0) then get(r,1)(i) else b))))))(n),λ(r:ℕ×(ℕ→𝔹)).(μ(k:ℕ×ℤ→Distribution(Distribution(𝔹))).λ(s:ℕ×ℤ).if get(s,0)<get(r,0) then if get(r,1)(get(s,0)) then if get(s,1)=1 then δ(δ(true)) else k((get(s,0)+1,1)) else k((get(s,0)+1,0)) else δ(δ(false)))((0,0)))'
# λ(n:ℕ). (1-get(((2,1,0),(2,0,1),(0,0,3))^n@(0,0,1),0)/3^n)·δ(0)[x]+get(((2,1,0),(2,0,1),(0,0,3))^n@(0,0,1),0)/3^n·δ(1)[x]
```

Loops of these forms have such reports, too:

- An entry adds one to a number or takes one from it, and the loop stops below a barrier.
  At the end the number can have to be a certain one. The law is that of such walks.
- Every entry changes a number in the same way in all rounds, and the loop returns what
  becomes of it. The law is that of a loop that draws the entries itself.
- The loop looks for a word in the row. The places at which it looks begin at 0 and can end
  before the last one at which the word has place. The word can be written out, or it can be
  another row, which was drawn before. Then the lengths of both have to be numbers.
- The loop takes the first entry away from the row in every round, and does not count.
- Several rows are joined, and the loop reads the entries of all of them. They must have
  the same law. The joined row can also be the result.

The rows can have hundreds of entries. Then the program is not written out for all of them,
and neither is the certificate. If a program does not use what it draws, its result is a point.

For every state of the automaton the certificate says what the loop does if there is no entry
left, and what it does for each value of the next one. By
[RowScan.lean](lean/QSym/RowScan.lean) the loop then returns what the automaton says of the
list of the entries, and [JoinedRows.lean](lean/QSym/JoinedRows.lean) puts independent rows
together. The rest is a statement on independent letters, as in
[the table command](README.md#finite-state-observations).
[RandomWord.lean](lean/QSym/RandomWord.lean) has the sum over all words that can be drawn.
