// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.sampling;

import qsym.binding : Bindings, BoundNode, BoundOp, BoundTerm;
import qsym.finite : observedSupport, WeightedAtom;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, weight;
import qsym.ir : Arena, BigInt, Builtin, Number, Op, Rational, Sort;
import qsym.types : TypeKind;
import qsym.uniformreport : Interval, interval, intervalMask;
import std.exception : enforce;
import std.math : isFinite, sqrt;
import std.mathspecial : normalDistributionInverse;
import std.random : uniform;

@safe:

struct Outcome {
    Rational[] values;
    bool error;
    real[] numeric;
    ulong frequency = 1;
}

// Keep the cut points exact, even when a probability is much smaller than
// machine epsilon. Refine the random binary fraction only at ambiguous cuts.
private struct Cut {
    uint prefix;
    Rational probability;

    this(Rational p) {
        probability = p;
        prefix = cast(uint)((p.numerator << 32) / p.denominator).toLong();
    }

    bool above(uint bits, ref BigInt lower, ref BigInt scale) {
        if (prefix != bits) return prefix > bits;
        if (!scale) {
            lower = BigInt(bits);
            scale = BigInt(1) << 32;
        }
        while (true) {
            auto scaled = probability.numerator * scale;
            auto left = probability.denominator * lower;
            if (left >= scaled) return false;
            if (left + probability.denominator <= scaled) return true;
            lower = (lower << 32) + uniform!("[)")(0UL, 1UL << 32);
            scale <<= 32;
        }
    }
}

private struct FiniteLaw {
    Outcome[] atoms;
    Cut[] cuts;

    size_t draw() {
        if (!cuts.length) return 0;
        size_t lo = 0, hi = cuts.length;
        auto bits = cast(uint)uniform!("[)")(0UL, 1UL << 32);
        BigInt lower, scale;
        while (lo < hi) {
            auto mid = lo + (hi - lo) / 2;
            if (cuts[mid].above(bits, lower, scale)) hi = mid;
            else lo = mid + 1;
        }
        return lo;
    }
}

// The closed qsym kernel has already accounted for observations, assertions
// and termination. Normalize its outer mass, keeping errors in the population.
private bool finiteLaw(Arena arena, FunctionResult result, bool tagged, out FiniteLaw law) {
    auto b = result.bindings;
    WeightedAtom[] support;
    if (result.scalarOnly || result.exhausted) return false;
    if (!observedSupport(arena, b, result.reduction.output, support)) {
        // A guarded sum may have no direct sampling procedure even when
        // its action on arbitrary tests gives an exact finite law.
        import qsym.binding : BindingResult;
        import qsym.finite : probeSupport;
        bool flattened;
        if (!probeSupport(arena,b,result.reduction.output,tagged,support,
                          new BindingResult,flattened)) return false;
    }

    Rational scalar(BoundTerm value) {
        auto n = b.node(value);
        enforce(n.op == BoundOp.scalar, "simulation requires scalar components");
        auto t = arena.at(n.data);
        auto v = arena.view(t);
        if (v.op == Op.boolLit) return Rational(v.value);
        Number c;
        enforce(b.literalNumber(t,c) && c.im.zero, "simulation requires real values");
        return c.re;
    }

    Rational[] cumulative;
    Rational total;
    foreach (atom; support) {
        enforce(atom.weight >= Rational(0), "simulation encountered a negative mass");
        if (atom.weight.zero) continue;
        total = total + atom.weight;
        cumulative ~= total;
        auto value = b.at(b.node(atom.dirac).a);
        if (tagged) {
            if (b.node(value).op == BoundOp.distributionZero) {
                law.atoms ~= Outcome(null, true);
                continue;
            }
            enforce(b.node(value).op == BoundOp.distributionDirac, "invalid simulation outcome");
            value = b.at(b.node(value).a);
        }
        Outcome sample;
        if (b.node(value).op != BoundOp.scalar) {
            auto n = b.node(value);
            while (n.op == BoundOp.pair || n.op == BoundOp.vectorCons) {
                sample.values ~= scalar(b.at(n.a));
                n = b.node(b.at(n.b));
            }
            enforce(n.op == BoundOp.unit || n.op == BoundOp.vectorNil, "invalid sample tuple");
        } else sample.values ~= scalar(value);
        law.atoms ~= sample;
    }
    foreach (i, end; cumulative)
        if (i + 1 < cumulative.length) law.cuts ~= Cut(end / total);
    return true;
}

private real approximate(Rational q) {
    import std.conv : to;
    auto value = to!real(to!string(q.numerator)) / to!real(to!string(q.denominator));
    enforce(isFinite(value) && (q.zero || value != 0), "numeric sampling literal out of range");
    return value;
}

private real openUnit() { return uniform!"()"(0.0L, 1.0L); }

/// Compile a numeric interpreter for a reduced, closed distribution. Each
/// bind samples exactly once, even if its variable occurs in multiple outputs.
/// Leaf densities must have unit mass. For weights and mixtures carry a
/// rational upper bound on the mass through the whole kernel. A rejected
/// proposal retries the whole draw, never just the current continuation.
private final class NumericLaw {
    private {
        Arena a;
        Bindings b;
        bool tagged;
        alias Scalar = real delegate();
        enum Status { value, error, reject }
        alias Trial = Status delegate();
        Trial run;

        // A trial's unrejected law times bound equals the encoded measure.
        struct Proposal {
            Trial trial;
            Rational bound = Rational(1);
        }

        static Trial choose(Rational probability, Trial yes, Trial no) {
            if (probability.zero) return no;
            if (probability.one) return yes;
            auto cut = Cut(probability);
            return () {
                BigInt lower, scale;
                auto bits = cast(uint)uniform!"[)"(0UL, 1UL << 32);
                return cut.above(bits,lower,scale) ? yes() : no();
            };
        }


        // Shared across mentions of one de Bruijn index, never across binds.
        class Cell { real value; }
        Cell[] locals;

        BoundNode node(uint id) { return b.node(b.at(id)); }

        static real checked(real x, bool integer) {
            enforce(isFinite(x), "numeric overflow while sampling");
            if (integer) enforce(-0x1p53L < x && x < 0x1p53L, "integer sampling exceeds exact precision");
            return x;
        }

        Scalar scalar(uint id) {
            auto n = node(id);
            if (n.op == BoundOp.variable) {
                enforce(n.data < locals.length, "open sampling expression");
                auto cell = locals[$-1-n.data];
                return () => cell.value;
            }
            if (n.op == BoundOp.scalar) {
                auto t = a.at(n.data);
                auto v = a.view(t);
                Number c;
                if (v.op == Op.boolLit) c = Number(v.value);
                else enforce(b.literalNumber(t,c) && c.im.zero, "non-numeric sampling literal");
                auto constant = checked(approximate(c.re), c.re.integral);
                if (!c.re.integral) continuous = true;
                return () => constant;
            }
            enforce(n.op == BoundOp.primitive, "unsupported scalar in qsym distribution");
            auto op = a.view(a.at(n.data));
            auto x = scalar(n.a);
            auto code = op.op == Op.builtin ? cast(Builtin)op.value : Builtin.invalid;
            if (code == Builtin.castNZ || code == Builtin.castZQ || code == Builtin.castQR)
                return x;
            if (op.op == Op.not_) return () => cast(real)!x();
            if (op.op == Op.abs) {
                import std.math : abs;
                return () => abs(x());
            }
            if (op.op == Op.inv || code == Builtin.invQ) {
                continuous = true;
                return () => checked(1 / x(), false);
            }
            auto integer = op.sort == Sort.integer || op.sort == Sort.natural;
            if (op.op == Op.pow) {
                auto exponent = op.value;
                if (exponent < 0) continuous = true;
                return () => checked(x() ^^ exponent, integer);
            }
            enforce(n.b != uint.max, "unsupported unary operation in qsym distribution");
            auto y = scalar(n.b);
            if (op.op == Op.add || code == Builtin.addZ || code == Builtin.addN || code == Builtin.addQ)
                return () => checked(x() + y(), integer);
            if (op.op == Op.mul || code == Builtin.mulZ || code == Builtin.mulN || code == Builtin.mulQ)
                return () => checked(x() * y(), integer);
            if (op.op == Op.le || code == Builtin.leZ || code == Builtin.leN || code == Builtin.leQ)
                return () => cast(real)(x() <= y());
            if (op.op == Op.lt || code == Builtin.ltZ || code == Builtin.ltN || code == Builtin.ltQ)
                return () => cast(real)(x() < y());
            if (op.op == Op.and_) return () => cast(real)(x() && y());
            if (op.op == Op.or_) return () => cast(real)(x() || y());
            throw new Exception("unsupported binary operation in qsym distribution");
        }

        // Invert elementary survival functions. For s(x)=exp(-a·x^k) the
        // density must be exactly -s'(x) on the positive half-line. This
        // covers exponential and Rayleigh laws as well as higher powers.
        // Also accept two equally weighted reflected exponentials and
        // s(x)=(lo/x)^k. Check the coefficient before composing a mixture.
        Scalar inverseTail(uint id) {
            import std.math : log;
            bool primitive(BoundNode n, Op op) {
                return n.op == BoundOp.primitive && a.view(a.at(n.data)).op == op;
            }
            bool literal(BoundNode n, out Rational value) {
                Number c;
                if (n.op != BoundOp.scalar || !b.literalNumber(a.at(n.data),c) ||
                    !c.im.zero || c.re.words > 32) return false;
                value = c.re;
                return true;
            }
            bool local(BoundNode n) { return n.op == BoundOp.variable && n.data == 0; }

            // Decompose c · x^k · f(x), with at most one residual factor.
            uint budget = 64;
            bool product(uint i, ref Rational c, ref long k, ref uint residual) {
                if (!budget) return false;
                --budget;
                auto n = node(i);
                if (primitive(n,Op.mul))
                    return product(n.a,c,k,residual) && product(n.b,c,k,residual);
                Rational factor;
                if (literal(n,factor)) {
                    c = c*factor;
                    return c.words <= 64;
                }
                auto base = primitive(n,Op.inv) ? node(n.a) : n;
                auto power = primitive(base,Op.pow) ? a.view(a.at(base.data)).value : 1;
                if (local(primitive(base,Op.pow) ? node(base.a) : base)) {
                    k += primitive(n,Op.inv) ? -power : power;
                    return true;
                }
                if (residual != uint.max) return false;
                residual = i;
                return true;
            }

            auto d = node(id);
            if (node(d.b).op != BoundOp.distributionLebesgue || node(d.a).op != BoundOp.lambda)
                return null;
            auto body = node(d.a).a;
            bool half = primitive(node(body),Op.mask);
            Rational lo;
            if (half) {
                auto guard = node(node(body).a);
                if (!primitive(guard,Op.le) || !literal(node(guard.a),lo) || !local(node(guard.b)))
                    return null;
                body = node(body).b;
            }
            auto c = Rational(1);
            long degree;
            uint extra = uint.max;
            if (!product(body,c,degree,extra) || c <= Rational(0)) return null;
            if (extra == uint.max) {
                auto k = -degree - 1;
                if (!half || lo <= Rational(0) || k <= 0 || k > 64) return null;
                auto height = Rational(k);
                foreach (_; 0 .. k) height = height*lo;
                if (height != c) return null;
                auto lower = approximate(lo);
                return () => checked(lower / openUnit() ^^ (1.0L/k), false);
            }
            auto exponential = node(extra);
            if (!primitive(exponential,Op.builtin) || a.view(a.at(exponential.data)).value != Builtin.expR)
                return null;
            auto rate = Rational(-1);
            long k;
            uint distance = uint.max;
            if (!product(exponential.a,rate,k,distance) || rate <= Rational(0)) return null;
            auto alpha = approximate(rate);
            if (half) {
                if (!lo.zero || distance != uint.max || k <= 0 || degree != k-1 || c != rate*Rational(k))
                    return null;
                return () => checked((-log(openUnit())/alpha) ^^ (1.0L/k), false);
            }
            if (degree || k || distance == uint.max || !primitive(node(distance),Op.abs) ||
                c*Rational(2) != rate) return null;
            auto x = node(node(distance).a);
            Rational offset;
            if (primitive(x,Op.add)) {
                auto left = node(x.a), right = node(x.b);
                if (!literal(local(left) ? right : left,offset)) return null;
                x = local(left) ? left : right;
            }
            if (!local(x)) return null;
            auto center = -approximate(offset);
            return () => checked(center + (uniform(0,2) ? 1 : -1)*log(openUnit())/alpha, false);
        }

        Scalar density(uint id) {
            continuous = true;
            Interval u;
            if (interval(a,b,id,u)) {
                auto lo = approximate(u.lo), width = approximate(u.width);
                return () => checked(lo + width * openUnit(), false);
            }
            Gaussian g;
            if (weight(a,b,node(id),g)) {
                auto mu = approximate(g.mean), sigma = sqrt(approximate(g.variance));
                return () => checked(mu + sigma * normalDistributionInverse(openUnit()), false);
            }
            if (auto sample = inverseTail(id)) return sample;
            throw new Exception("simulation cannot sample this qsym density");
        }

        alias Continuation = Proposal delegate(Scalar);
        Proposal bind(Scalar draw, Cell[] scopeCells, uint body, Continuation nextStep) {
            auto cell = new Cell;
            auto saved = locals;
            locals = scopeCells ~ cell;
            scope(exit) locals = saved;
            auto next = distribution(body,nextStep);
            return Proposal(() {
                cell.value = draw();
                return next.trial();
            }, next.bound);
        }

        // A uniform integer proposal has reciprocal cardinality per index.
        // Include the whole interval's weight in the proposal bound.
        Proposal counting(uint id, Continuation nextStep) {
            auto sum = node(id);
            enforce(node(sum.a).op == BoundOp.lambda &&
                    b.typePool.view(b.typePool.view(b.type(b.at(sum.a))).fields[0]).kind == TypeKind.integer,
                    "unsupported scaled qsym distribution");
            auto body = node(sum.a).a;
            auto guard = node(body);
            while (guard.op == BoundOp.distributionBind) guard = node(guard.a);
            Interval u;
            Rational h;
            if (guard.op == BoundOp.conditional && node(guard.c).op == BoundOp.distributionZero) {
                enforce(intervalMask(a,b,guard.a,u,h,true), "unsupported integer sampling guard");
            } else {
                auto term = node(body);
                enforce(term.op == BoundOp.distributionScale && intervalMask(a,b,term.a,u,h,true),
                        "unsupported integer sampling mask");
                body = term.b;
            }
            enforce(u.lo.integral && u.hi.integral && u.lo <= u.hi && h > Rational(0),
                    "simulation requires a positive integer interval weight");
            auto lo = cast(long)checked(approximate(u.lo), true);
            auto hi = cast(long)checked(approximate(u.hi), true);
            auto proposal = bind(() => cast(real)uniform!"[]"(lo,hi), locals, body, nextStep);
            proposal.bound = proposal.bound * h * (u.width + Rational(1));
            return proposal;
        }

        Proposal output(Scalar[] components) {
            enforce(components.length == values.length, "wrong sample arity");
            return Proposal(() {
                foreach (i, read; components) values[i] = read();
                return Status.value;
            });
        }

        Proposal distribution(uint id, Continuation nextStep = null) {
            auto n = node(id);
            switch (n.op) {
                case BoundOp.distributionWeight:
                    if (nextStep) return nextStep(density(id));
                    enforce(!tagged, "missing sample outcome marker");
                    return output([density(id)]);
                case BoundOp.distributionBind:
                    enforce(node(n.b).op == BoundOp.lambda, "unsupported qsym continuation");
                    auto scopeCells = locals;
                    return distribution(n.a,draw => bind(draw,scopeCells,node(n.b).a,nextStep));
                case BoundOp.distributionSum:
                    return counting(id,nextStep);
                case BoundOp.distributionRange: {
                    auto length = node(n.a), rows = node(n.b);
                    Number count;
                    enforce(length.op == BoundOp.scalar && b.literalNumber(a.at(length.data),count) &&
                            rows.op == BoundOp.lambda, "simulation needs a fixed finite choice");
                    auto size = cast(long)checked(approximate(count.re), true);
                    if (!size) return Proposal(() => Status.reject, Rational(0));
                    auto proposal = bind(() => cast(real)uniform!"[)"(0L,size), locals, rows.a, nextStep);
                    proposal.bound = proposal.bound * count.re;
                    return proposal;
                }
                case BoundOp.distributionZero:
                    return Proposal(() => Status.reject, Rational(0));
                case BoundOp.distributionAdd: {
                    auto left = distribution(n.a,nextStep), right = distribution(n.b,nextStep);
                    if (left.bound.zero) return right;
                    if (right.bound.zero) return left;
                    auto total = left.bound + right.bound;
                    return Proposal(choose(left.bound / total,left.trial,right.trial), total);
                }
                case BoundOp.distributionScale:
                    auto factor = node(n.a);
                    Number c;
                    enforce(factor.op == BoundOp.scalar && b.literalNumber(a.at(factor.data),c) &&
                            c.im.zero && c.re >= Rational(0), "invalid qsym sampling weight");
                    auto child = distribution(n.b,nextStep);
                    child.bound = c.re * child.bound;
                    return child;
                case BoundOp.conditional: {
                    auto test = scalar(n.a);
                    auto yes = distribution(n.b,nextStep), no = distribution(n.c,nextStep);
                    auto bound = yes.bound > no.bound ? yes.bound : no.bound;
                    if (bound.zero) return yes;
                    auto thenTrial = choose(yes.bound/bound,yes.trial,() => Status.reject);
                    auto elseTrial = choose(no.bound/bound,no.trial,() => Status.reject);
                    return Proposal(() => test() ? thenTrial() : elseTrial(), bound);
                }
                case BoundOp.distributionDirac:
                    if (nextStep) return nextStep(scalar(n.a));
                    auto value = node(n.a);
                    if (tagged) {
                        if (value.op == BoundOp.distributionZero) return Proposal(() => Status.error);
                        enforce(value.op == BoundOp.distributionDirac, "invalid simulation outcome");
                        value = node(value.a);
                    }
                    Scalar[] parts;
                    if (value.op == BoundOp.pair || value.op == BoundOp.vectorCons ||
                        value.op == BoundOp.unit || value.op == BoundOp.vectorNil) {
                        while (value.op == BoundOp.pair || value.op == BoundOp.vectorCons) {
                            parts ~= scalar(value.a);
                            value = node(value.b);
                        }
                        enforce(value.op == BoundOp.unit || value.op == BoundOp.vectorNil, "invalid sample tuple");
                    } else parts ~= scalar(tagged ? node(n.a).a : n.a);
                    return output(parts);
                default:
                    throw new Exception("simulation cannot sample this residual qsym distribution");
            }
        }
    }

    real[] values;
    bool continuous;

    this(Arena arena, FunctionResult result, bool tagged, size_t arity) {
        enforce(!result.scalarOnly && !result.exhausted, "incomplete qsym distribution");
        this.a = arena;
        this.b = result.bindings;
        this.tagged = tagged;
        values.length = arity;
        auto proposal = distribution(result.reduction.output.id);
        enforce(!proposal.bound.zero, "cannot sample a zero-mass distribution");
        run = proposal.trial;
    }

    // A zero result from the finite solver is conclusive. Rejection sampling
    // cannot distinguish a rare observation from an impossible one.
    bool draw(size_t budget = 100_000) {
        foreach (_; 0 .. budget) {
            auto status = run();
            if (status != Status.reject) return status == Status.value;
        }
        throw new Exception("simulation exhausted the rejection budget");
    }
}

/// Stream the reduced kernel, accumulating repeated exact atoms just once
/// when their order is immaterial. Numeric samples are borrowed until next().
final class Samples {
    private {
        FiniteLaw law;
        NumericLaw numeric;
        ulong remaining;
        ulong[] frequencies;
        size_t position, arity;
    }

    this(Arena arena, FunctionResult result, bool tagged, size_t arity, ulong count, bool group = false) {
        enforce(count > 0, "simulation count must be positive");
        this.arity = arity;
        remaining = count;
        if (!finiteLaw(arena,result,tagged,law)) {
            numeric = new NumericLaw(arena,result,tagged,arity);
            return;
        }
        foreach (atom; law.atoms)
            enforce(atom.error || atom.values.length == arity, "wrong sample arity");
        if (empty) remaining = 0;
        else if (group) {
            frequencies.length = law.atoms.length;
            foreach (_; 0 .. count) ++frequencies[law.draw()];
        }
    }

    bool empty() const { return !numeric && !law.atoms.length; }

    bool next(out Outcome sample) {
        if (!remaining) return false;
        if (numeric) {
            if (!numeric.draw()) sample.error = true;
            else if (numeric.continuous) sample.numeric = numeric.values;
            else foreach (x; numeric.values) sample.values ~= Rational(cast(long)x);
        } else if (frequencies.length) {
            while (!frequencies[position]) ++position;
            sample = law.atoms[position];
            sample.frequency = frequencies[position++];
        } else sample = law.atoms[law.draw()];
        remaining -= sample.frequency;
        return true;
    }

    /// Empirical mean conditional on non-error outcomes. Keep the exact
    /// accumulator for rational atoms and wide integer draws.
    Outcome mean() {
        auto sums = new Rational[](arity);
        auto means = new real[](arity);
        means[] = 0;
        ulong successes;
        Outcome sample;
        while (next(sample)) {
            if (sample.error) continue;
            successes += sample.frequency;
            foreach (j,x; sample.numeric) means[j] += (x-means[j])/successes;
            foreach (j,q; sample.values) {
                auto n = Rational(BigInt(sample.frequency),BigInt(1));
                sums[j] = sums[j] + n*q;
            }
        }
        if (!successes) return Outcome(null,true);
        if (numeric && numeric.continuous) return Outcome(null,false,means);
        auto n = Rational(BigInt(successes),BigInt(1));
        foreach (ref q; sums) q = q/n;
        return Outcome(sums);
    }
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    import std.exception : assertThrown;
    auto session = Session.open(), a = session.arena;
    FunctionResult reduce(string term) {
        FunctionSyntax syntax;
        return syntax.run(a,term);
    }
    NumericLaw sampler(string term, size_t arity = 1, bool tagged = false) {
        return new NumericLaw(a,reduce(term),tagged,arity);
    }
    string law(string pdf) { return "weightD(λ(x:ℝ)." ~ pdf ~ ",lebesgueD())"; }

    // A zero measure rejects, whereas a Dirac at a zero measure is a
    // retained error. Every successful draw uses the same x on both axes.
    auto unit = law("[0≤x∧x≤1]");
    auto conditioned = sampler("bindD(" ~ unit ~
        ",λ(x:ℝ).if x≤1/2 then δ((x,x+1)) else zeroD((ℝ)^(2)))", 2);
    foreach (_; 0 .. 16) {
        assert(conditioned.draw());
        auto x = conditioned.values[0];
        assert(0 <= x && x <= 0.5L && x+1 == conditioned.values[1]);
    }
    auto failure = sampler("bindD(" ~ unit ~ ",λ(x:ℝ).δ(zeroD(ℝ)))",1,true);
    assert(!failure.draw());
    auto impossible = sampler("bindD(" ~ unit ~ ",λ(x:ℝ).if x<0 then δ(x) else zeroD(ℝ))");
    assertThrown(impossible.draw(4));
    auto mixture = sampler("addD(scaleD(0,δ((2:ℝ))),scaleD(3," ~ unit ~ "))");
    assert(mixture.draw() && mixture.values[0] <= 1);
    auto integers = sampler("sumD(λ(i:ℤ).if -1000≤i∧i≤400 then δ(i) else zeroD(ℤ))");
    assert(integers.draw() && -1000 <= integers.values[0] && integers.values[0] <= 400);

    foreach (pdf; ["[0≤x]*2*exp(-2*x)", "[0≤x]*x*exp(-x^2/2)",
                  "[0≤x]*3*x^2*exp(-x^3)"]) {
        auto draw = sampler(law(pdf));
        assert(draw.draw() && draw.values[0] >= 0);
    }
    auto powerTail = sampler(law("[2≤x]*8/(x^3)"));
    assert(powerTail.draw() && powerTail.values[0] >= 2);
    assert(sampler(law("exp(-abs(x-2))/2")).draw());
    assert(sampler(law("exp(-x^2/2)/sqrt(2*π)")).draw());
    // Reject unsupported or incorrectly normalized densities. Silently
    // renormalizing a subterm could reweight branches in a mixture.
    foreach (pdf; ["[0≤x]*exp(-2*x)", "[0≤x]*x*exp(-x^3)", "[2≤x]*7/(x^3)",
                  "exp(-abs(x-2))", "[0≤x∧x≤1]*2"])
        assertThrown(sampler(law(pdf)));
}
