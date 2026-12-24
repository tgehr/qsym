module qsym.seriesreport;

import qsym.binding : Bindings, BoundNode, BoundOp, BoundTerm;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Op, Rational, Sort;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.orbit : LatticeCDF, LatticeLaw, Reader, power;
import qsym.realterm : Polynomial, RealForm, RealTerms, rationalForm;
import qsym.report : ObservedTerms, Report;
import qsym.types : TypeId, TypeKind;
import std.conv : text;
import std.string : replace;

@safe:

private enum names = "Distribution.Series.";
private Rational one() { return Rational(1); }
private RealForm numeral(Rational q) { return rationalForm(q); }

/// The weights p·c(n)·qⁿ of a law, where the c(n) are the coefficients of a
/// power series with a known sum, as in `Series.Weight`.
package struct Weight {
    enum Kind { geometric, factorial, next, pascal, rising, cut, mixture }
    Kind kind;
    uint column;       // of a binomial
    Rational order;    // of a rising factorial
    long count;        // of the first terms of a geometric series
    Mixture* mixture;  // of the rates of several geometric draws
    RealForm p, q;     // over the constants
    RealTerms constants;
    // p is a number times the exponential of one and other constants.
    Rational factor, exponent;
    private RealForm exponential, others;
    private string printed;  // the other constants in the syntax of qsym
    private bool unprinted;  // or that there is none

    string lean() const {
        final switch (kind) {
            case Kind.geometric: return names ~ "Weight.geometric";
            case Kind.factorial: return names ~ "Weight.factorial";
            case Kind.next: return names ~ "Weight.next";
            case Kind.pascal: return text("(",names,"Weight.pascal ",column,")");
            case Kind.rising: return "(" ~ names ~ "Weight.rising (" ~ order.toString ~ "))";
            case Kind.cut: return text("(",names,"Weight.cut ",count,")");
            case Kind.mixture: return mixture.data;
        }
    }
    bool poisson() const { return kind == Kind.factorial; }
    /// The sum of the series is a power of 1-q with this negative exponent.
    Rational shape() const {
        return kind == Kind.geometric || kind == Kind.cut ? one : kind == Kind.next ? Rational(2) :
            kind == Kind.pascal ? Rational(column+1) : kind == Kind.mixture ? Rational(mixture.rates.length) : order;
    }
    /// The mean of the index, unless large powers are left in it.
    Rational average() const {
        auto rate = q.value;
        return kind == Kind.mixture ? mixture.average : poisson ? rate : kind == Kind.cut && moved.number ? moved.value : shape*rate/(one-rate);
    }
    /// The same weights with sum one in the display.
    LatticeLaw lattice(Rational origin, Rational stride) {
        if (kind == Kind.mixture) {
            auto law = mixture.law;
            law.origin = origin;
            law.stride = stride;
            return law;
        }
        auto k = shape;
        bool whole = k.integral && k <= Rational(4096);
        auto n = whole ? cast(uint)k.integer : 0;
        return LatticeLaw(origin,stride,poisson ? one : power(one-q.value,n),q.value,count,n ? n : 1,poisson);
    }
    /// The term at n, where z is the power of the rate.
    RealForm term(ref RealTerms r, string n, RealForm z) {
        final switch (kind) {
            case Kind.geometric, Kind.cut: return z;
            case Kind.factorial: return r.divided(z,r.factorial(n));
            case Kind.next: return r.multiplied(r.added(r.index(n),numeral(one)),z);
            case Kind.pascal: return r.multiplied(r.choose(n,column),z);
            case Kind.rising: return r.multiplied(r.rising(n,order),z);
            case Kind.mixture: assert(0);
        }
    }
    /// The mean of the index, as data.
    string mean() const {
        auto stop = "(.sub .one " ~ q.term ~ ")";
        final switch (kind) {
            case Kind.geometric: return "(.div " ~ q.term ~ " " ~ stop ~ ")";
            case Kind.factorial: return q.term;
            case Kind.next: return "(.div (.mul (.nat 2) " ~ q.term ~ ") " ~ stop ~ ")";
            case Kind.pascal: return text("(.div (.mul (.add (.nat ",column,") .one) ",q.term,") ",stop,")");
            case Kind.rising: return "(.div (.mul " ~ numeral(order).term ~ " " ~ q.term ~ ") " ~ stop ~ ")";
            case Kind.cut: return moved.term;
            case Kind.mixture: return mixture.mean;
        }
    }
    /// The weights with sum one, as the certificate shows them.
    string law() const {
        auto r = q.expression, stop = "(1 - " ~ r ~ ")";
        final switch (kind) {
            case Kind.geometric: return stop ~ " * " ~ r ~ "^i";
            case Kind.factorial: return "Real.exp (-" ~ r ~ ") * " ~ r ~ "^i / (i.factorial : ℝ)";
            case Kind.next: return stop ~ "^2 * ((i : ℝ) + 1) * " ~ r ~ "^i";
            case Kind.pascal: return text(stop,"^",column+1," * ((i+",column,").choose ",column," : ℝ) * ",r,"^i");
            case Kind.rising: return "(" ~ stop ~ " ^ (" ~ order.toString ~ " : ℝ)) * Distribution.Rising.coeff (" ~ order.toString ~ ") i * " ~ r ~ "^i";
            case Kind.cut: return text("if i < ",count," then ",stop," / (1 - ",r,"^",count,") * ",r,"^i else 0");
            case Kind.mixture: return mixture.law.leanSeriesTerm;
        }
    }
    /// The weights as they are.
    string raw() const {
        auto z = q.expression ~ "^i";
        final switch (kind) {
            case Kind.geometric: break;
            case Kind.factorial: z = "(" ~ z ~ " / (i.factorial : ℝ))"; break;
            case Kind.next: z = "(((i : ℝ) + 1) * " ~ z ~ ")"; break;
            case Kind.pascal: z = text("(((i+",column,").choose ",column," : ℝ) * ",z,")"); break;
            case Kind.rising: z = "(Distribution.Rising.coeff (" ~ order.toString ~ ") i * " ~ z ~ ")"; break;
            case Kind.cut: z = text("(if i < ",count," then ",z," else 0)"); break;
            case Kind.mixture: z = "(" ~ mixture.law.leanSeriesTerm ~ ")"; break;
        }
        return p.expression ~ " * " ~ z;
    }

    /// Take the factor p from a product of constants, over another one that is
    /// a number. Exponentials are joined. Returns that the product is p times
    /// this number, or nothing if this is no single product.
    package string factored(RealForm product, RealForm over = RealForm.init) {
        auto parts = product.poly.parts;
        if (!product.poly.known || parts.length != 1 || parts[0].factor <= Rational(0)) return null;
        factor = over.term.length ? parts[0].factor/over.value : parts[0].factor;
        exponent = Rational(0);
        exponential = others = RealForm.init;
        printed = null;
        unprinted = false;
        size_t[2][] powers; // exponentials, with 1 for an inverse
        foreach (f; parts[0].monomial) {
            auto x = constants.atoms[f.variable/2];
            if (x.name == "Real.exp" && x.argument.number && f.exponent <= 16) foreach (_; 0 .. f.exponent) powers ~= [f.variable/2,f.variable&1];
            else constant(f.variable/2,f.variable&1,f.exponent);
        }
        string joined;
        RealForm rest, together, both; // what stands beside the exponentials, these, and the one that they are
        if (powers.length == 1 && !powers[0][1]) constant(powers[0][0],false,1);
        else if (powers.length) {
            rest = front.form;
            together = numeral(one);
            Rational sum;
            joined = "Real.exp_zero.symm";
            foreach_reverse (f; powers) {
                auto x = constants.atomForm(f[0]);
                auto e = constants.argument(x);
                auto next = f[1] ? sum-e.value : sum+e.value;
                together = RealTerms.multiplied(f[1] ? constants.inverted(x) : x,together);
                joined = "(" ~ names ~ (f[1] ? "exp_behind " : "exp_after ") ~ joined ~ " (RealTerm.equal [] (" ~
                    (f[1] ? ".sub " ~ numeral(sum).term ~ " " ~ e.term : ".add " ~ e.term ~ " " ~ numeral(sum).term) ~ ") " ~ numeral(next).term ~ " rfl))";
                sum = next;
            }
            exponent = sum;
            if (sum.zero) {
                joined = "(" ~ joined ~ ".trans Real.exp_zero)";
                both = numeral(one);
            } else both = exponential = constants.apply_("Real.exp",numeral(sum));
        }
        p = front.form;
        auto whole = over.term.length ? RealTerms.multiplied(p,over) : p;
        if (!joined.length) return constants.equal(product,whole);
        return "(" ~ constants.equal(product,over.term.length ? RealTerms.multiplied(RealTerms.multiplied(rest,over),together) : RealTerms.multiplied(rest,together)) ~
            ".trans ((congrArg (fun z : ℝ => " ~ (over.term.length ? RealTerms.multiplied(rest,over) : rest).expression ~ " * z) " ~ joined ~ ").trans " ~
            constants.equal(RealTerms.multiplied(over.term.length ? RealTerms.multiplied(rest,over) : rest,both),whole) ~ "))";
    }
    /// Read the constants of p.
    private void constant(size_t i, bool inverse, uint exponent) {
        auto x = constants.atoms[i];
        auto y = constants.atomForm(i);
        if (x.name == "Real.exp" && x.argument.number && !inverse && exponent == 1 && !exponential.term.length) {
            this.exponent = x.argument.value;
            exponential = y;
            return;
        }
        if (inverse) y = constants.inverted(y);
        if (exponent > 1) y = constants.raised(y,exponent);
        others = others.term.length ? RealTerms.multiplied(others,y) : y;
        auto e = Rational(inverse ? -cast(long)exponent : exponent);
        string base;
        if (x.name == "Real.sqrt" && x.argument.number) base = "sqrt(" ~ x.argument.value.toString ~ ")";
        else if (x.name == "Real.exp" && x.argument.number) base = "exp(" ~ x.argument.value.toString ~ ")";
        else if (x.expression == "Real.pi") base = "π";
        else if (x.name == "root") { base = "(" ~ x.argument.value.toString ~ ")"; e = e*x.exponent; }
        else unprinted = true;
        printed ~= (printed.length ? "·" : "") ~ base ~ (e.one ? "" : "^(" ~ e.toString ~ ")");
    }

    // Powers of the rate: that of the length of a cut series, the rest that
    // it leaves, and the mean of its index.
    private RealForm tail, rest, moved;

    bool large(long n) const { return n > 64/q.value.words; }

    /// The weights of the indices from `start` on, `n` of them or all. Large
    /// powers of the rate stay as they are. Returns that the new factor is this one.
    string window(long start, long n) {
        auto base = "(" ~ q.value.toString ~ ")";
        RealForm raised(long k) {
            if (!large(k)) return RealTerms.raised(q,cast(uint)k);
            auto e = text("(",q.expression," ^ ",k,")");
            return constants.atom("power " ~ e,e,"(pow_pos " ~ constants.positive(q) ~ text(" ",k,")"));
        }
        auto old = p, power_ = raised(start);
        if (large(start)) {
            others = others.term.length ? RealTerms.multiplied(others,power_) : power_;
            printed ~= (printed.length ? "·" : "") ~ text(base,"^",start);
        } else factor = factor*power(q.value,start);
        p = start ? front.form : old;
        if (n) {
            kind = Kind.cut;
            count = n;
            auto unit = numeral(one);
            tail = raised(n);
            rest = RealTerms.subtracted(unit,tail);
            auto length = RealForm.numeral(text("((",n," : ℕ) : ℝ)"),text("(.nat ",n,")"),Rational(n));
            moved = RealTerms.subtracted(constants.divided(q,RealTerms.subtracted(unit,q)),
                RealTerms.multiplied(RealTerms.multiplied(length,tail),constants.inverted(rest)));
        }
        return constants.equal(RealTerms.multiplied(old,power_),p);
    }

    /// Several constants in front of the weights: a number and what stands
    /// beside it, as real expression and in the syntax of qsym.
    static struct Constant {
        Rational number;
        RealForm rest;
        string printed;
        RealForm form() {
            auto q = numeral(number);
            return !rest.term.length ? q : number.one ? rest : RealTerms.multiplied(q,rest);
        }
        /// Nothing is written for a factor one, unless it stands alone.
        string text() { return !rest.term.length ? number.toString : (number.one ? "" : number.toString ~ "·") ~ printed; }
        Constant times(Rational q) { return number.zero || q.zero ? Constant(Rational(0)) : Constant(number*q,rest,printed); }
    }
    private Constant beside(Rational number, RealForm exponential, string exp) {
        auto rest = !others.term.length ? exponential : !exponential.term.length ? others : RealTerms.multiplied(others,exponential);
        return Constant(number,rest,printed ~ (printed.length && exp.length ? "·" : "") ~ exp);
    }
    Constant front() { return beside(factor,exponential,exponential.term.length ? "exp(" ~ exponent.toString ~ ")" : null); }

    /// The mass p·∑ c(n)·qⁿ, and the proof that it is this.
    Constant mass(out RealTerms r, out string proof) {
        r = constants.dup;
        RealForm sum; // as `Weight.sum` writes it
        auto stop = RealTerms.subtracted(numeral(one),q);
        if (poisson) {
            sum = r.apply_("Real.exp",q);
            if (!exponential.term.length) {
                auto m = beside(factor,sum,"exp(" ~ q.value.toString ~ ")");
                proof = r.equal(RealTerms.multiplied(p,sum),m.form);
                return m;
            }
            // Two exponentials are joined.
            auto s = exponent+q.value;
            auto rest = beside(factor,RealForm.init,null).form, both = RealTerms.multiplied(exponential,sum);
            RealForm joined = numeral(one);
            if (!s.zero) joined = r.apply_("Real.exp",numeral(s));
            auto m = s.zero ? beside(factor,RealForm.init,null) : beside(factor,joined,"exp(" ~ s.toString ~ ")");
            auto step = "(" ~ names ~ (s.zero ? "exp_cancel" : "exp_join") ~ " (RealTerm.equal [] (.add " ~ r.argument(exponential).term ~ " " ~ r.argument(sum).term ~ ") " ~
                (s.zero ? ".zero" : r.argument(joined).term) ~ " rfl))";
            proof = "(" ~ r.equal(RealTerms.multiplied(p,sum),RealTerms.multiplied(rest,both)) ~ ".trans ((congrArg (fun z : ℝ => " ~ rest.expression ~ " * z) " ~ step ~ ").trans " ~
                r.equal(RealTerms.multiplied(rest,joined),m.form) ~ "))";
            return m;
        }
        auto f = front;
        if (kind == Kind.mixture) sum = numeral(one);
        else if (kind == Kind.cut) {
            sum = r.divided(rest,stop);
            f.number = f.number/stop.value;
            if (rest.number) f.number = f.number*rest.value;
            else {
                f.rest = f.rest.term.length ? RealTerms.multiplied(f.rest,rest) : rest;
                f.printed ~= (f.printed.length ? "·" : "") ~ text("(1-(",q.value.toString,")^",count,")");
            }
        } else if (shape.integral && shape <= Rational(4096)) {
            auto n = cast(uint)shape.integer;
            sum = r.inverted(kind == Kind.geometric ? stop : RealTerms.raised(stop,n));
            f.number = f.number/power(stop.value,n);
        } else {
            auto x = r.atom("power of the rest","(" ~ stop.expression ~ " ^ (" ~ order.toString ~ " : ℝ))",
                "(Real.rpow_pos_of_pos (RealTerm.positive [] [] trivial " ~ numeral(stop.value).term ~ " rfl) _)");
            sum = r.inverted(x);
            f.rest = f.rest.term.length ? RealTerms.multiplied(f.rest,sum) : sum;
            f.printed ~= (f.printed.length ? "·" : "") ~ "(" ~ stop.value.toString ~ ")^(-" ~ order.toString ~ ")";
        }
        proof = r.equal(RealTerms.multiplied(p,sum),f.form);
        return f;
    }

    /// That the factor is positive and that the series converges, for this
    /// series.
    string holds(bool factor = true) {
        return "(w := " ~ lean ~ ") (q := " ~ q.expression ~ ")" ~ (factor ? " (p := " ~ p.expression ~ ") " ~ constants.positive(p) : "") ~ " " ~ converges;
    }
    private string converges() const {
        if (kind == Kind.mixture) return "(Distribution.Count.mixture_converges rfl)";
        auto least = "(RealTerm.atMost [] .zero " ~ q.term ~ " rfl)";
        if (poisson) return least;
        auto unit = "(And.intro " ~ least ~ " (RealTerm.less [] " ~ q.term ~ " .one rfl))";
        if (kind == Kind.cut) return "(And.intro (of_decide_eq_true rfl) " ~ unit ~ ")";
        return kind == Kind.rising ? "(And.intro (RealTerm.atMost [] .zero " ~ numeral(order).term ~ " rfl) " ~ unit ~ ")" : unit;
    }
}

/// The sum of several geometric draws with the given rates, the outermost one
/// first. As expressions in the index and the powers of the rates there are the
/// weights with sum one, for each draw and those behind it, and their first sums.
package struct Mixture {
    // An expression over the index and the powers of the rates, in this order.
    package static string expression(string source, Rational[] rates, string i, string power) {
        RealTerms r;
        r.read("(" ~ i ~ " : ℝ)");
        foreach (q; rates) r.read("(" ~ q.toString ~ ")^" ~ power);
        auto x = r.read(source);
        assert(r.atoms.length == 1+rates.length);
        return x.term;
    }

    Rational[] rates;
    LatticeLaw law;     // with mass one
    Rational average;
    enum data = "(Distribution.Count.mixture rates steps)";
    string definitions; // of these names
    string mean;        // that average as data
    RealForm gap;       // the product of all 1-q
    string accumulated; // the proof of the first sums

    /// Nothing for rates that are not between zero and one, or too long ones.
    static Mixture* of(Rational[] rates) {
        import std.algorithm : canFind;
        import std.array : join;
        size_t words;
        foreach (q; rates) {
            if (q <= Rational(0) || q >= one) return null;
            words += q.words;
        }
        if (!rates.length || rates.length > 32 || words > 256) return null;
        auto m = new Mixture(rates);
        Rational[] distinct;
        foreach (q; rates) if (!distinct.canFind(q)) distinct ~= q;
        string term(string source, string i, string power) { return expression(source,distinct,i,power); }
        string[] steps, terms;
        foreach (q; distinct) terms ~= numeral(q).term;
        auto unit = numeral(one);
        foreach_reverse (i, q; rates) {
            auto draw = LatticeLaw(Rational(0),one,one-q,q);
            auto stop = RealTerms.subtracted(unit,numeral(q));
            auto each = "(.div " ~ numeral(q).term ~ " (.sub .one " ~ numeral(q).term ~ "))";
            bool last = i+1 == rates.length;
            if (last) m.law = draw;
            else m.law.multiply(draw);
            m.law.order;
            m.mean = last ? each : "(.add " ~ each ~ " " ~ m.mean ~ ")";
            m.gap = last ? stop : RealTerms.multiplied(stop,m.gap);
            m.average = m.average+q/(one-q);
            steps ~= "(" ~ numeral(q).term ~ ", " ~ term(m.law.leanSeriesTerm,"i","i") ~ ")";
        }
        string listed;
        foreach_reverse (x; steps) listed ~= (listed.length ? ",\n   " : "") ~ x;
        m.definitions = "\n/- The rates, and the weights of the sums from each draw on. -/\ndef rates : List RealTerm.Term := [" ~ terms.join(", ") ~
            "]\ndef steps : List (RealTerm.Term × RealTerm.Term) :=\n  [" ~ listed ~ "]\n";
        m.accumulated = "(Distribution.Count.accumulated (qs := rates) (S := " ~ term(m.law.leanSums,"n","(n)") ~ ") (v := Distribution.Count.top steps) rfl)";
        return m;
    }
}

/// The rows of a sum over the natural numbers: their weights, and points that
/// are affine in the index.
package struct Rows {
    Arena a;
    Bindings b;
    OpenEvaluation e;
    Weight weight;
    string proof, rate; // that a weight is p·c(i)·z, and that z is qⁱ
    size_t constants;

    this(Arena a, Bindings b) {
        this.a = a;
        this.b = b;
        e = OpenEvaluation(a,b,new RealTerms,null);
    }

    // The closed parts of a weight are atoms before the index is one.
    package void prime(uint id, ref bool[uint] seen) {
        if (id in seen) return;
        seen[id] = true;
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.scalar) e.scalar(a.at(n.data));
        else foreach (c; [n.a,n.b,n.c]) if (c != uint.max) prime(c,seen);
    }
    /// Start with the constants of these terms, which are closed or in the row.
    void start(uint[] ids...) {
        bool[uint] seen;
        foreach (id; ids) prime(id,seen);
        constants = e.reals.atoms.length;
        begin(1);
    }
    /// Begin a row under so many variables, of which its weight has the last one.
    void begin(size_t depth) {
        e.reals.forget(constants);
        e.variables = new OpenValue[depth-1] ~ e.exactVariable("i",Sort.natural);
        e.budget = OpenEvaluation.init.budget;
        weight = Weight.init;
        proof = rate = null;
    }

    private static Polynomial.Power[] without(Polynomial.Power[] m, size_t v, out uint exponent) {
        Polynomial.Power[] z;
        foreach (p; m) if (p.variable != v) z ~= p; else exponent = p.exponent;
        return z;
    }

    bool read(uint id) {
        auto r = e.reals;
        auto x = e.term(id);
        if (x.kind != OpenValue.Kind.real_ || !x.plain || !x.form.poly.known) return false;
        auto parts = x.form.poly.parts;
        if (!parts.length || parts.length > 16) return false;
        auto m = parts[0].monomial;
        auto c = parts[0].factor, scale = one;
        // (i+1)·w, or (i+1)·⋯·(i+k)·w, which is k!·choose(i+k,k)·w
        auto column = cast(uint)parts.length-1;
        if (column) {
            auto v = r.index("i").poly.parts[0].monomial[0].variable;
            auto found = new Rational[parts.length], product = [one];
            foreach (j, part; parts) {
                uint n;
                auto rest = without(part.monomial,v,n);
                if (!j) m = rest;
                if (rest != m || n > column) return false;
                found[n] = part.factor;
            }
            foreach (t; 1 .. column+1) {
                auto next = new Rational[t+1];
                foreach (n, q; product) { next[n] = next[n]+q*Rational(t); next[n+1] = next[n+1]+q; }
                product = next;
                scale = scale*Rational(t);
            }
            c = found[column];
            foreach (n, q; product) if (found[n] != c*q) return false;
            c = c*scale;
            weight.kind = column == 1 ? Weight.Kind.next : Weight.Kind.pascal;
            weight.column = column == 1 ? 0 : column;
        }
        if (c <= Rational(0)) return false;
        weight.factor = c;
        weight.constants = r.dup;
        weight.constants.forget(constants);
        bool combinatorial = column != 0;
        uint top, low;
        static struct Rate { size_t atom; uint exponent; }
        Rate[] rates;
        auto p = numeral(c);
        bool shown = !c.one;
        foreach (f; m) {
            auto i = f.variable/2;
            bool inverse = f.variable & 1;
            if (i < constants) {
                weight.constant(i,inverse,f.exponent);
                auto y = r.atomForm(i);
                if (inverse) y = r.inverted(y);
                if (f.exponent > 1) y = r.raised(y,f.exponent);
                p = shown ? r.multiplied(p,y) : y;
                shown = true;
                continue;
            }
            switch (r.atoms[i].name) {
                case "power":
                    if (inverse) return false;
                    rates ~= Rate(i,f.exponent);
                    break;
                case "factorial":
                    if (inverse) low = f.exponent;
                    else top = f.exponent;
                    break;
                case "choose", "rising":
                    if (combinatorial || inverse || f.exponent > 1) return false;
                    combinatorial = true;
                    auto value = r.atoms[i].argument.value;
                    weight.kind = r.atoms[i].name == "choose" ? Weight.Kind.pascal : Weight.Kind.rising;
                    if (weight.kind == Weight.Kind.pascal) weight.column = cast(uint)value.integer;
                    else weight.order = value;
                    break;
                default: return false;
            }
        }
        // The factorials that two gamma functions share cancel.
        bool cancel = top && low;
        if (cancel) { --top; --low; }
        if (top || low > 1 || low && combinatorial) return false;
        if (low) weight.kind = Weight.Kind.factorial;

        // The rate is one number. Its power is the product of those that occur.
        RealForm z;
        if (!rates.length) {
            weight.q = numeral(one);
            z = numeral(one);
            rate = "(one_pow i)";
        } else if (rates.length == 1 && rates[0].exponent == 1) {
            weight.q = r.atoms[rates[0].atom].argument;
            z = r.atomForm(rates[0].atom);
            rate = "rfl";
            // A number is written in one way, so that equal rates are the same.
            auto q = weight.q.number ? numeral(weight.q.value) : weight.q;
            if (q.term != weight.q.term) {
                rate = "(congrArg (fun z : ℝ => z ^ i) (RealTerm.equal [] " ~ q.term ~ " " ~ weight.q.term ~ " rfl))";
                weight.q = q;
            }
        } else {
            RealForm q;
            foreach (t; rates) {
                auto base = r.atoms[t.atom].argument, y = r.atomForm(t.atom);
                if (!base.number) return false;
                auto h = "(Known.rate " ~ base.expression ~ " i)";
                if (t.exponent > 1) {
                    base = r.raised(base,t.exponent);
                    y = r.raised(y,t.exponent);
                    h = text("(Known.rate_power ",t.exponent," ",h,")");
                }
                rate = rate.length ? "(Known.rate_product " ~ rate ~ " " ~ h ~ ")" : h;
                q = q.term.length ? r.multiplied(q,base) : base;
                z = z.term.length ? r.multiplied(z,y) : y;
            }
            weight.q = numeral(q.value);
            rate = "((congrArg (fun z : ℝ => z ^ i) (RealTerm.equal [] " ~ weight.q.term ~ " " ~ q.term ~ " rfl)).trans " ~ rate ~ ")";
        }
        if (weight.q.number && (weight.q.value < Rational(0) || !weight.poisson && weight.q.value >= one)) return false;
        weight.p = p;
        if (!p.positive) return false;

        auto target = r.multiplied(p,weight.term(*r,"i",z));
        if (column > 1) {
            // The product as it stands, from the first number on.
            auto after = r.added(r.index("i"),numeral(one));
            foreach (t; 2 .. column+1) after = r.multiplied(after,r.added(r.index("i"),numeral(Rational(t))));
            auto front = r.multiplied(p,numeral(one/scale)), form = r.multiplied(front,r.multiplied(after,z));
            if (form.poly.key != x.form.poly.key) return false;
            proof = text("(Known.column ",column-1," i ",e.shown(x,form)," ",r.equal(r.multiplied(front,numeral(scale)),p),")");
        } else if (cancel) {
            auto f = r.factorial("i");
            auto whole = r.multiplied(target,r.multiplied(f,r.inverted(f)));
            if (whole.poly.key != x.form.poly.key) return false;
            proof = "(Known.cancelled " ~ r.list ~ " " ~ x.form.term ~ " " ~ target.term ~ " " ~
                text(f.poly.parts[0].monomial[0].variable/2) ~ " " ~ x.proof ~ " " ~ r.at(f).sign ~ ".ne' rfl)";
        } else {
            if (target.poly.key != x.form.poly.key) return false;
            proof = e.shown(x,target);
        }
        return true;
    }

    /// A point `origin + stride·i`, and the number that it is, as Lean writes it.
    static struct Point {
        Rational origin, stride;
        Sort sort;
        string value, embedding; // the value, and that it embeds into this number
        string proof;
        bool known() const { return proof.length != 0; }

        private OpenValue line(ref OpenEvaluation e) {
            auto r = e.reals;
            auto line = e.line(origin,stride,"i",sort);
            if (!line.known) return line;
            value = line.value;
            auto affine = r.added(numeral(origin),r.multiplied(numeral(stride),r.index("i")));
            auto equal = r.equal(line.form,affine);
            embedding = sort == Sort.real_ ? equal : "(" ~ line.reading ~ ".trans " ~ equal ~ ")";
            return line;
        }
        /// Take the line from its origin and stride.
        package bool on(ref OpenEvaluation e) { return line(e).known; }
        /// The points from the index `start` on.
        Point from(ref OpenEvaluation e, long start) {
            auto z = this;
            z.origin = origin+stride*Rational(start);
            z.proof = null;
            z.line(e);
            return z;
        }
    }
    Point point(uint id, uint wrappers) {
        Point z;
        foreach (_; 0 .. wrappers+1) {
            auto n = b.node(b.at(id));
            if (n.op != BoundOp.distributionDirac) return z;
            id = n.a;
        }
        auto r = e.reals;
        auto x = e.term(id);
        auto index = r.index("i");
        if (!x.numeric || !x.plain || !x.form.poly.affine(index.poly.parts[0].monomial[0].variable/2,z.stride,z.origin) || z.stride.zero) return z;
        if (!b.typePool.scalarSort(b.type(b.at(id)),z.sort)) return z;
        auto line = z.line(e);
        if (!line.known) return z;
        z.proof = e.evaluates(id,line);
        foreach (_; 0 .. z.proof.length ? wrappers+1 : 0) z.proof = "(Known.dirac " ~ z.proof ~ ")";
        return z;
    }
}

/// Constant factors and empty branches around a program.
package struct Around {
    enum core = "@core@"; // stands for a proof that the program is as it is written
    uint inside;
    bool plain = true;    // there are none
    RealForm factor;
    string proof;

    static bool read(ref OpenEvaluation e, uint id, out Around x) {
        auto b = e.b;
        string front, back;
        RealForm[] factors;
        x.inside = id;
        for (;; x.plain = false) {
            auto n = b.node(b.at(x.inside));
            if (n.op == BoundOp.distributionScale) {
                auto c = e.term(n.a);
                if (c.kind != OpenValue.Kind.real_ || !c.plain || !c.form.positive) return false;
                front ~= "(" ~ names ~ "Around.scale " ~ c.proof ~ " ";
                back = ")" ~ back;
                factors ~= c.form;
                x.inside = n.b;
            } else if (n.op == BoundOp.distributionAdd) {
                auto z = empty(e,n.b);
                bool first = z.length != 0;
                if (!first) z = empty(e,n.a);
                if (!z.length) break;
                front ~= first ? "(" ~ names ~ "Around.first " : "(" ~ names ~ "Around.second " ~ z ~ " ";
                back = (first ? " " ~ z : "") ~ ")" ~ back;
                x.inside = first ? n.a : n.b;
            } else break;
        }
        x.factor = numeral(one);
        foreach_reverse (c; factors) x.factor = RealTerms.multiplied(c,x.factor);
        x.proof = front ~ "(" ~ names ~ "Around.here " ~ core ~ ")" ~ back;
        return true;
    }
    // A proof that all integrals are zero.
    private static string empty(ref OpenEvaluation e, uint id) {
        auto n = e.b.node(e.b.at(id));
        if (n.op == BoundOp.distributionZero) return names ~ "Empty.zero";
        if (n.op != BoundOp.distributionScale) return null;
        auto z = empty(e,n.b);
        if (!z.length) return null;
        auto c = e.term(n.a);
        return c.kind == OpenValue.Kind.real_ && c.plain ? "(" ~ names ~ "Empty.scale " ~ c.proof ~ " " ~ (z[0] == '(' ? z : "(" ~ z ~ ")") ~ ")" : null;
    }
    /// The proof about this program from that about the one inside. The
    /// series there gets the factor.
    string taken(string lemma, string proof, ref Weight w, string rest) {
        auto c = factor;
        auto old = w.p;
        auto moved = w.factored(RealTerms.multiplied(c,old));
        return !moved.length ? null : "(" ~ lemma ~ " " ~ this.proof.replace(core,proof) ~ " " ~ w.constants.positive(c) ~ ".ne' " ~ (rest.length ? rest ~ " " : "") ~ moved ~ ")";
    }
}

/// The proofs that a program is related to a series, and its results behind
/// marks to those of the series. This can be a relation that holds for the
/// tests which the series integrates.
package struct Transfer {
    string own, results;
    bool countable;
    string opIndex(string lemma) const { return "(Distribution." ~ (countable ? "Count." : "") ~ lemma ~ " "; }
}

/// What a report on a series shows, for points on a line.
package Report written(ref Weight w, Rational origin, Rational stride, string value, string embedding, TypeKind carrier, bool markers, bool normalize,
                       string axis, ObservedTerms* terms, Transfer transfer = Transfer.init) {
    auto rate = w.q.value;
    auto poisson = w.poisson, mixed = w.kind == Weight.Kind.mixture;
    // The first terms of a series, whose powers of the rate can stay as they are.
    bool compact = w.kind == Weight.Kind.cut && !w.moved.number;
    bool whole = w.shape.integral && w.shape <= Rational(4096);
    // Without normalization the factor stands in front of the printed weights.
    if (!normalize && (w.unprinted || rate.zero)) return Report.init;
    if (whole && rate.words*cast(uint)w.shape.integer > 4096) return Report.init;
    auto stop = one-rate;
    auto mean = origin+stride*w.average;
    RealTerms reals;
    string sum;
    auto mass = w.mass(reals,sum), integral = mass.times(mean);
    auto average = numeral(mean), whole_ = integral.form;
    auto shown = mean.toString, total = integral.text;
    if (compact) {
        auto lost = stride*Rational(w.count);
        auto tail = text("(",rate,")^",w.count);
        shown ~= (lost < Rational(0) ? "+" ~ (-lost).toString : "-" ~ lost.toString) ~ "·" ~ tail ~ "/(1-" ~ tail ~ ")";
        average = RealTerms.subtracted(average,RealTerms.multiplied(RealTerms.multiplied(numeral(lost),w.tail),reals.inverted(w.rest)));
        whole_ = RealTerms.multiplied(mass.form,average);
        total = mass.text ~ "·(" ~ shown ~ ")";
    }

    auto type = carrier == TypeKind.natural ? "ℕ" : carrier == TypeKind.integer ? "ℤ" : carrier == TypeKind.rational ? "ℚ" : "ℝ";
    auto evidence = mass.rest.term.length ? mass.form.expression : mass.number.toString;
    auto law = Collected(null,type,null,evidence,"fun x => (x : ℝ)",normalize ? shown : total,"0",evidence);
    law.literal = "Distribution.seriesD (fun i => (" ~ (normalize ? w.law : w.raw) ~ ") •ᵐ δᵐ (" ~ value ~ "))";
    LatticeCDF cumulative;
    string accumulated; // the proof of the first sums of the weights
    auto front = w.front;
    if (whole || poisson) {
        auto lattice = w.lattice(origin,stride), unit_ = lattice;
        if (!normalize) lattice.initial = mixed ? w.factor*lattice.initial : w.factor;
        string factor;
        if (!normalize && (front.rest.term.length || poisson)) {
            front.number = lattice.initial;
            // Several rates have factors of their own.
            factor = lattice.several ? front.printed : front.text;
        }
        if (normalize && compact) factor = text(stop.numerator,"/(",stop.denominator,"·(1-(",rate,")^",w.count,"))");
        bool unit = normalize && !compact;
        law.display = lattice.measure(axis,unit,null,factor);
        law.latticePMF = lattice.pmf(axis,unit,false,factor);
        law.scalarPMF = lattice.pmf(axis,unit,true,factor);
        bool columns = w.kind == Weight.Kind.next || w.kind == Weight.Kind.pascal && w.column < 32;
        if (mixed) accumulated = w.mixture.accumulated;
        else if (columns && rate.words*(w.column+2) <= 256) accumulated = "(Distribution.Count.column_sums (w := " ~ w.lean ~ ") (q := " ~ w.q.term ~ ") (S := " ~
            Mixture.expression(unit_.leanSums,[rate],"n","(n)") ~ ") trivial rfl)";
        else if (w.kind == Weight.Kind.geometric) accumulated = "(" ~ names ~ "geometric_sums _)";
        if (accumulated.length && stride > Rational(0) && !rate.zero && (normalize || !front.rest.term.length))
            cumulative = LatticeCDF(lattice.cdf(axis,normalize),(normalize ? "" : "(" ~ evidence ~ ") * ") ~ unit_.leanCumulative,null,normalize,lattice.cdf(axis,normalize,true));
    } else rising(law,w,origin,stride,axis,normalize ? "(" ~ stop.toString ~ ")^(" ~ w.order.toString ~ ")" : front.text);

    auto point = "(fun i : ℕ => " ~ value ~ ")", x = markers ? "(fun i : ℕ => Distribution.Presentation.dirac (" ~ value ~ "))" : point;
    if (terms.evaluation.length && !terms.claim.length && !terms.value.length) terms.value = "(" ~ names ~ "rows " ~ w.lean ~ " " ~ w.p.expression ~ " " ~ w.q.expression ~ " " ~ x ~ ")";
    auto both = w.holds;
    string rule(string name) {
        import std.ascii : toUpper;
        return "(" ~ names ~ (markers ? "marked" ~ toUpper(name[0]) ~ name[1 .. $] : name) ~ " ";
    }
    string carried(string lemma, string proof) { return transfer.own.length ? transfer[lemma] ~ transfer.own ~ " " ~ proof ~ ")" : proof; }
    // The same for the results behind marks.
    string behind(string lemma, string proof) { return transfer.results.length ? transfer[lemma] ~ transfer.results ~ " " ~ proof ~ ")" : carried(lemma,proof); }
    auto massive = rule("mass") ~ "(p := " ~ w.p.expression ~ ") " ~ w.holds(false) ~ " _)";
    auto first = numeral(origin), step = numeral(stride);
    auto affine = first.expression ~ " " ~ step.expression ~ " (fun i : ℕ => " ~ embedding ~ ")";
    auto averaged = rule("mean") ~ both ~ " " ~ affine ~ " (RealTerm.equal " ~ w.constants.list ~ " (.add " ~ first.term ~ " (.mul " ~ step.term ~ " " ~ w.mean ~ ")) " ~ average.term ~ " rfl))";
    if (normalize) {
        if (rate.zero) {
            auto at = origin.toString;
            law.literal = "some (δᵐ (" ~ at ~ " : " ~ type ~ "))";
            law.atoms = ["δ(" ~ at ~ ")"];
            law.factors = [""];
            law.values = ["(" ~ at ~ ")"];
            terms.law = rule("first") ~ both ~ " (RealTerm.equal [] " ~ w.q.term ~ " .zero rfl) " ~ point ~ ")";
        } else terms.law = rule("report") ~ both ~ " " ~ point ~ ")";
        terms.law = carried("transfer_normalized",terms.law);
        terms.mean = behind("transfer_mean",averaged);
    } else {
        terms.law = markers ? "(Distribution.series_marks _ " ~ point ~ ")" : "(fun _ => rfl)";
        // The relation says something only if the series has a mass.
        terms.law = carried("transfer_raw",transfer.countable ? w.holds(false) ~ " " ~ terms.law : terms.law);
        terms.mean = behind("transfer_integral","(" ~ names ~ "raw " ~ massive ~ " " ~ sum ~ " " ~ averaged ~ " " ~ reals.equal(RealTerms.multiplied(mass.form,average),whole_) ~ ")");
        terms.failure = transfer.countable ? carried("whole",both) : "(" ~ names ~ "whole " ~ (transfer.own.length ? transfer.own : "(fun _ => rfl)") ~ " " ~ both ~ ")";
    }
    if (cumulative.display.length) {
        auto below = rule("lower") ~ both ~ " " ~ first.expression ~ " " ~ step.expression ~ " t " ~ accumulated ~ " (RealTerm.less [] .zero " ~ step.term ~ " rfl) (fun i : ℕ => " ~ embedding ~ "))";
        cumulative.proof = normalize ? behind("transfer_mean",below) :
            behind("transfer_integral","(" ~ names ~ "raw " ~ massive ~ " " ~ sum ~ " " ~ below ~ " rfl)");
    }
    auto report = Report(law,(transfer.countable ? "Countable" : "") ~ (normalize ? "Normalized" : transfer.countable ? "Eq" : "TotalEq"),null,null,!rate.zero);
    report.lowerRay = cumulative;
    report.terms = terms;
    if (compact || !normalize && integral.rest.term.length) report.leanMean = (normalize ? average : whole_).expression;
    return report;
}

// The coefficients of a negative binomial law of a real order.
private void rising(ref Collected law, ref Weight w, Rational origin, Rational stride, string axis, string front) {
    auto r = w.order.toString, q = w.q.value.toString;
    auto n = axis == "i" ? "i'" : "i", j = axis == "j" ? "j'" : "j";
    string weight(string i) {
        return (front == "1" ? "" : front ~ "·") ~ "(" ~ q ~ ")^" ~ i ~ "·(∏(" ~ j ~ "<" ~ i ~ "). (" ~ r ~ "+" ~ j ~ ")/(1+" ~ j ~ "))";
    }
    auto step = stride.one ? "" : stride == -one ? "-" : stride.toString ~ "·";
    auto start = origin.zero ? "" : origin.toString ~ (stride < Rational(0) ? "" : "+");
    law.display = "∑(" ~ n ~ ":ℕ). " ~ weight(n) ~ "·δ(" ~ start ~ step ~ n ~ ")[" ~ axis ~ "]";
    auto lattice = LatticeLaw(origin,stride,one,w.q.value);
    auto index = lattice.index(axis);
    law.latticePMF = "[" ~ index ~ "∈ℕ]·" ~ weight(origin.zero && stride.one ? index : "(" ~ index ~ ")");
}

/// Laws of points that a natural index selects: a sum over the index, whose
/// weights are those of a geometric, a Poisson or a negative binomial law up to
/// a constant factor.
package Report seriesReport(Arena a, FunctionResult result, bool markers, bool normalize, string axis, FunctionSyntax* syntax = null) {
    auto b = result.bindings;
    auto ty = outcomeType(result,markers);
    if (b is null || ty == TypeId.init || !b.integrateDiscrete()) return Report.init;
    auto carrier = b.typePool.view(ty).kind;
    bool numeric = carrier == TypeKind.natural || carrier == TypeKind.integer || carrier == TypeKind.rational || carrier == TypeKind.real_;
    auto rows = Rows(a,b);
    Around around;
    if (!Around.read(rows.e,result.reduction.output.id,around)) return Report.init;
    auto root = b.node(b.at(around.inside)), checked = root;
    bool guarded = root.op == BoundOp.conditional && around.plain;
    if (guarded) {
        if (!markers || !normalize || syntax is null || carrier != TypeKind.natural) return Report.init;
        root = b.node(b.at(root.b));
    }
    if (root.op != BoundOp.distributionSum) return Report.init;
    auto k = b.node(b.at(root.a));
    if (k.op != BoundOp.lambda) return Report.init;
    auto row = b.node(b.at(k.a));
    if (row.op != BoundOp.distributionScale) return Report.init;
    auto returned = b.node(b.at(row.b)).op;
    if (returned == BoundOp.conditional && !guarded) return windowReport(rows,around,ty,row,markers,normalize,axis);
    if (returned != BoundOp.distributionDirac || !numeric) return Report.init;
    rows.start(row.a);
    if (!rows.read(row.a) || rows.weight.q.number == guarded) return Report.init;
    auto point = rows.point(row.b,markers ? 1 : 0);
    if (!point.known) return Report.init;
    auto evaluated = "(Known.series (fun i => (" ~ names ~ "row " ~ rows.weight.lean ~ " " ~ rows.weight.p.expression ~ " " ~ rows.weight.q.expression ~
        " i\n      " ~ rows.proof ~ " " ~ rows.rate ~ "\n      " ~ point.proof ~ ")))";
    if (guarded) return checkedSeries(a,b,checked,rows.weight,point,evaluated,axis,*syntax);
    auto terms = new ObservedTerms;
    if (around.plain) {
        terms.evaluation = "Known.same " ~ evaluated ~ " rfl";
        return written(rows.weight,point.origin,point.stride,point.value,point.embedding,carrier,markers,normalize,axis,terms);
    }
    auto proof = around.taken(names ~ "Around.same",evaluated,rows.weight,null);
    if (!proof.length) return Report.init;
    string claim(string d) {
        return names ~ "Same " ~ d ~ " (" ~ names ~ "rows " ~ rows.weight.lean ~ " " ~ rows.weight.p.expression ~ " " ~ rows.weight.q.expression ~
            " (fun i : ℕ => " ~ (markers ? "Distribution.Presentation.dirac (" ~ point.value ~ ")" : point.value) ~ "))";
    }
    terms.claim = claim("@answer@");
    terms.evaluation = "Known.reported (P := fun d => " ~ claim("d") ~ ")\n    " ~ proof ~ " rfl rfl";
    enum known = "(evaluated γ ξ ρ)";
    return written(rows.weight,point.origin,point.stride,point.value,point.embedding,carrier,markers,normalize,axis,terms,
        Transfer(known ~ ".total",markers ? known ~ ".successes" : null));
}

/// Geometric laws of an index whose point is returned on an interval only. The
/// work does not depend on the size of the interval.
private Report windowReport(ref Rows rows, ref Around around, TypeId type, BoundNode row, bool markers, bool normalize, string axis) {
    import qsym.indexprogram : IndexWindow;
    auto a = rows.a;
    auto b = rows.b;
    rows.start(row.a);
    if (!rows.read(row.a) || rows.weight.kind != Weight.Kind.geometric || !rows.weight.q.positive || rows.weight.q.value.words > 16) return Report.init;
    auto window = IndexWindow.read(a,b,row.b);
    if (!window.known) return Report.init;
    auto w = rows.weight;
    auto marks = markers ? 1 : 0;
    auto point = rows.point(window.term,marks);
    // Where one point is left, a finite law has it, unless the numbers are large.
    bool single = !point.known || window.count == 1;
    if (single && !w.large(window.start) && !w.large(window.count)) return Report.init;
    auto old = w.p.expression, moved = w.window(window.start,window.count);

    auto terms = new ObservedTerms;
    string marked(string x) { return markers ? "Distribution.Presentation.dirac (" ~ x ~ ")" : x; }
    // That the program is the series of the points y from the first number of
    // the interval on, if it returns x at i.
    string series(string x, string y, string proof, string there) {
        return "(Distribution.Index." ~ (markers ? "markedWindow" : "window") ~ " (e := " ~ window.data ~ ") (lo := " ~ text(window.start) ~ ") (n := " ~ window.length ~
            ") rfl\n    (x := " ~ x ~ ") (y := " ~ y ~ ") (p := " ~ old ~ ") (q := " ~ w.q.expression ~ ") (p' := " ~ w.p.expression ~ ")\n    (fun i => " ~
            rows.proof ~ ") (fun i => " ~ rows.rate ~ ")\n    (fun i => " ~ window.proof.replace(IndexWindow.here,proof) ~ ")\n    " ~ moved ~ " (fun i => " ~ there ~ "))";
    }
    bool observed(string y, string proof) {
        if (!around.plain) proof = around.taken(names ~ (markers ? "Around.agree" : "Around.total"),"rfl",w,proof);
        if (!proof.length) return false;
        auto rest = " (" ~ names ~ "rows " ~ w.lean ~ " " ~ w.p.expression ~ " " ~ w.q.expression ~ " (" ~ y ~ "))";
        string claim(string d) { return (markers ? "Distribution.NullRows.Agree Distribution.NullRows.markers " : "Distribution.TotalEq ") ~ d ~ rest; }
        terms.claim = claim("@answer@");
        terms.evaluation = "Known.reported (P := fun d => " ~ claim("d") ~ ")\n    " ~ proof ~ " rfl rfl";
        return true;
    }
    enum known = "(evaluated γ ξ ρ)";
    auto own = known ~ (markers ? ".total" : ""), results = known ~ (markers ? ".successes" : "");
    string injective, there, line;
    Rows.Point behind;
    if (point.known) {
        injective = point.sort == Sort.natural ? "Nat.cast_injective" : point.sort == Sort.integer ? "Int.cast_injective" :
            point.sort == Sort.rational ? "Rat.cast_injective" : "Function.injective_id";
        behind = point.from(rows.e,window.start);
        line = "(y := fun i : ℕ => " ~ behind.value ~ ") " ~ injective ~ " (s := " ~ numeral(point.stride).expression ~ ") (b := " ~ numeral(behind.origin).expression ~ ")";
        there = text("(Distribution.Index.moved (x := fun i : ℕ => ",point.value,") ",line," (a := ",numeral(point.origin).expression,") ",window.start," (fun i : ℕ => ",
            point.embedding,") (fun i : ℕ => ",behind.embedding,") (RealTerm.equal [] (.add ",numeral(point.origin).term," (.mul ",numeral(point.stride).term," (.nat ",window.start,"))) ",numeral(behind.origin).term," rfl) i)");
    }
    if (!single) {
        if (!observed("fun i : ℕ => " ~ marked(behind.value),series("fun i : ℕ => " ~ point.value,"fun i : ℕ => " ~ behind.value,point.proof,there))) return Report.init;
        return written(w,behind.origin,behind.stride,behind.value,behind.embedding,b.typePool.view(type).kind,markers,normalize,axis,terms,Transfer(own,results));
    }

    import qsym.collected : Points;
    import qsym.evaluation : Evaluation;
    import qsym.ir : Number;
    import qsym.product : ProductPrinter;
    import qsym.productmean : ProductMoments;
    BoundTerm closed;
    string proof;
    if (point.known) closed = b.scalar(b.empty(),a.number(Number(behind.origin),behind.sort));
    else {
        auto id = window.term;
        foreach (_; 0 .. marks+1) {
            auto n = b.node(b.at(id));
            if (n.op != BoundOp.distributionDirac) return Report.init;
            id = n.a;
        }
        if (b.depends(b.at(id),0)) return Report.init;
        closed = b.substitute(b.at(id),b.empty(),[b.scalar(b.empty(),a.natural_(0))]);
        proof = Evaluation(a,b,new RealTerms).term(id).proof;
        if (!proof.length) return Report.init;
        foreach (_; 0 .. marks+1) proof = "(Known.dirac " ~ proof ~ ")";
    }
    auto printer = ProductPrinter(a,b);
    auto carrier = printer.carrier(type), kind = b.typePool.view(type).kind;
    string shown, literal;
    Rational[] coordinates;
    if (!carrier.length || !printer.point(closed.id,shown,literal,coordinates)) return Report.init;
    auto v = "(" ~ literal ~ " : " ~ carrier ~ ")";
    if (point.known) {
        auto s = behind.sort;
        auto form = s == Sort.real_ ? numeral(behind.origin).term : (s == Sort.natural ? "(.nat " : s == Sort.integer ? "(.int " : "(.rat ") ~ "(" ~ behind.origin.toString ~ "))";
        proof = "(Distribution.Index." ~ (markers ? "markedAlone " : "alone ") ~ series("fun i : ℕ => " ~ point.value,"fun i : ℕ => " ~ behind.value,point.proof,there) ~
            "\n    (v := " ~ v ~ ") (Distribution.Index.starts " ~ line ~ " (fun i : ℕ => " ~ behind.embedding ~ ") (RealTerm.equal [] " ~ form ~ " " ~ numeral(behind.origin).term ~ " rfl)))";
    } else proof = series("fun _ : ℕ => " ~ v,"fun _ : ℕ => " ~ v,proof,"rfl");
    if (!observed("fun _ : ℕ => " ~ marked(v),proof)) return Report.init;

    bool product = kind == TypeKind.tuple || kind == TypeKind.vector || kind == TypeKind.unit;
    Points points;
    points.add(product ? shown : "(" ~ shown ~ ")","(" ~ literal ~ ")",one,product ? closed.id : uint.max);
    auto law = points.render(carrier,one,Rational(0),normalize);
    if (!law.literal.length) return Report.init;
    if (product) {
        ProductMoments moments;
        moments.add(one,coordinates);
        moments.finish(law,b.typePool,type,one);
    } else {
        law.mean = coordinates[0].toString;
        law.score = kind == TypeKind.boolean ? "fun x => if x then 1 else 0" : "fun x => (x : ℝ)";
    }
    RealTerms reals;
    string sum;
    auto mass = w.mass(reals,sum);
    auto z = mass.form.expression, factor = mass.text ~ "·";
    law.mass = law.successMass = z;
    if (!normalize) {
        law.display = law.atoms[0] = factor ~ law.display;
        law.factors[0] = factor;
        if (law.coordinates.length) law.coordinates[0].factor = factor;
        law.literal = "some (" ~ z ~ " •ᵐ δᵐ (" ~ literal ~ "))";
        if (law.mean.length) law.mean = law.mean == "1" ? mass.text : factor ~ law.mean;
        foreach (ref m; law.componentMeans) m = z ~ " * (" ~ m ~ ")";
    }
    string rule(string name) {
        import std.ascii : toUpper;
        return "(" ~ names ~ (markers ? "marked" ~ toUpper(name[0]) ~ name[1 .. $] : name) ~ " ";
    }
    // The mean is the score of the point, or that of every coordinate.
    auto test = product ? "(fun y => scores y i) " : "_ ";
    auto equal = !product ? "rfl" : "(" ~ names ~ "each (u := " ~ (normalize ? "scores " ~ v : "fun i => " ~ z ~ " * scores " ~ v ~ " i") ~ ") (v := average) rfl i)";
    if (normalize) {
        terms.law = "(Distribution.transfer_normalized " ~ own ~ " " ~ rule("constant") ~ w.holds ~ " " ~ v ~ "))";
        terms.mean = "(Distribution.transfer_mean " ~ results ~ " " ~ rule("constantMean") ~ w.holds ~ " " ~ v ~ " " ~ test ~ equal ~ "))";
    } else {
        auto holds = "(p := " ~ w.p.expression ~ ") " ~ w.holds(false) ~ " " ~ v ~ " ";
        terms.law = "(Distribution.transfer_raw " ~ own ~ " " ~ rule("constantRaw") ~ holds ~ sum ~ "))";
        terms.mean = "(Distribution.transfer_integral " ~ results ~ " " ~ rule("constantIntegral") ~ holds ~ test ~ sum ~ " " ~ equal ~ "))";
        terms.failure = "(" ~ names ~ "whole " ~ own ~ " " ~ w.holds ~ ")";
    }
    if (product) terms.mean = "(fun i => " ~ terms.mean ~ ")";
    auto report = Report(law,normalize ? "Normalized" : "TotalEq",null,null,false);
    if (!normalize && !product) report.leanMean = z ~ " * " ~ (kind == TypeKind.boolean ? coordinates[0].toString : "((" ~ literal ~ " : " ~ carrier ~ ") : ℝ)");
    report.terms = terms;
    return report;
}

/// A Poisson law whose rate is a parameter that the program checks first. The
/// failure of the check is the outcome of the program.
private Report checkedSeries(Arena a, Bindings b, BoundNode root, ref Weight w, ref Rows.Point point, string evaluated, string axis, ref FunctionSyntax syntax) {
    // The rate is the parameter itself, and its exponential the factor.
    auto failure = b.node(b.at(root.c)), test = b.node(b.at(root.a));
    if (failure.op != BoundOp.distributionDirac || b.node(b.at(failure.a)).op != BoundOp.distributionZero || test.op != BoundOp.scalar) return Report.init;
    auto le = a.view(a.at(test.data));
    if (!w.poisson || !w.factor.one || le.op != Op.le || a.viewChild(a.at(test.data),0) != a.real_(0)) return Report.init;
    auto rate = a.viewChild(a.at(test.data),1), slot = a.view(rate).value;
    if (a.view(rate).op != Op.variable || slot >= syntax.scalar.variables.length || w.q.expression != text("(ξ.real ",slot,")")) return Report.init;
    auto r = w.constants.dup;
    auto unit = r.apply_("Real.exp",RealTerms.negated(w.q));
    if (w.p.poly.key != unit.poly.key) return Report.init;

    auto q = syntax.scalar.variables[slot].name, valid = "0≤" ~ q, Q = w.q.expression, ok = "0 ≤ " ~ Q;
    string i = "i";
    while (i == q || i == axis) i ~= "₁";
    auto start = point.origin.zero ? "" : point.origin.toString ~ "+", step = point.stride.one ? "" : point.stride.toString ~ "·";
    string weight(string n) { return "exp(-" ~ q ~ ")·" ~ q ~ "^" ~ n ~ "/" ~ n ~ "!"; }
    auto law = Collected("[" ~ valid ~ "]·∑(" ~ i ~ ":ℕ). " ~ weight(i) ~ "·δ(" ~ start ~ step ~ i ~ ")[@axis@]","ℕ",
        "if " ~ ok ~ " then Distribution.seriesD (fun i => (" ~ w.law ~ ") •ᵐ δᵐ (" ~ point.value ~ ")) else Distribution.zeroValue","1",
        "fun x => (x : ℝ)","if " ~ valid ~ " then " ~ start ~ step ~ q ~ " else ⊥","[" ~ q ~ "<0]","[" ~ valid ~ "]");
    auto index = LatticeLaw(point.origin,point.stride,one,one).index(axis);
    law.latticePMF = "[" ~ valid ~ "]·[" ~ index ~ "∈ℕ]·" ~ weight(point.origin.zero && point.stride.one ? index : "(" ~ index ~ ")");

    auto e = OpenEvaluation(a,b,new RealTerms,null);
    auto check = e.term(root.a);
    if (check.kind != OpenValue.Kind.truth) return Report.init;
    auto x = "(fun i : ℕ => " ~ point.value ~ ")";
    auto terms = new ObservedTerms;
    terms.value = "(if " ~ ok ~ " then " ~ names ~ "rows " ~ w.lean ~ " " ~ w.p.expression ~ " " ~ Q ~ " (fun i : ℕ => Distribution.Presentation.dirac (" ~ point.value ~ ")) else some (.dirac .zero))";
    terms.evaluation = "Known.same (Known.whether (ok := " ~ ok ~ ") " ~ check.proof ~ " " ~ evaluated ~ "\n      (Eq.refl (some (.dirac .zero) : Option (Distribution.D (Distribution.D ℕ))))) rfl";
    auto holds = "(ok := " ~ ok ~ ") (w := " ~ w.lean ~ ") (q := " ~ Q ~ ") (p := " ~ w.p.expression ~ ") (fun _ => " ~ w.constants.positive(w.p) ~ ") (fun h => h)";
    terms.law = "(" ~ names ~ "checkedReport " ~ holds ~ " " ~ x ~ ")";
    terms.failure = "(" ~ names ~ "checkedShare " ~ holds ~ " " ~ x ~ ")";
    auto first = numeral(point.origin), stride = numeral(point.stride);
    auto mean = RealTerms.added(first,RealTerms.multiplied(stride,w.q));
    terms.mean = "(" ~ names ~ "checkedMean " ~ holds ~ " " ~ first.expression ~ " " ~ stride.expression ~ " (fun i : ℕ => " ~ point.embedding ~ ") rfl)";
    auto report = Report(law,"Normalized",null,null,true);
    report.symbolicLaw = true;
    report.leanError = "if " ~ ok ~ " then 0 else 1";
    report.leanMean = mean.expression;
    report.terms = terms;
    return report;
}

/// Programs that return a point or call themselves again, with constant
/// weights. What comes back goes through affine maps, or the call has an
/// argument that is affine in that of the caller. The points form an orbit.
private struct Orbit {
    Arena a;
    Bindings b;
    TypeKind carrier;
    Rational start, factor, ratio;     // the first point, and the weights of both branches
    Rational slope = one, offset;      // of the map from one point to the next
    RealForm slopes, offsets, starts;  // as the proof composes them
    string proof;                      // up to the closed form of the orbit

    private static bool scalar(TypeKind k) { return k == TypeKind.natural || k == TypeKind.integer || k == TypeKind.real_; }
    private static string view(TypeKind k) { return "Distribution.OrbitView." ~ (k == TypeKind.natural ? "nat" : k == TypeKind.integer ? "int" : "real"); }
    private static Sort sort(TypeKind k) { return k == TypeKind.natural ? Sort.natural : k == TypeKind.integer ? Sort.integer : Sort.real_; }
    private TypeKind kind(uint id) { return b.typePool.view(b.type(b.at(id))).kind; }
    private BoundNode node(uint id) { return b.node(b.at(id)); }

    // A constant weight, with its proof.
    private string weight(uint id, out Rational q) {
        auto e = OpenEvaluation(a,b,new RealTerms,null);
        auto w = e.term(id);
        if (w.kind != OpenValue.Kind.real_ || !w.plain || !w.form.number || w.form.value.words > 128) return null;
        q = w.form.value;
        return e.shown(w,numeral(q));
    }
    // s·y + c for the variable y of a function, with `outer` other variables.
    private string affine(uint id, TypeKind domain, uint outer, out Rational s, out Rational c) {
        auto r = new RealTerms;
        auto e = OpenEvaluation(a,b,r,null);
        e.variables = new OpenValue[outer] ~ (domain == TypeKind.real_ ? e.realVariable("y") : e.exactVariable("y",sort(domain)));
        auto x = e.term(id);
        if (!x.numeric || !x.plain || !x.form.poly.affine(0,s,c) || s.words > 128 || c.words > 128) return null;
        auto target = r.added(r.multiplied(numeral(s),r.atomForm(0)),numeral(c));
        return "(fun y => " ~ (x.kind == OpenValue.Kind.real_ ? "(" ~ names ~ "At.real " ~ e.shown(x,target) ~ ")" :
            "(Known.reads_shown " ~ r.list ~ " " ~ x.form.term ~ " " ~ target.term ~ " " ~ x.proof ~ " rfl)") ~ ")";
    }
    private string closed(uint id, out RealForm x) {
        auto e = OpenEvaluation(a,b,new RealTerms,null);
        auto y = e.term(id);
        if (!y.numeric || !y.plain || !y.form.number || y.form.value.words > 128) return null;
        x = y.form;
        return y.kind == OpenValue.Kind.real_ ? "(" ~ names ~ "At.real " ~ y.proof ~ ")" : y.proof;
    }

    // The branches in the order in which they stand, a point and what follows.
    private bool branches(uint id, out string weights, out uint point, out uint rest) {
        auto sum = node(id);
        if (sum.op != BoundOp.distributionAdd) return false;
        auto first = node(sum.a), second = node(sum.b);
        if (first.op != BoundOp.distributionScale || second.op != BoundOp.distributionScale || node(first.b).op != BoundOp.distributionDirac) return false;
        auto p = weight(first.a,factor), q = p.length ? weight(second.a,ratio) : null;
        if (!q.length || factor <= Rational(0) || ratio <= Rational(0) || ratio >= one) return false;
        weights = p ~ " " ~ q ~ " (RealTerm.atMost [] .zero " ~ numeral(factor).term ~ " rfl) (RealTerm.atMost [] .zero " ~ numeral(ratio).term ~ " rfl)";
        point = node(first.b).a;
        rest = second.b;
        return true;
    }

    // The maps on the way back, the last one outermost.
    private string maps(uint id, uint depth) {
        auto n = node(id);
        if (n.op == BoundOp.variable && n.data == 0) {
            slopes = numeral(one);
            offsets = numeral(Rational(0));
            return "(" ~ names ~ "Returns.here " ~ view(carrier) ~ ")";
        }
        if (n.op != BoundOp.distributionBind || depth > 64) return null;
        auto before = maps(n.a,depth+1);
        auto k = node(n.b);
        if (!before.length || k.op != BoundOp.lambda || kind(node(k.a).a) != carrier || node(k.a).op != BoundOp.distributionDirac) return null;
        auto domain = b.typePool.view(b.typePool.view(b.type(b.at(n.b))).fields[0]).kind;
        if (domain != carrier) return null;
        Rational s, c;
        auto h = affine(node(k.a).a,carrier,1,s,c);
        if (!h.length) return null;
        slope = s*slope;
        offset = s*offset+c;
        slopes = RealTerms.multiplied(numeral(s),slopes);
        offsets = RealTerms.added(RealTerms.multiplied(numeral(s),offsets),numeral(c));
        return "(" ~ names ~ "Returns." ~ (carrier == TypeKind.real_ ? "realBind" : "bind") ~ " (s := " ~ numeral(s).expression ~ ") (e := " ~ numeral(c).expression ~ ") " ~ before ~ " " ~ h ~ ")";
    }

    bool read(uint id) {
        auto root = node(id);
        string weights;
        uint point, rest;
        if (root.op == BoundOp.distributionFixed) {
            auto f = node(root.a);
            if (f.op != BoundOp.lambda || !branches(f.a,weights,point,rest)) return false;
            carrier = kind(point);
            if (!scalar(carrier)) return false;
            auto seed = closed(point,starts), back = seed.length ? maps(rest,0) : null;
            if (!back.length) return false;
            start = starts.value;
            proof = "(" ~ names ~ "returned " ~ back ~ " @closes@ " ~ weights ~ " " ~ seed;
            return true;
        }
        if (root.op != BoundOp.apply) return false;
        auto kernel = node(root.a);
        if (kernel.op != BoundOp.distributionKernel) return false;
        auto f = node(kernel.a);
        if (f.op != BoundOp.lambda || node(f.a).op != BoundOp.lambda || !branches(node(f.a).a,weights,point,rest)) return false;
        auto domain = kind(root.b), call = node(rest);
        carrier = kind(point);
        if (!scalar(carrier) || !scalar(domain) || call.op != BoundOp.apply || node(call.a).op != BoundOp.variable || node(call.a).data != 1) return false;
        Rational u, v, s, c;
        RealForm at;
        auto he = affine(point,domain,1,u,v), hs = he.length ? affine(call.b,domain,1,s,c) : null, hx = hs.length ? closed(root.b,at) : null;
        if (!hx.length) return false;
        start = u*at.value+v;
        slope = s;
        offset = u*c+(one-s)*v;
        slopes = numeral(s);
        offsets = RealTerms.added(RealTerms.multiplied(numeral(u),numeral(c)),RealTerms.multiplied(RealTerms.subtracted(numeral(one),numeral(s)),numeral(v)));
        starts = RealTerms.added(RealTerms.multiplied(numeral(u),at),numeral(v));
        proof = "(" ~ names ~ "called (v := " ~ view(carrier) ~ ") (w := " ~ view(domain) ~ ") (u := " ~ numeral(u).expression ~ ") (b := " ~ numeral(v).expression ~ ") (s := " ~ numeral(s).expression ~
            ") (r := " ~ numeral(c).expression ~ ") " ~ weights ~ " " ~ he ~ " " ~ hs ~ " " ~ hx ~ " @closes@";
        return true;
    }
    string viewed() const { return view(carrier); }
    /// The proof for the orbit `x`, with its first value and its step.
    string closing(string x, string first, string step) const {
        auto closes = "(RealTerm.equal [] " ~ slopes.term ~ " " ~ numeral(slope).term ~ " rfl) (RealTerm.equal [] " ~ offsets.term ~ " " ~ numeral(offset).term ~ " rfl)";
        return proof.replace("@closes@",closes) ~ " " ~ x ~ "\n      (RealTerm.equal [] " ~ starts.term ~ " " ~ first ~ " rfl) " ~ step ~ ")";
    }
}

/// An orbit that rests after its first point, or alternates between two.
private Report pairReport(ref Orbit o, ref Weight w, RealForm center, RealForm k, string image, Rational second, bool normalize) {
    import qsym.collected : Points;
    auto p = o.factor, q = o.ratio, rest = o.slope.zero ? one-q : one-q*q;
    Rational[2] weights = [o.slope.zero ? p : p/rest,p*q/rest], points = [o.start,second];
    auto mass = weights[0]+weights[1], sum = weights[0]*points[0]+weights[1]*points[1];
    auto type = o.carrier == TypeKind.natural ? "ℕ" : o.carrier == TypeKind.integer ? "ℤ" : "ℝ";
    string at(size_t i) {
        return o.carrier == TypeKind.real_ ? numeral(points[i]).term : (o.carrier == TypeKind.natural ? "(.nat " ~ points[i].toString : "(.int (" ~ points[i].toString ~ ")") ~ ")";
    }
    string law(bool shown) {
        string z = "some (";
        foreach (i, y; points) z ~= (i ? " +ᵐ (" : "(") ~ (shown ? weights[i]/mass : weights[i]).toString ~ ") •ᵐ δᵐ (" ~ y.toString ~ " : " ~ type ~ ")";
        return z ~ ")";
    }
    auto claim(string d) { return "Distribution.TotalEq " ~ d ~ " (" ~ law(false) ~ ")"; }
    auto series = "(.inv (.sub .one " ~ (o.slope.zero ? w.q.term : "(.pow " ~ w.q.term ~ " 2)") ~ "))", next = "(.mul (.mul " ~ w.p.term ~ " " ~ w.q.term ~ ") " ~ series ~ ")";
    auto terms = new ObservedTerms;
    terms.claim = claim("@answer@");
    terms.evaluation = "Known.reported (P := fun d => " ~ claim("d") ~ ")\n    (" ~ names ~ (o.slope.zero ? "resting " : "alternating ") ~ image ~ " " ~ w.converges ~
        " (RealTerm.equal [] " ~ at(0) ~ " (.add " ~ center.term ~ " " ~ k.term ~ ") rfl) (RealTerm.equal [] " ~ at(1) ~ " " ~
        (o.slope.zero ? center.term : "(.sub " ~ center.term ~ " " ~ k.term ~ ")") ~ " rfl)\n      (RealTerm.equal [] " ~ (o.slope.zero ? w.p.term : "(.mul " ~ w.p.term ~ " " ~ series ~ ")") ~ " " ~
        numeral(weights[0]).term ~ " rfl) (RealTerm.equal [] " ~ next ~ " " ~ numeral(weights[1]).term ~ " rfl)) rfl rfl";
    Points shown;
    foreach (i, y; points) shown.add("(" ~ y.toString ~ ")","(" ~ y.toString ~ ")",weights[i]);
    auto collected = shown.render(type,mass,Rational(0),normalize);
    collected.literal = law(normalize);
    collected.score = "fun x => (x : ℝ)";
    auto mean = normalize ? sum/mass : sum;
    collected.mean = mean.toString;

    enum own = "(evaluated γ ξ ρ)";
    auto z = numeral(mass), whole = "(RealTerm.equal [] (.add " ~ numeral(weights[0]).term ~ " " ~ numeral(weights[1]).term ~ ") " ~ z.term ~ " rfl) (RealTerm.less [] .zero " ~ z.term ~ " rfl)";
    string share(size_t i) { return "(RealTerm.equal [] " ~ numeral(weights[i]).term ~ " (.mul " ~ z.term ~ " " ~ numeral(weights[i]/mass).term ~ ") rfl)"; }
    auto scored = "(RealTerm.equal [] (.add (.mul " ~ numeral(weights[0]).term ~ " " ~ at(0) ~ ") (.mul " ~ numeral(weights[1]).term ~ " " ~ at(1) ~ ")) " ~
        (normalize ? "(.mul " ~ z.term ~ " " ~ numeral(mean).term ~ ")" : numeral(mean).term) ~ " rfl)";
    if (normalize) {
        terms.law = "(" ~ names ~ "pairReport " ~ own ~ " " ~ whole ~ " " ~ share(0) ~ " " ~ share(1) ~ ")";
        terms.mean = "(" ~ names ~ "pairMean " ~ own ~ " " ~ whole ~ " " ~ scored ~ ")";
    } else {
        terms.law = own;
        terms.mean = "(" ~ names ~ "pairIntegral " ~ own ~ " " ~ scored ~ ")";
        terms.failure = "(" ~ names ~ "pairWhole " ~ own ~ " " ~ whole ~ ")";
    }
    auto report = Report(collected,normalize ? "Normalized" : "TotalEq");
    report.terms = terms;
    return report;
}

package Report orbitReport(Arena a, FunctionResult result, bool normalize, string axis) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted) return Report.init;
    auto d = result.reduction.output;
    if (b.context(d) != b.empty() || b.typePool.view(b.type(d)).kind != TypeKind.distribution) return Report.init;
    auto o = Orbit(a,b);
    if (!o.read(d.id)) return Report.init;
    Weight w;
    w.p = numeral(o.factor);
    w.q = numeral(o.ratio);
    w.factor = o.factor;
    auto terms = new ObservedTerms;
    auto program = names ~ "Weight.geometric " ~ w.p.expression ~ " " ~ w.q.expression;
    string known(string claim, string proof) { return "Known.reported (P := fun d => " ~ claim ~ ")\n    " ~ proof ~ " rfl rfl"; }
    enum own = "(evaluated γ ξ ρ)";
    auto t = numeral(o.slope), c = numeral(o.offset);
    if (o.slope.one) {
        if (o.offset.zero) return Report.init;
        // The point at depth i is start + offset·i.
        auto e = OpenEvaluation(a,b,new RealTerms,null);
        auto line = e.line(o.start,o.offset,"i",Orbit.sort(o.carrier));
        if (!line.known) return Report.init;
        auto s = numeral(o.start), index = e.reals.index("i");
        auto x = "(fun i : ℕ => " ~ s.expression ~ " + " ~ c.expression ~ " * (i : ℝ))";
        auto equal = e.reals.equal(line.form,e.reals.added(s,e.reals.multiplied(c,index)));
        auto embedding = o.carrier == TypeKind.real_ ? equal : "(" ~ line.reading ~ ".trans " ~ equal ~ ")";
        auto proof = "(" ~ names ~ "decoded " ~ o.closing(x,"(.add " ~ s.term ~ " (.mul " ~ c.term ~ " (.nat 0)))","(" ~ names ~ "line_step _ _)") ~
            " (y := fun i : ℕ => " ~ line.value ~ ") (fun i => " ~ embedding ~ "))";
        auto claim(string d) { return "Distribution.TotalEq " ~ d ~ " (" ~ names ~ "rows " ~ program ~ " (fun i : ℕ => " ~ line.value ~ "))"; }
        terms.claim = claim("@answer@");
        terms.evaluation = known(claim("d"),proof);
        return written(w,o.start,o.offset,line.value,embedding,o.carrier,false,normalize,axis,terms,Transfer(own));
    }
    // The point at depth i is center + k·slopeⁱ.
    auto center = o.offset/(one-o.slope), k = o.start-center;
    // Stationary points are handled by the invariant-emission rule.
    if (k.zero) return Report.init;
    auto s = numeral(center), m = numeral(k);
    auto x = "(fun i : ℕ => " ~ s.expression ~ " + " ~ m.expression ~ " * " ~ t.expression ~ "^i)";
    auto image = o.closing(x,"(.add " ~ s.term ~ " (.mul " ~ m.term ~ " (.pow " ~ t.term ~ " 0)))",
        "(" ~ names ~ "power_step _ _ (RealTerm.equal [] (.add (.mul " ~ t.term ~ " " ~ s.term ~ ") " ~ c.term ~ ") " ~ s.term ~ " rfl))");
    if (o.slope.zero || o.slope == -one) return pairReport(o,w,s,m,image,o.slope.zero ? center : center-k,normalize);
    auto claim(string d) { return "Distribution.GeometricImage " ~ d ~ " " ~ o.viewed ~ " " ~ x ~ " " ~ w.p.expression ~ " " ~ w.q.expression; }
    terms.claim = claim("@answer@");
    terms.evaluation = known(claim("d"),image);
    auto stop = one-o.ratio, mass = o.factor/stop, growth = o.ratio*o.slope, weight = normalize ? stop : o.factor;
    bool finite = -one < growth && growth < one;
    auto mean = finite ? center+stop*k/(one-growth) : Rational(0);
    auto type = o.carrier == TypeKind.natural ? "ℕ" : o.carrier == TypeKind.integer ? "ℤ" : "ℝ";
    auto value = s.expression ~ " + " ~ m.expression ~ " * " ~ t.expression ~ "^i";
    if (o.carrier != TypeKind.real_) value = "⌊(" ~ value ~ " : ℝ)⌋" ~ (o.carrier == TypeKind.natural ? "₊" : "");
    auto law = Collected(null,type,"Distribution.seriesD (fun i => (" ~ (normalize ? w.law : w.raw) ~ ") •ᵐ δᵐ (" ~ value ~ "))",mass.toString,"fun x => (x : ℝ)",
        finite ? (normalize ? mean : mass*mean).toString : null,"0",mass.toString);
    auto i = axis == "i" ? "i'" : "i";
    auto base = o.slope.integral && o.slope > Rational(0) ? o.slope.toString : "(" ~ o.slope.toString ~ ")";
    auto point = (k.one ? "" : k == -one ? "-" : k.toString ~ "·") ~ base ~ "^" ~ i ~ (center.zero ? "" : (center < Rational(0) ? "" : "+") ~ center.toString);
    auto q = "(" ~ o.ratio.toString ~ ")";
    auto series = "∑(" ~ i ~ ":ℕ). " ~ (weight == o.ratio ? q ~ "^(" ~ i ~ "+1)" : (weight.one ? "" : weight.toString ~ "·") ~ q ~ "^" ~ i) ~ "·";
    law.display = series ~ "δ(" ~ point ~ ")[" ~ axis ~ "]";
    // No injectivity assumption. All visits to the same outcome contribute.
    law.latticePMF = series ~ "[" ~ axis ~ "=" ~ point ~ "]";

    auto both = w.holds, transfer = own ~ ".law";
    string averaged = !finite ? null : "(" ~ names ~ "powerMean " ~ both.replace("(w := " ~ w.lean ~ ") ","") ~ " " ~ s.expression ~ " " ~ m.expression ~ " " ~ t.expression ~
        " (RealTerm.less [] (.neg .one) (.mul " ~ w.q.term ~ " " ~ t.term ~ ") rfl) (RealTerm.less [] (.mul " ~ w.q.term ~ " " ~ t.term ~ ") .one rfl) " ~ own ~ ".exactOn (RealTerm.equal [] (.add " ~
        s.term ~ " (.div (.mul (.sub .one " ~ w.q.term ~ ") " ~ m.term ~ ") (.sub .one (.mul " ~ w.q.term ~ " " ~ t.term ~ ")))) " ~ numeral(mean).term ~ " rfl))";
    if (normalize) {
        terms.law = "(Distribution.transfer_normalized " ~ transfer ~ " (" ~ names ~ "report " ~ both ~ " _))";
        if (finite) terms.mean = "(Distribution.transfer_mean " ~ transfer ~ " " ~ averaged ~ ")";
    } else {
        terms.law = transfer;
        if (finite) terms.mean = "(Distribution.transfer_integral " ~ transfer ~ " (" ~ names ~ "raw (" ~ names ~ "mass (p := " ~ w.p.expression ~ ") " ~ w.holds(false) ~ " _) (RealTerm.equal [] (.mul " ~ w.p.term ~
            " (.inv (.sub .one " ~ w.q.term ~ "))) " ~ numeral(mass).term ~ " rfl) " ~ averaged ~ " (RealTerm.equal [] (.mul " ~ numeral(mass).term ~ " " ~ numeral(mean).term ~ ") " ~
            numeral(mass*mean).term ~ " rfl)))";
        terms.failure = "(" ~ names ~ "whole " ~ transfer ~ " " ~ both ~ ")";
    }
    auto report = Report(law,normalize ? "Normalized" : "TotalEq",null,null,true);
    report.terms = terms;
    return report;
}

@system unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report report(string source, bool markers = false, bool normalize = true, string axis = "i") {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        return seriesReport(a,syntax.run(a,source),markers,normalize,axis);
    }
    Report row(string weight, string point = "n") { return report("sumD(λ(n:ℕ).scaleD(" ~ weight ~ ",δ(" ~ point ~ ")))"); }
    auto scaled = row("3*(1/2)^n/tgamma(n+1)");
    assert(scaled.law.display == "∑(i':ℕ). exp(-1/2)·(1/2)^i'/i'!·δ(i')[i]");
    assert(scaled.law.mean == "1/2" && scaled.law.mass == "((3) * (Real.exp (1/2)))");
    // The product is over exactly the numbers below the index.
    Report product(string g, string count = "n") { return row("3*(1/2)^n/(prodN(" ~ count ~ ",λ(j:ℕ)." ~ g ~ "):ℝ)"); }
    assert(product("1+j").law.display == scaled.law.display && product("j+1").law.mean == scaled.law.mean);
    assert(!product("j+2").available && !product("1+n").available && !product("1+j","1+n").available);
    auto batches = report("sumD(λ(n:ℕ).scaleD(4^n/tgamma(1+n),δ(δ(3*n+5))))",true,true,"x");
    assert(batches.law.display == "∑(i:ℕ). exp(-4)·4^i/i!·δ(5+3·i)[x]" && batches.law.mean == "17");
    auto zero = row("0^n/tgamma(1+n)");
    assert(!zero.indexed && zero.law.display == "δ(0)[i]" && zero.law.mean == "0");
    assert(row("1/tgamma(1+n)").law.display == "∑(i':ℕ). exp(-1)/i'!·δ(i')[i]",row("1/tgamma(1+n)").law.display);
    assert(!row("(-2)^n/tgamma(1+n)").available && !row("2^n/tgamma(2+n)").available && !row("2^n/tgamma(1+n)","n*n").available);

    auto pascal = row("3*(1/2)^n*tgamma(n+3)/tgamma(1+n)","2+4*n");
    assert(pascal.law.display == "∑(i':ℕ). 1/8·choose(i'+2,i')·(1/2)^i'·δ(2+4·i')[i]");
    assert(pascal.law.mean == "14" && pascal.law.mass == "48");
    assert(!row("(1/2)^n*tgamma(n+3)").available && !row("2^n*tgamma(n+3)/tgamma(1+n)").available && !row("(1/2)^n*tgamma(n+3)/tgamma(2+n)").available);
    Report column(string top, string lower) { return row("(1/2)^n*(choose(" ~ top ~ "," ~ lower ~ "):ℝ)"); }
    foreach (k; ["3", "n"]) assert(column("n+3",k).law.mean == "4" && column("n+3",k).law.mass == "16");
    assert(column("n+1","1").law.mean == "2" && row("(n+1)*(1/2)^n").law.mean == "2");
    assert(!column("n+3","2").available && !column("2*n+3","3").available && !column("n+3","n+1").available);

    // The numbers after the index make a binomial up to a factor.
    foreach (weight; ["(n+1)*(n+2)*(1/2)^n", "(n^2+3*n+2)*(1/2)^n", "2*(1/2)^n*(choose(n+2,2):ℝ)"]) {
        auto after = row(weight);
        assert(after.law.display == "∑(i':ℕ). 1/8·choose(i'+2,i')·(1/2)^i'·δ(i')[i]",after.law.display);
        assert(after.law.mean == "3" && after.law.mass == "16");
    }
    assert(row("5*(n+1)*(n+2)*(n+3)*(1/3)^n").law.mean == "2");
    assert(!row("(n+1)*(n+3)*(1/2)^n").available && !row("(n+2)*(1/2)^n").available && !row("(n*n+1)*(1/2)^n").available);

    Report rising(string shape, string divisor = "1+j", string n = "n", string rate = "1/2", string prefactor = "6") {
        return row(prefactor ~ "*(" ~ rate ~ ")^n*prodN(" ~ n ~ ",λ(j:ℕ).(" ~ shape ~ "+j)/((" ~ divisor ~ "):ℝ))","2+4*n");
    }
    assert(rising("(3:ℝ)").law.mean == pascal.law.mean);
    assert(rising("(3/2:ℝ)").law.mean == "8");
    assert(rising("(3/2:ℝ)","1+j","n","1/2","sqrt(2)/2").law.mean == "8");
    assert(!rising("(3:ℝ)","2+j").available && !rising("(3:ℝ)","j").available && !rising("(3:ℝ)","1+j","1+n").available);
    assert(!rising("(3:ℝ)","1+j","n","1").available && !rising("(n:ℝ)").available && !rising("(-2:ℝ)").available);

    auto fair = report("sumD(λ(n:ℕ).scaleD(1/2*(1/2)^n,δ(δ(n))))",true,true,"r");
    assert(fair.law.display == "∑(i:ℕ). (1/2)^(i+1)·δ(i)[r]");
    assert(fair.law.latticePMF == "[r∈ℕ]·(1/2)^(r+1)");
    assert(fair.law.mean == "1" && fair.law.mass == "1" && fair.lowerRay.proof.length);
    auto stride = row("5*(2/3)^n","1+2*n");
    assert(stride.law.mean == "5" && stride.law.mass == "15");
    auto first = report("sumD(λ(n:ℕ).scaleD((0:ℝ)^n,δ(δ(n+7))))",true,true,"x");
    assert(first.law.display == "δ(7)[x]" && first.law.mean == "7");
    assert(!row("(1:ℝ)^n").available && !row("(3/2)^n").available && !row("(-1/2)^n").available);
    // Powers with several rates, and exponents that are affine in the index.
    assert(row("(1/2)^n*(1/3)^(n+1)").law.mean == "1/5" && row("(1/2)^(2*n+1)").law.mass == "2/3");
    // Points in other carriers.
    assert(row("(1/2)^n","(n:ℝ)/2-1").law.display == "∑(i':ℕ). (1/2)^(i'+1)·δ(-1+1/2·i')[i]");
    assert(row("(1/2)^n","3-2*(n:ℤ)").law.mean == "1" && row("(1/2)^n","(n:ℚ)/3").law.mean == "1/3");
    // Without normalization the factor is that of the program.
    auto raw = report("sumD(λ(n:ℕ).scaleD(3*(1/2)^n,δ(n)))",false,false,"x");
    assert(raw.law.display == "∑(i:ℕ). 3·(1/2)^i·δ(i)[x]" && raw.law.mean == "6" && raw.terms.failure.length);
    auto poisson = report("sumD(λ(n:ℕ).scaleD(sqrt(2)*exp(-1)*(1/2)^n/tgamma(1+n),δ(n)))",false,false,"x");
    assert(poisson.law.display == "∑(i:ℕ). sqrt(2)·exp(-1)·(1/2)^i/i!·δ(i)[x]",poisson.law.display);
    assert(poisson.law.scalarPMF == "[x=floorN(x)]·sqrt(2)·exp(-1)·(1/2)^floorN(x)/tgamma(1+floorN(x))",poisson.law.scalarPMF);
    assert(poisson.law.mean == "1/2·sqrt(2)·exp(-1/2)" && poisson.leanMean.length);
    auto real_ = report("sumD(λ(n:ℕ).scaleD((1/2)^n*prodN(n,λ(j:ℕ).((3/2:ℝ)+j)/((1+j):ℝ)),δ(n)))",false,false,"x");
    assert(real_.law.mean == "3/2·(1/2)^(-3/2)",real_.law.mean);
}

// A symbolic rate stands behind a check.
@system unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report checked(string condition = "0≤l", string weight = "exp(-l)*l^n", string point = "n", string fallback = "δ(zeroD(ℕ))") {
        auto syntax = new FunctionSyntax;
        syntax.unfinished = true;
        syntax.declare("l:ℝ");
        syntax.declare("p:ℝ");
        auto result = syntax.run(a,"if " ~ condition ~ " then sumD(λ(n:ℕ).scaleD(" ~ weight ~ "/(prodN(n,λ(j:ℕ).j+1):ℝ),δ(δ(" ~ point ~ ")))) else " ~ fallback);
        return seriesReport(a,result,true,true,"r",syntax);
    }
    auto variable = checked;
    assert(variable.law.latticePMF == "[0≤l]·[r∈ℕ]·exp(-l)·l^r/r!");
    assert(variable.law.mean == "if 0≤l then l else ⊥");
    assert(checked("0≤l","exp(-l)*l^n","5+3*n").law.mean == "if 0≤l then 5+3·l else ⊥");
    assert(!checked("0≤p").available && !checked("0≤l","exp(-p)*l^n").available && !checked("0≤l","2*exp(-l)*l^n").available);
    assert(!checked("0≤l","exp(-l)*l^n","n","δ(δ(0))").available);
}

@system unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report report(string source, string axis = "@axis@", bool normalize = true) {
        FunctionSyntax syntax;
        return orbitReport(a,syntax.run(a,source),normalize,axis);
    }
    enum sample = "μ(d:Distribution(ℕ)). 1/2·δ(0)+1/2·bindD(d,λ(x:ℕ).δ(x+1))";
    auto counter = report(sample);
    assert(report(sample,"x").law.scalarPMF == "[x=floorN(x)]·(1/2)^(floorN(x)+1)");
    assert(report(sample,"i").law.display == "∑(i':ℕ). (1/2)^(i'+1)·δ(i')[i]");
    assert(counter.law.literal == "Distribution.seriesD (fun i => ((1 - (1/2)) * (1/2)^i) •ᵐ δᵐ (i))",counter.law.literal);
    assert(counter.law.display == "∑(i:ℕ). (1/2)^(i+1)·δ(i)[@axis@]");
    assert(counter.law.mean == "1" && counter.law.mass == "1" && counter.lowerRay.proof.length);

    // Preserve the original mass in the proof while conditioning the display.
    enum late = "μ(d:Distribution(ℕ)). 1/6·δ(4)+2/3·bindD(d,λ(x:ℕ).δ(2+x))";
    auto shifted = report(late);
    assert(shifted.law.display == "∑(i:ℕ). 1/3·(2/3)^i·δ(4+2·i)[@axis@]");
    assert(shifted.law.mass == "1/2" && shifted.law.mean == "8");
    auto raw = report(late,"x",false);
    assert(raw.law.display == "∑(i:ℕ). 1/6·(2/3)^i·δ(4+2·i)[x]" && raw.law.mean == "4");

    auto loop = report("(μ₀(k:ℕ→Distribution(ℝ)).λ(x:ℕ).1/3·δ(x:ℝ)+2/3·k(x+2))(4)");
    assert(loop.law.leanType == "ℝ" && loop.law.mean == "8");
    assert(loop.law.display == shifted.law.display);

    // An affine observation of the running state and an affine return
    // can give the same orbit, despite different operational semantics.
    auto forward = report("(μ₀(k:ℕ→Distribution(ℕ)).λ(x:ℕ).3/4·δ(2*x+1)+1/4·k(2*x+1))(1)");
    auto backward = report("μ₀(d:Distribution(ℕ)). 3/4·δ(3)+1/4·bindD(d,λ(x:ℕ).δ(2*x+1))");
    assert(forward.law.display == "∑(i:ℕ). 3/4·(1/4)^i·δ(4·2^i-1)[@axis@]");
    assert(backward.law.display == forward.law.display);
    assert(forward.law.mean == "5" && backward.law.mean == "5");

    auto realShift = report("μ(d:Distribution(ℝ)). 1/2·δ(7:ℝ)+1/2·bindD(d,λ(x:ℝ).δ(x+1))","r");
    assert(realShift.law.display == "∑(i:ℕ). (1/2)^(i+1)·δ(7+i)[r]");
    assert(realShift.law.mean == "8");
    auto descending = report("μ₀(d:Distribution(ℝ)). 1/2·δ(7:ℝ)+1/2·bindD(d,λ(x:ℝ).δ(x-3))","r");
    assert(descending.law.display == "∑(i:ℕ). (1/2)^(i+1)·δ(7-3·i)[r]");
    assert(descending.law.mean == "4" && !descending.lowerRay.available);

    assert(!report("δ(1)").available);
    enum doubling = "μ₀(d:Distribution(ℕ)). 1/3·δ(2)+1/2·bindD(d,λ(x:ℕ).δ(2*x))";
    auto critical = report(doubling);
    assert(critical.law.display == "∑(i:ℕ). (1/2)^(i+1)·δ(2·2^i)[@axis@]");
    assert(critical.law.mass == "2/3" && !critical.law.mean.length && !critical.provesMean);
    assert(critical.law.latticePMF == "∑(i:ℕ). (1/2)^(i+1)·[@axis@=2·2^i]");
    assert(report(doubling,"x",false).law.display == "∑(i:ℕ). 1/3·(1/2)^i·δ(2·2^i)[x]");
    assert(!report("μ₀(d:Distribution(ℕ)). 1/3·δ(2)+1/2·bindD(d,λ(x:ℕ).δ(x*x))").available);
    assert(!report("μ₀(d:Distribution(ℕ)). 1/3·δ(2)+3/2·bindD(d,λ(x:ℕ).δ(x+1))").available);
    // An orbit of two points is a finite law.
    enum flip = "μ(d:Distribution(ℤ)). 1/2·δ((1:ℤ))+1/2·bindD(d,λ(x:ℤ).δ(-x))";
    assert(report(flip).law.display == "2/3·δ(1)+1/3·δ(-1)" && report(flip).law.mean == "1/3" && report(flip,"x",false).law.mean == "1/3");
    auto rest = report("(μ₀(k:ℕ→Distribution(ℕ)).λ(x:ℕ).1/3·δ(2*x)+1/2·k(3))(1)");
    assert(rest.law.display == "1/2·δ(2)+1/2·δ(6)" && rest.law.mean == "4" && rest.law.mass == "2/3",rest.law.display);
    auto signedLaw = report("μ₀(d:Distribution(ℤ)). 1/3·δ(-1)+2/3·bindD(d,λ(x:ℤ).δ(x+1))");
    assert(signedLaw.law.display == "∑(i:ℕ). 1/3·(2/3)^i·δ(-1+i)[@axis@]");
    assert(signedLaw.law.leanType == "ℤ" && signedLaw.law.mean == "1");
}

@system unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report report(string source, bool markers, bool normalize) {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        return seriesReport(a,syntax.run(a,source),markers,normalize,"r");
    }
    // An index that is tested before the point is returned.
    Report observe(string test, bool normalize = true) {
        return report("sumD(λ(i:ℕ).scaleD(1/2*(1/2)^i,if " ~ test ~ " then δ(δ(2*i+1)) else zeroD(Distribution(ℕ))))",true,normalize);
    }
    auto band = observe("1≤i∧i≤3");
    assert(band.law.display == "∑(i:ℕ). [i<3]·4/7·(1/2)^i·δ(3+2·i)[r]");
    assert(band.law.mass == "7/16" && band.law.mean == "29/7" && !band.lowerRay.available);
    assert(observe("1≤i∧i≤3",false).law.mean == "29/16");
    auto tail = observe("3<2*i");
    assert(tail.law.mean == "7" && tail.law.mass == "1/4" && tail.lowerRay.available);
    // Neither the work nor the output grows with the bounds.
    auto far = observe("1000000≤i");
    assert(far.law.mean == "2000003" && far.law.display == "∑(i:ℕ). (1/2)^(i+1)·δ(2000001+2·i)[r]");
    assert(observe("1000000≤i",false).law.mean == "2000003·(1/2)^1000000");
    assert(observe("1999≤2*i∧i<1001").law.display == "δ(2001)");
    assert(observe("1999≤2*i∧i<1001",false).law.display == "1/2·(1/2)^1000·δ(2001)");
    auto wide = observe("1000≤i∧i<1500");
    assert(wide.law.mean == "2003-1000·(1/2)^500/(1-(1/2)^500)");
    assert(wide.law.display == "∑(i:ℕ). [i<500]·1/(2·(1-(1/2)^500))·(1/2)^i·δ(2001+2·i)[r]");
    assert(!observe("i*i<10").available && !observe("i<2∨4<i").available);
    assert(!observe("i≤99999999999999999999999999999999999999999").available);
    // A finite law has a single point, unless the numbers are large.
    assert(!observe("i=3").available);
    Report point(string type, string value, bool normalize = true) {
        return report("sumD(λ(i:ℕ).scaleD(1/3*(2/3)^i,if i<2000 then δ(" ~ value ~ ") else zeroD(" ~ type ~ ")))",false,normalize);
    }
    assert(point("𝔹","true").law.display == "δ(true)" && point("𝔹","true",false).law.mean == "(1-(2/3)^2000)");
    assert(point("ℤ","(5:ℤ)",false).law.display == "(1-(2/3)^2000)·δ(5)");
    auto pair = point("ℝ^2","(3:ℝ,1/2:ℝ)",false);
    assert(pair.law.componentMeans.length == 2 && pair.law.display == "(1-(2/3)^2000)·δ(3,1/2)");
    // Other factors, and points that descend.
    auto root = report("sumD(λ(i:ℕ).scaleD(sqrt(2)*(1/2)^i,if 2≤i∧i<6 then δ(4-(i:ℝ)/2) else zeroD(ℝ)))",false,false);
    assert(root.law.display == "∑(i:ℕ). [i<4]·1/4·sqrt(2)·(1/2)^i·δ(3-1/2·i)[r]");
}
