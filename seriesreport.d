module qsym.seriesreport;

import qsym.binding : Bindings, BoundNode, BoundOp;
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
private struct Weight {
    enum Kind { geometric, factorial, next, pascal, rising }
    Kind kind;
    uint column;       // of a binomial
    Rational order;    // of a rising factorial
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
        }
    }
    bool poisson() const { return kind == Kind.factorial; }
    /// The sum of the series is a power of 1-q with this negative exponent.
    Rational shape() const {
        return kind == Kind.geometric ? one : kind == Kind.next ? Rational(2) :
            kind == Kind.pascal ? Rational(column+1) : order;
    }
    /// The term at n, where z is the power of the rate.
    RealForm term(ref RealTerms r, string n, RealForm z) {
        final switch (kind) {
            case Kind.geometric: return z;
            case Kind.factorial: return r.divided(z,r.factorial(n));
            case Kind.next: return r.multiplied(r.added(r.index(n),numeral(one)),z);
            case Kind.pascal: return r.multiplied(r.choose(n,column),z);
            case Kind.rising: return r.multiplied(r.rising(n,order),z);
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
        }
        return p.expression ~ " * " ~ z;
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
        else if (x.name == "root") { base = "(" ~ x.argument.value.toString ~ ")"; e = e*x.exponent; }
        else unprinted = true;
        printed ~= (printed.length ? "·" : "") ~ base ~ (e.one ? "" : "^(" ~ e.toString ~ ")");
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
        if (shape.integral && shape <= Rational(4096)) {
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
        auto least = "(RealTerm.atMost [] .zero " ~ q.term ~ " rfl)";
        if (poisson) return least;
        auto unit = "(And.intro " ~ least ~ " (RealTerm.less [] " ~ q.term ~ " .one rfl))";
        return kind == Kind.rising ? "(And.intro (RealTerm.atMost [] .zero " ~ numeral(order).term ~ " rfl) " ~ unit ~ ")" : unit;
    }
}

/// The rows of a sum over the natural numbers: their weights, and points that
/// are affine in the index.
private struct Rows {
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
    private void prime(uint id, ref bool[uint] seen) {
        if (id in seen) return;
        seen[id] = true;
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.scalar) e.scalar(a.at(n.data));
        else foreach (c; [n.a,n.b,n.c]) if (c != uint.max) prime(c,seen);
    }
    void start(uint id) {
        bool[uint] seen;
        prime(id,seen);
        constants = e.reals.atoms.length;
        e.variables = [e.exactVariable("i",Sort.natural)];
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
        string value, embedding; // the value, and that it embeds into this number
        string proof;
        bool known() const { return proof.length != 0; }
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
        Sort s;
        if (!b.typePool.scalarSort(b.type(b.at(id)),s)) return z;
        auto line = e.line(z.origin,z.stride,"i",s);
        if (!line.known) return z;
        z.value = line.value;
        auto affine = r.added(numeral(z.origin),r.multiplied(numeral(z.stride),index));
        auto equal = r.equal(line.form,affine);
        z.embedding = s == Sort.real_ ? equal : "(" ~ line.reading ~ ".trans " ~ equal ~ ")";
        z.proof = e.evaluates(id,line);
        foreach (_; 0 .. z.proof.length ? wrappers+1 : 0) z.proof = "(Known.dirac " ~ z.proof ~ ")";
        return z;
    }
}

/// What a report on a series shows, for points on a line.
private Report written(ref Weight w, Rational origin, Rational stride, string value, string embedding, TypeKind carrier, bool markers, bool normalize,
                       string axis, ObservedTerms* terms, string transfer = null) {
    auto rate = w.q.value;
    auto poisson = w.poisson;
    bool whole = w.shape.integral && w.shape <= Rational(4096);
    // Without normalization the factor stands in front of the printed weights.
    if (!normalize && (w.unprinted || rate.zero)) return Report.init;
    auto shape = whole ? cast(uint)w.shape.integer : 0;
    if (whole && rate.words*shape > 4096) return Report.init;
    auto stop = one-rate;
    auto mean = origin+stride*(poisson ? rate : w.shape*rate/stop);
    RealTerms reals;
    string sum;
    auto mass = w.mass(reals,sum), integral = mass.times(mean);

    auto type = carrier == TypeKind.natural ? "ℕ" : carrier == TypeKind.integer ? "ℤ" : carrier == TypeKind.rational ? "ℚ" : "ℝ";
    auto evidence = mass.rest.term.length ? mass.form.expression : mass.number.toString;
    auto law = Collected(null,type,null,evidence,"fun x => (x : ℝ)",normalize ? mean.toString : integral.text,"0",evidence);
    law.literal = "Distribution.seriesD (fun i => (" ~ (normalize ? w.law : w.raw) ~ ") •ᵐ δᵐ (" ~ value ~ "))";
    LatticeCDF cumulative;
    auto front = w.front;
    if (whole || poisson) {
        auto lattice = LatticeLaw(origin,stride,normalize ? poisson ? one : power(stop,shape) : w.factor,rate,0,shape ? shape : 1,poisson);
        auto factor = normalize || !front.rest.term.length && !poisson ? null : front.text;
        law.display = lattice.measure(axis,normalize,null,factor);
        law.latticePMF = lattice.pmf(axis,normalize,false,factor);
        law.scalarPMF = lattice.pmf(axis,normalize,true,factor);
        if (normalize && w.kind == Weight.Kind.geometric && stride > Rational(0) && !rate.zero)
            cumulative = LatticeCDF(lattice.cdf(axis,true),lattice.leanCumulative,null,true,lattice.cdf(axis,true,true));
    } else rising(law,w,origin,stride,axis,normalize ? "(" ~ stop.toString ~ ")^(" ~ w.order.toString ~ ")" : front.text);

    auto point = "(fun i : ℕ => " ~ value ~ ")", x = markers ? "(fun i : ℕ => Distribution.Presentation.dirac (" ~ value ~ "))" : point;
    if (terms.evaluation.length && !terms.claim.length) terms.value = "(" ~ names ~ "rows " ~ w.lean ~ " " ~ w.p.expression ~ " " ~ w.q.expression ~ " " ~ x ~ ")";
    auto both = w.holds;
    string rule(string name) {
        import std.ascii : toUpper;
        return "(" ~ names ~ (markers ? "marked" ~ toUpper(name[0]) ~ name[1 .. $] : name) ~ " ";
    }
    string carried(string lemma, string proof) { return transfer.length ? "(Distribution." ~ lemma ~ " " ~ transfer ~ " " ~ proof ~ ")" : proof; }
    auto first = numeral(origin), step = numeral(stride);
    auto affine = first.expression ~ " " ~ step.expression ~ " (fun i : ℕ => " ~ embedding ~ ")";
    auto average = "(.add " ~ first.term ~ " (.mul " ~ step.term ~ " " ~ w.mean ~ "))";
    string averaged(Rational v) { return rule("mean") ~ both ~ " " ~ affine ~ " (RealTerm.equal " ~ w.constants.list ~ " " ~ average ~ " " ~ numeral(v).term ~ " rfl))"; }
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
        terms.mean = carried("transfer_mean",averaged(mean));
        if (cumulative.display.length) cumulative.proof = carried("transfer_mean",rule("lower") ~ w.holds.replace("(w := " ~ w.lean ~ ") ","") ~ " " ~ first.expression ~ " " ~ step.expression ~
            " t (RealTerm.less [] .zero " ~ step.term ~ " rfl) (fun i : ℕ => " ~ embedding ~ "))");
    } else {
        terms.law = carried("transfer_raw",markers ? "(Distribution.series_marks _ " ~ point ~ ")" : "(fun _ => rfl)");
        terms.mean = carried("transfer_integral","(" ~ names ~ "raw " ~ rule("mass") ~ "(p := " ~ w.p.expression ~ ") " ~ w.holds(false) ~ " _) " ~ sum ~ " " ~ averaged(mean) ~ " " ~
            reals.equal(RealTerms.multiplied(mass.form,numeral(mean)),integral.form) ~ ")");
        terms.failure = "(" ~ names ~ "whole " ~ (transfer.length ? transfer : "(fun _ => rfl)") ~ " " ~ both ~ ")";
    }
    auto report = Report(law,normalize ? "Normalized" : "TotalEq",null,null,!rate.zero);
    report.lowerRay = cumulative;
    report.terms = terms;
    if (!normalize && integral.rest.term.length) report.leanMean = integral.form.expression;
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
    if (carrier != TypeKind.natural && carrier != TypeKind.integer && carrier != TypeKind.rational && carrier != TypeKind.real_) return Report.init;
    auto root = b.node(result.reduction.output), checked = root;
    bool guarded = root.op == BoundOp.conditional;
    if (guarded) {
        if (!markers || !normalize || syntax is null || carrier != TypeKind.natural) return Report.init;
        root = b.node(b.at(root.b));
    }
    if (root.op != BoundOp.distributionSum) return Report.init;
    auto k = b.node(b.at(root.a));
    if (k.op != BoundOp.lambda) return Report.init;
    auto row = b.node(b.at(k.a));
    if (row.op != BoundOp.distributionScale || b.node(b.at(row.b)).op != BoundOp.distributionDirac) return Report.init;
    auto rows = Rows(a,b);
    rows.start(row.a);
    if (!rows.read(row.a) || rows.weight.q.number == guarded) return Report.init;
    auto point = rows.point(row.b,markers ? 1 : 0);
    if (!point.known) return Report.init;
    auto evaluated = "(Known.series (fun i => (" ~ names ~ "row " ~ rows.weight.lean ~ " " ~ rows.weight.p.expression ~ " " ~ rows.weight.q.expression ~
        " i\n      " ~ rows.proof ~ " " ~ rows.rate ~ "\n      " ~ point.proof ~ ")))";
    if (guarded) return checkedSeries(a,b,checked,rows.weight,point,evaluated,axis,*syntax);
    auto terms = new ObservedTerms;
    terms.evaluation = "Known.same " ~ evaluated ~ " rfl";
    return written(rows.weight,point.origin,point.stride,point.value,point.embedding,carrier,markers,normalize,axis,terms);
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
        return written(w,o.start,o.offset,line.value,embedding,o.carrier,false,normalize,axis,terms,own);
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
