/// Programs that draw real numbers with exponentials of quadratic expressions
/// as weights, and return expressions that are affine in the draws. All draws
/// are integrated by completing squares, and normal laws are left. The program
/// is data in Lean, and Lean repeats the computation that is made here.
module qsym.normalreport;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Rational, Sort, Term;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.radicals : Radicals;
import qsym.realterm : Polynomial, RealForm, RealTerms, rationalForm;
import qsym.report : ObservedTerms, Report;
import qsym.types : TypeId, TypeKind;
import std.array : join, replace;
import std.bigint : BigInt;
import std.conv : text;

@safe:

private enum names = "Distribution.Normal.";
private Rational one() { return Rational(1); }

/* Polynomials in the variables of a program, of which the innermost one is
   the first, and in constants behind them. */

private alias Powers = Polynomial.Power[];

private Polynomial zero() { return Polynomial(null,true); }

// A product over the outer variables alone.
private bool lower(Powers m, out Powers n) {
    foreach (x; m) {
        if (x.variable < 2) return false;
        n ~= Polynomial.Power(x.variable-2,x.exponent);
    }
    return true;
}
private bool lower(Polynomial p, out Polynomial q) {
    q = zero;
    foreach (t; p.parts) {
        Powers n;
        if (!lower(t.monomial,n)) return false;
        q.parts ~= Polynomial.Part(n,t.factor);
    }
    return p.known;
}
// The same with one more variable behind the innermost one.
private Polynomial raised(Polynomial p) {
    auto q = Polynomial(null,p.known);
    foreach (t; p.parts) {
        Powers n;
        foreach (x; t.monomial) n ~= Polynomial.Power(x.variable < 2 ? x.variable : x.variable+2,x.exponent);
        q.parts ~= Polynomial.Part(n,t.factor);
    }
    return q;
}
// The power of the innermost variable, and what stands behind it.
private uint order(ref Powers m) {
    if (!m.length || m[0].variable) return 0;
    auto k = m[0].exponent;
    m = m[1 .. $];
    return k;
}
// The coefficients of the powers of the innermost variable, up to the square.
private bool quadratic(Polynomial p, out Polynomial[3] c) {
    c[] = zero;
    foreach (t; p.parts) {
        auto m = t.monomial;
        auto k = order(m);
        Powers n;
        if (k > 2 || !lower(m,n)) return false;
        c[k].parts ~= Polynomial.Part(n,t.factor);
    }
    return p.known;
}
// The innermost variable replaced by an expression in the outer ones.
private Polynomial plug(Polynomial t, Polynomial p) {
    auto q = zero;
    foreach (x; p.parts) {
        auto m = x.monomial;
        auto k = order(m);
        Powers n;
        if (!lower(m,n)) return Polynomial.init;
        auto row = Polynomial([Polynomial.Part(n,x.factor)],true);
        q = q.plus(k ? t.power(k).times(row) : row);
    }
    return p.known ? q : p;
}

/// What is left of a program for the outer variables: with a weight
/// `k·√(q·πⁿ)·exp r` a normal law, or a failure.
private struct Leaf {
    RealForm k = rationalForm(Rational(1)); // as `Program.constants` writes it
    Rational q = Rational(1);
    uint n;
    Polynomial r = Polynomial(null,true), c = Polynomial([Polynomial.Part([Polynomial.Power(0,1)],Rational(1))],true), v = Polynomial(null,true);
    bool fails;

    static Leaf failure() {
        Leaf l;
        l.c = zero;
        l.fails = true;
        return l;
    }
    void behind() { r = raised(r); c = raised(c); v = raised(v); }
    bool put(Polynomial t) {
        r = plug(t,r); c = plug(t,c); v = plug(t,v);
        return r.known && c.known && v.known;
    }
    void times(RealForm f, Polynomial e) { k = RealTerms.multiplied(f,k); r = e.plus(r); }
    /// The innermost variable is drawn with the weight `f·exp e`.
    bool drawn(RealForm f, Polynomial e) {
        Polynomial[3] E, C;
        Polynomial w;
        auto sum = e.plus(r);
        if (!quadratic(sum,E) || !quadratic(c,C) || !lower(v,w) || C[2].parts.length) return false;
        if (E[2].parts.length != 1 || E[2].parts[0].monomial.length || E[2].parts[0].factor >= Rational(0)) return false;
        auto s = (Rational(-2)*E[2].parts[0].factor).inverse;
        r = E[0].plus(E[1].times(E[1]),s/Rational(2));
        c = C[1].times(E[1]).scaled(s).plus(C[0]);
        v = C[1].times(C[1]).scaled(s).plus(w);
        q = q*Rational(2)*s;
        k = RealTerms.multiplied(f,k);
        ++n;
        return r.known && c.known && v.known && q.words <= 256;
    }
    /// A draw moves the result only where no inner one does.
    bool steady() {
        Polynomial[3] C;
        return !v.parts.length || quadratic(c,C) && !C[1].parts.length;
    }
}

/// A program as a term of `Normal.Program`.
private struct Program {
    enum Kind { point, draw, bind, sum, scaled, fail, absent }
    Kind kind;
    string term, proof, positive; // the proof is that of its value
    RealForm k;   // the constant of a weight
    Polynomial p; // its exponent, or a point
    Program[] parts;
    private enum limit = 256;

    bool known() const { return term.length != 0; }

    /// The leaves behind a program whose result the leaves `ls` read.
    bool collapse(bool marked, ref Leaf[] ls) {
        final switch (kind) {
            case Kind.point:
                foreach (ref l; ls) if (!l.put(p)) return false;
                return true;
            case Kind.draw:
                foreach (ref l; ls) if (!l.drawn(k,p)) return false;
                return true;
            case Kind.bind:
                foreach (ref l; ls) l.behind;
                return parts[1].collapse(marked,ls) && parts[0].collapse(false,ls);
            case Kind.sum:
                auto more = ls.dup;
                if (!parts[0].collapse(marked,ls) || !parts[1].collapse(marked,more)) return false;
                ls ~= more;
                return ls.length <= limit;
            case Kind.scaled:
                if (!parts[0].collapse(marked,ls)) return false;
                foreach (ref l; ls) l.times(k,p);
                return true;
            case Kind.fail:
                ls = [Leaf.failure];
                return marked;
            case Kind.absent:
                ls = null;
                return true;
        }
    }
    private bool source(ref Leaf l) {
        if (kind == Kind.point) return l.put(p);
        if (kind == Kind.draw) return l.steady && l.drawn(k,p);
        if (kind != Kind.scaled || !parts[0].source(l)) return false;
        l.times(k,p);
        return true;
    }
    /// The one leaf of a program in which at most one draw moves the result.
    bool only(out Leaf l) {
        final switch (kind) {
            case Kind.point, Kind.draw: return source(l);
            case Kind.bind: return parts[1].only(l) && parts[0].source(l);
            case Kind.sum: return parts[0].kind == Kind.absent ? parts[1].only(l) : parts[1].kind == Kind.absent && parts[0].only(l);
            case Kind.scaled:
                if (!parts[0].only(l)) return false;
                l.times(k,p);
                return true;
            case Kind.fail, Kind.absent: return false;
        }
    }
}

/// Read a program from the bindings.
private struct Reading {
    Bindings b;
    OpenEvaluation e;
    RealTerms closed;    // the constants of the weights
    string[] variables;  // the outermost first
    string[] constants;  // that exponents and results read
    bool marked, row;    // what a result stands in
    uint draws, budget = 1024;
    bool factors;        // there are some beside the draws

    this(Arena a, Bindings b, bool marked, bool row) {
        this.b = b;
        e = OpenEvaluation(a,b,new RealTerms,null);
        this.marked = marked;
        this.row = row;
    }

    private BoundNode node(uint id) { return b.node(b.at(id)); }
    private bool depends(string expression) const {
        static bool part(char c) { return c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9' || c == '_' || c == '.' || c >= 0x80; }
        for (size_t i; i < expression.length;) {
            auto j = i;
            while (j < expression.length && part(expression[j])) ++j;
            foreach (x; variables) if (expression[i .. j] == x) return true;
            i = j > i ? j : i+1;
        }
        return false;
    }

    // An expression over the variables, the innermost first, and constants.
    private RealForm over(RealForm x) {
        RealTerms own;
        own.verbatim = true;
        foreach_reverse (y; variables) own.atom(y,y,null);
        foreach (y; constants) own.read(y);
        auto y = own.read(x.expression);
        foreach (ref z; own.atoms[variables.length+constants.length .. $]) {
            if (depends(z.expression)) return RealForm.init;
            constants ~= z.expression;
        }
        return y;
    }

    // A polynomial over the variables as an expression.
    private string written(Polynomial p) const {
        RealTerms own;
        own.verbatim = true;
        foreach_reverse (y; variables) own.atom(y,y,null);
        foreach (y; constants) own.read(y);
        string[] s;
        foreach (t; p.parts) {
            string[] f;
            if (!t.factor.one || !t.monomial.length) f ~= "(" ~ t.factor.toString ~ ")";
            foreach (m; t.monomial) {
                auto x = own.atoms[m.variable/2].expression ~ (m.variable & 1 ? "⁻¹" : "");
                f ~= m.exponent == 1 ? x : text("(",x," ^ ",m.exponent,")");
            }
            s ~= f.join(" * ");
        }
        return s.length ? "(" ~ s.join(" + ") ~ ")" : "(0)";
    }

    // The density of an affine image of a draw, where it is observed.
    private bool sensor(BoundNode n, ref Program x) {
        auto d = node(n.a);
        if (d.op != BoundOp.distributionBind || node(d.b).op != BoundOp.lambda) return false;
        auto w = node(d.a), point = node(node(d.b).a);
        if (w.op != BoundOp.distributionWeight || node(w.a).op != BoundOp.lambda || node(w.b).op != BoundOp.distributionLebesgue ||
            point.op != BoundOp.distributionDirac) return false;
        auto t = open;
        bool found = weight(node(w.a).a,x);
        close;
        if (!found) return false;
        open;
        auto y = e.term(point.a);
        Polynomial[3] c;
        found = y.kind == OpenValue.Kind.real_ && y.plain && quadratic(over(y.form).poly,c) && !c[2].parts.length &&
            c[1].parts.length == 1 && !c[1].parts[0].monomial.length;
        string slope, offset, image;
        if (found) {
            slope = rationalForm(c[1].parts[0].factor).expression;
            variables.length--;
            offset = written(c[0]);
            variables ~= t;
            image = "(fun " ~ t ~ " => (Known.dirac " ~ e.shown(y,e.reals.read("(" ~ slope ~ " * " ~ t ~ " + " ~ offset ~ ")")) ~ "))";
        }
        close;
        if (!found) return false;
        auto z = e.term(n.b);
        if (z.kind != OpenValue.Kind.real_ || !z.plain) return false;
        auto a = c[1].parts[0].factor, size = rationalForm(a < Rational(0) ? -a : a);
        auto u = over(e.reals.read("((" ~ z.form.expression ~ " - " ~ offset ~ ") / " ~ slope ~ ")"));
        if (!u.poly.known) return false;
        x.proof = "(" ~ names ~ "Weight.sensor (W := " ~ x.term ~ ") (a := " ~ slope ~ ") (b := " ~ offset ~ ") (r := " ~ size.expression ~ ") " ~ u.term ~ " (fun " ~ t ~ " => " ~ x.proof ~ ") " ~ image ~ " " ~ z.proof ~ " " ~
            closed.positive(size) ~ " (RealTerm.equal [] (.mul " ~ size.term ~ " " ~ size.term ~ ") (.mul " ~ rationalForm(a).term ~ " " ~ rationalForm(a).term ~ ") rfl) rfl)";
        x.term = "(.observed " ~ x.term ~ " " ~ size.expression ~ " " ~ u.term ~ ")";
        x.p = plug(u.poly,x.p);
        x.k = RealTerms.multiplied(closed.inverted(size),x.k);
        x.positive = x.k.positive ? closed.positive(x.k) : null;
        return x.p.known;
    }

    // A weight as it is written in Lean: a constant times exponentials.
    private bool weight(uint id, ref Program x) {
        if (node(id).op == BoundOp.distributionDensityAt) return sensor(node(id),x);
        auto w = e.term(id);
        if (w.kind != OpenValue.Kind.real_ || !w.plain || !w.form.monomial) return false;
        auto part = w.form.poly.parts[0];
        RealForm factor, all;
        if (!part.factor.one) factor = rationalForm(part.factor);
        RealForm[] powers;
        string[] exps;
        x.p = zero;
        foreach (m; part.monomial) {
            auto y = e.reals.atomForm(m.variable/2);
            if (e.reals.atoms[m.variable/2].name == "Real.exp" && !(m.variable & 1)) {
                auto z = over(e.reals.argument(y));
                if (!z.poly.known) return false;
                foreach (_; 0 .. m.exponent) {
                    powers ~= y;
                    exps ~= z.term;
                    x.p = x.p.plus(z.poly);
                }
                continue;
            }
            if (depends(y.expression)) return false;
            if (m.variable & 1) y = e.reals.inverted(y);
            if (m.exponent != 1) y = RealTerms.raised(y,m.exponent);
            factor = factor.term.length ? RealTerms.multiplied(factor,y) : y;
        }
        if (!factor.term.length) factor = rationalForm(one);
        foreach_reverse (y; powers) all = all.term.length ? RealTerms.multiplied(y,all) : y;
        x.proof = e.shown(w,all.term.length ? RealTerms.multiplied(factor,all) : factor);
        x.k = closed.read(factor.expression);
        x.term = "⟨" ~ factor.expression ~ ", [" ~ exps.join(", ") ~ "]⟩";
        x.positive = x.k.positive ? closed.positive(x.k) : null;
        return x.p.known;
    }

    private bool failure(BoundNode n) { return n.op == BoundOp.distributionDirac && node(n.a).op == BoundOp.distributionZero; }

    /// With `tail` its results are those of the whole program.
    Program read(uint id, bool tail = true) {
        if (!budget) return Program.init;
        --budget;
        auto n = node(id);
        bool inside = tail && (marked || row);
        Program x;
        switch (n.op) {
            case BoundOp.distributionWeight:
                if (inside || node(n.a).op != BoundOp.lambda || node(n.b).op != BoundOp.distributionLebesgue) return x;
                auto y = open;
                bool found = weight(node(n.a).a,x);
                close;
                if (!found) return Program.init;
                ++draws;
                x.kind = Program.Kind.draw;
                x.term = "(.draw " ~ x.term ~ ")";
                x.proof = "(Known.density (fun " ~ y ~ " => " ~ x.proof ~ "))";
                return x;
            case BoundOp.distributionDirac:
                auto at = n.a;
                if (tail && marked) {
                    if (failure(n)) return Program(Program.Kind.fail,".fail","(Known.dirac rfl)","trivial");
                    if (node(at).op != BoundOp.distributionDirac) return x;
                    at = node(at).a;
                } else if (tail && row) {
                    if (node(at).op != BoundOp.vectorCons || node(node(at).b).op != BoundOp.vectorNil) return x;
                    at = node(at).a;
                }
                auto y = e.term(at);
                if (y.kind != OpenValue.Kind.real_ || !y.plain) return x;
                auto z = over(y.form);
                if (!z.poly.known) return x;
                x.p = z.poly;
                x.kind = Program.Kind.point;
                x.term = "(.point " ~ z.term ~ ")";
                x.proof = "(Known.dirac " ~ (inside ? marked ? "(Known.dirac " ~ y.proof ~ ")" : "(Known.cons " ~ y.proof ~ " Known.nil)" : y.proof) ~ ")";
                x.positive = "trivial";
                return x;
            case BoundOp.distributionBind:
                if (node(n.b).op != BoundOp.lambda) return x;
                auto d = read(n.a,false);
                if (!d.known) return x;
                auto y = open;
                auto k = read(node(n.b).a,tail);
                close;
                return joined(Program.Kind.bind,"bind",d,k,"(Known.bind" ~ (inside ? "Law " : "Real ") ~ d.proof ~ " (fun " ~ y ~ " => " ~ k.proof ~ "))");
            case BoundOp.distributionAdd:
                auto d = read(n.a,tail), k = d.known ? read(n.b,tail) : d;
                return joined(Program.Kind.sum,"add",d,k,"(congrArg₂ Distribution.addValue " ~ d.proof ~ " " ~ k.proof ~ ")");
            case BoundOp.distributionScale:
                if (!weight(n.a,x)) return Program.init;
                if (tail && marked && x.k.number && x.k.value.zero && failure(node(n.b)))
                    return Program(Program.Kind.absent,".void","(congrArg₂ Distribution.scaleValue " ~ x.proof ~ " (Known.dirac rfl))","trivial");
                auto d = read(n.b,tail);
                if (!d.known) return d;
                factors = true;
                x.kind = Program.Kind.scaled;
                x.term = "(.scale " ~ x.term ~ " " ~ d.term ~ ")";
                x.proof = "(congrArg₂ Distribution.scaleValue " ~ x.proof ~ " " ~ d.proof ~ ")";
                x.positive = x.positive.length && d.positive.length ? "(And.intro " ~ x.positive ~ " " ~ d.positive ~ ")" : null;
                x.parts = [d];
                return x;
            case BoundOp.distributionZero:
                return inside ? x : Program(Program.Kind.absent,".void","rfl","trivial");
            case BoundOp.conditional:
                auto p = e.term(n.a);
                if (p.kind != OpenValue.Kind.truth || !p.value.length) return x;
                x = read(p.holds ? n.b : n.c,tail);
                x.proof = "(Known.chosen_" ~ p.value ~ " _ " ~ p.proof ~ " " ~ x.proof ~ ")";
                return x;
            default: return x;
        }
    }
    private static Program joined(Program.Kind kind, string name, Program x, Program y, string proof) {
        if (!x.known || !y.known) return Program.init;
        return Program(kind,"(." ~ name ~ " " ~ x.term ~ " " ~ y.term ~ ")",proof,
            x.positive.length && y.positive.length ? "(And.intro " ~ x.positive ~ " " ~ y.positive ~ ")" : null,RealForm.init,Polynomial.init,[x,y]);
    }
    // The atoms of a variable do not outlive its scope.
    private size_t[] scopes;
    private string open() {
        auto y = e.fresh;
        scopes ~= e.reals.atoms.length;
        e.variables ~= e.realVariable(y);
        variables ~= y;
        return y;
    }
    private void close() {
        variables.length--;
        e.variables.length--;
        e.reals.forget(scopes[$-1]);
        scopes.length--;
    }
}

/* Weights: rational numbers times √m, a power of √π and an exponential. */

private struct Unit {
    BigInt root = BigInt(1); // without square factors
    int half;                // the power of √π
    Rational exponent;

    bool rational() const { return root == 1 && !half && exponent.zero; }
}

private struct Amount {
    static struct Part { Rational factor; Unit unit; }
    Part[] parts;

    static Amount number(Rational q) { return q.zero ? Amount.init : Amount([Part(q,Unit.init)]); }
    bool rational() const { return !parts.length || parts.length == 1 && parts[0].unit.rational; }
    Rational value() const { return parts.length ? parts[0].factor : Rational(0); }
    bool isOne() const { return rational && value.one; }

    void add(Amount x) {
        parts = parts.dup; // other sums can have the same parts
        next: foreach (p; x.parts) {
            foreach (i, ref y; parts) if (y.unit == p.unit) {
                y.factor = y.factor+p.factor;
                if (y.factor.zero) parts = parts[0 .. i] ~ parts[i+1 .. $];
                continue next;
            }
            parts ~= p;
        }
    }
    Amount times(Rational q) const {
        Amount x;
        if (!q.zero) foreach (p; parts) x.parts ~= Part(p.factor*q,p.unit);
        return x;
    }
    Amount times(Amount y) const {
        Amount x;
        foreach (p; parts) foreach (q; y.parts) {
            auto g = gcd(p.unit.root,q.unit.root);
            x.add(Amount([Part(p.factor*q.factor*Rational(g,BigInt(1)),
                Unit(p.unit.root/g*(q.unit.root/g),p.unit.half+q.unit.half,p.unit.exponent+q.unit.exponent))]));
        }
        return x;
    }
    bool same(Amount y) const {
        auto x = times(Rational(1));
        x.add(y.times(Rational(-1)));
        return !x.parts.length;
    }
    /// The quotient by a single part.
    Amount over(Part y) {
        Amount x;
        foreach (p; parts) {
            auto g = gcd(p.unit.root,y.unit.root);
            x.add(Amount([Part(p.factor/y.factor*Rational(g,y.unit.root),
                Unit(p.unit.root/g*(y.unit.root/g),p.unit.half-y.unit.half,p.unit.exponent-y.unit.exponent))]));
        }
        return x;
    }

    /// The factors of a part: a number, a root, a power of π, an exponential.
    private static string factors(Part p, bool lean) {
        string[] s;
        auto r = p.unit;
        bool below = r.half < 0 && r.half % 2; // the root stands in the denominator
        auto q = below ? p.factor*Rational(r.root,BigInt(1)) : p.factor;
        auto power = (r.half-(below ? -1 : r.half % 2))/2;
        auto star = lean ? " * " : "·", pi = lean ? "Real.pi" : "π";
        if (!q.one) s ~= lean ? "(" ~ q.toString ~ ")" : q.toString;
        if (r.root != 1 || r.half % 2) {
            auto inner = r.root == 1 ? pi : r.half % 2 ? text(r.root) ~ star ~ pi : text(r.root);
            s ~= (lean ? "(Real.sqrt " ~ (inner == pi ? inner : "(" ~ inner ~ ")") ~ ")" : "sqrt(" ~ inner ~ ")") ~ (below ? "⁻¹" : "");
        }
        if (power) {
            auto n = power < 0 ? -power : power;
            auto x = n == 1 ? pi : text("(",pi,lean ? " ^ " : "^",n,")");
            s ~= x ~ (power < 0 ? "⁻¹" : "");
        }
        if (!r.exponent.zero) s ~= lean ? "Real.exp (" ~ r.exponent.toString ~ ")" : "exp(" ~ r.exponent.toString ~ ")";
        return s.length ? s.join(star) : lean ? "(1)" : "1";
    }
    string lean() const {
        if (rational) return rationalForm(value).expression;
        string[] s;
        foreach (p; parts) s ~= factors(Part(p.factor,p.unit),true);
        return s.length ? "(" ~ s.join(" + ") ~ ")" : "(0)";
    }
    string display() const {
        string s;
        foreach (p; parts) {
            auto t = factors(Part(p.factor,p.unit),false);
            s ~= (s.length && t[0] != '-' ? "+" : "") ~ t;
        }
        return s.length ? s : "0";
    }
    /// The same as a term of an arena.
    Term term(Arena s) const {
        auto sum = s.real_(0), pi = s.call(Builtin.pi,[]);
        foreach (p; parts) {
            auto x = s.real_(p.factor);
            auto root = s.real_(Rational(p.unit.root,BigInt(1)));
            if (p.unit.root != 1) x = s.mul(x,s.call(Builtin.sqrtR,[root]));
            auto h = p.unit.half;
            if (h % 2) x = h < 0 ? s.div(x,s.call(Builtin.sqrtR,[pi])) : s.mul(x,s.call(Builtin.sqrtR,[pi]));
            foreach (_; 0 .. (h < 0 ? -h : h)/2) x = h < 0 ? s.div(x,pi) : s.mul(x,pi);
            if (!p.unit.exponent.zero) x = s.mul(x,s.call(Builtin.expR,[s.real_(p.unit.exponent)]));
            sum = s.add(sum,x);
        }
        return sum;
    }

    /// √(q·π^half).
    private static Part root(Rational q, int half) {
        // √(a/b) = √(a·b)/b, and squares leave the root.
        auto rest = q.numerator*q.denominator, outside = BigInt(1), root = BigInt(1);
        for (BigInt p = 2; p*p <= rest && p < 4096; p += p == 2 ? 1 : 2) {
            uint count;
            while (rest % p == 0) { rest /= p; ++count; }
            foreach (_; 0 .. count/2) outside *= p;
            if (count & 1) root *= p;
        }
        auto whole = isqrt(rest);
        if (whole*whole == rest) outside *= whole; else root *= rest;
        return Part(Rational(outside,q.denominator),Unit(root,half));
    }
    /// The weight of the density of a normal law, without the exponential.
    Amount peak(Rational variance) const {
        Amount x;
        foreach (p; parts) x.parts ~= Part(p.factor,p.unit);
        return x.over(root(Rational(2)*variance,1));
    }

    /// A polynomial in constants, where it has this form.
    static bool of(ref RealTerms r, Polynomial p, out Amount x) {
        foreach (t; p.parts) {
            Amount y;
            if (!of(r,Polynomial([t],true),Rational(1),0,Rational(0),y)) return false;
            x.add(y);
        }
        return p.known;
    }
    /// The same for a product, times √(q·πⁿ)·exp r.
    static bool of(ref RealTerms r, Polynomial k, Rational q, uint n, Rational exponent, out Amount x) {
        if (!k.known || k.parts.length > 1) return false;
        if (!k.parts.length) return true;
        auto part = k.parts[0];
        auto square = q; // of the root
        int half = n;
        foreach (m; part.monomial) {
            auto e = cast(int)m.exponent*(m.variable & 1 ? -1 : 1);
            auto a = r.atoms[m.variable/2];
            if (a.expression == "Real.pi") { half += 2*e; continue; }
            if (a.name != "Real.sqrt") return false;
            RealTerms own;
            auto y = own.read(a.argument.expression);
            if (!y.monomial || y.poly.parts[0].factor <= Rational(0)) return false;
            foreach (_; 0 .. m.exponent) square = e > 0 ? square*y.poly.parts[0].factor : square/y.poly.parts[0].factor;
            foreach (z; y.poly.parts[0].monomial) {
                if (own.atoms[z.variable/2].expression != "Real.pi") return false;
                half += e*cast(int)z.exponent*(z.variable & 1 ? -1 : 1);
            }
        }
        if (square <= Rational(0) || square.words > 256) return false;
        x.parts = [root(square,half)];
        x.parts[0].factor = x.parts[0].factor*part.factor;
        x.parts[0].unit.exponent = exponent;
        return true;
    }
}

private BigInt gcd(BigInt x, BigInt y) {
    while (y != 0) { auto t = x % y; x = y; y = t; }
    return x;
}
private BigInt isqrt(BigInt n) {
    if (n < 2) return n;
    auto x = BigInt(1) << (cast(uint)((n.uintLength*32+1)/2)+1);
    for (;;) {
        auto y = (x+n/x)/2;
        if (y >= x) return x;
        x = y;
    }
}

// That two closed real expressions are equal, modulo the squares of roots.
private string equal(string x, string y) {
    RealTerms r;
    r.verbatim = true;
    auto l = r.read(x), t = r.read(y);
    return "(RealTerm.equal_radical " ~ Radicals.of(r).arguments ~ " " ~ l.term ~ " " ~ t.term ~ " rfl)";
}
private string positive(string x) {
    RealTerms r;
    r.verbatim = true;
    auto y = r.read(x);
    return r.above(y);
}

/// A normal law, an atom where the variance is zero, or a failure.
private struct Place {
    Amount mean, variance;
    bool fails;

    bool atom() const { return !variance.parts.length; }
    bool same(Place x) const { return fails == x.fails && mean.same(x.mean) && variance.same(x.variance); }
}

/// The report on such a program, whose results are real numbers, successes
/// that are marked, or rows with one entry.
package Report normalReport(Arena a, FunctionResult result, bool markers, bool normalize) {
    auto b = result.bindings;
    auto ty = outcomeType(result,markers);
    if (b is null || ty == TypeId.init || !b.integrateContinuous()) return Report.init;
    auto t = b.typePool.view(ty);
    bool row = !markers && t.kind == TypeKind.vector && t.dimension.constant && t.length == 1 && b.typePool.view(t.fields[0]).kind == TypeKind.real_;
    if (t.kind != TypeKind.real_ && !row) return Report.init;
    auto r = Reading(a,b,markers,row);
    auto p = r.read(result.reduction.output.id);
    if (!p.known || !r.draws) return Report.init;

    // One law, whose relation holds for all tests, or a sum of laws.
    Leaf[] leaves = [Leaf.init];
    Leaf single;
    bool exact = p.positive.length && p.only(single);
    if (exact) leaves = [single];
    else if (!p.collapse(markers,leaves) || !leaves.length) return Report.init;
    // Other reports show the density of a single draw directly.
    if (exact && !normalize && !markers && r.draws == 1 && !r.factors && !single.v.zero && !r.constants.length) return Report.init;

    Amount[] weights;
    Place[] places;
    Place centre; // the last one that is no failure
    string[] keys, shown, equations, spots;
    RealTerms fixed; // the constants that the program reads
    fixed.verbatim = true;
    foreach (x; r.constants) fixed.read(x);
    // The mean or the variance as Lean computes it, and as it is shown.
    bool constant(Polynomial p, out Amount x, out string term, ref string proof) {
        if (!Amount.of(fixed,p,x) || x.parts.length > 16) return false;
        if (p.parts.length < 2 && (!p.parts.length || !p.parts[0].monomial.length)) {
            term = rationalForm(x.value).term;
            return x.value.words <= 96;
        }
        auto e = r.written(p);
        term = fixed.dup.read(e).term;
        proof = equal(e,x.lean);
        return true;
    }
    foreach (ref l; leaves) {
        Place at;
        Amount w, x;
        string c, v, e, pc = "rfl", pv = "rfl", none;
        if (!constant(l.r,x,e,none) || none.length || !constant(l.v,at.variance,v,pv) || !l.fails && !constant(l.c,at.mean,c,pc) ||
            !Amount.of(r.closed,l.k.poly,l.q,l.n,x.value,w)) return Report.init;
        at.fails = l.fails;
        weights ~= w;
        places ~= at;
        if (!at.fails) centre = at;
        keys ~= "⟨" ~ l.q.toString ~ ", " ~ text(l.n) ~ ", " ~ e ~ ", " ~ (l.fails ? "none" : "some " ~ c) ~ ", " ~ v ~ "⟩";
        shown ~= "⟨" ~ w.lean ~ ", " ~ (l.fails ? "none" : "some (" ~ at.mean.lean ~ ", " ~ at.variance.lean ~ ")") ~ "⟩";
        spots ~= pc == "rfl" && pv == "rfl" ? "rfl" : "(congrArg some (Prod.ext " ~ pc ~ " " ~ pv ~ "))";
        equations ~= equal("(" ~ l.k.expression ~ " * Real.sqrt (((" ~ l.q.toString ~ " : ℚ) : ℝ) * Real.pi ^ " ~ text(l.n) ~ ")) * Real.exp " ~ x.lean,w.lean);
    }
    auto embed = markers ? "Distribution.Presentation.dirac" : row ? "Distribution.ImageEq.singleton" : "id";
    auto bad = markers ? "Distribution.Presentation.zero" : "(fun _ => 0)";
    auto terms = new ObservedTerms;
    terms.definitions = "noncomputable def program : " ~ names ~ "Program :=\n  " ~ p.term ~ "\n";
    auto rule = "(" ~ names ~ "Program." ~ (exact ? "drawn" : "mixed") ~ (markers || row ? "_into " ~ embed ~ " " ~ bad : "") ~ " [" ~ r.constants.join(", ") ~ "] program ";
    auto target = embed ~ " " ~ (markers || row ? "(some " ~ bad ~ ")" : "none") ~ " @answer@ ";
    if (exact) {
        terms.claim = names ~ "Drawn " ~ target ~ weights[0].lean ~ " " ~ places[0].mean.lean ~ " " ~ places[0].variance.lean;
        terms.evaluation = rule ~ keys[0] ~ "\n    " ~ p.proof ~ "\n    rfl " ~ p.positive ~ " rfl " ~ equations[0] ~ " " ~ spots[0] ~ ")";
    } else {
        terms.claim = names ~ "Mixed " ~ target ~ "[" ~ shown.join(", ") ~ "]";
        string all = "trivial";
        foreach_reverse (i, x; equations) all = "(And.intro " ~ x ~ " (And.intro " ~ spots[i] ~ " " ~ all ~ "))";
        terms.evaluation = rule ~ "[" ~ keys.join(", ") ~ "]\n    " ~ p.proof ~ "\n    rfl " ~ all ~ ")";
    }
    enum proved = "(evaluated γ ξ ρ)";

    // Equal laws are collected.
    Amount total, failing;
    Amount[] sums;
    Place[] kinds;
    collected: foreach (i, w; weights) {
        total.add(w);
        if (places[i].fails) { failing.add(w); continue; }
        foreach (j, ref k; kinds) if (k.same(places[i])) { sums[j].add(w); continue collected; }
        kinds ~= places[i];
        sums ~= w;
    }
    foreach (p_; total.parts) if (p_.factor <= Rational(0)) return Report.init;
    if (!total.parts.length) return Report.init;
    auto evidence = total;
    // The weights that are shown are rational, or quotients.
    Amount under = Amount.number(one);
    if (normalize) {
        auto reference = total.parts[0];
        foreach (x; total.parts) if (x.unit.exponent > reference.unit.exponent) reference = x;
        foreach (ref s; sums) s = s.over(reference);
        failing = failing.over(reference);
        total = total.over(reference);
        if (total.rational) {
            foreach (ref s; sums) s = s.times(total.value.inverse);
            failing = failing.times(total.value.inverse);
        } else under = total;
    }
    bool alone = sums.length == 1 && !failing.parts.length && (normalize || sums[0].isOne);
    string quotient(Amount x) { return under.isOne ? x.lean : "(" ~ x.lean ~ " / " ~ under.lean ~ ")"; }

    string[] laws, proofs, sides, parts; // of the parts that are shown
    foreach (i, k; kinds) {
        auto m = k.mean.lean, v = k.variance.lean;
        auto law = k.atom ? "some (Distribution.Presentation.dirac (" ~ (k.mean.rational ? k.mean.value.toString : m) ~ " : ℝ))" :
            "Distribution.Convolution.law (Distribution.Gaussian.pdf " ~ m ~ " " ~ v ~ ")";
        auto proof = k.atom ? names ~ "Drawn.atom" : "(" ~ names ~ "Drawn.bell " ~ positive(v) ~ ")";
        laws ~= alone ? law : "Distribution.scaleValue (some " ~ quotient(sums[i]) ~ ") (" ~ law ~ ")";
        proofs ~= exact ? alone ? proof : "(" ~ names ~ "Drawn.scaled " ~ positive(sums[i].lean) ~ " " ~ proof ~ ")" :
            alone ? "(" ~ names ~ "Drawn.mixed " ~ proof ~ ")" : "(" ~ names ~ "Mixed.part " ~ quotient(sums[i]) ~ " " ~ proof ~ ")";
        sides ~= sums[i].lean ~ " * G " ~ m ~ " " ~ v;
        parts ~= "⟨" ~ sums[i].lean ~ ", some (" ~ m ~ ", " ~ v ~ ")⟩";
    }
    if (!kinds.length) {
        laws = ["some .zero"];
        proofs = [names ~ "Mixed.nothing"];
    }
    string folded(string[] xs, string f) {
        auto s = xs[$-1];
        foreach_reverse (x; xs[0 .. $-1]) s = "(" ~ f ~ " " ~ (x[0] == '(' ? x : "(" ~ x ~ ")") ~ " " ~ (s[0] == '(' ? s : "(" ~ s ~ ")") ~ ")";
        return s;
    }
    auto literal = folded(laws,"Distribution.addValue"), law = folded(proofs,names ~ "Mixed.add");
    if (markers) law = "(" ~ names ~ (exact ? "Drawn.marked " : failing.parts.length ? "Mixed.marked " ~ quotient(failing) ~ " " : "Mixed.succeeded ") ~ law ~ ")";
    if (failing.parts.length) {
        sides ~= failing.lean ~ " * b";
        parts ~= "⟨" ~ failing.lean ~ ", none⟩";
    }
    if (row) {
        literal = "Distribution.ImageEq.image Distribution.ImageEq.singleton (" ~ literal ~ ")";
        law = "(" ~ names ~ (exact ? "Drawn" : "Mixed") ~ ".row " ~ law ~ ")";
    }
    // The values of the statement on all leaves.
    string side(string delegate(Place) @safe test) {
        string s = "0";
        foreach_reverse (i, w; weights) s = "(" ~ w.lean ~ " * " ~ test(places[i]) ~ " + " ~ s ~ ")";
        return s;
    }
    string sum(string[] xs) {
        string s = "0";
        foreach_reverse (x; xs) s = "(" ~ x ~ " + " ~ s ~ ")";
        return s;
    }
    auto left = side((x) => x.fails ? "b" : "G " ~ x.mean.lean ~ " " ~ x.variance.lean);
    auto mass = side((x) => "1"), right = sum(sides);

    bool unit = evidence.isOne;
    string relation;
    if (exact) {
        relation = normalize ? "Normalized" : "TotalEq";
        terms.law = "(" ~ names ~ "Drawn." ~ (normalize ? "normalized " : "total ") ~ proved ~ " " ~ law ~ ")";
    } else if (unit || !normalize) {
        relation = row ? "ImageEq" : markers ? "MarkedBoundedEq" : "BoundedEq";
        terms.law = "(" ~ names ~ "Mixed.same " ~ proved ~ " " ~ law ~ " (fun G b => " ~ (left == right ? "rfl" : equal(left,right)) ~ "))";
    } else if (row) return Report.init;
    else if (weights.length == 1 && !failing.parts.length) {
        relation = markers ? "MarkedBoundedNormalized" : "BoundedNormalized";
        terms.law = "(" ~ names ~ "Mixed.single " ~ proved ~ " " ~ positive(evidence.lean) ~ " " ~ law ~ ")";
    } else {
        relation = markers ? "MarkedBoundedNormalized" : "BoundedNormalized";
        bool whole = under.isOne;
        auto agree = "(fun G b => " ~ equal(whole ? left : left ~ " * " ~ under.lean,mass ~ " * " ~ right) ~ ")";
        terms.law = "(" ~ names ~ "Mixed." ~ (whole ? "conditioned " : "shared (qs := [" ~ parts.join(", ") ~ "]) " ~ under.lean ~ " ") ~ proved ~ " " ~ law ~ " " ~
            (whole ? "" : positive(under.lean) ~ ".ne' ") ~ positive(mass) ~ " " ~ agree ~ ")";
    }
    // Without normalization the mean is an integral over the successes alone.
    bool conserved = unit && (normalize || !markers);
    if (conserved && !exact) terms.unit = "((" ~ names ~ "Mixed.mass " ~ law ~ ").trans (congrArg some " ~ equal(sum(ones(sums,failing)),"(1)") ~ "))";
    if (conserved && exact && !normalize) terms.unit = "(" ~ names ~ "Drawn.mass " ~ law ~ ")";

    // The mean of the numbers that are returned.
    auto live = Amount.init, moment = Amount.init;
    foreach (i, w; weights) if (!places[i].fails) {
        live.add(w);
        moment.add(w.times(places[i].mean));
    }
    auto type = row ? "(Fin 1 → ℝ)" : "ℝ";
    static string quantity(Amount x) { return x.rational ? x.value.toString : x.lean; }
    auto output = Collected(null,type,literal,quantity(evidence),null,null,null,quantity(live));
    bool share = !failing.parts.length || under.isOne && failing.rational;
    output.error = share ? failing.value.toString : under.isOne ? failing.display : factor(failing.display) ~ "/(" ~ under.display ~ ")";
    if (!share) output.leanError = quotient(failing);
    string leanMean;
    if (!row && (kinds.length || !normalize)) {
        output.score = "fun x => (x : ℝ)";
        auto success = markers ? "(" ~ names ~ (exact ? "Drawn" : "Mixed") ~ ".success " ~ proved ~ ")" : proved;
        string[] lives, ms;
        foreach (i, w; weights) if (!places[i].fails) {
            lives ~= w.lean ~ " * 1";
            ms ~= w.lean ~ " * " ~ places[i].mean.lean;
        }
        if (!normalize && !conserved) {
            auto value = moment;
            output.mean = value.display;
            leanMean = value.rational ? null : value.lean;
            terms.mean = "(" ~ names ~ (exact ? "Drawn" : "Mixed") ~ ".raw " ~ success ~ " " ~
                equal(exact ? ms[0] : sum(ms),value.lean) ~ ")";
        } else if (exact || lives.length == 1) {
            output.mean = centre.mean.display;
            leanMean = centre.mean.rational ? null : centre.mean.lean;
            terms.mean = "(" ~ names ~ (exact ? "Drawn.mean " ~ success : "Mixed.centre " ~ success ~ " " ~ positive(live.lean)) ~ ")";
        } else {
            auto z = live.parts[0];
            foreach (x; live.parts) if (x.unit.exponent > z.unit.exponent) z = x;
            auto top = moment.over(z), below = live.over(z);
            auto start = sum(ms), whole = sum(lives);
            if (below.rational && top.times(below.value.inverse).rational) {
                auto value = top.times(below.value.inverse);
                output.mean = value.display;
                terms.mean = "(" ~ names ~ "Mixed.mean " ~ success ~ " " ~ positive(whole) ~ " " ~ equal(start,whole ~ " * " ~ value.lean) ~ ")";
            } else {
                output.mean = below.isOne ? top.display : factor(top.display) ~ "/(" ~ below.display ~ ")";
                leanMean = "(" ~ top.lean ~ " / " ~ below.lean ~ ")";
                terms.mean = "(" ~ names ~ "Mixed.ratio " ~ below.lean ~ " " ~ success ~ " " ~ positive(below.lean) ~ ".ne' " ~ positive(whole) ~ " " ~
                    equal(start ~ " * " ~ below.lean,whole ~ " * " ~ top.lean) ~ ")";
            }
        }
    }
    output.display = display(kinds,sums,under,output.density);
    if (!output.display.length) return Report.init;
    auto report = Report(output,relation,null,null,true);
    report.terms = terms;
    report.leanMean = leanMean;
    return report;
}

private string[] ones(Amount[] sums, Amount failing) {
    string[] s;
    foreach (x; sums) s ~= x.lean ~ " * 1";
    if (failing.parts.length) s ~= failing.lean ~ " * 1";
    return s;
}

// An expression as a factor of a product.
private string factor(string s) {
    uint open;
    foreach (i, c; s) {
        if (c == '(' || c == '[') ++open;
        else if (c == ')' || c == ']') --open;
        else if ((c == '+' || c == '-') && i && !open) return "(" ~ s ~ ")";
    }
    return s;
}
private string peaked(Amount w) { return w.isOne ? "" : factor(w.display) ~ "·"; }
private string exponential(Place x) {
    auto m = x.mean.value, z = m.zero ? "@axis@" : "(@axis@" ~ (m < Rational(0) ? "+" ~ (-m).toString : "-" ~ m.toString) ~ ")";
    auto width = (Rational(2)*x.variance.value).inverse;
    return "exp(-" ~ (width.one ? "" : width.toString ~ "·") ~ z ~ "^2)";
}

/// Atoms, and one density in which equal summands and factors are collected.
private string display(Place[] places, Amount[] weights, Amount under, out string density) {
    import qsym.gaussianreport : bell = density;
    import qsym.ir : Session;
    import qsym.simplify : simplify;
    import qsym.spec : Parameter;
    import qsym.text : Syntax;
    if (!places.length) return "0";
    if (places.length == 1 && under.isOne && places[0].mean.rational && places[0].variance.rational) {
        auto x = places[0], w = weights[0];
        if (!x.atom) density = w.isOne ? bell(x.mean.value,x.variance.value) : "(" ~ peaked(w.peak(x.variance.value)) ~ exponential(x) ~ ")";
        return density.length ? density ~ "·λ[@axis@]" : peaked(w) ~ "δ(" ~ x.mean.display ~ ")[@axis@]";
    }
    auto session = Session.open(), s = session.arena;
    auto syntax = Syntax([Parameter("@axis@",Sort.real_)]);
    string written(Term t) {
        auto y = simplify(s,t);
        return y.exhausted ? null : syntax.format(s,y.output);
    }
    static struct Group { Amount variance; Term sum; }
    Group[] groups;
    string atoms;
    auto z = under.term(s);
    foreach (i, x; places) {
        auto w = under.isOne ? weights[i].term(s) : s.div(weights[i].term(s),z);
        if (x.atom) {
            auto y = weights[i].isOne && under.isOne ? "" : written(w);
            if (y is null) return null;
            atoms ~= (atoms.length ? "+" : "") ~ (y.length ? factor(y) ~ "·" : "") ~ "δ(" ~ x.mean.display ~ ")[@axis@]";
            continue;
        }
        auto u = s.sub(s.variable(Sort.real_,0),x.mean.term(s));
        auto term = s.mul(w,s.call(Builtin.expR,[s.div(s.neg(s.pow(u,2)),x.variance.times(Rational(2)).term(s))]));
        bool found;
        foreach (ref g; groups) if (g.variance.same(x.variance)) {
            g.sum = s.add(g.sum,term);
            found = true;
            break;
        }
        if (!found) groups ~= Group(x.variance,term);
    }
    if (!groups.length) return atoms;
    auto value = s.real_(0), pi = s.call(Builtin.pi,[]);
    foreach (g; groups) value = s.add(value,s.div(g.sum,s.call(Builtin.sqrtR,[s.mul(g.variance.times(Rational(2)).term(s),pi)])));
    auto pdf = written(value);
    if (!pdf.length) return null;
    if (!atoms.length) density = "(" ~ pdf ~ ")";
    return (atoms.length ? atoms ~ "+" : "") ~ "(" ~ pdf ~ ")·λ[@axis@]";
}

version(unittest) private enum standard = "exp(-t^2/2)/sqrt(2*π)";

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    import std.algorithm.searching : canFind;
    auto session = Session.open(), a = session.arena;
    Report check(string term, bool markers = false, bool normalize = true) {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        return normalReport(a,syntax.run(a,term),markers,normalize);
    }
    static string draw(string weight) { return "weightD(λ(t:ℝ)." ~ weight ~ ",lebesgueD())"; }
    static string sum(string left, string right, string output = "x+y") {
        return "bindD(" ~ draw(left) ~ ",λ(x:ℝ).bindD(" ~ draw(right) ~ ",λ(y:ℝ).δ(" ~ output ~ ")))";
    }
    enum first = "exp(-(t-1)^2/4)/sqrt(4*π)";
    enum second = "exp(-(t-2)^2/6)/sqrt(6*π)";
    auto law = check(sum(first,second));
    assert(law.relation == "BoundedEq" && law.law.display == "(sqrt(10·π)⁻¹·exp(-1/10·(@axis@-3)^2))·λ[@axis@]");
    assert(law.law.literal == "Distribution.Convolution.law (Distribution.Gaussian.pdf (3) (5))");
    assert(law.law.mean == "3" && law.law.successMass == "1" && law.terms.unit.length);
    assert(check(sum(first,second,"y+x")).law.display == law.law.display);
    auto fractional = check(sum("exp(-(t+2)^2)/sqrt(π)","exp(-(t-1/3)^2/3)/sqrt(3*π)"));
    assert(fractional.law.display == "(sqrt(4·π)⁻¹·exp(-1/4·(@axis@+5/3)^2))·λ[@axis@]");

    // A mean can read earlier draws, and a result can use a draw twice.
    enum conditional = "exp(-(t-x)^2/6)/sqrt(6*π)";
    assert(check(sum(first,conditional)).law.literal.canFind("pdf (2) (11)"));
    auto twice = check(sum(first,second,"x+x"));
    assert(twice.relation == "Normalized" && twice.law.literal.canFind("pdf (2) (8)"));
    // Without normalization the evidence stays in front.
    auto raw = check(sum(first,"exp(-(t-2)^2/6)/sqrt(2*π)"),false,false);
    assert(raw.law.display == "(3·sqrt(30·π)⁻¹·exp(-1/10·(@axis@-3)^2))·λ[@axis@]" && raw.law.mean == "3·sqrt(3)");
    // No product of draws, no signed weight and none without an integral.
    assert(!check(sum(first,second,"x*y")).law.literal.length);
    assert(!check(sum(first,"-" ~ second)).law.literal.length);
    assert(!check(sum(first,"exp(t^2/2)/sqrt(2*π)")).law.literal.length);

    // An observation leaves a normal law and its evidence, for every test.
    enum prior = draw(first);
    enum sample = "bindD(" ~ prior ~ ",λ(x:ℝ).scaleD(exp(-(4-x)^2/6)/sqrt(6*π),";
    auto posterior = check(sample ~ "δ(x)))");
    assert(posterior.relation == "Normalized" && posterior.law.mean == "11/5");
    assert(posterior.law.literal == "Distribution.Convolution.law (Distribution.Gaussian.pdf (11/5) (6/5))");
    assert(posterior.law.mass == "((Real.sqrt (10 * Real.pi))⁻¹ * Real.exp (-9/10))");
    assert(check(sample ~ "δ(3-2*x)))").law.literal.canFind("pdf (-7/5) (24/5)"));
    auto constant = check(sample ~ "δ((-2:ℝ))))");
    assert(constant.law.display == "δ(-2)[@axis@]" && constant.law.mass == posterior.law.mass);
    assert(!check(sample ~ "δ(x^2)))").law.literal.length);
    auto marked = check(sample ~ "δ(δ(x))))",true);
    assert(marked.relation == "Normalized" && marked.law.error == "0" && marked.law.display == posterior.law.display);
    // It can be made through an affine image of another draw.
    auto sensor = check("bindD(" ~ draw(standard) ~ ",λ(x:ℝ).scaleD(densityAtD(bindD(" ~ draw(standard) ~ ",λ(z:ℝ).δ(3*x-2*z)),(4:ℝ)),δ(x)))");
    assert(sensor.law.mean == "12/13" && sensor.law.mass == "((Real.sqrt (26 * Real.pi))⁻¹ * Real.exp (-8/13))");

    // Roots and π in the results.
    auto root = check("bindD(" ~ draw(standard) ~ ",λ(x:ℝ).δ(sqrt(2)*x+π))");
    assert(root.law.literal == "Distribution.Convolution.law (Distribution.Gaussian.pdf (Real.pi) (2))" && root.law.mean == "π");
    // Rows with one entry.
    assert(check("bindD(" ~ prior ~ ",λ(x:ℝ).δ((2*x+3,)))").law.literal ==
        "Distribution.ImageEq.image Distribution.ImageEq.singleton (Distribution.Convolution.law (Distribution.Gaussian.pdf (5) (8)))");
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    import std.algorithm.searching : canFind;
    auto session = Session.open(), a = session.arena;
    Report check(string term, bool markers = false, bool normalize = true) {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        return normalReport(a,syntax.run(a,term),markers,normalize);
    }
    // Both the oldest and newest coordinates enter the conditional mean. The
    // covariance from using x0 twice must be retained.
    string regression(string phase) {
        auto body_ = "δ(x0+x9)";
        foreach_reverse (i; 0..10)
            body_ = text("bindD(weightD(λ(t:ℝ).exp(-(t-(",i == 9 ? phase : "1","))^2/4)/sqrt(4*π),lebesgueD()),λ(x",i,":ℝ).",body_,")");
        return body_;
    }
    assert(check(regression("2*x0-x8+3")).law.literal == "Distribution.Convolution.law (Distribution.Gaussian.pdf (5) (22))");
    assert(!check(regression("x0*x8")).law.literal.length);

    // Branches share the draws before them. An integrated source can itself
    // be an affine image.
    enum prior = "weightD(λ(t:ℝ).exp(-(t-1)^2/4)/sqrt(4*π),lebesgueD())";
    string branch(string first, string factor = "1/3", string second = "δ(x)") {
        return "bindD(" ~ prior ~ ",λ(x:ℝ).addD(scaleD(" ~ factor ~ "," ~ first ~ "),scaleD(2/3," ~ second ~ ")))";
    }
    auto atom = check(branch("δ((0:ℝ))"));
    assert(atom.law.display.canFind("1/3·δ(0)[@axis@]") && !atom.law.density.length && atom.law.mean == "2/3");
    auto conditional = check(branch("weightD(λ(t:ℝ).exp(-(t-(2*x+1))^2/2)/sqrt(2*π),lebesgueD())"));
    assert(conditional.law.literal.canFind("Distribution.Gaussian.pdf (3) (9)") && conditional.law.density.length && conditional.terms.unit.length);
    auto nested = check(branch("bindD(bindD(" ~ prior ~ ",λ(y:ℝ).δ(2*y+x)),λ(z:ℝ).δ(z-x))"));
    assert(nested.law.literal.canFind("Distribution.Gaussian.pdf (2) (8)"));
    assert(!check(branch("δ(x*x)")).law.literal.length);
    // Equal laws are collected, and the masses need not add up to one.
    auto merged = check(branch("δ(2-x)","1/2"));
    assert(merged.relation == "BoundedNormalized" && merged.law.literal == "Distribution.Convolution.law (Distribution.Gaussian.pdf (1) (2))");
    assert(merged.law.mass == "7/6");
    // An observation changes the odds of the branches.
    auto odds = check("addD(scaleD(1/2,bindD(" ~ prior ~ ",λ(x:ℝ).scaleD(exp(-x^2),δ(x)))),scaleD(1/2,δ((3:ℝ))))");
    assert(odds.law.mean == "(1/25·sqrt(5)·exp(-1/5)+3)/(1/5·sqrt(5)·exp(-1/5)+1)",odds.law.mean);
    // Failures keep their share.
    auto partly = check(branch("δ(zeroD(ℝ))","1/3","δ(δ(x))"),true);
    assert(partly.relation == "MarkedBoundedEq" && partly.law.error == "1/3" && partly.law.mean == "1");
    assert(check(branch("δ(zeroD(ℝ))","1/3","δ(δ(x))"),true,false).law.mean == "2/3");
    auto never = check("bindD(" ~ prior ~ ",λ(x:ℝ).scaleD(exp(-x^2),δ(zeroD(ℝ))))",true);
    assert(never.law.display == "0" && never.law.error == "1" && !never.law.mean.length);
}
