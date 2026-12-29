/// Programs that draw real numbers with exponentials of quadratic expressions
/// as weights, and return numbers or rows that are affine in the draws. All
/// draws are integrated by completing squares, and normal laws are left. The
/// program is data in Lean, and Lean repeats the computation that is made here.
module qsym.normalreport;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Rational, Sort, Term;
import qsym.loopproof : RankedLoop;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.radicals : Radicals;
import qsym.realterm : Polynomial, RealForm, RealTerms, rationalForm;
import qsym.report : ObservedTerms, Report;
import qsym.types : TypeId, TypeKind;
import std.array : join, replace;
import std.bigint : BigInt;
import std.conv : text;

@safe:

private enum ns = "Distribution.Normal.";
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

private Polynomial[] each(Polynomial[] ps, scope Polynomial delegate(Polynomial) @safe f) {
    Polynomial[] qs;
    foreach (p; ps) qs ~= f(p);
    return qs;
}
private bool known(Polynomial[] ps) {
    foreach (p; ps) if (!p.known) return false;
    return true;
}

/// What is left of a program for the outer variables: with a weight
/// `k·√(q·πⁿ)·exp r` a row around `c`, which independent draws move, or a
/// failure. The first of these draws is the outermost one.
private struct Leaf {
    static struct Draw { Polynomial[] slopes; Rational variance; }
    static struct Track { Polynomial[] slopes; Polynomial variance; }
    RealForm k = rationalForm(Rational(1)); // as `Program.constants` writes it
    Rational q = Rational(1);
    uint n;
    Polynomial r = Polynomial(null,true);
    Polynomial[] c;
    Draw[] draws;
    bool fails;

    static Leaf row(Polynomial[] c) {
        Leaf l;
        l.c = c;
        return l;
    }
    /// The innermost variable itself.
    static Leaf here() { return row([Polynomial([Polynomial.Part([Polynomial.Power(0,1)],Rational(1))],true)]); }
    static Leaf failure() {
        Leaf l;
        l.fails = true;
        return l;
    }
    private bool change(scope Polynomial delegate(Polynomial) @safe f) {
        r = f(r);
        c = each(c,f);
        bool all = r.known && known(c);
        draws = draws.dup; // other leaves can have the same ones
        foreach (ref d; draws) {
            d.slopes = each(d.slopes,f);
            all = all && known(d.slopes);
        }
        return all;
    }
    void behind() { change((p) => raised(p)); }
    bool put(Polynomial t) { return change((p) => plug(t,p)); }
    void times(RealForm f, Polynomial e) { k = RealTerms.multiplied(f,k); r = e.plus(r); }
    /// The innermost variable is drawn with the weight `f·exp e`.
    bool drawn(RealForm f, Polynomial e) {
        Polynomial[3] E;
        auto sum = e.plus(r);
        if (!quadratic(sum,E)) return false;
        if (E[2].parts.length != 1 || E[2].parts[0].monomial.length || E[2].parts[0].factor >= Rational(0)) return false;
        auto s = (Rational(-2)*E[2].parts[0].factor).inverse;
        r = E[0].plus(E[1].times(E[1]),s/Rational(2));
        q = q*Rational(2)*s;
        k = RealTerms.multiplied(f,k);
        ++n;
        if (fails) return r.known && q.words <= 256;
        Draw first;
        first.variance = s;
        Polynomial[] centre;
        foreach (p; c) {
            Polynomial[3] C;
            if (!quadratic(p,C) || C[2].parts.length) return false;
            first.slopes ~= C[1];
            centre ~= C[1].times(E[1]).scaled(s).plus(C[0]);
        }
        auto all = [first];
        foreach (d; draws) {
            Draw x;
            x.variance = d.variance;
            foreach (p; d.slopes) {
                Polynomial y;
                if (!lower(p,y)) return false;
                x.slopes ~= y;
            }
            all ~= x;
        }
        c = centre;
        draws = all;
        return r.known && known(c) && q.words <= 256;
    }
    Polynomial covariance(size_t i, size_t j) {
        auto p = zero;
        foreach_reverse (d; draws) p = d.slopes[i].times(d.slopes[j]).scaled(d.variance).plus(p);
        return p;
    }
    /// The draws that move the row, in the form of `Normal.canon`: a factor
    /// that all slopes have stands in the variance.
    Track[] tracks() {
        Track[] ts;
        next: foreach (d; draws) foreach (p; d.slopes) {
            if (!p.parts.length) continue;
            auto number = p.parts.length == 1 && !p.parts[0].monomial.length;
            bool same = true;
            foreach (x; d.slopes) if (x.parts.length && x != p) same = false;
            if (number) {
                auto a = p.parts[0].factor;
                ts ~= Track(each(d.slopes,(x) => x.scaled(a.inverse)),Polynomial.number(a*a*d.variance));
            } else if (same) ts ~= Track(each(d.slopes,(x) => x.parts.length ? Polynomial.number(one) : x),p.times(p).scaled(d.variance));
            else ts ~= Track(d.slopes,Polynomial.number(d.variance));
            continue next;
        }
        return ts;
    }
}

/// A program as a term of `Normal.Program`.
private struct Program {
    enum Kind { point, row, draw, bind, sum, scaled, fail, absent }
    Kind kind;
    string term, proof, positive; // the proof is that of its value
    RealForm k;   // the constant of a weight
    Polynomial p; // its exponent, or a point
    Program[] parts;
    Polynomial[] entries; // of a row
    private enum limit = 256;

    bool known() const { return term.length != 0; }

    /// The leaves behind a program whose result the leaves `ls` read.
    bool collapse(bool marked, ref Leaf[] ls) {
        final switch (kind) {
            case Kind.row:
                ls = [Leaf.row(entries)];
                return true;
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
        if (kind == Kind.draw) return l.drawn(k,p);
        if (kind != Kind.scaled || !parts[0].source(l)) return false;
        l.times(k,p);
        return true;
    }
    /// The leaf of a program that has one.
    bool only(out Leaf l) {
        final switch (kind) {
            case Kind.row:
                l = Leaf.row(entries);
                return true;
            case Kind.point, Kind.draw:
                l = Leaf.here;
                return source(l);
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

/// What polynomials are read over.
private struct Names {
    string[] variables;  // the outermost first
    string[] constants;  // that exponents and results read

    bool depends(string expression) const {
        static bool part(char c) { return c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9' || c == '_' || c == '.' || c >= 0x80; }
        for (size_t i; i < expression.length;) {
            auto j = i;
            while (j < expression.length && part(expression[j])) ++j;
            foreach (x; variables) if (expression[i .. j] == x) return true;
            i = j > i ? j : i+1;
        }
        return false;
    }

    /// An expression over the variables, the innermost first, and constants.
    RealForm over(string expression) {
        RealTerms own;
        own.verbatim = true;
        foreach_reverse (y; variables) own.atom(y,y,null);
        foreach (y; constants) own.read(y);
        auto y = own.read(expression);
        foreach (ref z; own.atoms[variables.length+constants.length .. $]) {
            if (depends(z.expression)) return RealForm.init;
            constants ~= z.expression;
        }
        return y;
    }

    /// A polynomial over the variables as an expression.
    string written(Polynomial p) const {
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
}

/// Read a program from the bindings.
private struct Reading {
    Bindings b;
    OpenEvaluation e;
    RealTerms closed;    // the constants of the weights
    Names at;
    bool marked;
    uint width;          // of a row, unless numbers are returned
    uint draws, budget = 1024;
    bool factors;        // there are some beside the draws
    /// In a loop, which is called at every result: the state there, and the proof.
    string delegate(uint, out OpenValue) @safe called;

    this(Arena a, Bindings b, bool marked, uint width) {
        this.b = b;
        e = OpenEvaluation(a,b,new RealTerms,null);
        this.marked = marked;
        this.width = width;
    }

    private BoundNode node(uint id) { return b.node(b.at(id)); }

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
        found = y.kind == OpenValue.Kind.real_ && y.plain && quadratic(at.over(y.form.expression).poly,c) && !c[2].parts.length &&
            c[1].parts.length == 1 && !c[1].parts[0].monomial.length;
        string slope, offset, image;
        if (found) {
            slope = rationalForm(c[1].parts[0].factor).expression;
            at.variables.length--;
            offset = at.written(c[0]);
            at.variables ~= t;
            image = "(fun " ~ t ~ " => (Known.dirac " ~ e.shown(y,e.reals.read("(" ~ slope ~ " * " ~ t ~ " + " ~ offset ~ ")")) ~ "))";
        }
        close;
        if (!found) return false;
        auto z = e.term(n.b);
        if (z.kind != OpenValue.Kind.real_ || !z.plain) return false;
        auto a = c[1].parts[0].factor, size = rationalForm(a < Rational(0) ? -a : a);
        auto u = at.over("((" ~ z.form.expression ~ " - " ~ offset ~ ") / " ~ slope ~ ")");
        if (!u.poly.known) return false;
        x.proof = "(" ~ ns ~ "Weight.sensor (W := " ~ x.term ~ ") (a := " ~ slope ~ ") (b := " ~ offset ~ ") (r := " ~ size.expression ~ ") " ~ u.term ~ " (fun " ~ t ~ " => " ~ x.proof ~ ") " ~ image ~ " " ~ z.proof ~ " " ~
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
        if (w.kind != OpenValue.Kind.real_ || !w.plain) return false;
        if (w.form.number && w.form.value.zero) {
            // The paths behind it do not count.
            auto none = rationalForm(Rational(0));
            x = Program(Program.Kind.init,"⟨" ~ none.expression ~ ", []⟩",e.shown(w,none));
            x.p = zero;
            x.k = closed.read(none.expression);
            return true;
        }
        if (!w.form.monomial) return false;
        auto part = w.form.poly.parts[0];
        RealForm factor, all;
        if (!part.factor.one) factor = rationalForm(part.factor);
        RealForm[] powers;
        string[] exps;
        x.p = zero;
        foreach (m; part.monomial) {
            auto y = e.reals.atomForm(m.variable/2);
            if (e.reals.atoms[m.variable/2].name == "Real.exp" && !(m.variable & 1)) {
                auto z = at.over(e.reals.argument(y).expression);
                if (!z.poly.known) return false;
                foreach (_; 0 .. m.exponent) {
                    powers ~= y;
                    exps ~= z.term;
                    x.p = x.p.plus(z.poly);
                }
                continue;
            }
            if (at.depends(y.expression)) return false;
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
        bool inside = tail && (marked || width), calls = tail && called !is null;
        Program x;
        switch (n.op) {
            case BoundOp.apply:
                OpenValue y;
                auto proof = calls ? called(id,y) : null;
                if (!proof.length) return x;
                auto z = at.over(y.form.expression);
                return z.poly.known ? Program(Program.Kind.point,"(.point " ~ z.term ~ ")",proof,"trivial",RealForm.init,z.poly) : x;
            case BoundOp.distributionWeight:
                if (inside || calls || node(n.a).op != BoundOp.lambda || node(n.b).op != BoundOp.distributionLebesgue) return x;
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
                if (calls) return x;
                auto value = n.a;
                if (tail && marked) {
                    if (failure(n)) return Program(Program.Kind.fail,".fail","(Known.dirac rfl)","trivial");
                    if (node(value).op != BoundOp.distributionDirac) return x;
                    value = node(value).a;
                }
                string[] terms, proofs;
                bool number(uint id) {
                    auto y = e.term(id);
                    if (y.kind != OpenValue.Kind.real_ || !y.plain) return false;
                    auto z = at.over(y.form.expression);
                    terms ~= z.term;
                    proofs ~= y.proof;
                    x.entries ~= z.poly;
                    return z.poly.known;
                }
                string proof;
                if (tail && width) {
                    foreach (_; 0 .. width) {
                        if (node(value).op != BoundOp.vectorCons || !number(node(value).a)) return Program.init;
                        value = node(value).b;
                    }
                    if (node(value).op != BoundOp.vectorNil) return Program.init;
                    x.kind = Program.Kind.row;
                    x.term = "(.row [" ~ terms.join(", ") ~ "])";
                    proof = "Known.nil";
                    foreach_reverse (y; proofs) proof = "(Known.cons " ~ y ~ " " ~ proof ~ ")";
                } else {
                    if (!number(value)) return Program.init;
                    x.p = x.entries[0];
                    x.kind = Program.Kind.point;
                    x.term = "(.point " ~ terms[0] ~ ")";
                    proof = proofs[0];
                }
                x.proof = "(Known.dirac " ~ (tail && marked ? "(Known.dirac " ~ proof ~ ")" : proof) ~ ")";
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
                return tail && marked ? x : Program(Program.Kind.absent,".void","rfl","trivial");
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
        at.variables ~= y;
        return y;
    }
    private void close() {
        at.variables.length--;
        e.variables.length--;
        e.reals.forget(scopes[$-1]);
        scopes.length--;
    }
}

/// The body of a loop with a real number as its state, at one rank. The program
/// moves this number `x` to `slope·x + offset`, and by a normal draw.
package struct Round {
    string term, proof, moves; // the program, that it is the body, and that it moves the state
    Rational slope, offset, variance;

    static bool of(ref RankedLoop loop, RankedLoop.Rank rank, out Round r) {
        auto reading = Reading(loop.a,loop.b,false,0);
        reading.e = loop.within(rank);
        reading.at.variables = ["x"];
        if (rank != RankedLoop.Rank.last) reading.called = (uint id, out OpenValue y) => loop.called(reading.e,rank,id,y);
        auto p = reading.read(loop.body);
        auto leaves = [Leaf.here];
        // It has one leaf, whose weight is one.
        if (!p.known || !p.collapse(false,leaves) || leaves.length != 1 || leaves[0].r.parts.length || reading.at.constants.length) return false;
        auto l = &leaves[0];
        Amount w;
        string none, proof;
        if (!Numbers(reading.at,reading.closed).weight(*l,w,none,proof) || !w.isOne) return false;
        foreach (t; l.c[0].parts) (t.monomial.length ? r.slope : r.offset) = t.factor;
        if (l.c[0] != Polynomial.number(r.offset).plus(Polynomial([Polynomial.Part([Polynomial.Power(0,1)],one)],true).scaled(r.slope))) return false;
        auto v = l.covariance(0,0);
        if (v.parts.length) r.variance = v.parts[0].factor;
        if (v != Polynomial.number(r.variance)) return false;
        r.term = p.term;
        r.proof = p.proof;
        r.moves = ns ~ "Moves.of (" ~ l.q.toString ~ ") " ~ text(l.n) ~ " rfl rfl " ~ proof;
        return true;
    }
}

/* Weights: rational numbers times √m, a power of √π and an exponential. */

private struct Unit {
    BigInt root = BigInt(1); // without square factors
    int half;                // the power of √π
    Rational exponent;

    bool rational() const { return root == 1 && !half && exponent.zero; }
    bool before(Unit x) const {
        if (exponent != x.exponent) return exponent < x.exponent;
        return half != x.half ? half < x.half : root < x.root;
    }
}

package struct Amount {
    static struct Part { Rational factor; Unit unit; }
    Part[] parts;

    static Amount number(Rational q) { return q.zero ? Amount.init : Amount([Part(q,Unit.init)]); }
    bool rational() const { return !parts.length || parts.length == 1 && parts[0].unit.rational; }
    Rational value() const { return parts.length ? parts[0].factor : Rational(0); }
    bool isOne() const { return rational && value.one; }
    size_t words() const {
        size_t n;
        foreach (p; parts) if (p.factor.words+p.unit.exponent.words > n) n = p.factor.words+p.unit.exponent.words;
        return n;
    }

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
    /// In one order, so that equal numbers are written alike.
    string lean() const {
        import std.algorithm.sorting : sort;
        if (rational) return rationalForm(value).expression;
        Part[] sorted;
        foreach (p; parts) sorted ~= Part(p.factor,p.unit);
        sort!((x,y) => x.unit.before(y.unit))(sorted);
        string[] s;
        foreach (p; sorted) s ~= factors(p,true);
        return s.length ? "(" ~ s.join(" + ") ~ ")" : "(0)";
    }
    string display() const {
        string s;
        foreach (p; parts) {
            auto t = factors(Part(p.factor,p.unit),false);
            enum negative = "-1·";
            if (t.length > negative.length && t[0 .. negative.length] == negative) t = "-" ~ t[negative.length .. $];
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
    /// Positive square root, with square factors extracted for display.
    static Amount radical(Rational q, int half = 0) {
        assert(q > Rational(0));
        return Amount([root(q,half)]);
    }

    /// Turn monomials in rational half-powers into the same representation
    /// used for ordinary square roots. This only formats known constants.
    static bool product(ref RealTerms r, Polynomial p, out Amount x) {
        if (!p.known || p.parts.length != 1) return false;
        auto t = p.parts[0];
        Polynomial.Power[] rest;
        auto square = Rational(1);
        foreach (m; t.monomial) {
            auto a = r.atoms[m.variable/2];
            if (a.name != "root") { rest ~= m; continue; }
            auto n = a.exponent*Rational(2);
            if (!n.integral || n < Rational(-128) || n > Rational(128) ||
                m.exponent > 128 || !a.argument.number || a.argument.value <= Rational(0)) return false;
            auto k = n.numerator.toLong*m.exponent;
            if (m.variable & 1) k = -k;
            auto q = k < 0 ? a.argument.value.inverse : a.argument.value;
            foreach (_; 0 .. (k < 0 ? -k : k)) {
                square = square*q;
                if (square.words > 256) return false;
            }
        }
        return of(r,Polynomial([Polynomial.Part(rest,t.factor)],true),square,0,Rational(0),x);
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
/// The mean and the variance, if a weight is the density of a normal law, and
/// the proof for this. The weight is an expression in `x`, and data in the proof.
package string bell(string weight, out Rational mean, out Rational variance) {
    import qsym.openvalue : gaussianWeight;
    auto reals = new RealTerms;
    reals.read("x");
    auto w = reals.read(weight);
    if (!w.monomial) return null;
    // The coefficients of the exponent, and what stands before the exponential.
    Rational[3] c;
    auto factor = w.poly.parts[0];
    factor.monomial = null;
    size_t found;
    foreach (m; w.poly.parts[0].monomial) {
        auto y = reals.atoms[m.variable/2];
        if (y.name != "Real.exp") { factor.monomial ~= m; continue; }
        if (m.variable & 1 || m.exponent != 1 || !y.argument.poly.known) return null;
        ++found;
        foreach (p; y.argument.poly.parts) {
            if (p.monomial.length > 1 || p.monomial.length && (p.monomial[0].variable || p.monomial[0].exponent > 2)) return null;
            c[p.monomial.length ? p.monomial[0].exponent : 0] = p.factor;
        }
    }
    if (found != 1 || c[2] >= Rational(0)) return null;
    variance = (Rational(-2)*c[2]).inverse;
    mean = c[1]*variance;
    Amount all;
    if (c[0] != c[2]*mean*mean || !Amount.of(*reals,Polynomial([factor],true),Rational(2)*variance,1,Rational(0),all) || !all.isOne) return null;
    return gaussianWeight(reals,w,(whole) => "(congrArg some " ~ reals.equal(w,whole) ~ ")",mean,variance);
}
private string positive(string x) {
    RealTerms r;
    r.verbatim = true;
    auto y = r.read(x);
    auto proof = r.above(y);
    if (!proof.length) throw new Undecided;
    return proof;
}
private class Undecided : Exception {
    this() pure nothrow { super("the sign of a number is not decided"); }
}

/// A normal law of rows: the centre and the covariances of the entries, from
/// the diagonal on, or a failure. Numbers are rows with one entry.
private struct Place {
    Amount[] mean;
    Amount[][] spread;
    bool fails;

    Amount covariance(size_t i, size_t j) { return i <= j ? spread[i][j-i] : spread[j][i-j]; }
    bool same(Place x) {
        if (fails || x.fails) return fails == x.fails;
        foreach (i,m; mean) if (!m.same(x.mean[i])) return false;
        foreach (i,row; spread) foreach (j,v; row) if (!v.same(x.spread[i][j])) return false;
        return true;
    }
}
/// The same with the draws that move the row, for the relation of all tests.
private struct Draws {
    static struct Draw { Amount[] slopes; Amount variance; }
    Amount[] mean;
    Draw[] draws;

    bool same(Draws x) {
        if (draws.length != x.draws.length) return false;
        foreach (i,m; mean) if (!m.same(x.mean[i])) return false;
        foreach (k,d; draws) {
            if (!d.variance.same(x.draws[k].variance)) return false;
            foreach (i,a; d.slopes) if (!a.same(x.draws[k].slopes[i])) return false;
        }
        return true;
    }
}

private string listed(string[] xs) { return "[" ~ xs.join(", ") ~ "]"; }
private bool trivial(string[] proofs) {
    foreach (p; proofs) if (p != "rfl") return false;
    return true;
}
// The proof that two lists are equal.
private string entrywise(string[] proofs) {
    if (trivial(proofs)) return "rfl";
    string all = "rfl";
    foreach_reverse (p; proofs) all = "(congrArg₂ List.cons " ~ p ~ " " ~ all ~ ")";
    return all;
}
private string paired(string x, string y) { return x == "rfl" && y == "rfl" ? x : "(Prod.ext " ~ x ~ " " ~ y ~ ")"; }

/// The numbers in the leaves of a program.
private struct Numbers {
    Names at;
    RealTerms fixed, closed; // over the constants that the program reads, and of the weights

    this(Names at, RealTerms closed) {
        this.at = at;
        this.closed = closed;
        fixed.verbatim = true;
        foreach (x; at.constants) fixed.read(x);
    }

    /// The value of a polynomial, its term, and the proof that this denotes
    /// the number as it is shown.
    bool number(Polynomial p, out Amount x, out string term, ref string proof) {
        if (!Amount.of(fixed,p,x) || x.parts.length > 16) return false;
        if (p.parts.length < 2 && (!p.parts.length || !p.parts[0].monomial.length)) {
            term = rationalForm(x.value).term;
            return x.value.words <= 96;
        }
        auto e = at.written(p);
        term = fixed.dup.read(e).term;
        proof = equal(e,x.lean);
        return true;
    }
    /// A row of numbers.
    bool row(Polynomial[] ps, out Amount[] xs, out string term, out string proof) {
        string[] terms, proofs;
        foreach (p; ps) {
            Amount x;
            string t, e = "rfl";
            if (!number(p,x,t,e)) return false;
            xs ~= x;
            terms ~= t;
            proofs ~= e;
        }
        term = listed(terms);
        proof = entrywise(proofs);
        return true;
    }
    /// The weight of a leaf.
    bool weight(ref Leaf l, out Amount w, out string term, out string proof) {
        Amount x;
        string none = "rfl";
        if (!number(l.r,x,term,none) || none != "rfl" || !Amount.of(closed,l.k.poly,l.q,l.n,x.value,w)) return false;
        proof = equal("(" ~ l.k.expression ~ " * Real.sqrt (((" ~ l.q.toString ~ " : ℚ) : ℝ) * Real.pi ^ " ~ text(l.n) ~ ")) * Real.exp " ~ x.lean,w.lean);
        return true;
    }

    /// A leaf as a `Key`, with the proof of its weight and that of its place.
    bool key(ref Leaf l, out Amount w, out Place p, out string term, out string[2] proof) {
        string r, c;
        if (!weight(l,w,r,proof[0])) return false;
        auto start = "⟨" ~ l.q.toString ~ ", " ~ text(l.n) ~ ", " ~ r ~ ", ";
        p.fails = l.fails;
        proof[1] = "rfl";
        if (p.fails) {
            term = start ~ "none, []⟩";
            return true;
        }
        string centre, e, vs;
        if (!row(l.c,p.mean,c,centre)) return false;
        string[] rows, proofs;
        foreach (i; 0 .. l.c.length) {
            Polynomial[] v;
            foreach (j; i .. l.c.length) v ~= l.covariance(i,j);
            Amount[] xs;
            if (!row(v,xs,vs,e)) return false;
            p.spread ~= xs;
            rows ~= vs;
            proofs ~= e;
        }
        term = start ~ "some " ~ c ~ ", " ~ listed(rows) ~ "⟩";
        auto all = paired(centre,entrywise(proofs));
        if (all != "rfl") proof[1] = "(congrArg some " ~ all ~ ")";
        return true;
    }
    /// The same as a `Track`.
    bool track(ref Leaf l, out Amount w, out Draws p, out string term, out string[2] proof) {
        string r, c, centre, e;
        if (l.fails || !weight(l,w,r,proof[0]) || !row(l.c,p.mean,c,centre)) return false;
        string[] terms, proofs;
        foreach (t; l.tracks) {
            Draws.Draw d;
            string a, v, ev = "rfl";
            if (!row(t.slopes,d.slopes,a,e) || !number(t.variance,d.variance,v,ev)) return false;
            p.draws ~= d;
            terms ~= "(" ~ a ~ ", " ~ v ~ ")";
            proofs ~= paired(e,ev);
        }
        term = "⟨" ~ l.q.toString ~ ", " ~ text(l.n) ~ ", " ~ r ~ ", " ~ c ~ ", " ~ listed(terms) ~ "⟩";
        proof[1] = paired(centre,entrywise(proofs));
        return true;
    }
}

// Numbers and places as they are written in Lean.
private string lean(Amount[] xs) {
    string[] s;
    foreach (x; xs) s ~= x.lean;
    return listed(s);
}
private string lean(Place p) {
    string[] rows;
    foreach (r; p.spread) rows ~= lean(r);
    return lean(p.mean) ~ " " ~ listed(rows);
}
private string lean(Draws p) {
    string[] s;
    foreach (d; p.draws) s ~= "(" ~ lean(d.slopes) ~ ", " ~ d.variance.lean ~ ")";
    return lean(p.mean) ~ " " ~ listed(s);
}

/// A normal law of rows as a program that draws some entries, one after the
/// other, and computes the others.
private struct Chain {
    static struct Affine { Amount offset; Amount[] slopes; } // in draws
    size_t[] drawn;    // the entry of every draw
    Affine[] centres;  // of the draws, in the earlier ones
    Amount[] variances;
    Affine[] entries;

    /// From the independent parts of the draws: the slopes of all entries in
    /// them, where that of the entry which is drawn is one.
    private static bool of(Amount[] mean, Amount[][] slopes, Amount[] variances, size_t[] drawn, out Chain x) {
        x.drawn = drawn;
        x.variances = variances;
        foreach (v; variances) if (!v.rational || v.value <= Rational(0) || v.value.words > 96) return false;
        Affine[] apart; // of the independent parts in the draws
        bool fits = true;
        Affine combined(size_t i, size_t count) {
            Affine y;
            y.offset.add(mean[i]);
            y.slopes.length = count;
            foreach (k; 0 .. count) {
                auto a = slopes[k][i];
                y.offset.add(apart[k].offset.times(a));
                foreach (j; 0 .. k+1) y.slopes[j].add(apart[k].slopes[j].times(a));
            }
            foreach (z; y.slopes ~ y.offset) if (z.parts.length > 8 || z.words > 96) fits = false;
            return y;
        }
        foreach (k,i; drawn) {
            auto c = combined(i,k);
            x.centres ~= c;
            Affine rest;
            rest.offset = c.offset.times(Rational(-1));
            foreach (y; c.slopes) rest.slopes ~= y.times(Rational(-1));
            rest.slopes ~= Amount.number(one);
            apart ~= rest;
        }
        foreach (i; 0 .. mean.length) x.entries ~= combined(i,drawn.length);
        return fits;
    }
    /// With the draws of a program, where each of them moves an entry that
    /// no later one does.
    static bool of(Draws p, out Chain x) {
        Amount[][] slopes;
        Amount[] variances;
        size_t[] drawn;
        next: foreach (k,d; p.draws) {
            foreach (i,a; d.slopes) {
                if (a.parts.length != 1) continue;
                bool last = true;
                foreach (e; p.draws[k+1 .. $]) if (e.slopes[i].parts.length) last = false;
                if (!last) continue;
                Amount[] row;
                foreach (y; d.slopes) row ~= y.over(a.parts[0]);
                slopes ~= row;
                variances ~= d.variance.times(a).times(a);
                drawn ~= i;
                continue next;
            }
            return false;
        }
        return of(p.mean,slopes,variances,drawn,x);
    }
    /// The entries in their order, by elimination.
    static bool of(Place p, out Chain x) {
        auto n = p.mean.length;
        auto rest = new Amount[][](n,n);
        foreach (i; 0 .. n) foreach (j; 0 .. n) rest[i][j] = p.covariance(i,j);
        Amount[][] slopes;
        Amount[] variances;
        size_t[] drawn;
        foreach (i; 0 .. n) {
            auto v = rest[i][i];
            if (!v.parts.length) continue;
            if (!v.rational || v.value.words > 96) return false;
            Amount[] row;
            foreach (j; 0 .. n) row ~= rest[j][i].over(v.parts[0]);
            foreach (j; 0 .. n) foreach (k; 0 .. n) {
                auto y = row[j].times(row[k]).times(v).times(Rational(-1));
                y.add(rest[j][k]);
                if (y.parts.length > 8 || y.words > 96) return false;
                rest[j][k] = y;
            }
            slopes ~= row;
            variances ~= v;
            drawn ~= i;
        }
        return of(p.mean,slopes,variances,drawn,x);
    }

    private static string variable(size_t k) { return text("z",k); }
    private static string lean(Affine x) {
        string[] s;
        if (x.offset.parts.length) s ~= x.offset.lean;
        foreach (k,a; x.slopes) if (a.parts.length) s ~= a.isOne ? variable(k) : a.lean ~ " * " ~ variable(k);
        return s.length ? "(" ~ s.join(" + ") ~ ")" : "(0)";
    }
    string literal() {
        string[] row;
        foreach (e; entries) row ~= lean(e);
        auto s = "some (Distribution.Presentation.dirac ![" ~ row.join(", ") ~ "])";
        foreach_reverse (k; 0 .. drawn.length)
            s = text("Distribution.bindValue (Distribution.Convolution.law (Distribution.Gaussian.pdf ",lean(centres[k])," ",variances[k].lean,")) (some fun ",variable(k)," => ",s,")");
        return s;
    }
    /// The same as data.
    bool program(ref Names at, ref RealTerms closed, out Program x) {
        Program row;
        row.kind = Program.Kind.row;
        row.positive = "trivial";
        foreach (k; 0 .. drawn.length) at.variables ~= variable(k);
        string[] terms;
        foreach (e; entries) {
            auto y = at.over(lean(e));
            if (!y.poly.known) return false;
            row.entries ~= y.poly;
            terms ~= y.term;
        }
        row.term = "(.row " ~ listed(terms) ~ ")";
        row.proof = "rfl";
        at.variables = null;
        x = row;
        Program[] draws;
        foreach (k; 0 .. drawn.length) {
            // The weight is `Gaussian.pdf` with its definition.
            Program d;
            auto v = variances[k].lean;
            auto y = at.over(v);
            at.variables ~= "y";
            auto e = at.over("-(2 * " ~ v ~ ")⁻¹ * (y - " ~ lean(centres[k]) ~ ") ^ 2");
            at.variables[$-1] = variable(k);
            if (!y.poly.known || !e.poly.known) return false;
            d.kind = Program.Kind.draw;
            d.k = closed.read("(Real.sqrt (2 * Real.pi * " ~ v ~ "))⁻¹");
            d.p = e.poly;
            d.term = "(.draw ⟨" ~ d.k.expression ~ ", [" ~ e.term ~ "]⟩)";
            d.positive = closed.positive(d.k);
            d.proof = "rfl";
            draws ~= d;
        }
        at.variables = null;
        foreach_reverse (d; draws) x = Reading.joined(Program.Kind.bind,"bind",d,x,"rfl");
        return true;
    }

    /// The density of the draws, over their entries.
    Term density(Arena s, Term weight) {
        auto scale = weight, pi = s.call(Builtin.pi,[]);
        foreach (v; variances) scale = s.div(scale,s.call(Builtin.sqrtR,[s.mul(s.real_(Rational(2)*v.value),pi)]));
        return drawn.length ? s.mul(scale,bells(s)) : scale;
    }
    /// The same without its constant.
    Term bells(Arena s) {
        auto exponent = s.real_(0);
        foreach (k,i; drawn) {
            auto rest = s.sub(s.variable(Sort.real_,cast(uint)i),term(s,centres[k]));
            exponent = s.sub(exponent,s.div(s.pow(rest,2),s.real_(Rational(2)*variances[k].value)));
        }
        return s.call(Builtin.expR,[exponent]);
    }
    /// An affine expression over the entries that are drawn.
    Term term(Arena s, Affine x) {
        auto y = x.offset.term(s);
        foreach (k,a; x.slopes) if (a.parts.length) y = s.add(y,s.mul(a.term(s),s.variable(Sort.real_,cast(uint)drawn[k])));
        return y;
    }
}

/// A law that is shown, with the proofs of `Normal.Drawn` and `Normal.Mixed`.
private struct Shown {
    string literal, drawn, mixed, definitions;
    Chain chain;
}

// A number: a density or an atom.
private Shown number(Amount m, Amount v) {
    Shown x;
    if (v.parts.length) {
        x.literal = "Distribution.Convolution.law (Distribution.Gaussian.pdf " ~ m.lean ~ " " ~ v.lean ~ ")";
        x.drawn = "(" ~ ns ~ "Drawn.bell " ~ positive(v.lean) ~ ")";
        x.mixed = "(" ~ ns ~ "Drawn.mixed_bell " ~ x.drawn ~ ")";
    } else {
        x.literal = "some (Distribution.Presentation.dirac (" ~ (m.rational ? m.value.toString : m.lean) ~ " : ℝ))";
        x.drawn = ns ~ "Drawn.atom";
        x.mixed = "(" ~ ns ~ "Drawn.mixed_atom " ~ x.drawn ~ ")";
    }
    return x;
}
// A row, as the program of its chain: with its draws, for all tests, or with
// its covariances.
private bool rows(string name, Place[] place, Draws[] draws, out Shown x) {
    if (draws.length ? !Chain.of(draws[0],x.chain) : !Chain.of(place[0],x.chain)) return false;
    x.literal = x.chain.literal;
    Names at;
    RealTerms closed;
    Program p;
    if (!x.chain.program(at,closed,p)) return false;
    x.definitions = "noncomputable def " ~ name ~ " : " ~ ns ~ "Program :=\n  " ~ p.term ~ "\n";
    auto numbers = Numbers(at,closed);
    Leaf l;
    Amount w;
    string key;
    string[2] proof;
    if (!p.only(l)) return false;
    // Lean reads the proofs of irrational numbers with the numbers known.
    auto known = draws.length ? "(cs := " ~ lean(draws[0]).replace("] [","]) (bs := [") ~ ")" : "(ps := [" ~ part("(1)",place[0]) ~ "])";
    auto rule = "(" ~ ns ~ "Program." ~ (draws.length ? "drawn_into " : "mixed_into ") ~ known ~ " id none " ~ listed(at.constants) ~ " " ~ name ~ " ";
    if (draws.length) {
        Draws y;
        if (!numbers.track(l,w,y,key,proof) || !w.isOne || !y.same(draws[0])) return false;
        x.drawn = rule ~ key ~ "\n    rfl rfl " ~ p.positive ~ " rfl " ~ proof[0] ~ " " ~ proof[1] ~ ")";
    } else {
        Place y;
        if (!numbers.key(l,w,y,key,proof) || !w.isOne || !y.same(place[0])) return false;
        x.mixed = rule ~ "[" ~ key ~ "]\n    rfl rfl (And.intro " ~ proof[0] ~ " (And.intro " ~ proof[1] ~ " trivial)))";
    }
    return true;
}

// A part of a sum, and a sum, as Lean writes them.
private string part(string weight, Place p) {
    return "⟨" ~ weight ~ ", " ~ (p.fails ? "none" : "some (" ~ lean(p).replace("] [[","], [[") ~ ")") ~ "⟩";
}
private string sum(string[] xs) {
    string s = "0";
    foreach_reverse (x; xs) s = "(" ~ x ~ " + " ~ s ~ ")";
    return s;
}
private string mark(bool markers) { return markers ? "Distribution.Presentation.dirac" : "id"; }

/// The report on such a program, whose results are real numbers or rows of
/// them, or successes that are marked.
package Report normalReport(Arena a, FunctionResult result, bool markers, bool normalize, string axis = "@axis@") {
    try return found(a,result,markers,normalize,axis);
    catch (Undecided) return Report.init;
}
private Report found(Arena a, FunctionResult result, bool markers, bool normalize, string axis) {
    auto b = result.bindings;
    auto ty = outcomeType(result,markers);
    if (b is null || ty == TypeId.init || !b.integrateContinuous()) return Report.init;
    auto t = b.typePool.view(ty);
    bool row = t.kind == TypeKind.vector && t.dimension.constant && t.length && t.length <= 32 && b.typePool.view(t.fields[0]).kind == TypeKind.real_;
    if (t.kind != TypeKind.real_ && !row) return Report.init;
    auto width = row ? cast(uint)t.length : 0, size = row ? width : 1;
    auto r = Reading(a,b,markers,width);
    auto p = r.read(result.reduction.output.id);
    if (!p.known || !r.draws) return Report.init;

    // One law whose relation holds for all tests, or a sum of laws.
    auto numbers = Numbers(r.at,r.closed);
    Leaf single;
    Draws draws;
    Place[] places;
    Amount[] weights;
    string[] keys, equations, spots;
    Shown[] shown;
    bool chained(Place[] q, Draws[] d) {
        Shown x;
        if (width > 1) {
            if (!rows(text("chain",shown.length),q,d,x)) return false;
        } else x = d.length ? number(d[0].mean[0],d[0].draws.length ? d[0].draws[0].variance : Amount.init) : number(q[0].mean[0],q[0].spread[0][0]);
        shown ~= x;
        return true;
    }
    bool exact = p.positive.length && p.only(single);
    if (exact) {
        Amount w;
        string key;
        string[2] proof;
        exact = numbers.track(single,w,draws,key,proof) && (size > 1 || draws.draws.length <= 1) && chained(null,[draws]);
        if (exact) {
            weights = [w];
            keys = [key];
            equations = [proof[0]];
            spots = [proof[1]];
        }
    }
    // Other reports show the density of a single draw directly.
    if (exact && !normalize && !markers && !row && r.draws == 1 && !r.factors && draws.draws.length && !r.at.constants.length) return Report.init;
    if (!exact) {
        Leaf[] leaves = [Leaf.here];
        if (!p.collapse(markers,leaves) || !leaves.length) return Report.init;
        foreach (ref l; leaves) {
            Amount w;
            Place q;
            string key;
            string[2] proof;
            if (!numbers.key(l,w,q,key,proof)) return Report.init;
            weights ~= w;
            places ~= q;
            keys ~= key;
            equations ~= proof[0];
            spots ~= proof[1];
        }
    }
    auto embed = row ? "id" : ns ~ "number", bad = markers ? "(some .zero)" : "none";
    if (markers) embed = "(Distribution.Presentation.dirac ∘ " ~ embed ~ ")";
    auto terms = new ObservedTerms;
    terms.definitions = "noncomputable def program : " ~ ns ~ "Program :=\n  " ~ p.term ~ "\n";
    auto rule = "(" ~ ns ~ "Program." ~ (exact ? "drawn" : "mixed") ~ (markers || row ? "_into " ~ embed ~ " " ~ bad : "") ~ " " ~ listed(r.at.constants) ~ " program ";
    auto target = " " ~ embed ~ " " ~ bad ~ " @answer@ ";
    if (exact) {
        terms.claim = ns ~ "Drawn" ~ target ~ weights[0].lean ~ " " ~ lean(draws);
        terms.evaluation = rule ~ keys[0] ~ "\n    " ~ p.proof ~ "\n    rfl " ~ p.positive ~ " rfl " ~ equations[0] ~ " " ~ spots[0] ~ ")";
    } else {
        string[] parts;
        foreach (i, w; weights) parts ~= part(w.lean,places[i]);
        terms.claim = ns ~ "Mixed" ~ target ~ listed(parts);
        string all = "trivial";
        foreach_reverse (i, x; equations) all = "(And.intro " ~ x ~ " (And.intro " ~ spots[i] ~ " " ~ all ~ "))";
        terms.evaluation = rule ~ listed(keys) ~ "\n    " ~ p.proof ~ "\n    rfl " ~ all ~ ")";
    }
    enum proved = "(evaluated γ ξ ρ)";

    // Equal laws are collected.
    Amount total, failing;
    Amount[] sums;
    Place[] kinds;
    size_t[] kind;
    collected: foreach (i, w; weights) {
        total.add(w);
        if (exact) { sums = [w]; break; }
        kind ~= kinds.length;
        if (places[i].fails) { failing.add(w); continue; }
        foreach (j, ref k; kinds) if (k.same(places[i])) { sums[j].add(w); kind[$-1] = j; continue collected; }
        kinds ~= places[i];
        sums ~= w;
        if (!chained([kinds[$-1]],null)) return Report.init;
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
    // A single law has the whole weight, also where that is not rational.
    if (normalize && sums.length == 1 && !failing.parts.length) sums[0] = under = Amount.number(one);
    bool alone = sums.length == 1 && !failing.parts.length && (normalize || sums[0].isOne);
    string quotient(Amount x) { return under.isOne ? x.lean : "(" ~ x.lean ~ " / " ~ under.lean ~ ")"; }

    // The law that is shown, and that it is this one.
    string[] laws, proofs;
    foreach (i, x; shown) {
        laws ~= alone ? x.literal : "Distribution.scaleValue (some " ~ quotient(sums[i]) ~ ") (" ~ x.literal ~ ")";
        proofs ~= exact ? alone ? x.drawn : "(" ~ ns ~ "Drawn.scaled " ~ positive(sums[i].lean) ~ " " ~ x.drawn ~ ")" :
            alone ? x.mixed : "(" ~ ns ~ "Mixed.part " ~ quotient(sums[i]) ~ " " ~ x.mixed ~ ")";
        terms.definitions ~= x.definitions;
    }
    if (!laws.length) {
        laws = ["some .zero"];
        proofs = [ns ~ "Mixed.nothing"];
    }
    string folded(string[] xs, string f) {
        auto s = xs[$-1];
        foreach_reverse (x; xs[0 .. $-1]) s = "(" ~ f ~ " " ~ (x[0] == '(' ? x : "(" ~ x ~ ")") ~ " " ~ (s[0] == '(' ? s : "(" ~ s ~ ")") ~ ")";
        return s;
    }
    auto literal = folded(laws,"Distribution.addValue"), law = folded(proofs,ns ~ "Mixed.add");
    if (width == 1) {
        literal = "Distribution.ImageEq.image Distribution.ImageEq.singleton (" ~ literal ~ ")";
        law = "(" ~ ns ~ (exact ? "Drawn" : "Mixed") ~ ".row " ~ law ~ ")";
    }
    if (markers) law = "(" ~ ns ~ (exact ? "Drawn.marked " : failing.parts.length ? "Mixed.marked " ~ quotient(failing) ~ " " : "Mixed.succeeded ") ~ law ~ ")";

    // The values of both sums on tests, which are atoms of the equations.
    string[] sides, parts;
    static string atom(size_t i) { return text("test",i,"_"); }
    foreach (i, k; kinds) {
        sides ~= sums[i].lean ~ " * " ~ atom(i);
        parts ~= part(sums[i].lean,k);
    }
    if (failing.parts.length) {
        sides ~= failing.lean ~ " * b";
        parts ~= part(failing.lean,Place(null,null,true));
    }
    string side(string delegate(size_t) @safe test) {
        string[] s;
        foreach (i, w; weights) s ~= w.lean ~ " * " ~ test(i);
        return sum(s);
    }
    auto left = side((i) => places.length && places[i].fails ? "b" : atom(kind.length ? kind[i] : 0));
    auto mass = side((i) => "1"), right = sum(sides);
    string agreeing(string x, string y) {
        auto e = x == y ? "rfl" : equal(x,y);
        foreach_reverse (i, k; kinds) e = e.replace(atom(i),"(G " ~ lean(k) ~ ")");
        return "(fun G b => " ~ e ~ ")";
    }

    bool unit = evidence.isOne;
    string relation;
    auto marks = markers ? "Marked" : "", bounded = row ? "Image" : "Bounded";
    if (exact) {
        relation = normalize ? "Normalized" : "TotalEq";
        terms.law = "(" ~ ns ~ "Drawn." ~ (normalize ? "normalized " : "total ") ~ proved ~ " " ~ law ~ ")";
    } else if (unit || !normalize) {
        relation = marks ~ bounded ~ "Eq";
        terms.law = "(" ~ ns ~ "Mixed." ~ (row ? "same " : "number_same " ~ mark(markers) ~ " ") ~ proved ~ " " ~ law ~ " " ~ agreeing(left,right) ~ ")";
    } else {
        relation = marks ~ bounded ~ "Normalized";
        bool whole = under.isOne;
        auto same = weights.length == 1 && !failing.parts.length ? "single " ~ proved ~ " " ~ positive(evidence.lean) ~ " " ~ law :
            (whole ? "conditioned " : "shared (qs := " ~ listed(parts) ~ ") " ~ under.lean ~ " ") ~ proved ~ " " ~ law ~ " " ~
            (whole ? "" : positive(under.lean) ~ ".ne' ") ~ positive(mass) ~ " " ~ agreeing(whole ? left : left ~ " * " ~ under.lean,mass ~ " * " ~ right);
        same = "(" ~ ns ~ "Mixed." ~ same ~ ")";
        terms.law = row ? same : "(" ~ ns ~ "Mixed.numbers " ~ mark(markers) ~ " " ~ same ~ ")";
    }
    // Without normalization the mean is an integral over the successes alone.
    bool conserved = unit && (normalize || !markers);
    if (conserved && !exact) terms.unit = "((" ~ ns ~ "Mixed.mass " ~ law ~ ").trans (congrArg some " ~ equal(sum(ones(sums,failing)),"(1)") ~ "))";
    if (conserved && exact && !normalize) terms.unit = "(" ~ ns ~ "Drawn.mass " ~ law ~ ")";

    // The means of the numbers that are returned.
    auto live = Amount.init;
    auto moments = new Amount[size];
    foreach (i, w; weights) if (exact || !places[i].fails) {
        live.add(w);
        foreach (j, m; exact ? draws.mean : places[i].mean) moments[j].add(w.times(m));
    }
    static string quantity(Amount x) { return x.rational ? x.value.toString : x.lean; }
    auto output = Collected(null,row ? text("(Fin ",width," → ℝ)") : "ℝ",literal,quantity(evidence),null,null,null,quantity(live));
    bool share = !failing.parts.length || under.isOne && failing.rational;
    output.error = share ? failing.value.toString : under.isOne ? failing.display : factor(failing.display) ~ "/(" ~ under.display ~ ")";
    if (!share) output.leanError = quotient(failing);
    string leanMean;
    if (shown.length || !normalize) {
        output.score = row ? "fun x => x" : "fun x => (x : ℝ)";
        auto success = markers ? "(" ~ ns ~ (exact ? "Drawn" : "Mixed") ~ ".success " ~ proved ~ ")" : proved;
        string[] lives;
        auto ms = new string[][size];
        foreach (i, w; weights) if (exact || !places[i].fails) {
            lives ~= w.lean ~ " * 1";
            foreach (j, m; exact ? draws.mean : places[i].mean) ms[j] ~= w.lean ~ " * " ~ m.lean;
        }
        // Every mean, as it is shown and as Lean writes it, and equations for them.
        string[] means, written, facts;
        string lemma;
        bool plain = true;
        if (!normalize && !conserved) {
            lemma = "raw";
            foreach (j, m; moments) {
                means ~= m.display;
                written ~= m.lean;
                plain = plain && m.rational;
                facts ~= equal(exact ? ms[j][0] : sum(ms[j]),m.lean);
            }
        } else if (exact || lives.length == 1) {
            lemma = exact ? "mean" : "centre";
            foreach (i, w; weights) if (exact || !places[i].fails) foreach (m; exact ? draws.mean : places[i].mean) {
                means ~= m.display;
                written ~= m.lean;
                plain = plain && m.rational;
            }
            if (!exact) success ~= " " ~ positive(live.lean);
        } else if (kinds.length == 1) {
            // Every branch returns the same law, whatever its weight.
            lemma = "mean";
            foreach (j, m; kinds[0].mean) {
                means ~= m.display;
                written ~= m.lean;
                plain = plain && m.rational;
                facts ~= equal(sum(ms[j]),sum(lives) ~ " * " ~ m.lean);
            }
            success ~= " " ~ positive(sum(lives));
        } else {
            auto z = live.parts[0];
            foreach (x; live.parts) if (x.unit.exponent > z.unit.exponent) z = x;
            auto below = live.over(z), whole = sum(lives);
            // The common denominator is one where the weights have the same roots.
            bool split = !below.rational;
            Amount[] tops;
            foreach (m; moments) tops ~= split ? m.over(z) : m.over(z).times(below.value.inverse);
            foreach (j, top; tops) {
                means ~= split ? factor(top.display) ~ "/(" ~ below.display ~ ")" : top.display;
                written ~= split ? "(" ~ top.lean ~ " / " ~ below.lean ~ ")" : top.lean;
                plain = plain && !split && top.rational;
                auto f = split ? equal(sum(ms[j]) ~ " * " ~ below.lean,whole ~ " * " ~ top.lean) : equal(sum(ms[j]),whole ~ " * " ~ top.lean);
                facts ~= row && split ? "(And.intro " ~ f ~ " rfl)" : f;
            }
            lemma = split ? "ratio" : "mean";
            success = (split ? below.lean ~ " " ~ (row ? lean(tops) ~ " " : "") : "") ~ success ~ (split ? " " ~ positive(below.lean) ~ ".ne'" : "") ~ " " ~ positive(whole);
        }
        if (row && facts.length) {
            string all = "trivial";
            foreach_reverse (f; facts) all = "(And.intro " ~ f ~ " " ~ all ~ ")";
            facts = [all];
        }
        terms.mean = "(" ~ ns ~ (exact ? "Drawn." : "Mixed.") ~ lemma ~ (row ? "s " : " ") ~ success ~ (facts.length ? " " ~ facts[0] : "") ~ ")";
        if (row) {
            output.componentMeans = written;
            output.mean = "(" ~ means.join(",") ~ (width == 1 ? ",)" : ")");
        } else {
            output.mean = means[0];
            leanMean = plain ? null : written[0];
        }
    }
    if (width > 1) {
        Chain[] chains;
        foreach (x; shown) chains ~= x.chain;
        output.display = display(chains,sums,under,named(axis,width));
    } else {
        Place[] shown_ = kinds;
        if (exact) shown_ = [Place(draws.mean,[[draws.draws.length ? draws.draws[0].variance : Amount.init]])];
        output.display = display(shown_,sums,under,output.density);
        if (row) output.density = null;
    }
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
package string exponential(Rational m, Rational variance) {
    auto z = m.zero ? "@axis@" : "(@axis@" ~ (m < Rational(0) ? "+" ~ (-m).toString : "-" ~ m.toString) ~ ")";
    auto width = (Rational(2)*variance).inverse;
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
    if (places.length == 1 && under.isOne && places[0].mean[0].rational && places[0].spread[0][0].rational) {
        auto m = places[0].mean[0], v = places[0].spread[0][0], w = weights[0];
        if (v.parts.length) density = w.isOne ? bell(m.value,v.value) : "(" ~ peaked(w.peak(v.value)) ~ exponential(m.value,v.value) ~ ")";
        return density.length ? density ~ "·λ[@axis@]" : peaked(w) ~ "δ(" ~ m.display ~ ")[@axis@]";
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
        auto mean = x.mean[0], variance = x.spread[0][0];
        if (!variance.parts.length) {
            auto y = weights[i].isOne && under.isOne ? "" : written(w);
            if (y is null) return null;
            atoms ~= (atoms.length ? "+" : "") ~ (y.length ? factor(y) ~ "·" : "") ~ "δ(" ~ mean.display ~ ")[@axis@]";
            continue;
        }
        auto u = s.sub(s.variable(Sort.real_,0),mean.term(s));
        auto term = s.mul(w,s.call(Builtin.expR,[s.div(s.neg(s.pow(u,2)),variance.times(Rational(2)).term(s))]));
        bool found;
        foreach (ref g; groups) if (g.variance.same(variance)) {
            g.sum = s.add(g.sum,term);
            found = true;
            break;
        }
        if (!found) groups ~= Group(variance,term);
    }
    if (!groups.length) return atoms;
    auto value = s.real_(0), pi = s.call(Builtin.pi,[]);
    foreach (g; groups) value = s.add(value,s.div(g.sum,s.call(Builtin.sqrtR,[s.mul(g.variance.times(Rational(2)).term(s),pi)])));
    auto pdf = written(value);
    if (!pdf.length) return null;
    if (!atoms.length) density = "(" ~ pdf ~ ")";
    return (atoms.length ? atoms ~ "+" : "") ~ "(" ~ pdf ~ ")·λ[@axis@]";
}

/// The names of the entries of a row.
package string[] named(string axis, size_t count) {
    import std.array : split;
    auto names = axis.split(",");
    if (names.length == count) return names;
    if (names.length != 1) return null;
    names = null;
    foreach (i; 0 .. count) {
        string suffix;
        foreach (c; text(i+1)) suffix ~= cast(dchar)(0x2080 + c - '0');
        names ~= axis ~ suffix;
    }
    return names;
}

/// Densities over the entries that are drawn, with points for the others.
/// Summands with the same points have one density.
private string display(Chain[] chains, Amount[] weights, Amount under, string[] names) {
    import qsym.gaussianreport : bell = density;
    import qsym.ir : Session;
    import qsym.simplify : simplify;
    import qsym.spec : Parameter;
    import qsym.text : Syntax;
    if (!names.length) return null;
    if (!chains.length) return "0";
    auto session = Session.open(), s = session.arena;
    Parameter[] parameters;
    foreach (name; names) parameters ~= Parameter(name,Sort.real_);
    auto syntax = Syntax(parameters);
    string written(Term t) {
        auto y = simplify(s,t);
        return y.exhausted ? null : syntax.format(s,y.output);
    }
    static struct Group { string measure, single; Term sum; bool points; }
    Group[] groups;
    auto z = under.term(s);
    next: foreach (i, ref x; chains) {
        string[] factors;
        foreach (j, name; names) {
            bool drawn;
            foreach (k; x.drawn) if (k == j) drawn = true;
            auto value = drawn ? null : written(x.term(s,x.entries[j]));
            if (!drawn && !value.length) return null;
            factors ~= (drawn ? "λ" : "δ(" ~ value ~ ")") ~ "[" ~ name ~ "]";
        }
        auto measure = factors.join("·");
        auto sum = x.density(s,under.isOne ? weights[i].term(s) : s.div(weights[i].term(s),z));
        foreach (ref g; groups) if (g.measure == measure) {
            g.sum = s.add(g.sum,sum);
            g.single = null;
            continue next;
        }
        string single;
        if (x.drawn.length && under.isOne && !(x.drawn.length == 1 && weights[i].isOne)) {
            // The evidence stands in front, with the constants of the draws.
            auto w = weights[i];
            foreach (v; x.variances) w = w.peak(v.value);
            single = "(" ~ peaked(w) ~ written(x.bells(s)) ~ ")";
        } else if (x.drawn.length == 1 && under.isOne && x.centres[0].offset.rational)
            single = bell(x.centres[0].offset.value,x.variances[0].value,names[x.drawn[0]]);
        groups ~= Group(measure,single,sum,!x.drawn.length);
    }
    string all;
    foreach (g; groups) {
        auto pdf = g.single.length ? g.single : written(g.sum);
        if (!pdf.length) return null;
        if (g.points) pdf = pdf == "1" ? "" : factor(pdf) ~ "·";
        else pdf = (g.single.length ? pdf : "(" ~ pdf ~ ")") ~ "·";
        all ~= (all.length ? "+" : "") ~ pdf ~ g.measure;
    }
    return all;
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

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    import std.algorithm.searching : canFind;
    auto session = Session.open(), a = session.arena;
    enum prior = "weightD(λ(t:ℝ)." ~ standard ~ ",lebesgueD())", next = "weightD(λ(t:ℝ).exp(-(t-x)^2/2)/sqrt(2*π),lebesgueD())";
    Report law(string term, string axis = "x,y", bool markers = false, bool normalize = true) {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        return normalReport(a,syntax.run(a,term),markers,normalize,axis);
    }
    // Every draw is an entry of the row: the relation holds for all tests.
    Report conditional(string weight, string result = "(y,x)") {
        return law("bindD(" ~ prior ~ ",λ(x:ℝ).bindD(" ~ next ~ ",λ(y:ℝ).scaleD(" ~ weight ~ ",δ(" ~ result ~ "))))","y,x");
    }
    auto posterior = conditional("exp(-(y-3)^2/2)");
    assert(posterior.relation == "Normalized" && posterior.law.mean == "(2,1)");
    assert(posterior.law.display ==
        "(1/2·sqrt(3)·π⁻¹·exp(-3/4·(x-1)^2-(y-x·(1/2)-3/2)^2))·λ[y]·λ[x]",posterior.law.display);
    assert(conditional("exp(3*y-y^2/2)").law.literal == posterior.law.literal);
    assert(conditional("exp(-x*y)").law.literal.length);
    assert(!conditional("exp((x-y)^2/2)").law.literal.length);
    assert(!conditional("exp(-(x*y)^2)").law.literal.length);
    // Entries that depend on the others are points.
    auto twice = conditional("exp(-y^2)","(x,x)");
    assert(twice.relation == "Normalized" && twice.law.display == "(sqrt(6/5·π)⁻¹·exp(-5/6·y^2))·λ[y]·δ(y)[x]",twice.law.display);
    // The law depends on the covariances where no entry is that of a draw.
    auto sums = conditional("1","(x+y,x-y)");
    assert(sums.relation == "ImageEq" && sums.law.literal.canFind("pdf (0) (5)"),sums.law.literal);
    assert(law("bindD(" ~ prior ~ ",λ(x:ℝ).bindD(" ~ next ~ ",λ(y:ℝ).bindD(" ~ prior ~ ",λ(z:ℝ).δ((y+z,z)))))").relation == "ImageEq");

    // One draw moves all entries.
    Report line(string weight, bool normalize = true, string result = "δ((x,1-x))") {
        return law("bindD(" ~ prior ~ ",λ(x:ℝ).scaleD(" ~ weight ~ "," ~ result ~ "))","x,y",result.canFind("δ(δ("),normalize);
    }
    auto shifted = line("exp(-(x-2)^2/2)");
    assert(shifted.law.display == "(sqrt(π)⁻¹·exp(-(x-1)^2))·λ[x]·δ(-x+1)[y]" && shifted.law.mean == "(1,0)");
    assert(line("exp(-(x-x)^2/2)").law.mean == "(0,1)");
    static string read(string f) { return "densityAtD(bindD(" ~ prior ~ ",λ(z:ℝ).δ(" ~ f ~ ")),(4:ℝ))"; }
    assert(line(read("3*x-2*z")).law.mean == "(12/13,1/13)");
    assert(!line(read("x*z")).law.literal.length);
    // A positive weight can have an infinite integral.
    assert(!line("exp(x^2/2)").law.literal.length);
    assert(!line("exp(x^2)").law.literal.length);
    assert(!line("exp(-x^4)").law.literal.length);
    assert(!line("-exp(-(x-2)^2/2)").law.literal.length);
    auto raw = line("exp(-(x-2)^2/2)",false);
    assert(raw.relation == "TotalEq" && raw.law.mean == "(1/2·sqrt(2)·exp(-1),0)",raw.law.mean);
    auto marked = line("exp(-(x-2)^2/2)",true,"addD(scaleD(1/4,δ(zeroD(ℝ×ℝ))),scaleD(3/4,δ(δ((x,1-x)))))");
    assert(marked.relation == "MarkedImageNormalized" && marked.law.error == "1/4" && marked.law.mean == "(1,0)");

    // Branches whose rows vary along different lines.
    auto mixed = law("bindD(" ~ prior ~ ",λ(x:ℝ).addD(scaleD(1/3,δ((x,(0:ℝ)))),scaleD(2/3,bindD(" ~ next ~ ",λ(y:ℝ).δ((x,y))))))");
    assert(mixed.relation == "ImageEq" && mixed.law.display == "(1/3·sqrt(2·π)⁻¹·exp(-1/2·x^2))·λ[x]·δ(0)[y]+" ~
        "(1/3·π⁻¹·exp(-1/2·x^2-1/2·(-x+y)^2))·λ[x]·λ[y]",mixed.law.display);
    // One name stands for a row with subscripts.
    assert(law("bindD(" ~ prior ~ ",λ(x:ℝ).δ((x,2*x)))","@axis@").law.display ==
        "(sqrt(2·π)⁻¹·exp(-1/2·@axis@₁^2))·λ[@axis@₁]·δ(2·@axis@₁)[@axis@₂]");
}
