/// Real expressions, conditions, and functions given piece by piece, as trees
/// of the constructors that `RealTerm` has in Lean. Here are the computations
/// on them that a certificate leaves to Lean, so that its results are known.
module qsym.realdata;

import qsym.ir : Rational;
import qsym.realterm : Polynomial, RealTerms, rationalForm;
import std.algorithm : canFind;
import std.array : join;
import std.conv : text, to;

@safe:

private alias Q = Rational;

struct Data {
    string head; // a constructor or a number
    Data[] args;

    static Data read(string s) {
        size_t i;
        return read(s,i);
    }
    private static Data read(string s, ref size_t i) {
        // The arguments of a constructor, or the elements of a list or of a tuple.
        Data[] until(char end) {
            Data[] xs;
            for (++i;;) {
                while (i < s.length && (s[i] == ' ' || s[i] == ',')) ++i;
                if (i >= s.length || s[i] == end) break;
                xs ~= read(s,i);
            }
            ++i;
            return xs;
        }
        while (i < s.length && s[i] == ' ') ++i;
        if (i < s.length && s[i] == '[') return Data("[]",until(']'));
        if (i < s.length && s[i] == '(') {
            auto xs = until(')');
            if (xs.length == 2 && xs[0].head == ".par") return Data(parameter(xs[1].head.to!size_t));
            if (xs.length == 2 && xs[0].head == ".bessel") return Data(bessel(xs[1].head.to!uint));
            return xs.length ? Data(xs[0].head,xs[0].args ~ xs[1 .. $]) : Data.init;
        }
        auto from = i;
        while (i < s.length && !" ()[],".canFind(s[i])) ++i;
        if (i == from) ++i;
        return Data(s[from .. i]);
    }
    static Data atom(size_t i) { return Data(".atom",[Data(text(i))]); }
    static Data number(Rational q) { return read(rationalForm(q).term); }
    static Data of(string head, Data[] args...) { return Data(head,args.dup); }

    bool known() const { return head.length != 0; }
    bool opEquals(const Data other) const {
        if (head != other.head || args.length != other.args.length) return false;
        foreach (i, ref a; args) if (a != other.args[i]) return false;
        return true;
    }
    size_t toHash() const nothrow @safe {
        size_t h = hashOf(head);
        foreach (ref a; args) h = hashOf(a.toHash,h);
        return h;
    }
    string toString() const {
        if (!args.length) return head.length && (head[0] == '-' || slash) ? "(" ~ head ~ ")" : head;
        if (head == "[]") {
            string[] xs;
            foreach (ref a; args) xs ~= a.toString;
            return "[" ~ xs.join(", ") ~ "]";
        }
        auto s = "(" ~ head, pair = head == "true" || head == "false";
        foreach (ref a; args) s ~= (pair ? ", " : " ") ~ a.toString;
        return s ~ ")";
    }
    private bool slash() const {
        foreach (c; head) if (c == '/') return true;
        return false;
    }
    /// The number that the first argument spells out.
    Q numeral() const {
        import std.bigint : BigInt;
        auto s = args[0].head;
        foreach (i, c; s) if (c == '/') return Q(BigInt(s[0 .. i]),BigInt(s[i+1 .. $]));
        return Q(s);
    }
    size_t index() const { return args[0].head.to!size_t; }

    /// With other expressions in the place of the atoms. Nothing is known
    /// where one of them is not.
    Data put(scope Data delegate(size_t) @safe at) {
        if (head == ".atom") return at(index);
        Data x = Data(head);
        foreach (a; args) {
            auto y = a.put(at);
            if (!y.known) return y;
            x.args ~= y;
        }
        return x;
    }
    /// `Term.fixed`: with a number in the place of a parameter.
    Data fixed(size_t i, Data u) {
        if (head == ".fn" && args[0].head == parameter(i)) return u;
        if (head == ".atom") return this;
        auto x = Data(head);
        foreach (a; args) x.args ~= a.fixed(i,u);
        return x;
    }
    /// One of the functions satisfies this.
    bool mentions(scope bool delegate(string) @safe ok) const {
        if (head == ".fn" && ok(args[0].head)) return true;
        foreach (ref a; args) if (a.mentions(ok)) return true;
        return false;
    }
    /// All atoms satisfy this.
    bool reads(scope bool delegate(size_t) @safe ok) {
        if (head == ".atom") return ok(index);
        foreach (a; args) if (!a.reads(ok)) return false;
        return true;
    }
    /// The number of its operations.
    size_t size() const {
        size_t n = 1;
        foreach (ref x; args) n += x.size;
        return n;
    }
    bool closed() { return reads((i) => false); }

    /// The polynomial in the atoms and their inverses, unless there are functions.
    Polynomial polynomial() { return polynomial((i) => 2*i,false); }
    /// `Term.form`: the parameters are variables, too, and the atoms have every other place.
    Polynomial form() { return polynomial((i) => 4*i,true); }
    /// The coefficients of a polynomial that only reads one parameter.
    bool inParameter(out size_t parameter, out Q[] c) {
        auto p = form;
        if (!p.known) return false;
        bool found;
        foreach (x; p.parts) {
            if (x.monomial.length > 1) return false;
            size_t n;
            if (x.monomial.length) {
                auto y = x.monomial[0];
                if (y.variable%4 != 2 || found && parameter != y.variable/4) return false;
                found = true;
                parameter = y.variable/4;
                n = y.exponent;
            }
            if (n > 1000) return false;
            while (c.length <= n) c ~= Q(0);
            c[n] = x.factor;
        }
        return found;
    }
    private Polynomial polynomial(scope size_t delegate(size_t) @safe place, bool parameters) {
        Polynomial x(size_t i) { return args[i].polynomial(place,parameters); }
        switch (head) {
            case ".zero": return Polynomial.number(Q(0));
            case ".one": return Polynomial.number(Q(1));
            case ".nat", ".int", ".rat": return Polynomial.number(numeral);
            case ".atom": return Polynomial.variable(place(index));
            case ".neg": return x(0).scaled(Q(-1));
            case ".inv": return x(0).inverse;
            case ".add": return x(0).plus(x(1));
            case ".sub": return x(0).plus(x(1),Q(-1));
            case ".mul": return x(0).times(x(1));
            case ".div": return x(0).times(x(1).inverse);
            case ".pow": return x(0).power(args[1].head.to!uint);
            case ".fn": return parameters && isParameter(args[0].head) ? Polynomial.variable(4*parameterIndex(args[0].head)+2) : Polynomial.init;
            default: return Polynomial.init;
        }
    }
    /// A function given piece by piece, with its powers as the products that
    /// they are by definition.
    Data expanded() {
        if (head == ".pow") {
            auto x = Data(".term",[Data(".one")]), y = args[0].expanded;
            foreach (_; 0 .. args[1].head.to!uint) x = of(".mul",y,x);
            return x;
        }
        Data x = Data(head,args.dup);
        if (head != ".term") foreach (i; head == ".mask" .. args.length) x.args[i] = args[i].expanded;
        return x;
    }
    /// The first comparison in it that is not one of these.
    bool comparison(out Data c, scope bool delegate(Data) @safe known) {
        if (head == ".le" || head == ".lt") { c = this; if (!known(this)) return true; c = Data.init; return false; }
        foreach (a; args) if (a.comparison(c,known)) return true;
        return false;
    }

    /// `Term.line`: the expression as a line in the first atom. The slope is
    /// not known if this atom does not occur, and slope and rest read the
    /// atoms behind it.
    bool line(out Data slope, out Data rest) {
        Data a, b, c, d;
        switch (head) {
            case ".atom":
                if (index) rest = atom(index-1);
                else { slope = Data(".one"); rest = Data(".zero"); }
                return true;
            case ".neg":
                if (!args[0].line(a,b)) return false;
                if (a.known) slope = a.negated;
                rest = b.negated;
                return true;
            case ".inv", ".pow", ".fn":
                auto x = args[head == ".fn"];
                if (!x.line(a,b)) return false;
                if (a.known) {
                    if (head != ".pow" || args[1].head != "1") return false;
                    slope = a;
                    rest = b;
                    return true;
                }
                rest = head == ".fn" ? of(".fn",args[0],b) : head == ".pow" ? of(".pow",b,args[1]) : of(".inv",b);
                return true;
            case ".add":
                if (!args[0].line(a,b) || !args[1].line(c,d)) return false;
                slope = !a.known ? c : !c.known ? a : a.plus(c);
                rest = b.plus(d);
                return true;
            case ".sub":
                if (!args[0].line(a,b) || !args[1].line(c,d)) return false;
                slope = !c.known ? a : !a.known ? c.negated : a.minus(c);
                rest = b.minus(d);
                return true;
            case ".mul":
                if (!args[0].line(a,b) || !args[1].line(c,d) || a.known && c.known) return false;
                if (a.known) slope = a.times(d);
                else if (c.known) slope = b.times(c);
                rest = b.times(d);
                return true;
            case ".div":
                if (!args[0].line(a,b) || !args[1].line(c,d) || c.known) return false;
                if (a.known) slope = a.over(d);
                rest = b.over(d);
                return true;
            default:
                rest = this;
                return true;
        }
    }
    // Operations as `Term.plus` and the others make them.
    Data plus(Data b) { return head == ".zero" ? b : b.head == ".zero" ? this : of(".add",this,b); }
    Data negated() { return head == ".zero" ? this : head == ".neg" ? args[0] : of(".neg",this); }
    Data minus(Data b) { return b.head == ".zero" ? this : head == ".zero" ? b.negated : of(".sub",this,b); }
    Data over(Data b) { return head == ".zero" || b.head == ".one" ? this : of(".div",this,b); }
    Data times(Data b) {
        if (head == ".zero" || b.head == ".zero") return Data(".zero");
        return head == ".one" ? b : b.head == ".one" ? this : of(".mul",this,b);
    }

    /// Expressions and conditions as Lean writes them, with names for the atoms and the parameters.
    string written(string[] names, const string[] parameters = null) const {
        string x(size_t i) { return args[i].written(names,parameters); }
        string part(size_t i) { return args[i].operand(names,parameters); }
        string operation(string op) { return part(0) ~ op ~ part(1); }
        switch (head) {
            case ".zero": return "0";
            case ".one": return "1";
            case ".nat": return args[0].head;
            case ".int": return "((" ~ args[0].head ~ " : ℤ) : ℝ)";
            case ".rat": return "((" ~ args[0].head ~ " : ℚ) : ℝ)";
            case ".atom": return names[index];
            case ".neg": return "-" ~ part(0);
            case ".inv": return part(0) ~ "⁻¹";
            case ".add": return operation(" + ");
            case ".sub": return operation(" - ");
            case ".mul": return operation(" * ");
            case ".div": return operation(" / ");
            case ".pow": return part(0) ~ " ^ " ~ args[1].head;
            case ".fn":
                if (args[0].head == ".pi") return "Real.pi";
                if (isParameter(args[0].head)) return parameters[parameterIndex(args[0].head)];
                if (args[0].head == ".abs") return "|" ~ x(1) ~ "|";
                if (args[0].head == ".power") return part(1) ~ " ^ ((" ~ args[0].args[0].head ~ " : ℚ) : ℝ)";
                return named(args[0].head) ~ " " ~ part(1);
            case ".truth": return "(" ~ args[0].head ~ " = true)";
            case ".le": return x(0) ~ " ≤ " ~ x(1);
            case ".lt": return x(0) ~ " < " ~ x(1);
            case ".not": return "¬" ~ part(0);
            case ".and": return operation(" ∧ ");
            case ".or": return operation(" ∨ ");
            case ".term": return x(0);
            case ".mask": return "if " ~ x(0) ~ " then " ~ x(1) ~ " else 0";
            default: assert(0,"no real expression: " ~ head);
        }
    }
    private string operand(string[] names, const string[] parameters) const {
        auto s = written(names,parameters);
        foreach (c; s) if (c == ' ' || c == '-') return s[0] == '(' && whole(s) || s[0] == '|' ? s : "(" ~ s ~ ")";
        return s;
    }
    private static bool whole(string s) {
        uint open;
        foreach (i, c; s) {
            if (c == '(') ++open;
            else if (c == ')' && !--open && i+1 < s.length) return false;
        }
        return true;
    }
}

/// The parameters of a program are constant functions with a number.
string parameter(size_t i) { return text("(.par ",i,")"); }
bool isParameter(string f) { return f.length > 6 && f[0 .. 6] == "(.par "; }
size_t parameterIndex(string f) { return f[6 .. $-1].to!size_t; }
/// Bessel functions have a number, too.
string bessel(uint n) { return text("(.bessel ",n,")"); }
bool isBessel(string f) { return f.length > 9 && f[0 .. 9] == "(.bessel "; }
uint besselIndex(string f) { return f[9 .. $-1].to!uint; }

/// The functions that `RealTerm.Fun` has, by their names in Lean.
private static immutable string[2][] functions = [[".exp","Real.exp"],[".log","Real.log"],[".sqrt","Real.sqrt"],[".sin","Real.sin"],[".cos","Real.cos"],
    [".sinh","Real.sinh"],[".cosh","Real.cosh"],[".tanh","Real.tanh"],[".atan","Real.arctan"],[".erf","Functions.erfR.value"],[".erfc","Functions.erfcR.value"],
    [".erfi","Functions.erfiR.value"],[".expint","Special.expint"],[".abs","abs"]];
private string named(string constructor) {
    foreach (f; functions) if (f[0] == constructor) return f[1];
    if (isBessel(constructor)) return text("Special.besselK (",besselIndex(constructor)," : ℕ)");
    assert(0,"no function: " ~ constructor);
}
/// Whether `RealTerm.Fun` has a function with this name in Lean.
bool isFunction(string name) { return constructorOf(name).length != 0; }
private string constructorOf(string name) {
    foreach (f; functions) if (f[1] == name) return f[0];
    return null;
}
/// An atom that is a function of an expression, as a tree over the atoms that
/// occur in this expression. Of any other atom nothing is known.
Data spelled(ref const RealTerms.Atom x) {
    if (x.expression == "Real.pi") return Data.of(".fn",Data(".pi"),Data(".zero"));
    if (x.name == "inverse") return Data.of(".inv",Data.read(x.argument.term));
    auto f = constructorOf(x.name);
    return f.length ? Data.of(".fn",Data(f),Data.read(x.argument.term)) : Data.init;
}

/* What follows from conditions. */

/// `RealTerm.Bound`: a number is not negative, positive, or not zero.
enum Bound { least, above, apart }

/// It is used through its polynomial, or as it is written.
struct Fact {
    Bound bound;
    Polynomial p;
    Data t;
    static Fact of(Bound b, Data t) { return Fact(b,t.form,t); }
}

/// `Cond.facts`: what a condition says if it holds, or if it does not.
Fact[] facts(Data c, bool holds) {
    Data gap(Data x, uint i) { return Data.of(".sub",x.args[i],x.args[1-i]); }
    Fact[] one(Bound b, Data t) { return [Fact.of(b,t)]; }
    switch (c.head) {
        case ".le": return holds ? one(Bound.least,gap(c,1)) : one(Bound.above,gap(c,0));
        case ".lt": return holds ? one(Bound.above,gap(c,1)) : one(Bound.least,gap(c,0));
        case ".not": return facts(c.args[0],!holds);
        case ".and", ".or":
            if ((c.head == ".and") == holds) return facts(c.args[0],holds) ~ facts(c.args[1],holds);
            if (holds || c.args[0].head != ".le" || c.args[1].head != ".le") return null;
            auto p = gap(c.args[0],1).form, q = gap(c.args[1],0).form;
            return p.known && q.known && p.key == q.key ? one(Bound.apart,gap(c.args[0],1)) : null;
        default: return null;
    }
}

private bool follows(Bound from, Bound to, Q c, Q r) {
    auto zero = Q(0);
    if (from == Bound.apart) return to == Bound.apart && !c.zero && r.zero;
    final switch (to) {
        case Bound.least: return c >= zero && r >= zero;
        case Bound.above: return c >= zero && r > zero || from == Bound.above && c > zero && r >= zero;
        case Bound.apart: return c >= zero && r > zero || c <= zero && r < zero || from == Bound.above && !c.zero && r.zero;
    }
}
// `RealTerm.multiple`: the numbers `c` and `r` for which `p` is `c·q + r`.
private struct Multiple {
    bool known;
    Q c, r;

    // The first part of `q` that is not a number tells the factor, which is
    // the one of the same part in `p` over its own.
    static Q ratio(Polynomial q, Polynomial p) {
        foreach (ref m; q.parts) if (m.monomial.length) {
            foreach (ref n; p.parts) if (n.monomial == m.monomial) return n.factor/m.factor;
            return Q(0);
        }
        return Q(0);
    }
    static Multiple of(Polynomial q, Polynomial p) {
        bool number(ref Polynomial x) { return !x.parts.length || x.parts.length == 1 && !x.parts[0].monomial.length; }
        if (number(q)) return Multiple.init;
        auto c = ratio(q,p);
        auto r = p.plus(q,-c);
        return r.known && number(r) ? Multiple(true,c,r.parts.length ? r.parts[0].factor : Q(0)) : Multiple.init;
    }
}
private bool implies(ref Fact f, Bound to, Polynomial p, Data t) {
    if (!p.known || !f.p.known) return t.known && t == f.t && follows(f.bound,to,Q(1),Q(0));
    auto x = Multiple.of(f.p,p);
    return x.known && follows(f.bound,to,x.c,x.r);
}
// `RealTerm.implied`: by two facts together, a multiple of each of them and a number.
private bool implied(ref Fact f, ref Fact h, Bound to, Polynomial p) {
    if (!p.known || !f.p.known || !h.p.known || f.bound == Bound.apart || h.bound == Bound.apart) return false;
    auto a = Multiple.ratio(f.p,h.p), b = Multiple.ratio(f.p,p);
    auto x = Multiple.of(h.p.plus(f.p,-a),p.plus(f.p,-b));
    if (!x.known) return false;
    auto c = b-x.c*a, zero = Q(0);
    bool adds(Q c, Q d, Q r) {
        return c >= zero && d >= zero && r >= zero && (to == Bound.least || r > zero || f.bound == Bound.above && c > zero || h.bound == Bound.above && d > zero);
    }
    return adds(c,x.c,x.r) || to == Bound.apart && adds(-c,-x.c,-x.r);
}

/// A sum of multiples of one or two of the facts and of a number that says why
/// this is positive, or not negative.
Data combined(Fact[] hs, Data t, Bound g) {
    auto p = t.form;
    if (!p.known || g == Bound.apart) return Data.init;
    Data times(Q c, Data x) { return c.zero ? Data(".zero") : c == Q(1) ? x : Data.of(".mul",Data.number(c),x); }
    foreach (i, ref f; hs) {
        if (!f.p.known || f.bound == Bound.apart) continue;
        auto x = Multiple.of(f.p,p);
        if (x.known && follows(f.bound,g,x.c,x.r)) return times(x.c,f.t).plus(Data.number(x.r));
        foreach (ref h; hs[i+1 .. $]) if (implied(f,h,g,p)) {
            auto a = Multiple.ratio(f.p,h.p), b = Multiple.ratio(f.p,p);
            auto y = Multiple.of(h.p.plus(f.p,-a),p.plus(f.p,-b));
            return times(b-y.c*a,f.t).plus(times(y.c,h.t)).plus(Data.number(y.r));
        }
    }
    return Data.init;
}

// `RealTerm.sumOfSquares`: a sum of squares and a number that is not negative, or positive.
private bool squares(bool strict, Polynomial p, uint n = 3) {
    if (!p.known) return false;
    if (!p.parts.length || p.parts.length == 1 && !p.parts[0].monomial.length)
        return p.parts.length ? p.parts[0].factor > Q(0) : !strict;
    if (n) foreach (ref m; p.parts) if (m.monomial.length == 1 && m.monomial[0].exponent == 2 && m.factor > Q(0)) {
        auto x = m.monomial[0].variable;
        auto q = Polynomial.variable(x);
        foreach (ref l; p.parts) foreach (i, y; l.monomial) if (y.variable == x && y.exponent == 1)
            q = q.plus(Polynomial([Polynomial.Part(l.monomial[0 .. i] ~ l.monomial[i+1 .. $],l.factor/(Q(2)*m.factor))],true));
        return squares(strict,p.plus(q.times(q),-m.factor),n-1);
    }
    return false;
}

// `Term.known`: by one of the facts, by two, or as a sum of squares. A number is
// positive if it is neither negative nor zero.
private bool known(Fact[] hs, Polynomial p, Bound g, Data t = Data.init) {
    bool any(Bound g) {
        foreach (i, ref f; hs) {
            if (implies(f,g,p,t)) return true;
            foreach (ref h; hs[i+1 .. $]) if (implied(f,h,g,p)) return true;
        }
        return false;
    }
    if (any(g)) return true;
    if (g == Bound.above && any(Bound.least)) foreach (ref f; hs) if (implies(f,Bound.apart,p,t)) return true;
    return squares(g != Bound.least,p) || g == Bound.apart && squares(true,p.scaled(Q(-1)));
}

/// `Term.sure`: whether this is known of an expression, by its form and the facts.
bool sure(Fact[] hs, Data t, Bound g) {
    bool byForm() {
        bool number(Q q) { return g == Bound.least ? q >= Q(0) : g == Bound.above ? q > Q(0) : !q.zero; }
        switch (t.head) {
            case ".zero": return g == Bound.least;
            case ".one": return true;
            case ".nat", ".int", ".rat": return number(t.numeral);
            case ".neg": return g == Bound.apart && sure(hs,t.args[0],g);
            case ".inv": return sure(hs,t.args[0],g);
            case ".add":
                bool both(Bound x, Bound y) { return sure(hs,t.args[0],x) && sure(hs,t.args[1],y); }
                return g == Bound.least ? both(g,g) : both(Bound.above,Bound.least) || both(Bound.least,Bound.above);
            case ".mul", ".div": return sure(hs,t.args[0],g) && sure(hs,t.args[1],g);
            case ".pow": return sure(hs,t.args[0],g) || t.args[1].head.to!uint%2 == 0 && (g == Bound.least || sure(hs,t.args[0],Bound.apart));
            case ".fn":
                switch (t.args[0].head) {
                    case ".exp", ".cosh", ".erfc", ".pi": return true;
                    case ".erf", ".erfi", ".sinh", ".tanh", ".atan": return sure(hs,t.args[1],g);
                    case ".log":
                        auto d = t.args[1].form.plus(Polynomial.number(Q(1)),Q(-1)), least = g == Bound.least;
                        if (d.known && (!d.parts.length || d.parts.length == 1 && !d.parts[0].monomial.length))
                            return d.parts.length ? least ? d.parts[0].factor >= Q(0) : d.parts[0].factor > Q(0) : least;
                        return known(hs,d,least ? Bound.least : Bound.above);
                    case ".sqrt": return g == Bound.least || sure(hs,t.args[1],Bound.above);
                    case ".abs": return g == Bound.least || sure(hs,t.args[1],Bound.apart);
                    case ".power": return g == Bound.least && sure(hs,t.args[1],g) || sure(hs,t.args[1],Bound.above);
                    case ".expint": return sure(hs,t.args[1],Bound.above);
                    default: return isBessel(t.args[0].head) && (g == Bound.least || sure(hs,t.args[1],Bound.above));
                }
            default: return false;
        }
    }
    return byForm || known(hs,t.form,g,t);
}
/// `Piece.sure`: a function given piece by piece is not negative.
bool nonnegative(Fact[] hs, Data w) {
    switch (w.head) {
        case ".term": return sure(hs,w.args[0],Bound.least);
        case ".mask": return nonnegative(facts(w.args[0],true) ~ hs,w.args[1]);
        case ".add", ".mul": return nonnegative(hs,w.args[0]) && nonnegative(hs,w.args[1]);
        default: return false;
    }
}

/// `RealTerm.nonzero`
Data nonzero(Data t) { return Data.of(".not",Data.of(".and",Data.of(".le",t,Data(".zero")),Data.of(".le",Data(".zero"),t))); }

unittest {
    auto x = Data.read("(.add (.mul (.atom 0) (.atom 1)) (.sub (.atom 1) (.fn .exp (.neg (.atom 2)))))");
    assert(Data.read(x.toString) == x && x.toString == "(.add (.mul (.atom 0) (.atom 1)) (.sub (.atom 1) (.fn .exp (.neg (.atom 2)))))");
    auto point = Data.read("(.draw (.term .one) (.point [(true, 2)] [(.atom 0), .one]))").args[1];
    assert(point.args[0].args.length == 1 && point.args[1].args == [Data.atom(0),Data(".one")]);
    Data slope, rest;
    assert(x.line(slope,rest) && slope.toString == "(.atom 0)" && rest.toString == "(.sub (.atom 0) (.fn .exp (.neg (.atom 1))))");
    assert(!Data.read("(.fn .log (.atom 0))").line(slope,rest) && !Data.read("(.pow (.atom 0) 2)").line(slope,rest));
    assert(x.written(["x","y","z"]) == "(x * y) + (y - (Real.exp (-z)))");
    assert(Data.read("(.mask (.and (.le .zero (.atom 0)) (.not (.lt (.atom 0) (.div .one (.nat 2))))) (.term (.inv (.fn .sqrt (.atom 0)))))").written(["x"]) ==
        "if (0 ≤ x) ∧ (¬(x < 1 / 2)) then (Real.sqrt x)⁻¹ else 0");
    // Signs of expressions under conditions.
    bool known(string condition, string t, Bound g, bool holds = true) { return sure(facts(Data.read(condition),holds),Data.read(t),g); }
    enum unit = "(.and (.lt .zero (.atom 0)) (.le (.atom 0) .one))";
    assert(known(unit,"(.atom 0)",Bound.above) && known(unit,"(.sub .one (.atom 0))",Bound.least) && !known(unit,"(.sub .one (.atom 0))",Bound.above));
    assert(known(unit,"(.sub (.nat 3) (.mul (.nat 2) (.atom 0)))",Bound.above) && known(unit,"(.mul (.atom 0) (.sub (.nat 2) (.atom 0)))",Bound.apart));
    assert(known("(.and (.le (.atom 0) .zero) (.le .zero (.atom 0)))","(.div (.neg (.atom 0)) (.nat 2))",Bound.apart,false));
    // As a sum of squares.
    assert(sure(null,Data.read("(.add (.pow (.atom 0) 2) (.add (.mul (.nat 2) (.atom 0)) (.nat 5)))"),Bound.above));
    assert(sure(null,Data.read("(.sub (.mul (.atom 0) (.atom 1)) (.add (.pow (.atom 0) 2) (.pow (.atom 1) 2)))").negated,Bound.least));
    assert(!sure(null,Data.read("(.add (.pow (.atom 0) 2) (.add (.mul (.nat 2) (.atom 0)) .one))"),Bound.above));
    // By two conditions: 0 < x and y ≤ 1 - x give y < 1.
    auto below = "(.and (.lt .zero (.atom 0)) (.le (.atom 1) (.sub .one (.atom 0))))";
    assert(known(below,"(.sub .one (.atom 1))",Bound.above) && known(below,"(.sub (.atom 1) .one)",Bound.apart) && !known(below,"(.atom 1)",Bound.least));
    assert(known("(.le (.atom 0) .one)","(.fn .sqrt (.sub (.atom 0) .one))",Bound.above,false) && !known(unit,"(.fn .log (.atom 0))",Bound.least));
    assert(known(unit,"(.fn .log (.add (.atom 0) .one))",Bound.above) && known("(.lt .one (.atom 0))","(.inv (.fn .log (.atom 0)))",Bound.apart));
    assert(sure(null,Data.read("(.mul (.fn .log (.nat 2)) (.fn .erf (.div .one (.nat 2))))"),Bound.above));
    assert(nonnegative(null,Data.read("(.mul (.mask (.le .zero (.atom 0)) (.term (.atom 0))) (.term (.fn .exp (.atom 1))))")));
    assert(!nonnegative(null,Data.read("(.mask (.le (.atom 0) .one) (.term (.atom 0)))")));
}
