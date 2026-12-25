/// Real expressions as sums of products, for finding integrals. A product has
/// a rational factor, powers of atoms with integer exponents, and an
/// exponential function of another such sum. The atoms are variables,
/// functions of a sum, and inverses of sums. Signs are read off at a sample
/// point, and every sum whose sign was used is remembered.
module qsym.formalsum;

import qsym.ir : Rational;
import qsym.realdata : Data;
import std.algorithm : sort;
import std.conv : text, to;
import std.math : abs, isFinite, isNaN;

@safe:

private alias Q = Rational;
private Q numerator(Q q) { return Q(q.numerator.to!string); }
private Q denominator(Q q) { return Q(q.denominator.to!string); }

package struct Power {
    size_t atom;
    int n;
}
package struct Part {
    Power[] powers; // by their atoms
    Q factor;
    Part[] exponent; // in the order of their keys
}
package struct Sum {
    Part[] parts; // in the order of their keys, without zeros
    bool known = true;

    bool zero() const { return known && !parts.length; }
    /// A rational number.
    bool number(out Q q) const {
        q = Q(0);
        if (!known || parts.length > 1) return false;
        if (!parts.length) return true;
        q = parts[0].factor;
        return !parts[0].powers.length && !parts[0].exponent.length;
    }
    bool one() const { Q q; return number(q) && q.one; }
    static Sum none() { return Sum(null,false); }
}

/// What the atoms are.
package struct Atom {
    enum Kind { variable, function_, inverse }
    Kind kind;
    size_t variable; // the outermost one is the first
    string name;     // of the function, as in `RealTerm.Fun`
    Sum argument;
}

package final class Sums {
    Atom[] atoms;
    private size_t[string] places;
    /// Values of the variables.
    real[] at;
    /// Sums that were used as positive ones.
    Sum[] signs;
    /// More parts than this are too many.
    enum limit = 400;

    static string key(const Part[] parts) {
        string s;
        foreach (ref p; parts) s ~= p.factor.toString ~ "*" ~ key(p) ~ "+";
        return s;
    }
    /// Without the factor.
    static string key(ref const Part p) {
        string s;
        foreach (x; p.powers) s ~= text(x.atom,"^",x.n,".");
        return p.exponent.length ? s ~ "e(" ~ key(p.exponent) ~ ")" : s;
    }
    static bool alike(ref const Part a, ref const Part b) { return key(a) == key(b); }
    static bool same(const Sum a, const Sum b) { return a.known && b.known && key(a.parts) == key(b.parts); }

    /* Arithmetic. */

    static Sum number(Q q) { return q.zero ? Sum.init : Sum([Part(null,q)]); }
    static Sum number(long n) { return number(Q(n)); }
    private size_t place(string name, Atom x) {
        if (auto i = name in places) return *i;
        places[name] = atoms.length;
        atoms ~= x;
        return atoms.length-1;
    }
    private static Sum power(size_t atom, int n) { return Sum([Part([Power(atom,n)],Q(1))]); }
    Sum variable(size_t i) { return power(place(text("v",i),Atom(Atom.Kind.variable,i)),1); }

    private static Sum collected(Part[] parts) {
        if (parts.length > 8*limit) return Sum.none;
        string[] names;
        Part[string] all;
        foreach (ref p; parts) {
            auto k = key(p);
            if (auto x = k in all) x.factor = x.factor+p.factor;
            else { all[k] = p; names ~= k; }
        }
        sort(names);
        Sum s;
        foreach (k; names) if (!all[k].factor.zero) s.parts ~= all[k];
        return s.parts.length > limit ? Sum.none : s;
    }
    static Sum add(Sum a, Sum b) { return a.known && b.known ? collected(a.parts ~ b.parts) : Sum.none; }
    static Sum scale(Sum a, Q q) {
        if (!a.known || q.zero) return a.known ? Sum.init : a;
        Sum s;
        foreach (p; a.parts) s.parts ~= Part(p.powers,p.factor*q,p.exponent);
        return s;
    }
    static Sum negated(Sum a) { return scale(a,Q(-1)); }
    static Sum minus(Sum a, Sum b) { return add(a,negated(b)); }
    private static Power[] product(Power[] a, Power[] b) {
        Power[] c;
        size_t i, j;
        while (i < a.length || j < b.length) {
            if (j == b.length || i < a.length && a[i].atom < b[j].atom) c ~= a[i++];
            else if (i == a.length || b[j].atom < a[i].atom) c ~= b[j++];
            else {
                auto n = a[i].n+b[j].n;
                if (n) c ~= Power(a[i].atom,n);
                ++i, ++j;
            }
        }
        return c;
    }
    private static Part product(Part a, Part b) {
        auto e = !a.exponent.length ? b.exponent : !b.exponent.length ? a.exponent : add(Sum(a.exponent),Sum(b.exponent)).parts;
        return Part(product(a.powers,b.powers),a.factor*b.factor,e);
    }
    Sum mul(Sum a, Sum b) {
        if (!a.known || !b.known || a.parts.length*b.parts.length > 8*limit) return Sum.none;
        Part[] all;
        foreach (ref x; a.parts) foreach (ref y; b.parts) all ~= product(x,y);
        return reduced(collected(all));
    }
    Sum pow(Sum a, int n) {
        if (n < 0) return pow(inverse(a),-n);
        auto s = number(1);
        foreach (_; 0 .. n) s = mul(s,a);
        return s;
    }
    // Squares of roots, and inverses beside their sums, are written out.
    private Sum reduced(Sum s) {
        if (!s.known) return s;
        foreach (i, ref p; s.parts) foreach (j, x; p.powers) {
            auto a = atoms[x.atom];
            if (a.kind == Atom.Kind.function_ && a.name == ".sqrt" && (x.n > 1 || x.n < 0)) {
                // y⁻¹ is y over its square.
                auto k = x.n > 0 ? x.n/2 : (x.n-1)/2;
                Part rest = Part(p.powers[0 .. j] ~ (x.n-2*k ? [Power(x.atom,x.n-2*k)] : null) ~ p.powers[j+1 .. $],p.factor,p.exponent);
                auto others = Sum(s.parts[0 .. i] ~ s.parts[i+1 .. $]);
                return reduced(add(others,mul(Sum([rest]),pow(a.argument,k))));
            }
        }
        return s;
    }

    /// Two sums whose quotient is a number.
    static bool multiple(Sum a, Sum b, out Q q) {
        if (!a.known || !b.known || !a.parts.length || a.parts.length != b.parts.length) return false;
        q = a.parts[0].factor/b.parts[0].factor;
        return same(a,scale(b,q));
    }
    Sum inverse(Sum a) {
        if (!a.known || !a.parts.length) return Sum.none;
        if (a.parts.length == 1) {
            auto p = a.parts[0];
            Power[] fs;
            auto s = number(p.factor.inverse);
            foreach (x; p.powers) {
                auto y = atoms[x.atom];
                if (y.kind == Atom.Kind.inverse) s = mul(s,pow(y.argument,x.n));
                else fs ~= Power(x.atom,-x.n);
            }
            return mul(s,Sum([Part(fs,Q(1),negated(Sum(p.exponent)).parts)]));
        }
        auto q = a.parts[0].factor;
        auto b = scale(a,q.inverse);
        return scale(power(place("i(" ~ key(b.parts) ~ ")",Atom(Atom.Kind.inverse,0,null,b)),1),q.inverse);
    }
    Sum over(Sum a, Sum b) { return mul(a,inverse(b)); }
    /// The exponential function. That of a multiple of a logarithm is a power.
    Sum exp(Sum q) {
        if (!q.known) return q;
        auto powers = number(1);
        Part[] rest;
        foreach (p; q.parts) {
            auto a = p.powers.length == 1 && p.powers[0].n == 1 && !p.exponent.length ? atoms[p.powers[0].atom] : Atom.init;
            auto twice = p.factor*Q(2);
            if (a.kind != Atom.Kind.function_ || a.name != ".log" || !whole(twice)) { rest ~= p; continue; }
            auto n = twice.numerator.to!string.to!int, half = n >= 0 ? n/2 : (n-1)/2;
            powers = mul(powers,pow(a.argument,half));
            if (n != 2*half) powers = mul(powers,sqrt(a.argument));
        }
        return rest.length < q.parts.length ? mul(powers,Sum([Part(null,Q(1),rest)])) : Sum([Part(null,Q(1),q.parts)]);
    }

    /* Values and signs. */

    private real value(ref const Part p) const {
        import std.math : exp;
        real x = real_(p.factor);
        foreach (f; p.powers) x *= value(f.atom)^^f.n;
        return p.exponent.length ? x*exp(value(p.exponent)) : x;
    }
    real value(const Part[] parts) const {
        real s = 0;
        foreach (ref p; parts) s += value(p);
        return s;
    }
    real value(const Sum s) const { return s.known ? value(s.parts) : real.nan; }
    private static real real_(Q q) { return q.numerator.to!string.to!real/q.denominator.to!string.to!real; }
    private real value(size_t i) const {
        import std.math : PI, atan, cos, cosh, log, sin, sinh, sqrt, tanh;
        import std.mathspecial : erf;
        auto a = &atoms[i];
        final switch (a.kind) {
            case Atom.Kind.variable: return a.variable < at.length ? at[a.variable] : real.nan;
            case Atom.Kind.inverse: return 1/value(a.argument.parts);
            case Atom.Kind.function_:
                auto x = value(a.argument.parts);
                switch (a.name) {
                    case ".pi": return PI;
                    case ".log": return x > 0 ? log(x) : x < 0 ? log(-x) : -real.infinity;
                    case ".sqrt": return sqrt(x);
                    case ".erf": return erf(cast(double)x);
                    case ".sin": return sin(x);
                    case ".cos": return cos(x);
                    case ".sinh": return sinh(x);
                    case ".cosh": return cosh(x);
                    case ".tanh": return tanh(x);
                    case ".atan": return atan(x);
                    default: return real.nan;
                }
        }
    }
    /// The sign at the sample point, or zero for a number that is or may be zero.
    int sign(const Sum s) const {
        Q q;
        if (s.number(q)) return q > Q(0) ? 1 : q < Q(0) ? -1 : 0;
        auto x = value(s);
        real scale = 0;
        foreach (ref p; s.parts) scale += abs(value(p));
        return isNaN(x) || abs(x) <= 1e-13L*scale ? 0 : x > 0 ? 1 : -1;
    }
    /// The same, remembered.
    private int used(Sum s) {
        auto k = sign(s);
        Q q;
        if (k && !s.number(q)) signs ~= k > 0 ? s : negated(s);
        return k;
    }

    /* Functions. */

    private Sum atom(string name, Sum a) { return power(place(name ~ "(" ~ key(a.parts) ~ ")",Atom(Atom.Kind.function_,0,name,a)),1); }
    Sum pi() { return atom(".pi",Sum.init); }
    private static uint[] smallFactors(Q q, out bool known) {
        uint[] fs;
        known = false;
        if (!(q < Q(1L << 40))) return null;
        auto n = q.toString.to!ulong;
        foreach (d; 2 .. 1024) while (n%d == 0 && n > 1) { fs ~= d; n /= d; }
        known = n < 1024*1024;
        if (n > 1 && known) fs ~= cast(uint)n;
        return fs;
    }
    private Sum log(Q q) {
        if (q.one) return Sum.init;
        auto s = Sum.init;
        foreach (k; 0 .. 2) {
            bool known;
            auto fs = smallFactors(k ? .denominator(q) : .numerator(q),known);
            if (!known) return Sum.none;
            foreach (f; fs) s = add(s,scale(atom(".log",number(f)),Q(k ? -1 : 1)));
        }
        return s;
    }
    private Sum root(Q q) {
        auto s = number(1);
        foreach (k; 0 .. 2) {
            bool known;
            auto fs = smallFactors(k ? .denominator(q) : .numerator(q),known);
            if (!known) return Sum.none;
            foreach (f; fs) s = mul(s,pow(atom(".sqrt",number(f)),k ? -1 : 1));
        }
        return s;
    }
    Sum log(Sum a) {
        if (!a.known || !a.parts.length) return Sum.none;
        if (a.parts.length > 1) return atom(".log",a);
        auto p = a.parts[0];
        if (sign(a) <= 0) return Sum.none;
        auto s = add(log(p.factor < Q(0) ? -p.factor : p.factor),Sum(p.exponent));
        foreach (x; p.powers) {
            auto y = power(x.atom,1);
            auto t = atoms[x.atom];
            if (t.kind == Atom.Kind.inverse) s = add(s,scale(log(used(y) < 0 ? negated(t.argument) : t.argument),Q(-x.n)));
            else if (t.kind == Atom.Kind.function_ && t.name == ".sqrt") s = add(s,scale(log(t.argument),Q(x.n)/Q(2)));
            else s = add(s,scale(atom(".log",used(y) < 0 ? negated(y) : y),Q(x.n)));
        }
        return s;
    }
    Sum sqrt(Sum a) {
        if (!a.known || !a.parts.length) return a;
        if (a.parts.length > 1) return atom(".sqrt",a);
        auto p = a.parts[0];
        if (sign(a) <= 0) return Sum.none;
        auto s = mul(root(p.factor < Q(0) ? -p.factor : p.factor),exp(scale(Sum(p.exponent),Q(1)/Q(2))));
        foreach (x; p.powers) {
            auto y = power(x.atom,1), k = x.n >= 0 ? x.n/2 : (x.n-1)/2;
            if (used(y) < 0) y = negated(y);
            s = mul(s,pow(y,k));
            if (x.n-2*k) s = mul(s,atom(".sqrt",y));
        }
        return s;
    }
    Sum function_(string name, Sum a) {
        if (!a.known) return a;
        switch (name) {
            case ".exp": return exp(a);
            case ".log": return log(a);
            case ".sqrt": return sqrt(a);
            case ".pi": return pi;
            case ".abs":
                auto k = used(a);
                return k > 0 ? a : k < 0 ? negated(a) : a.zero ? a : Sum.none;
            case ".erfc": return minus(number(1),function_(".erf",a));
            case ".erf", ".sin", ".sinh", ".tanh", ".atan":
                if (!a.parts.length) return a;
                return a.parts[0].factor < Q(0) ? negated(atom(name,negated(a))) : atom(name,a);
            case ".cos", ".cosh":
                if (!a.parts.length) return number(1);
                return atom(name,a.parts[0].factor < Q(0) ? negated(a) : a);
            default: return Sum.none;
        }
    }

    /// An expression whose innermost variable is the last one of `depth`.
    Sum read(Data t, size_t depth) {
        Sum x(size_t i) { return read(t.args[i],depth); }
        switch (t.head) {
            case ".zero": return Sum.init;
            case ".one": return number(1);
            case ".nat", ".int", ".rat": return number(t.numeral);
            case ".atom": return variable(depth-1-t.index);
            case ".neg": return negated(x(0));
            case ".inv": return inverted(t.args[0],depth);
            case ".add": return add(x(0),x(1));
            case ".sub": return minus(x(0),x(1));
            case ".mul": return mul(x(0),x(1));
            case ".div": return mul(x(0),inverted(t.args[1],depth));
            case ".pow": return pow(x(0),t.args[1].head.to!int);
            case ".fn": return t.args[0].args.length ? Sum.none : function_(t.args[0].head,t.args[0].head == ".pi" ? Sum.init : x(1));
            default: return Sum.none;
        }
    }

    // The inverse of a product by those of its factors.
    private Sum inverted(Data t, size_t depth) {
        switch (t.head) {
            case ".mul": return mul(inverted(t.args[0],depth),inverted(t.args[1],depth));
            case ".div": return mul(inverted(t.args[0],depth),read(t.args[1],depth));
            case ".inv": return read(t.args[0],depth);
            case ".neg": return negated(inverted(t.args[0],depth));
            case ".pow": return pow(inverted(t.args[0],depth),t.args[1].head.to!int);
            default: return inverse(read(t,depth));
        }
    }

    /* Variables. */

    bool has(const Part[] parts, size_t variable) const {
        foreach (ref p; parts) {
            foreach (x; p.powers) if (has(x.atom,variable)) return true;
            if (has(p.exponent,variable)) return true;
        }
        return false;
    }
    bool has(const Sum s, size_t variable) const { return has(s.parts,variable); }
    bool has(size_t atom, size_t variable) const {
        auto a = &atoms[atom];
        return a.kind == Atom.Kind.variable ? a.variable == variable : has(a.argument.parts,variable);
    }
    /// With another value for the variable.
    Sum put(Sum s, size_t variable, Sum e) { return has(s,variable) ? together(instead(s,variable,e)) : s; }
    /// Over a common denominator, if this has fewer parts.
    private Sum together(Sum s) {
        if (!s.known || s.parts.length < 2) return s;
        bool inverses;
        foreach (ref p; s.parts) foreach (x; p.powers) if (atoms[x.atom].kind == Atom.Kind.inverse) inverses = true;
        if (!inverses) return s;
        Sum[] below;
        auto n = numerator(s,below);
        if (!n.known || n.parts.length >= s.parts.length) return s;
        foreach (d; below) n = over(n,d);
        return n.known && n.parts.length < s.parts.length ? n : s;
    }
    private Sum instead(Sum s, size_t variable, Sum e) {
        if (!s.known || !has(s,variable)) return s;
        auto all = Sum.init;
        foreach (ref p; s.parts) {
            auto x = scale(exp(put(Sum(p.exponent),variable,e)),p.factor);
            foreach (f; p.powers) x = mul(x,!has(f.atom,variable) ? power(f.atom,f.n) : pow(instead(f.atom,variable,e),f.n));
            all = add(all,x);
            if (!all.known) return all;
        }
        return all;
    }
    private Sum instead(size_t atom, size_t variable, Sum e) {
        auto a = atoms[atom];
        final switch (a.kind) {
            case Atom.Kind.variable: return e;
            case Atom.Kind.inverse: return inverse(put(a.argument,variable,e));
            case Atom.Kind.function_: return function_(a.name,put(a.argument,variable,e));
        }
    }

    /// As a polynomial in the variable, where it does not occur in other atoms
    /// and has no negative powers. The coefficients begin with the constant one.
    bool polynomial(Sum s, size_t variable, out Sum[] all) {
        if (!s.known) return false;
        foreach (ref p; s.parts) {
            size_t n;
            Part rest = Part(null,p.factor,p.exponent);
            if (has(p.exponent,variable)) return false;
            foreach (x; p.powers) {
                if (atoms[x.atom].kind == Atom.Kind.variable && atoms[x.atom].variable == variable) {
                    if (x.n < 0) return false;
                    n = x.n;
                } else if (has(x.atom,variable)) return false;
                else rest.powers ~= x;
            }
            if (all.length <= n) all.length = n+1;
            all[n] = add(all[n],Sum([rest]));
        }
        if (!all.length) all = [Sum.init];
        return true;
    }
    /// `s = factor·√square + rest` for the root of a sum that occurs in some parts of `s`.
    bool root(Sum s, out Sum factor, out Sum square, out Sum rest) {
        foreach (i, t; atoms) if (t.kind == Atom.Kind.function_ && t.name == ".sqrt") {
            Part[] with_, others;
            foreach (p; s.parts) {
                Power[] less;
                foreach (x; p.powers) if (x.atom != i) less ~= x;
                if (less.length < p.powers.length) with_ ~= Part(less,p.factor,p.exponent); else others ~= p;
            }
            if (!with_.length || !others.length) continue;
            factor = Sum(with_);
            square = t.argument;
            rest = Sum(others);
            return true;
        }
        return false;
    }
    /// The denominators that occur, and what is left if they are multiplied out.
    Sum numerator(Sum s, out Sum[] denominators) {
        if (!s.known) return s;
        for (;;) {
            size_t atom = size_t.max;
            int n;
            foreach (ref p; s.parts) foreach (x; p.powers) {
                auto inverted = atoms[x.atom].kind == Atom.Kind.inverse;
                if (atom != size_t.max && x.atom != atom) continue;
                auto k = inverted ? x.n : -x.n;
                if (k > n) { atom = x.atom; n = k; }
            }
            if (atom == size_t.max) return s;
            auto d = atoms[atom].kind == Atom.Kind.inverse ? atoms[atom].argument : power(atom,1);
            denominators ~= d;
            auto all = Sum.init;
            foreach (ref p; s.parts) {
                int k;
                Power[] rest;
                foreach (x; p.powers) if (x.atom == atom) k = atoms[atom].kind == Atom.Kind.inverse ? x.n : -x.n; else rest ~= x;
                all = add(all,mul(Sum([Part(rest,p.factor,p.exponent)]),pow(d,n-k)));
            }
            foreach (_; 1 .. n) denominators ~= d;
            s = all;
            if (!s.known) return s;
        }
    }

    /* As trees. */

    /// The tree of a sum in the first `depth` variables. The exponents that
    /// are quadratic in the last one of them are written as squares if `squares` is set.
    Data data(Sum s, size_t depth, bool squares = false) {
        assert(s.known);
        Data all = Data(".zero");
        foreach (p; s.parts) {
            auto x = data(p,depth,squares);
            auto negative = p.factor < Q(0);
            all = all.head == ".zero" ? (negative ? x.negated : x) : Data.of(negative ? ".sub" : ".add",all,x);
        }
        return all;
    }
    // Without its sign.
    private Data data(Part p, size_t depth, bool squares) {
        lowered(p);
        Data above, below;
        void times(ref Data all, Data x) { all = all.known ? Data.of(".mul",all,x) : x; }
        auto q = p.factor < Q(0) ? -p.factor : p.factor;
        if (!.numerator(q).one) times(above,Data.number(.numerator(q)));
        if (!.denominator(q).one) times(below,Data.number(.denominator(q)));
        foreach (x; p.powers) {
            auto inverted = atoms[x.atom].kind == Atom.Kind.inverse;
            auto y = inverted ? data(atoms[x.atom].argument,depth) : data(x.atom,depth);
            auto n = x.n < 0 ? -x.n : x.n;
            times((x.n < 0) == inverted ? above : below,n == 1 ? y : Data.of(".pow",y,Data(text(n))));
        }
        if (p.exponent.length) times(above,Data.of(".fn",Data(".exp"),squares ? squared(Sum(p.exponent),depth) : data(Sum(p.exponent),depth)));
        if (!above.known) above = Data(".one");
        return below.known ? Data.of(".div",above,below) : above;
    }
    // A root over its square is one over the root.
    private void lowered(ref Part p) {
        p.powers = p.powers.dup;
        foreach (ref x; p.powers) {
            auto r = atoms[x.atom];
            if (r.kind != Atom.Kind.function_ || r.name != ".sqrt" || x.n != 1) continue;
            Q q;
            if (r.argument.number(q)) {
                if (whole(p.factor/q) || !whole(Q(p.factor.denominator.to!string)/q)) continue;
                p.factor = p.factor*q;
                x.n = -1;
            } else if (r.argument.parts.length == 1) {
                // One atom.
                auto y = r.argument.parts[0].powers;
                if (y.length != 1 || y[0].n != 1 || r.argument.parts[0].exponent.length || !r.argument.parts[0].factor.one) continue;
                foreach (ref z; p.powers) if (z.atom == y[0].atom && z.n < 0) { ++z.n; x.n = -1; break; }
            } else {
                foreach (ref z; p.powers) if (atoms[z.atom].kind == Atom.Kind.inverse && z.n > 0 && multiple(r.argument,atoms[z.atom].argument,q)) {
                    --z.n;
                    x.n = -1;
                    p.factor = p.factor*q;
                    break;
                }
            }
        }
        Power[] rest;
        foreach (x; p.powers) if (x.n) rest ~= x;
        p.powers = rest;
    }
    private static bool whole(Q q) { return Q(q.denominator.to!string).one; }
    private Data data(size_t atom, size_t depth) {
        auto a = atoms[atom];
        if (a.kind == Atom.Kind.variable) return Data.atom(depth-1-a.variable);
        return Data.of(".fn",Data(a.name),a.name == ".pi" ? Data(".zero") : data(a.argument,depth));
    }
    // An exponent as a line, or as a square and a constant.
    private Data squared(Sum q, size_t depth) {
        Sum[] c;
        if (!depth || !polynomial(q,depth-1,c) || c.length < 2 || c.length > 3) return data(q,depth);
        auto x = Data.atom(0);
        Data times(Sum k, Data y) { return k.one ? y : same(k,number(-1)) ? y.negated : Data.of(".mul",data(k,depth),y); }
        Data plus(Data a, Sum b) { return b.zero ? a : Data.of(".add",a,data(b,depth)); }
        if (c.length == 2) return plus(times(c[1],x),c[0]);
        auto s = over(c[1],scale(c[2],Q(-2))), rest = minus(c[0],mul(c[2],mul(s,s)));
        return plus(times(c[2],Data.of(".pow",s.zero ? x : Data.of(".sub",x,data(s,depth)),Data("2"))),rest);
    }
}
