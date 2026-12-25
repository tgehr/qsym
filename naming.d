/// Names for the functions in a comparison, as `NamedTerm.lean` reads them. Some
/// functions are variables. The others are given by these: exponential functions
/// by products of a few ones, logarithms by sums, and roots by products.
module qsym.naming;

import qsym.evidence : Reasons, fn, functions, list, nat, one, pow, zero;
import qsym.formalsum : Atom, Part, Power, Sum, Sums;
import qsym.ir : Rational;
import qsym.realdata : Bound, Data;
import std.algorithm : all, canFind, countUntil, map;
import std.array : join;
import std.conv : text, to;
import std.range : retro;

@safe:

private alias Q = Rational;

/* Exponents as combinations of a few ones. */

private alias Row = Q[string];
private Row row(Sum e) {
    Row r;
    foreach (ref p; e.parts) r[Sums.key(p)] = p.factor;
    return r;
}
private bool whole(Q q) { return Q(q.denominator.to!string).one; }

/// The factors with which these rows add up to another one. They do not depend on each other.
private bool combination(const Row[] rows, const Row sum, out Q[] c) {
    // Equations for the factors, with the right side at the end.
    Q[][] es;
    bool[string] keys;
    foreach (r; rows) foreach (k, _; r) keys[k] = true;
    foreach (k, _; sum) keys[k] = true;
    foreach (k, _; keys) {
        Q[] e;
        foreach (r; rows) e ~= k in r ? r[k] : Q(0);
        es ~= e ~ (k in sum ? sum[k] : Q(0));
    }
    foreach (i; 0 .. rows.length) {
        auto n = es[i .. $].countUntil!(e => !e[i].zero);
        if (n < 0) return false;
        auto t = es[i+n]; es[i+n] = es[i]; es[i] = t;
        auto f = t[i].inverse;
        foreach (ref x; es[i]) x = x*f;
        foreach (j, ref e; es) if (j != i && !e[i].zero) {
            auto g = e[i];
            foreach (m, ref x; e) x = x-g*es[i][m];
        }
    }
    foreach (e; es[rows.length .. $]) if (!e[$-1].zero) return false;
    foreach (i; 0 .. rows.length) c ~= es[i][$-1];
    return true;
}
/// Sums of which all of these are combinations with whole factors.
private Sum[] generators(Sum[] es) {
    Sum[] some;
    Row[] rows;
    bool divided;
    foreach (e; es) {
        Q[] c;
        if (!combination(rows,row(e),c)) { some ~= e; rows ~= row(e); }
        else if (!c.all!whole) divided = true;
    }
    if (!divided) return some;
    // Row by row, the greatest common divisors.
    Sum[] rest = es.dup, found;
    string[] keys;
    foreach (e; es) foreach (ref p; e.parts) if (!keys.canFind(Sums.key(p))) keys ~= Sums.key(p);
    Q at(Sum e, string k) { foreach (ref p; e.parts) if (Sums.key(p) == k) return p.factor; return Q(0); }
    foreach (k; keys) {
        for (;;) {
            ptrdiff_t least = -1;
            size_t n;
            foreach (i, e; rest) if (!at(e,k).zero) {
                ++n;
                auto q = at(e,k);
                if (least < 0 || magnitude(q) < magnitude(at(rest[least],k))) least = i;
            }
            if (!n) break;
            if (n == 1) { found ~= rest[least]; rest = rest[0 .. least] ~ rest[least+1 .. $]; break; }
            foreach (i, ref e; rest) if (i != least && !at(e,k).zero) e = Sums.minus(e,Sums.scale(rest[least],nearest(at(e,k)/at(rest[least],k))));
        }
    }
    return found;
}
private Q magnitude(Q q) { return q < Q(0) ? -q : q; }
// A whole number at a distance that is less than one.
private Q nearest(Q q) {
    import std.bigint : BigInt;
    return Q((BigInt(q.numerator.to!string)/BigInt(q.denominator.to!string)).to!string);
}

/* Names. */

/// A function in terms of others, and factors for squares of roots. For the
/// first expression of a pair, whose root is squared, `√x² - x` is added with
/// the second one as a factor.
private struct Rule {
    Data g, r;
    Data[2][] roots;
    string toString() const { return "⟨" ~ g.toString ~ ", " ~ r.toString ~ ", " ~ pairs(roots) ~ "⟩"; }
}
private string pairs(const Data[2][] xs) { return "[" ~ xs.map!(x => "(" ~ x[0].toString ~ ", " ~ x[1].toString ~ ")").join(", ") ~ "]"; }

package final class Naming {
    private Reasons r;
    private Sums a;
    private size_t depth;
    private Data[] all_;   // functions that occur
    private Sum[] powers;  // exponents of the exponential functions that are variables
    private Data[] right;  // the functions in terms of the variables
    private Data[] others; // what the arguments are compared with
    private Data[] base;
    private Rule[] rules;
    private int[] state;
    private bool together;

    this(Reasons r) {
        this.r = r;
        a = r.a;
        depth = r.depth;
    }

    /// The functions for the comparison of two expressions. Every exponential
    /// function is a variable of its own, if this is enough.
    string names(Data s, Data t) {
        auto before = r.failure;
        string found;
        foreach (x; [false,true]) if (!found.length) {
            r.failure = before;
            together = x;
            all_ = null;
            base = null;
            rules = null;
            state = null;
            found = attempt(Data.of(".sub",s,t));
        }
        return found;
    }
    private string attempt(Data d) {
        Data[] fs;
        functions(d,fs);
        if (!close(fs)) return null;
        foreach (f; fs) if (!visit(f)) return null;
        Data[2][] roots;
        if (!settle(d,roots)) return null;
        auto linear = group(balanced(d,roots));
        return "(some ⟨" ~ list(base) ~ text(", ",linear,", [") ~ rules.map!(x => x.toString).join(", ") ~ "], " ~ pairs(roots) ~ "⟩)";
    }

    private bool fail(string s) { r.stop(s); return false; }
    private Data data(Sum s) { return a.data(s,depth); }

    // All functions that a rule can meet, with their rules.
    private bool close(Data[] fs) {
        foreach (f; fs) if (!all_.canFind(f)) all_ ~= f;
        foreach (_; 0 .. 12) {
            Sum[] es;
            void exponents(Sum s) { foreach (ref p; s.parts) if (p.exponent.length) es ~= Sum(p.exponent); }
            foreach (f; all_) {
                auto s = a.read(f,depth);
                if (!s.known) return fail("the function " ~ f.toString);
                exponents(s);
            }
            powers = together ? generators(es) : different(es);
            right = null;
            others = null;
            auto n = all_.length;
            foreach (f; all_[0 .. n]) {
                auto x = shown(data(a.read(f,depth)));
                if (f.args[0].head == ".erfc") {
                    auto e = shown(data(a.read(fn(".erf",f.args[1]),depth)));
                    x = e.head == ".neg" ? Data.of(".add",one,e.args[0]) : Data.of(".sub",one,e);
                }
                right ~= x;
                Data e;
                if (x != f && !opposite(f,x,e)) return fail("a rule for " ~ f.toString ~ " as " ~ x.toString);
                others ~= e;
                Data[] gs;
                functions(f.args[1],gs);
                if (e.known) functions(e,gs);
                foreach (g; gs) if (!all_.canFind(g)) all_ ~= g;
            }
            if (all_.length == n) return true;
        }
        return fail("too many functions");
    }
    // Exponential functions as products of the chosen ones.
    private Data shown(Data t) {
        if (t.head != ".fn") return Data(t.head,t.args.map!(x => shown(x)).copied);
        if (t.args[0].head != ".exp") return t;
        if (!together) {
            foreach (e; powers) if (Sums.same(e,a.read(t.args[1],depth))) return fn(".exp",data(e));
            assert(0);
        }
        Q[] c;
        Row[] rows;
        foreach (e; powers) rows ~= row(e);
        if (!combination(rows,row(a.read(t.args[1],depth)),c)) assert(0);
        Data above, below;
        foreach (i, q; c) if (!q.zero) {
            auto n = magnitude(q).toString.to!uint;
            auto b = fn(".exp",data(powers[i]));
            if (n != 1) b = pow(b,n);
            if (q > Q(0)) above = above.known ? Data.of(".mul",above,b) : b; else below = below.known ? Data.of(".mul",below,b) : b;
        }
        if (!above.known) above = one;
        return below.known ? Data.of(".div",above,below) : above;
    }

    /* Rules, as in `NamedTerm.lean`. */

    private static Data exponent(Data t) {
        switch (t.head) {
            case ".one": return zero;
            case ".fn": if (t.args[0].head == ".exp") return t.args[1]; goto default;
            case ".inv": return Data.of(".neg",exponent(t.args[0]));
            case ".mul": return Data.of(".add",exponent(t.args[0]),exponent(t.args[1]));
            case ".div": return Data.of(".sub",exponent(t.args[0]),exponent(t.args[1]));
            case ".pow": return Data.of(".mul",Data.of(".nat",t.args[1]),exponent(t.args[0]));
            default: return fn(".log",t);
        }
    }
    private static Data argument(Data t) {
        switch (t.head) {
            case ".zero": return one;
            case ".fn": if (t.args[0].head == ".log") return t.args[1]; goto default;
            case ".neg": return Data.of(".inv",argument(t.args[0]));
            case ".add": return Data.of(".mul",argument(t.args[0]),argument(t.args[1]));
            case ".sub": return Data.of(".div",argument(t.args[0]),argument(t.args[1]));
            case ".mul": if (t.args[0].head == ".nat") return Data.of(".pow",argument(t.args[1]),t.args[0].args[0]); goto default;
            case ".div": if (t.args[1] == nat(2)) return fn(".sqrt",argument(t.args[0])); goto default;
            default: return fn(".exp",t);
        }
    }
    private static Data squared(Data t) {
        switch (t.head) {
            case ".fn": if (t.args[0].head == ".sqrt") return t.args[1]; goto default;
            case ".inv": return Data.of(".inv",squared(t.args[0]));
            case ".mul", ".div": return Data.of(t.head,squared(t.args[0]),squared(t.args[1]));
            case ".pow": return Data.of(".pow",squared(t.args[0]),t.args[1]);
            default: return pow(t,2);
        }
    }
    // What the argument of a function has to be for a rule.
    private bool opposite(Data f, Data x, out Data e) {
        auto g = f.args[0].head;
        switch (g) {
            case ".exp": e = exponent(x); return true;
            case ".log": e = argument(x); return true;
            case ".sqrt": e = squared(x); return true;
            case ".abs":
                auto same = Sums.same(a.read(f.args[1],depth),a.read(x,depth));
                e = same ? x : Data.of(".neg",x);
                return true;
            case ".erfc":
                e = x.head == ".add" ? Data.of(".neg",x.args[1].args[1]) : x.args[1].args[1];
                return true;
            default:
                if (x == zero) { e = zero; return true; }
                if (x.head == ".fn" && x.args[0].head == g) { e = x.args[1]; return true; }
                if (x.head == ".neg" && x.args[0].head == ".fn" && x.args[0].args[0].head == g) { e = Data.of(".neg",x.args[0].args[1]); return true; }
                return false;
        }
    }
    // What a rule needs to be known.
    private bool ready(Data f, Data x, Data e) {
        bool factors(Data t) {
            switch (t.head) {
                case ".one": return true;
                case ".fn": if (t.args[0].head == ".exp") return true; goto default;
                case ".inv", ".pow": return factors(t.args[0]);
                case ".mul", ".div": return factors(t.args[0]) && factors(t.args[1]);
                default: return r.need(Bound.above,t);
            }
        }
        bool terms(Data t) {
            switch (t.head) {
                case ".fn": return t.args[0].head != ".log" || r.need(Bound.above,t.args[1]);
                case ".neg": return terms(t.args[0]);
                case ".add", ".sub": return terms(t.args[0]) && terms(t.args[1]);
                case ".mul": return t.args[0].head != ".nat" || terms(t.args[1]);
                case ".div": return t.args[1] != nat(2) || terms(t.args[0]);
                default: return true;
            }
        }
        bool squares(Data t) {
            switch (t.head) {
                case ".fn": return t.args[0].head != ".sqrt" || r.need(Bound.least,t.args[1]);
                case ".inv", ".pow": return squares(t.args[0]);
                case ".mul", ".div": return squares(t.args[0]) && squares(t.args[1]);
                default: return true;
            }
        }
        if (!r.divides(x) || !r.divides(f.args[1]) || !r.divides(e)) return false;
        switch (f.args[0].head) {
            case ".exp": return factors(x);
            case ".log": return terms(x);
            case ".sqrt": return squares(x) && r.need(Bound.least,x);
            case ".abs": return r.need(Bound.least,x);
            default: return true;
        }
    }

    // The variables that a function needs, and its rule behind the ones for the functions in it.
    private bool visit(Data f) {
        auto i = all_.countUntil(f);
        assert(i >= 0);
        state.length = all_.length;
        if (state[i] == 2) return true;
        if (state[i] == 1) return fail("rules in a circle");
        state[i] = 1;
        Data[] gs, hs;
        functions(right[i],gs);
        foreach (g; gs) if (!base.canFind(g)) base ~= g;
        if (right[i] != f) {
            functions(f.args[1],hs);
            functions(others[i],hs);
            foreach (h; hs) if (!visit(h)) return false;
            Data[2][] roots;
            if (!ready(f,right[i],others[i]) || !settle(Data.of(".sub",f.args[1],others[i]),roots)) return false;
            rules = Rule(f,right[i],roots) ~ rules;
        }
        state[i] = 2;
        return true;
    }

    /* Squares of roots. */

    // An expression with the variables in front of the others.
    private Data named(Data t) {
        if (t.head == ".atom") return Data.atom(t.index+base.length);
        if (t.head != ".fn") return Data(t.head,t.args.map!(x => named(x)).copied);
        auto i = base.countUntil(t);
        if (i >= 0) return Data.atom(i);
        foreach (x; rules) if (x.g == t) return named(x.r);
        assert(0,"no name for " ~ t.toString);
    }
    private Data original(Data t) { return t.put((i) => i < base.length ? base[i] : Data.atom(i-base.length)); }

    // Whether the difference is zero, where roots are squared.
    private bool settle(Data d, out Data[2][] roots) {
        return settled(d,roots) && (size(named(balanced(d,roots))).fits || fail("too large numbers"));
    }
    private static Data balanced(Data d, Data[2][] roots) {
        foreach (x; roots) d = d.plus(x[1].times(Data.of(".sub",pow(fn(".sqrt",x[0]),2),x[0])));
        return d;
    }
    // Put functions in front of which every product has one at most, and count
    // them, so that the numbers in the comparison are small.
    private size_t group(Data d) {
        auto t = named(d), least = size(t).bits;
        bool[] best;
        foreach (backwards; [false,true]) {
            auto some = new bool[base.length];
            foreach (j; 0 .. base.length) {
                auto i = backwards ? base.length-1-j : j;
                some[i] = true;
                some[i] = size(t,some).linear;
            }
            auto bits = size(t,some).bits;
            if (bits < least) { least = bits; best = some; }
        }
        if (!best.length) return 0;
        Data[] first, rest;
        foreach (i, f; base) if (best[i]) first ~= f; else rest ~= f;
        base = first ~ rest;
        return first.length;
    }
    private bool settled(Data d, out Data[2][] roots) {
        auto b = new Sums;
        Sum[] below;
        if (b.numerator(b.read(named(d),depth+base.length),below).zero) return true;
        foreach (f; base.dup) if (f.args[0].head == ".sqrt") {
            Data[] gs;
            functions(f.args[1],gs);
            if (!close(gs)) return false;
            foreach (g; gs) if (!visit(g)) return false;
        }
        auto n = depth+base.length;
        auto rest = b.read(named(d),n);
        foreach (_; 0 .. 3) foreach (i, f; base) if (f.args[0].head == ".sqrt") {
            Sum[] c, ds;
            auto top = b.numerator(rest,ds), v = n-1-i;
            if (top.zero) return true;
            if (!top.known || !b.polynomial(top,v,c)) return fail("squares of roots");
            if (c.length < 3) continue;
            auto square = b.read(named(f.args[1]),n), quotient = Sum.init, scale = b.number(1), y = b.variable(v);
            foreach (x; ds) scale = b.over(scale,x);
            foreach_reverse (j; 2 .. c.length) {
                quotient = b.add(quotient,b.mul(c[j],b.pow(y,cast(int)j-2)));
                c[j-2] = b.add(c[j-2],b.mul(c[j],square));
            }
            rest = b.mul(scale,b.add(c[0],b.mul(c[1],y)));
            auto factor = b.mul(scale,b.negated(quotient));
            if (!rest.known || !factor.known) return fail("squares of roots");
            auto x = original(b.data(factor,n));
            if (!r.need(Bound.least,f.args[1]) || !r.divides(x) || !r.divides(f.args[1])) return false;
            roots ~= [f.args[1],x];
            Sum[] none;
            if (b.numerator(rest,none).zero) return true;
        }
        return fail("a difference that is not zero: " ~ d.toString);
    }
}
private Sum[] different(Sum[] es) {
    Sum[] some;
    foreach (e; es) if (!some.canFind!(x => Sums.same(x,e))) some ~= e;
    return some;
}

/* The numbers in a comparison. */

/// The bounds that `Shape.size` in `PointTerm.lean` has for an expression in
/// variables: the logarithms of the sums of the coefficients above and below,
/// a number that is also below, and the degrees in the variables and in their
/// reciprocals. Some variables can have a common degree.
package struct Size {
    import std.bigint : BigInt;
    private real top = 0, bottom = 0;
    private BigInt den = 1;
    private uint[size_t] up, down; // by twice the place, and one more for a reciprocal
    private size_t many; // of the variables with the first place

    /// No product has two of these variables, or a reciprocal.
    bool linear() const { return up.get(0,0) <= 1 && up.get(1,0) == 0; }
    /// The length of the numbers.
    real bits() const {
        real n = (top < 1 ? 2 : top+1)*(many+1);
        size_t[] places;
        foreach (k, _; up) if (k > 1 && !places.canFind(k/2)) places ~= k/2;
        foreach (p; places) n *= up.get(2*p,0)+up.get(2*p+1,0)+1;
        return n;
    }
    /// Lean can compute with them.
    bool fits() const { return bits < 2.0L^^23 && up.byValue.all!(n => n < 128); }

    private static real log(BigInt n) {
        import std.math : log2;
        if (n == 0) return -real.infinity;
        size_t k;
        while (n >= BigInt(1)<<62) { n >>= 32; k += 32; }
        return log2(cast(real)n.toLong)+k;
    }
    private static Size number(Q q, bool under) {
        auto n = BigInt(magnitude(q).numerator.to!string), d = BigInt(q.denominator.to!string);
        return under && q.integral ? Size(0,0,n) : under ? Size(log(d),log(n)) : Size(log(n),0,d);
    }
    private static uint[size_t] sum(uint[size_t] a, uint[size_t] b) { auto c = a.dup; foreach (i, n; b) c[i] = c.get(i,0)+n; return c; }
    private static uint[size_t] either(uint[size_t] a, uint[size_t] b) { auto c = a.dup; foreach (i, n; b) c[i] = c.get(i,0)|n; return c; }
    private static uint[size_t] times(uint[size_t] a, uint n) { auto c = a.dup; foreach (_, ref m; c) m *= n; return c; }
    private Size plus(Size y) {
        import std.math : log2;
        import std.numeric : gcd;
        BigInt e = 1, f = 1;
        if (den != y.den) { auto g = gcd(den,y.den); e = y.den/g; f = den/g; }
        auto p = top+y.bottom+log(e), q = y.top+bottom+log(f), m = p > q ? p : q;
        return Size(m == -real.infinity ? m : m+log2(2.0L^^(p-m)+2.0L^^(q-m)),bottom+y.bottom,den*e,either(sum(up,y.down),sum(y.up,down)),sum(down,y.down));
    }
    private Size by(Size y) { return Size(top+y.top,bottom+y.bottom,den*y.den,sum(up,y.up),sum(down,y.down)); }
    private Size inverse() { return Size(log(den)+bottom,top,BigInt(1),down,up); }
}
package Size size(Data t, const bool[] first = null) {
    Size of(Data t, bool under) @safe {
        Size x(size_t i, bool other = false) { return of(t.args[i],under != other); }
        switch (t.head) {
            case ".zero": return Size.number(Q(0),false);
            case ".one": return Size.init;
            case ".nat", ".int", ".rat": return Size.number(t.numeral,under);
            case ".atom": auto i = t.index; return Size(0,0,Size.BigInt(1),[(i < first.length && first[i] ? 0 : 2*(i+1))+under: 1]);
            case ".neg": return x(0);
            case ".inv": return x(0,true);
            case ".add", ".sub": auto s = of(t.args[0],false).plus(of(t.args[1],false)); return under ? s.inverse : s;
            case ".mul": return x(0).by(x(1));
            case ".div": return x(0).by(x(1,true));
            case ".pow":
                auto y = x(0);
                auto n = t.args[1].head.to!uint;
                return Size(n*y.top,n*y.bottom,y.den^^n,Size.times(y.up,n),Size.times(y.down,n));
            default: assert(0);
        }
    }
    auto s = of(t,false);
    foreach (x; first) s.many += x;
    return s;
}
unittest {
    // Two reciprocals of a variable over a number are not more than one.
    auto s = size(Data.read("(.add (.div (.atom 1) (.mul (.nat 2) (.atom 0))) (.div .one (.mul (.nat 6) (.atom 0))))"));
    assert(s.top == 2 && s.den == 6 && s.up.length == 2 && s.up[3] == 1 && s.up[4] == 1 && !s.down.length && !s.bottom);
    assert(size(Data.read("(.add (.atom 0) (.atom 1))"),[true,true]).linear && !size(Data.read("(.mul (.atom 0) (.atom 1))"),[true,true]).linear);
    assert(!size(Data.read("(.inv (.atom 0))"),[true]).linear);
}
private Data[] copied(R)(R xs) {
    Data[] all;
    foreach (x; xs) all ~= x;
    return all;
}
