/// Names for the functions in a comparison, as `NamedTerm.lean` reads them. Some
/// functions are variables. The others are given by these: exponential functions
/// by products of a few ones, logarithms by sums, and roots by products.
module qsym.naming;

import qsym.evidence : Reasons, fn, functions, list, nat, one, pow, zero;
import qsym.formalsum : Atom, Part, Power, Sum, Sums;
import qsym.ir : Rational;
import qsym.realdata : Bound, Data;
import std.algorithm : all, canFind, countUntil, map, sort;
import std.array : array, join;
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
// Sums.numerator returns one copy of a factor for each power.
// Count equal factors once by the same key as Sums.same. Preserve first
// occurrences separately so the order of the proof is deterministic.
private struct Factors {
    Sum[] values;
    string[] keys;
    size_t[string] multiplicity;

    this(Sum[] ds) {
        foreach (d; ds) {
            assert(d.known);
            auto key = Sums.key(d.parts);
            if (key !in multiplicity) {
                values ~= d;
                keys ~= key;
            }
            ++multiplicity[key];
        }
    }
}

// The parts above a common denominator of all of them.
private Row[] numerators(Sums a, Sum[] es) {
    Sum[] tops, all;
    Factors[] below;
    size_t[string] greatest;
    string[] keys;
    foreach (e; es) {
        Sum[] ds;
        tops ~= a.numerator(e,ds);
        below ~= Factors(ds);
        foreach (i, k; below[$-1].keys) {
            auto n = below[$-1].multiplicity[k];
            foreach (_; greatest.get(k,0) .. n) {
                all ~= below[$-1].values[i];
                keys ~= k;
            }
            if (n > greatest.get(k,0)) greatest[k] = n;
        }
    }
    Row[] rows;
    foreach (i, t; tops) {
        foreach (j, k; keys) {
            auto n = k in below[i].multiplicity;
            if (n && *n) --*n;
            else t = a.mul(t,all[j]);
        }
        rows ~= row(t);
    }
    return rows;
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
private Sum[] generators(Sums a, Sum[] es) {
    static struct Line { Sum s; Row r; Q at(string k) { return r.get(k,Q(0)); } }
    Line[] rest;
    foreach (i, r; numerators(a,es)) rest ~= Line(es[i],r);
    Sum[] some, found;
    Row[] rows;
    bool divided;
    foreach (x; rest) {
        Q[] c;
        if (!combination(rows,x.r,c)) { some ~= x.s; rows ~= x.r; }
        else if (!c.all!whole) divided = true;
    }
    if (!divided) return some;
    // Row by row, the greatest common divisors.
    string[] keys;
    foreach (x; rest) foreach (k; x.r.keys.sort) if (!keys.canFind(k)) keys ~= k;
    foreach (k; keys) {
        for (;;) {
            ptrdiff_t least = -1;
            size_t n;
            foreach (i, x; rest) if (!x.at(k).zero) {
                ++n;
                if (least < 0 || magnitude(x.at(k)) < magnitude(rest[least].at(k))) least = i;
            }
            if (!n) break;
            if (n == 1) { found ~= rest[least].s; rest = rest[0 .. least] ~ rest[least+1 .. $]; break; }
            auto y = rest[least];
            foreach (i, ref x; rest) if (i != least && !x.at(k).zero) {
                auto q = nearest(x.at(k)/y.at(k));
                x.s = Sums.minus(x.s,Sums.scale(y.s,q));
                foreach (j, f; y.r) x.r[j] = x.r.get(j,Q(0))-q*f;
            }
        }
    }
    return found;
}
private Q magnitude(Q q) { return q < Q(0) ? -q : q; }
// `log x / n` instead of `m·log x / n`, as this is the logarithm of a root of x.
private Sum rooted(Sums a, Sum e) {
    if (e.parts.length != 1 || e.parts[0].exponent.length || e.parts[0].powers.length != 1 || e.parts[0].powers[0].n != 1) return e;
    auto x = a.atoms[e.parts[0].powers[0].atom];
    if (x.kind != Atom.Kind.function_ || x.name != ".log") return e;
    return Sum([Part(e.parts[0].powers,Q(1)/Q(e.parts[0].factor.denominator.to!string))]);
}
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
    private enum Mode { separate, basis, product }
    private Mode mode;
    private Sum singled;
    private Data replacement;
    /// The length of the numbers in the comparison.
    real bits = 0;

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
        foreach (strategy; [Mode.separate,Mode.basis,Mode.product]) if (!found.length) {
            if (strategy == Mode.product && !productRule(s,t)) break;
            r.failure = before;
            mode = strategy;
            all_ = null;
            base = null;
            rules = null;
            state = null;
            found = attempt(Data.of(".sub",s,t));
        }
        return found;
    }
    // When comparing two products, use their exponential factors directly.
    // Their signed exponents may sum to zero even when expressing each
    // in a common basis would require enormous integer powers. Solve for
    // one factor. Its rule is checked by settle just like any other rule.
    private bool productRule(Data s, Data t) {
        Sum[] es;
        Q[] cs;
        void collect(Data x, Q q) {
            switch (x.head) {
                case ".neg": collect(x.args[0],q); break;
                case ".inv": collect(x.args[0],-q); break;
                case ".mul", ".div":
                    collect(x.args[0],q);
                    collect(x.args[1],x.head == ".mul" ? q : -q);
                    break;
                case ".pow": collect(x.args[0],q*Q(x.args[1].head)); break;
                case ".fn":
                    if (x.args[0].head != ".exp") break;
                    auto e = a.read(x.args[1],depth);
                    if (!e.known || e.zero) break;
                    auto j = es.countUntil!(v => Sums.same(v,e));
                    if (j >= 0) cs[j] = cs[j]+q;
                    else { es ~= e; cs ~= q; }
                    break;
                default: break;
            }
        }
        collect(s,Q(1));
        collect(t,Q(-1));
        auto j = cs.countUntil!(q => magnitude(q).one);
        if (j < 0) return false;
        Data above, below;
        Sum total;
        foreach (i, q; cs) if (i != j && !q.zero) {
            auto m = magnitude(q);
            if (m >= Q(Size.degreeLimit)) return false;
            auto b = fn(".exp",data(es[i]));
            if (!m.one) b = pow(b,cast(uint)m.integer);
            if (q*cs[j] < Q(0)) above = above.known ? Data.of(".mul",above,b) : b;
            else below = below.known ? Data.of(".mul",below,b) : b;
            total = Sums.add(total,Sums.scale(es[i],-q*cs[j]));
        }
        if (!Sums.same(total,es[j])) return false;
        singled = es[j];
        if (!above.known) above = one;
        replacement = below.known ? Data.of(".div",above,below) : above;
        return true;
    }
    private string attempt(Data d) {
        Data[] fs;
        functions(d,fs);
        if (!close(fs)) return null;
        foreach (f; fs) if (!visit(f)) return null;
        Data[2][] roots;
        size_t linear;
        if (!settled(d,roots) || !group(balanced(d,roots),linear)) return null;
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
            powers = mode == Mode.basis ? generators(a,es).map!(e => rooted(a,e)).array : different(es);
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
        if (mode != Mode.basis) {
            if (mode == Mode.product && Sums.same(singled,a.read(t.args[1],depth))) return replacement;
            foreach (e; powers) if (Sums.same(e,a.read(t.args[1],depth))) return fn(".exp",data(e));
            assert(0);
        }
        Q[] c;
        auto rows = numerators(a,powers ~ a.read(t.args[1],depth));
        if (!combination(rows[0 .. $-1],rows[$-1],c)) assert(0);
        Data above, below;
        foreach (i, q; c) if (!q.zero) {
            auto m = magnitude(q);
            // Use the exponential itself as a variable when the basis
            // expansion exceeds the degree budget. Check before narrowing.
            if (!m.integral || m >= Q(Size.degreeLimit)) return t;
            auto n = cast(uint)m.integer;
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
    // `tangent`: that of a part of pi.
    private static Data tangent(Data t) {
        if (t.head != ".div" || t.args[0] != fn(".pi",zero)) return Data.init;
        auto root = fn(".sqrt",nat(3)), n = t.args[1];
        return n == nat(3) ? root : n == nat(4) ? one : n == nat(6) ? Data.of(".div",one,root) : Data.init;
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
                if (g == ".atan") {
                    e = tangent(x.head == ".neg" ? x.args[0] : x);
                    if (e.known) { if (x.head == ".neg") e = e.negated; return true; }
                }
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

    /* Powers of roots. */

    // The number below a root, with its degree: `√x`, or `exp (log x / n)`.
    private static uint degree(Data f, out Data x) {
        x = f.args[1];
        if (f.args[0].head == ".sqrt") return 2;
        if (f.args[0].head != ".exp" || x.head != ".div" || x.args[1].head != ".nat" || x.args[0].head != ".fn" || x.args[0].args[0].head != ".log") return 0;
        auto order = x.args[1].numeral;
        if (order > Q(int.max)) return 0;
        auto n = cast(uint)order.integer;
        x = x.args[0].args[1];
        return n;
    }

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

    // Whether the difference is zero, where roots are raised to their degree.
    private bool settle(Data d, out Data[2][] roots) {
        return settled(d,roots) && (size(named(balanced(d,roots))).fits || fail("too large numbers"));
    }
    // `balanced` in `NamedTerm.lean`: a square root is given by the number below it, any other one by itself.
    private static Data balanced(Data d, Data[2][] roots) {
        foreach (x; roots) {
            Data y;
            auto n = x[0].head == ".fn" ? degree(x[0],y) : 0;
            if (n && x[0].args[0].head == ".exp") d = d.plus(x[1].times(Data.of(".sub",pow(x[0],n),y)));
            else d = d.plus(x[1].times(Data.of(".sub",pow(fn(".sqrt",x[0]),2),x[0])));
        }
        return d;
    }
    // Put functions in front of which every product has one at most, and count
    // them, so that the numbers in the comparison are small.
    private bool group(Data d, out size_t n) {
        auto t = named(d), all = size(t), least = all.bits;
        bool[] best;
        foreach (backwards; [false,true]) {
            auto some = new bool[base.length];
            foreach (j; 0 .. base.length) {
                auto i = backwards ? base.length-1-j : j;
                some[i] = true;
                some[i] = size(t,some).linear;
            }
            immutable bits = size(t,some).bits;
            if (bits < least) { least = bits; best = some; }
        }
        bits = least;
        if (!Size.fits(least,all)) return fail("too large numbers");
        if (!best.length) return true;
        Data[] first, rest;
        foreach (i, f; base) if (best[i]) first ~= f; else rest ~= f;
        base = first ~ rest;
        n = first.length;
        return true;
    }
    private bool settled(Data d, out Data[2][] roots) {
        auto b = new Sums;
        Sum[] below;
        if (b.numerator(b.read(named(d),depth+base.length),below).zero) return true;
        Data below_;
        foreach (f; base.dup) if (degree(f,below_)) {
            Data[] gs;
            functions(below_,gs);
            if (!close(gs)) return false;
            foreach (g; gs) if (!visit(g)) return false;
        }
        auto n = depth+base.length;
        Sum[] ds;
        auto top = b.numerator(b.read(named(d),n),ds);
        // By the product of the denominators, as it is.
        Data over(Data x) {
            Data all;
            auto factors = Factors(ds);
            foreach (i, y; factors.values) {
                auto k = factors.multiplicity[factors.keys[i]];
                auto t = b.data(y,n);
                if (k > 1) t = pow(t,cast(uint)k);
                all = all.known ? Data.of(".mul",all,t) : t;
            }
            return all.known ? Data.of(".div",x,all) : x;
        }
        foreach (_; 0 .. 3) foreach (i, f; base) if (auto k = degree(f,below_)) {
            Sum[] c;
            auto v = n-1-i, x = below_;
            if (top.zero) return true;
            if (!top.known || !b.polynomial(top,v,c)) return fail("powers of roots");
            if (c.length <= k) continue;
            auto power = b.read(named(x),n), quotient = Sum.init, y = b.variable(v);
            foreach_reverse (j; k .. c.length) if (!c[j].zero) {
                quotient = b.add(quotient,b.mul(c[j],b.pow(y,cast(int)(j-k))));
                c[j-k] = b.add(c[j-k],b.mul(c[j],power));
            }
            if (!quotient.known) return fail("powers of roots");
            auto square = f.args[0].head == ".sqrt";
            auto z = original(over(b.data(b.negated(quotient),n)));
            if (!r.need(square ? Bound.least : Bound.above,x) || !r.divides(z) || !r.divides(x)) return false;
            roots ~= [square ? x : f,z];
            auto left = Sum.init;
            foreach (j; 0 .. k) if (!c[j].zero)
                left = b.add(left,b.mul(c[j],b.pow(y,cast(int)j)));
            Sum[] more;
            top = b.numerator(left,more);
            ds ~= more;
        }
        if (top.zero) return true;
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
    bool fits() const { return fits(bits,this); }
    enum degreeLimit = 128;
    /// The same with fewer bits, as some variables have a common degree.
    static bool fits(real bits, const Size x) { return bits < 2.0L^^23 && x.up.byValue.all!(n => n < degreeLimit); }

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

unittest {
    auto a = new Sums;
    auto x = a.variable(0), y = a.variable(1);
    // The common denominator uses each maximum, even when it is
    // reached in a later term or several denominators coincide.
    auto xs = a.pow(x,-5), ys = a.pow(y,-3);
    auto rs = numerators(a,[a.mul(xs,a.inverse(y)),a.mul(a.pow(x,-2),ys),xs,xs,a.number(1)]);
    assert(rs[0] == row(a.pow(y,2)));
    assert(rs[1] == row(a.pow(x,3)));
    assert(rs[2] == row(a.pow(y,3)) && rs[3] == rs[2]);
    assert(rs[4] == row(a.mul(a.pow(x,5),a.pow(y,3))));
    assert(Sums.same(a.pow(x,97),a.mul(a.pow(x,96),x)));
    assert(Sums.same(a.pow(x,0),a.number(1)));
}

unittest {
    // Expanding these in a common basis would require a power that
    // cannot be represented as a machine integer. Keep products small
    // even when a factor occurs repeatedly or in a denominator.
    auto x = Data.read("(.nat 123456789012345678901234567890)");
    auto large = fn(".exp",x), small = fn(".exp",one);
    auto added = fn(".exp",Data.of(".add",x,nat(2)));
    auto product = Data.of(".mul",large,pow(small,2));
    auto r = new Reasons(new Sums,null,null);
    assert(r.same(product,added).length);
    assert(r.same(Data.of(".div",added,large),pow(small,2)).length);
    assert(!r.same(product,large).length);
}
