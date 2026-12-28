/// Reasons for signs and equations of real expressions, as Lean checks them in
/// `EvidentTerm.lean`, `PointTerm.lean` and `NamedTerm.lean`. A sign is evident by
/// the operations in an expression and by facts that are written down. For any
/// other one a note gives an expression for the same number whose sign is
/// evident. Two expressions agree if their difference is zero in terms of the
/// functions in them, for which there are rules.
module qsym.evidence;

import qsym.formalsum : Atom, Part, Power, Sum, Sums;
import qsym.naming : Naming, size;
import qsym.ir : Rational;
import qsym.realdata : Bound, Data, Fact, combined, isBessel, isParameter;
import std.algorithm : all, canFind, map, min;
import std.array : join;
import std.conv : text, to;

@safe:

private alias Q = Rational;

package Data fn(string f, Data a) { return Data.of(".fn",Data(f),a); }
package Data nat(uint n) { return Data.of(".nat",Data(text(n))); }
package Data pow(Data a, uint n) { return Data.of(".pow",a,Data(text(n))); }
package enum one = Data(".one"), zero = Data(".zero");
package string list(const Data[] xs) { return "[" ~ xs.map!(x => x.toString).join(", ") ~ "]"; }

/* What is evident. */

package struct Known {
    bool least, apart;
    bool says(Bound g) const { return g == Bound.least ? least : g == Bound.apart ? apart : least && apart; }
    static Known of(Bound g) { return Known(g != Bound.apart,g != Bound.least); }
}

/// Something that is known of an expression.
package struct Stated {
    Bound bound;
    Data t;
    string toString() const { return "(." ~ bound.text ~ ", " ~ t.toString ~ ")"; }
}

private Known stated(const Stated[] hs, Data t, Known k = Known.init) {
    foreach (ref h; hs) {
        if (k.least && k.apart) break;
        auto s = Known.of(h.bound);
        if (h.t == t) k = Known(k.least || s.least,k.apart || s.apart);
        else if (h.t.head == ".neg" && h.t.args[0] == t) k.apart |= s.apart;
    }
    return k;
}
private bool increasing(string f) { return [".exp",".erf",".erfi",".sinh",".tanh",".atan"].canFind(f); }

package Known evidence(const Stated[] hs, Data t) {
    Known x(size_t i) { return evidence(hs,t.args[i]); }
    Known both(Known a, Known b) { return Known(a.least && b.least,a.apart && b.apart); }
    enum full = Known(true,true);
    Known k;
    switch (t.head) {
        case ".zero": return Known(true,false);
        case ".one": return full;
        case ".nat", ".int", ".rat": auto q = t.numeral; return Known(q >= Q(0),!q.zero);
        case ".neg": k = Known(false,x(0).apart); break;
        case ".inv": k = x(0); break;
        case ".add": auto a = x(0), b = x(1); k.least = a.least && b.least; k.apart = k.least && (a.apart || b.apart); break;
        case ".mul", ".div": k = both(x(0),x(1)); break;
        case ".pow": k = x(0); if (t.args[1].head.to!uint%2 == 0) k.least = true; break;
        case ".sub":
            auto a = t.args[0], b = t.args[1];
            if (a.head == ".fn" && b.head == ".fn" && a.args[0] == b.args[0]) {
                auto d = stated(hs,Data.of(".sub",a.args[1],b.args[1])), y = stated(hs,b.args[1]);
                auto f = a.args[0].head;
                if (increasing(f)) k = d;
                else if (f == ".log" && y.says(Bound.above) || f == ".sqrt" && y.least) k = Known(d.least,d.least && d.apart);
            }
            break;
        case ".fn":
            auto a = x(1);
            switch (t.args[0].head) {
                case ".exp", ".cosh", ".erfc", ".pi": k = full; break;
                case ".erf", ".erfi", ".sinh", ".tanh", ".atan": k = a; break;
                case ".sqrt": k = Known(true,a.least && a.apart); break;
                case ".abs": k = Known(true,a.apart); break;
                case ".log": auto d = stated(hs,Data.of(".sub",t.args[1],one)); k = Known(d.least,d.least && d.apart); break;
                case ".expint": k = Known(a.least && a.apart,a.least && a.apart); break;
                default: if (isBessel(t.args[0].head)) k = Known(true,a.least && a.apart); break;
            }
            break;
        default: break;
    }
    return stated(hs,t,k);
}
package bool evident(const Stated[] hs, Data t, Bound g) { return evidence(hs,t).says(g); }

/// `Cond.decided`: 1 or 0, or -1 if this is not evident.
package int decided(const Stated[] hs, Data c) {
    int both(int absorbing) {
        auto x = decided(hs,c.args[0]);
        if (x == absorbing) return x;
        auto y = decided(hs,c.args[1]);
        return y == absorbing || x >= 0 ? y : -1;
    }
    switch (c.head) {
        case ".truth": return c.args[0].head == "true";
        case ".le", ".lt":
            auto strict = c.head == ".lt";
            if (evident(hs,c.args[1].minus(c.args[0]),strict ? Bound.above : Bound.least)) return 1;
            return evident(hs,c.args[0].minus(c.args[1]),strict ? Bound.least : Bound.above) ? 0 : -1;
        case ".not": auto x = decided(hs,c.args[0]); return x < 0 ? x : 1-x;
        case ".and": return both(0);
        case ".or": return both(1);
        default: return -1;
    }
}

/// Around the sample point, a variable is between these numbers.
package struct End {
    bool infinite = true;
    Sum at;
    real value = real.infinity;
}
package struct Range { End lo, hi; }

/// The functions in an expression that are not in the argument of another one.
package void functions(Data t, ref Data[] all) {
    if (t.head == ".fn") { if (!all.canFind(t)) all ~= t; }
    else foreach (x; t.args) functions(x,all);
}
/// What is divided by.
package void denominators(Data t, ref Data[] all) {
    if (t.head == ".fn") return;
    if (t.head == ".inv") all ~= t.args[0];
    if (t.head == ".div") all ~= t.args[1];
    foreach (x; t.args) denominators(x,all);
}

/// Values of the first variables at which these facts hold, one after the other.
package bool sample(Sums a, size_t n, Stated[] facts, ref uint t) {
    enum real[] some = [0.3141L,0.7712L,-0.6180L,1.4142L,-1.7320L,2.2360L,0.1331L,-0.2679L,3.1622L];
    for (; t < 400;) {
        a.at = null;
        auto k = t++;
        foreach (i; 0 .. n) { a.at ~= some[(k+4*i)%$]*(1+0.01L*(i+t/9)); k /= 3; }
        bool good = true;
        foreach (f; facts) {
            auto side = a.sign(a.read(f.t,n));
            if (!side || side < 0 && f.bound != Bound.apart) { good = false; break; }
        }
        if (good) return true;
    }
    return false;
}

/// Facts about the first variables, and the notes that give them.
package final class Reasons {
    Sums a;
    size_t depth;
    Range[] ranges;
    Stated[] hs;
    string[] notes;
    /// Why something was not found.
    string failure;
    /// The length of the numbers in the last comparison.
    real bits = 0;
    package uint fuel = 400;
    private uint nested; // calls of `prove`

    /// The facts say what the ranges are.
    this(Sums a, Range[] ranges, Stated[] hs) {
        this.a = a;
        this.ranges = ranges;
        this.hs = hs;
        // Those on the parameters hold everywhere.
        foreach (f; a.known) if (!hs.canFind(Stated(f.bound,f.t))) this.hs ~= Stated(f.bound,f.t);
        depth = ranges.length;
    }
    string shown() const { return "[" ~ notes.join(", ") ~ "]"; }
    private bool fail(lazy string s) { if (!failure.length) failure = s; return false; }
    private Sum read(Data t) { return a.read(t,depth); }
    private Data data(Sum s) { return a.data(s,depth); }

    /* Signs. */

    /// Make this known.
    bool need(Bound g, Data t) {
        if (evident(hs,t,g)) return true;
        if (!fuel) return fail("too many steps");
        --fuel;
        auto old = failure;
        if (parts(g,t) && evident(hs,t,g)) { failure = old; return true; }
        auto s = read(t);
        auto k = a.sign(s);
        if (g == Bound.least ? k < 0 || !k && !s.zero : !k || k < 0 && g == Bound.above) return fail("the sign of " ~ t.toString);
        Data e;
        if (g == Bound.apart) {
            Q c;
            foreach (h; hs) if (h.bound == g && !e.known && Sums.multiple(s,read(h.t),c)) e = c.one ? h.t : Data.of(".mul",Data.number(c),h.t);
            if (!e.known) {
                if (k < 0) { t = Data.of(".neg",t); s = a.negated(s); }
                g = Bound.above;
            }
        }
        if (!e.known) e = prove(s,g);
        if (!e.known || !given(g,t,e)) return fail("no reason for the sign of " ~ t.toString);
        failure = old; // of ways that were tried before
        return true;
    }
    /// The same for an expression of the same number for which it is evident.
    bool given(Bound g, Data t, Data e) {
        if (!evident(hs,e,g)) return false;
        auto names = same(t,e);
        if (!names.length) return false;
        notes ~= text("(.as .",g," ",t.toString," ",e.toString," ",names,")");
        hs = Stated(g,t) ~ hs;
        return true;
    }
    /// The same, where it is no failure if there is no reason.
    bool tries(Bound g, Data t) {
        auto old = failure, facts = hs, names = notes, steps = fuel;
        fuel = min(fuel,120);
        auto good = need(g,t);
        fuel = steps ? steps-1 : 0;
        if (good) return true;
        failure = old;
        hs = facts;
        notes = names;
        return false;
    }
    /// The length of a range. It can be zero if nothing else is known.
    void ordered(Data t) {
        auto before = a.open.length;
        if (!tries(Bound.above,t) && need(Bound.least,t)) a.open = a.open[0 .. before];
    }
    // By the operations in it.
    private bool parts(Bound g, Data t) {
        int sign(Data x) { return a.sign(read(x)); }
        switch (t.head) {
            case ".neg": return g == Bound.apart && need(g,t.args[0]);
            case ".inv": return (g == Bound.apart || sign(t.args[0]) > 0) && need(g,t.args[0]);
            case ".mul", ".div":
                if (g != Bound.apart && (sign(t.args[0]) <= 0 || sign(t.args[1]) <= 0)) return false;
                return need(g,t.args[0]) && need(g,t.args[1]);
            case ".pow":
                if (t.args[1].head.to!uint%2 == 0) return g == Bound.least || need(Bound.apart,t.args[0]);
                return (g == Bound.apart || sign(t.args[0]) > 0) && need(g,t.args[0]);
            case ".fn":
                auto x = t.args[1];
                switch (t.args[0].head) {
                    case ".sqrt": return g == Bound.least || need(Bound.above,x);
                    case ".abs": return g == Bound.least || need(Bound.apart,x);
                    case ".erf", ".erfi", ".sinh", ".tanh", ".atan": return (g == Bound.apart || sign(x) > 0) && need(g,x);
                    case ".log": return sign(t) > 0 && need(Bound.above,Data.of(".sub",x,one));
                    case ".expint": return need(Bound.above,x);
                    default: return isBessel(t.args[0].head) && (g == Bound.least || need(Bound.above,x));
                }
            default: return false;
        }
    }

    /// An expression for a number whose sign is evident.
    private Data prove(Sum s, Bound g) {
        s = a.shortened(s);
        auto e = proved(s,g);
        if (!e.known && a.parametric(s) && a.sign(s) > 0) {
            Fact[] fs;
            foreach (h; hs) fs ~= Fact.of(h.bound,h.t);
            e = combined(fs,data(s),g);
        }
        if (!e.known && a.parametric(s) && a.sign(s) > 0) a.open ~= s;
        return e;
    }
    private Data proved(Sum s, Bound g) {
        Q q;
        auto none = Data.init;
        if (!s.known || !fuel || nested > 24) return none;
        --fuel;
        ++nested;
        scope(exit) --nested;
        foreach (ref p; s.parts) if (p.factor.words > 8) return none; // Rules follow each other without end.
        if (s.number(q)) return (g == Bound.least ? q >= Q(0) : q > Q(0)) ? Data.number(q) : none;
        if (a.sign(s) <= 0) return none;
        auto t = direct(s,g);
        if (t.known) return t;
        Sum[] below;
        auto n = a.numerator(s,below);
        if (!n.known) return none;
        if (below.length) {
            Data under;
            foreach (x; below) {
                if (a.sign(x) < 0) { x = a.negated(x); n = a.negated(n); }
                auto e = prove(x,Bound.above);
                if (!e.known) return e;
                under = under.known ? Data.of(".mul",under,e) : e;
            }
            auto over = prove(n,g);
            return over.known ? Data.of(".div",over,under) : over;
        }
        if (n.parts.length == 1) return product(n.parts[0],g);
        Data d;
        if (difference(n,g,d) || carried(n,g,d)) return d;
        // A multiple of the distance from an end of a range, and what is left there.
        foreach_reverse (v; 0 .. depth) {
            Sum[] c;
            if (!a.has(n,v) || !a.polynomial(n,v,c) || c.length < 2) continue;
            foreach (upper; [false,true]) {
                auto end = upper ? ranges[v].hi : ranges[v].lo;
                if (end.infinite) continue;
                auto rest = a.put(n,v,end.at), quotient = Sum.init, carry = Sum.init;
                foreach_reverse (j; 1 .. c.length) {
                    carry = a.add(c[j],a.mul(end.at,carry));
                    quotient = a.add(quotient,a.mul(carry,a.pow(a.variable(v),cast(int)j-1)));
                }
                if (upper) quotient = a.negated(quotient);
                if (a.sign(quotient) <= 0 || !rest.zero && a.sign(rest) <= 0) continue;
                auto e = prove(quotient,Bound.above), r = rest.zero ? zero : prove(rest,Bound.least);
                if (!e.known || !r.known) continue;
                auto x = Data.atom(depth-1-v), end_ = data(end.at);
                auto gap = upper ? end_.minus(x) : x.minus(end_);
                if (!need(Bound.above,gap)) continue;
                return gap.times(e).plus(r);
            }
        }
        // The same for a function that is bounded by a fact.
        foreach (h; hs) if (h.bound != Bound.apart) {
            auto f = read(h.t);
            if (!f.known || f.parts.length != 2) continue;
            auto k = f.parts[0].powers.length ? 0 : 1;
            auto x = f.parts[k], c_ = f.parts[1-k];
            if (x.powers.length != 1 || x.powers[0].n != 1 || x.exponent.length || c_.powers.length || c_.exponent.length) continue;
            Sum[] c;
            auto i = x.powers[0].atom;
            if (a.atoms[i].kind == Atom.Kind.variable || !powers(n,i,c) || c.length < 3) continue;
            auto end = Sums.number(Q(0)-c_.factor/x.factor), carry = Sum.init, quotient = Sum.init, rest = c[0];
            foreach_reverse (j; 1 .. c.length) {
                carry = a.add(c[j],a.mul(end,carry));
                quotient = a.add(quotient,a.mul(carry,j > 1 ? Sum([Part([Power(i,cast(int)j-1)],Q(1))]) : Sums.number(1)));
            }
            rest = a.add(rest,a.mul(end,carry));
            auto upper = x.factor < Q(0);
            if (upper) quotient = a.negated(quotient);
            if (!quotient.known || a.sign(quotient) <= 0 || (g == Bound.above || !rest.zero) && a.sign(rest) <= 0) continue;
            auto e = prove(quotient,Bound.least), r = rest.zero ? zero : prove(rest,g);
            if (!e.known || !r.known) continue;
            auto w = (upper ? Q(0)-x.factor : x.factor).inverse;
            return (w.one ? h.t : Data.of(".mul",Data.number(w),h.t)).times(e).plus(r);
        }
        // Between the values at both ends of a range, or above them.
        foreach_reverse (v; 0 .. depth) {
            Sum[] c;
            auto lo = ranges[v].lo, hi = ranges[v].hi;
            if (lo.infinite || hi.infinite || !a.has(n,v) || !a.polynomial(n,v,c) || c.length > 3 || c.length == 3 && a.sign(c[2]) >= 0) continue;
            auto first = a.put(n,v,lo.at), last = a.put(n,v,hi.at);
            if (!first.known || !last.known || !first.zero && a.sign(first) <= 0 || !last.zero && a.sign(last) <= 0 || first.zero && last.zero && c.length < 3) continue;
            auto x = Data.atom(depth-1-v), from = x.minus(data(lo.at)), to = data(hi.at).minus(x), width = data(a.minus(hi.at,lo.at));
            auto e = first.zero ? zero : prove(first,Bound.above), f = last.zero ? zero : prove(last,Bound.above);
            auto h = c.length < 3 ? zero : prove(a.negated(c[2]),Bound.above);
            if (!e.known || !f.known || !h.known || !need(Bound.above,from) || !need(Bound.above,to) || !need(Bound.above,width)) continue;
            return Data.of(".div",to.times(e).plus(from.times(f)),width).plus(from.times(to).times(h));
        }
        // A square and what is left.
        foreach (i; atoms(n)) {
            Sum[] c;
            if (!powers(n,i,c) || c.length != 3 || a.sign(c[2]) <= 0) continue;
            auto h = a.over(c[1],a.scale(c[2],Q(2)));
            auto rest = a.minus(c[0],a.mul(c[2],a.mul(h,h)));
            auto e = prove(c[2],Bound.above), r = rest.zero && g == Bound.least ? zero : prove(rest,g);
            if (!e.known || !r.known) continue;
            return e.times(pow(data(a.add(Sum([Part([Power(i,1)],Q(1))]),h)),2)).plus(r);
        }
        auto fact = partly(n,g);
        if (fact.known) return fact;
        // For w·√r + u, where w and u have different signs, the difference of the squares over that of the numbers.
        Sum w, r, u;
        if (a.root(n,w,r,u) && a.sign(w)*a.sign(u) < 0) {
            auto less = a.sign(w) < 0;
            if (less) { w = a.negated(w); u = a.negated(u); }
            auto top = a.minus(a.mul(a.mul(w,w),r),a.mul(u,u));
            auto e = prove(less ? a.negated(top) : top,g), f = prove(w,Bound.above), h = prove(a.negated(u),Bound.above), x = data(r);
            if (!e.known || !f.known || !h.known || !need(Bound.above,x)) return none;
            return Data.of(".div",e,Data.of(".add",f.times(fn(".sqrt",x)),h));
        }
        // `1 - erf x` is positive.
        foreach (p; n.parts) if (a.sign(Sum([p])) < 0) foreach (j, f; p.powers) {
            auto x = a.atoms[f.atom];
            if (f.n != 1 || x.kind != Atom.Kind.function_ || x.name != ".erf") continue;
            auto k = Sum([Part(p.powers[0 .. j] ~ p.powers[j+1 .. $],p.factor,p.exponent)]), y = x.argument;
            if (a.sign(k) < 0) k = a.negated(k); else y = a.negated(y);
            auto rest = a.minus(a.minus(n,Sum([p])),k);
            if (!rest.known || !rest.zero && a.sign(rest) <= 0) continue;
            auto e = prove(k,Bound.above), left = rest.zero ? zero : prove(rest,Bound.least);
            if (e.known && left.known) return e.times(fn(".erfc",data(y))).plus(left);
        }
        auto away = distances(n,g);
        if (away.known) return away;
        // All parts are positive.
        Data sum;
        foreach (p; n.parts) {
            auto e = a.sign(Sum([p])) > 0 ? product(p,Bound.above) : none;
            if (!e.known) return e;
            sum = sum.known ? Data.of(".add",sum,e) : e;
        }
        return sum;
    }
    // A polynomial in an atom that is between two numbers, or on one side of
    // one, as a sum of products of the distances from these.
    private Data distances(Sum s, Bound g) {
        enum most = 40;
        static struct End { bool known; Q at, unit; Stated h; }
        foreach (i; atoms(s)) {
            Sum[] all;
            if (!powers(s,i,all) || all.length < 3 || all.length > most) continue;
            Q[] c;
            foreach (x; all) { Q q; if (x.zero) c ~= Q(0); else if (x.number(q)) c ~= q; else break; }
            if (c.length != all.length) continue;
            End lo, hi;
            foreach (h; hs) if (h.bound != Bound.apart) {
                auto f = read(h.t);
                if (!f.known || !f.parts.length || f.parts.length > 2) continue;
                auto k = f.parts[0].powers.length ? 0 : 1;
                if (k >= f.parts.length) continue;
                auto x = f.parts[k], rest = f.parts.length > 1 ? f.parts[1-k] : Part.init;
                if (x.powers.length != 1 || x.powers[0].atom != i || x.powers[0].n != 1 || x.exponent.length || rest.powers.length || rest.exponent.length) continue;
                auto at = f.parts.length > 1 ? Q(0)-rest.factor/x.factor : Q(0);
                auto lower = x.factor > Q(0);
                auto old = lower ? lo : hi;
                // Nonnegativity and exclusion of the endpoint can come from separate facts.
                if (h.bound == Bound.least && evident(hs,h.t,Bound.apart)) h.bound = Bound.above;
                if (old.known && (old.at == at ? old.h.bound == Bound.above || h.bound != Bound.above : lower ? at < old.at : at > old.at)) continue;
                (lower ? lo : hi) = End(true,at,lower ? x.factor : Q(0)-x.factor,h);
            }
            if (!lo.known && !hi.known || lo.known && hi.known && lo.at >= hi.at) continue;
            // Polynomials in the first distance, of which the powers of the other one are the rest.
            static Q[] times(Q[] x, Q[] y) {
                auto z = new Q[x.length+y.length-1];
                z[] = Q(0);
                foreach (i, u; x) foreach (j, v; y) z[i+j] = z[i+j]+u*v;
                return z;
            }
            Q[] line, unit = [Q(1)];
            if (lo.known && hi.known) {
                auto width = hi.at-lo.at;
                line = [lo.at/width,hi.at/width];
                unit = [Q(1)/width,Q(1)/width];
            } else line = lo.known ? [lo.at,Q(1)] : [hi.at,Q(-1)];
            Q[] sum = [c[$-1]];
            foreach_reverse (k; 0 .. c.length-1) {
                sum = times(sum,line);
                Q[] rest = [c[k]];
                foreach (_; k+1 .. c.length) rest = times(rest,unit);
                foreach (j, x; rest) sum[j] = sum[j]+x;
            }
            for (;;) {
                bool strict, negative;
                auto n = sum.length-1;
                foreach (j, x; sum) {
                    if (x < Q(0)) negative = true;
                    auto a_ = unit.length > 1 ? j : lo.known ? j : 0, b_ = unit.length > 1 ? n-j : lo.known ? 0 : j;
                    if (x > Q(0) && (!a_ || lo.h.bound == Bound.above) && (!b_ || hi.h.bound == Bound.above)) strict = true;
                }
                if (!negative && (strict || g != Bound.above)) {
                    Data whole;
                    foreach (j, x; sum) if (!x.zero) {
                        auto a_ = unit.length > 1 ? j : lo.known ? j : 0, b_ = unit.length > 1 ? n-j : lo.known ? 0 : j;
                        Data t;
                        void factor(End y, size_t m) {
                            foreach (_; 0 .. m) x = x/y.unit;
                            if (m) { auto p = m == 1 ? y.h.t : pow(y.h.t,cast(uint)m); t = t.known ? Data.of(".mul",t,p) : p; }
                        }
                        factor(lo,a_);
                        factor(hi,b_);
                        if (!t.known) t = Data.number(x); else if (!x.one) t = Data.of(".mul",Data.number(x),t);
                        whole = whole.known ? Data.of(".add",whole,t) : t;
                    }
                    return whole.known ? whole : zero;
                }
                if (unit.length == 1 || sum.length > all.length+8 || sum.length > most) break;
                sum = times(sum,unit);
            }
        }
        return Data.init;
    }
    // A part of the sum is known.
    private Data partly(Sum s, Bound g) {
        foreach (h; hs) if (h.bound != Bound.apart) {
            auto f = read(h.t);
            if (!f.known || f.parts.length < 2) continue;
            foreach (ref p; f.parts) if (p.powers.length || p.exponent.length) {
                foreach (ref m; s.parts) if (Sums.alike(m,p) && ((m.factor > Q(0)) == (p.factor > Q(0)))) {
                    auto c = m.factor/p.factor, rest = a.minus(s,a.scale(f,c));
                    if (!(c > Q(0)) || a.sign(rest) < 0) continue;
                    auto left = g == Bound.above && h.bound == Bound.above ? Bound.least : g;
                    auto r = rest.zero ? zero : simpler(rest,s) ? prove(rest,left) : direct(rest,left);
                    if (rest.zero && g == Bound.above && h.bound == Bound.least || !r.known) continue;
                    return (c.one ? h.t : Data.of(".mul",Data.number(c),h.t)).plus(r);
                }
            }
        }
        return Data.init;
    }
    // The atoms in the parts of a sum, the innermost variables first.
    private size_t[] atoms(Sum s) {
        size_t[] all, others;
        foreach_reverse (v; 0 .. depth) foreach (ref p; s.parts) foreach (f; p.powers)
            if (a.atoms[f.atom].kind == Atom.Kind.variable && a.atoms[f.atom].variable == v && !all.canFind(f.atom)) all ~= f.atom;
        foreach (ref p; s.parts) foreach (f; p.powers) if (a.atoms[f.atom].kind != Atom.Kind.variable && !others.canFind(f.atom)) others ~= f.atom;
        return all ~ others;
    }
    // A polynomial in an atom, which does not occur elsewhere.
    private bool powers(Sum s, size_t i, out Sum[] all) {
        if (a.atoms[i].kind == Atom.Kind.variable) return a.polynomial(s,a.atoms[i].variable,all);
        foreach (ref p; s.parts) {
            int n;
            Power[] rest;
            foreach (f; p.powers) if (f.atom == i) n = f.n; else rest ~= f;
            if (n < 0) return false;
            if (all.length <= n) all.length = n+1;
            all[n] = a.add(all[n],Sum([Part(rest,p.factor,p.exponent)]));
        }
        return true;
    }
    // Fewer variables, or as many and fewer parts.
    private bool simpler(Sum s, Sum t) {
        bool less;
        foreach (v; 0 .. depth) { if (a.has(s,v) && !a.has(t,v)) return false; if (!a.has(s,v) && a.has(t,v)) less = true; }
        return less || s.parts.length < t.parts.length;
    }
    // Evident, or a multiple of something that is known.
    private Data direct(Sum s, Bound g) {
        auto t = data(s);
        if (evident(hs,t,g)) return t;
        foreach (h; hs) if (h.bound == Bound.above || h.bound == g) {
            Q c;
            if (Sums.multiple(s,read(h.t),c) && c > Q(0)) return c.one ? h.t : Data.of(".mul",Data.number(c),h.t);
        }
        // Another factor is one of roots and other numbers.
        if (s.parts.length > 1) foreach (h; hs) if (h.bound == Bound.above || h.bound == g) {
            auto f = read(h.t);
            if (f.parts.length != s.parts.length) continue;
            foreach (p; f.parts) {
                auto q = a.over(Sum([s.parts[0]]),Sum([p]));
                if (!q.known || q.parts.length != 1 || a.sign(q) <= 0 || !Sums.same(a.mul(f,q),s)) continue;
                auto x = prove(q,Bound.above);
                if (x.known) return Data.of(".mul",x,h.t);
            }
        }
        return Data.init;
    }
    private Data product(Part p, Bound g) {
        Data whole;
        void times(Data x) { whole = whole.known ? Data.of(".mul",whole,x) : x; }
        auto c = p.factor;
        foreach (f; p.powers) {
            auto y = Sum([Part([Power(f.atom,1)],Q(1))]);
            if (f.n%2 == 0) {
                auto t = data(y);
                if (!need(Bound.apart,t)) return Data.init;
                times(pow(t,f.n));
                continue;
            }
            auto negative = a.sign(y) < 0;
            if (negative) { y = a.negated(y); c = -c; }
            auto e = atom(f.atom,negative);
            if (!e.known) return e;
            times(f.n == 1 ? e : pow(e,f.n));
        }
        if (!(c > Q(0))) return Data.init;
        if (!c.one || !whole.known) times(Data.number(c));
        if (p.exponent.length) times(fn(".exp",data(Sum(p.exponent))));
        return whole;
    }
    // Of a variable or a function, or of its negation.
    private Data atom(size_t i, bool negative) {
        auto x = a.atoms[i];
        auto t = data(Sum([Part([Power(i,1)],Q(1))]));
        auto itself = negative ? Data.of(".neg",t) : t;
        if (evident(hs,itself,Bound.above)) return itself;
        if (x.kind == Atom.Kind.function_) {
            auto y = t.args[1];
            if (x.name == ".log") {
                // -log y = log(1/y)
                if (negative) { if (!need(Bound.above,y)) return Data.init; y = Data.of(".div",one,y); }
                if (!need(Bound.above,Data.of(".sub",y,one))) return Data.init;
                return fn(".log",y);
            }
            if ([".erf",".erfi",".atan",".sinh",".tanh"].canFind(x.name)) {
                if (negative) y = Data.of(".neg",y);
                return need(Bound.above,y) ? fn(x.name,y) : Data.init;
            }
            if ((x.name == ".sqrt" || x.name == ".expint" || isBessel(x.name)) && !negative) return need(Bound.above,y) ? t : Data.init;
            if (!isParameter(x.name)) return Data.init;
            auto s = Sum([Part([Power(i,1)],Q(negative ? -1 : 1))]);
            auto fact = direct(s,Bound.above);
            return fact.known ? fact : partly(s,Bound.above);
        }
        if (x.kind != Atom.Kind.variable) return Data.init;
        auto v = x.variable;
        auto end = negative ? ranges[v].hi : ranges[v].lo;
        if (end.infinite) return partly(Sum([Part([Power(i,1)],Q(negative ? -1 : 1))]),Bound.above);
        auto e = data(end.at);
        auto gap = negative ? e.minus(t) : t.minus(e), rest = negative ? a.negated(end.at) : end.at;
        auto r = rest.zero ? zero : prove(rest,Bound.least);
        return r.known && evident(hs,gap,Bound.above) ? gap.plus(r) : Data.init;
    }
    // Of two values of an increasing function.
    private bool difference(Sum s, Bound g, out Data e) {
        if (s.parts.length != 2 || !(s.parts[0].factor+s.parts[1].factor).zero) return false;
        auto first = s.parts[0].factor > Q(0) ? 0 : 1;
        Data[2] t;
        foreach (i; 0 .. 2) {
            auto p = s.parts[i ? 1-first : first];
            if (!p.powers.length) t[i] = fn(".exp",data(Sum(p.exponent)));
            else if (p.powers.length == 1 && p.powers[0].n == 1 && !p.exponent.length && a.atoms[p.powers[0].atom].kind == Atom.Kind.function_) t[i] = data(Sum([Part(p.powers,Q(1))]));
            else return false;
        }
        auto f = t[0].args[0].head, x = t[0].args[1], y = t[1].args[1];
        if (t[1].args[0].head != f || !(increasing(f) || f == ".log" || f == ".sqrt")) return false;
        if (!state(g,Data.of(".sub",x,y))) return false;
        if (!increasing(f) && !state(f == ".log" ? Bound.above : Bound.least,y)) return false;
        e = Data.of(".sub",t[0],t[1]);
        auto c = s.parts[first].factor;
        if (!c.one) e = Data.of(".mul",Data.number(c),e);
        return true;
    }

    // A logarithm or an exponential function and the rest of the sum, as two values of the function.
    private Sum[] carrying;
    private bool carried(Sum s, Bound g, out Data e) {
        // The other way leads back to the first one.
        Q q;
        if (carrying.length > 2 || s.parts.length > 4) return false;
        foreach (x; carrying) if (Sums.multiple(s,x,q)) return false;
        carrying ~= s;
        scope(exit) carrying = carrying[0 .. $-1];
        foreach (i, p; s.parts) {
            auto t = p.powers.length == 1 && p.powers[0].n == 1 && !p.exponent.length ? a.atoms[p.powers[0].atom] : Atom.init;
            auto logarithm = t.kind == Atom.Kind.function_ && t.name == ".log";
            if (!logarithm && !p.exponent.length) continue;
            auto rest = Sum(s.parts[0 .. i] ~ s.parts[i+1 .. $]);
            auto less = logarithm ? p.factor < Q(0) : a.sign(Sum([p])) < 0;
            Sum x, y;
            auto k = Q(1);
            if (logarithm) {
                k = less ? -p.factor : p.factor;
                x = t.argument;
                y = a.exp(a.scale(rest,-p.factor.inverse));
            } else {
                // The logarithms of both sides.
                if (less) p.factor = -p.factor; else rest = a.negated(rest);
                if (a.sign(rest) <= 0) continue;
                x = a.log(Sum([p]));
                y = a.log(rest);
            }
            if (!x.known || !y.known) continue;
            auto f = logarithm ? ".log" : ".exp";
            auto u = data(less ? y : x), v = data(less ? x : y);
            auto old = failure;
            if (!state(g,Data.of(".sub",u,v)) || logarithm && !state(Bound.above,v)) { failure = old; continue; }
            e = Data.of(".sub",fn(f,u),fn(f,v));
            if (!k.one) e = Data.of(".mul",Data.number(k),e);
            return true;
        }
        return false;
    }
    // Make this one of the facts.
    private bool state(Bound g, Data t) {
        if (!need(g,t)) return false;
        if (stated(hs,t).says(g)) return true;
        auto names = same(t,t);
        if (!names.length) return false;
        notes ~= text("(.as .",g," ",t.toString," ",t.toString," ",names,")");
        hs = Stated(g,t) ~ hs;
        return true;
    }

    /* Equations. */

    /// The functions for a comparison, as `Option Names`. Nothing if the expressions do not agree.
    string same(Data s, Data t) {
        Sum[] below;
        auto d = a.numerator(a.minus(read(s),read(t)),below);
        if (!d.zero) { fail("not the same: " ~ s.toString ~ " and " ~ t.toString); return null; }
        if (!divides(s) || !divides(t)) return null;
        Data[] fs;
        functions(Data.of(".sub",s,t),fs);
        if (fs.length) {
            auto n = new Naming(this);
            auto names = n.names(s,t);
            bits = n.bits;
            return names;
        }
        auto n = size(Data.of(".sub",s,t));
        bits = n.bits;
        return n.fits ? "none" : stop("too large numbers");
    }
    /// All denominators are known not to be zero.
    package bool divides(Data t) {
        Data[] ds;
        denominators(t,ds);
        return ds.all!(x => need(Bound.apart,x));
    }
    /// A step was not possible.
    package string stop(string s) { fail(s); return null; }
}

unittest {
    import std.exception : enforce;
    // One variable between 0 and 1, and another one above it.
    auto a = new Sums;
    Reasons reasons() {
        a.at = [0.3L,0.7L];
        auto x = a.variable(0);
        auto r = new Reasons(a,[Range(End(false,Sum.init,0),End(false,a.number(1),1)),Range(End(false,x,0.3L))],null);
        foreach (t; ["(.atom 1)","(.sub .one (.atom 1))","(.sub (.atom 0) (.atom 1))"]) r.hs ~= Stated(Bound.above,Data.read(t));
        return r;
    }
    void known(Bound g, string t, bool found = true, size_t line = __LINE__) {
        auto r = reasons;
        enforce(r.need(g,Data.read(t)) == found && (!found || evident(r.hs,Data.read(t),g)),text(t," in line ",line,": ",r.failure));
    }
    known(Bound.above,"(.atom 0)");
    known(Bound.above,"(.add (.atom 0) (.neg (.div (.atom 1) (.nat 2))))");
    known(Bound.apart,"(.sub (.atom 1) (.atom 0))");
    known(Bound.least,"(.sub (.atom 1) (.pow (.atom 1) 2))");
    known(Bound.above,"(.sub .one (.mul (.atom 1) (.atom 1)))");
    known(Bound.apart,"(.fn .log (.atom 1))");
    known(Bound.above,"(.sub (.fn .exp (.atom 0)) (.fn .exp (.atom 1)))");
    known(Bound.above,"(.sub .one (.fn .sqrt (.atom 1)))");
    known(Bound.above,"(.add (.pow (.atom 0) 2) (.add (.atom 0) .one))");
    known(Bound.above,"(.sub (.atom 0) .one)",false);
    // Polynomials between two numbers.
    known(Bound.above,"(.pow (.sub .one (.atom 1)) 3)");
    known(Bound.above,"(.sub (.add (.sub .one (.mul (.nat 3) (.atom 1))) (.mul (.nat 3) (.pow (.atom 1) 2))) (.pow (.atom 1) 3))");
    known(Bound.above,"(.sub .one (.pow (.sub .one (.atom 1)) 7))");
    known(Bound.above,"(.add (.sub (.pow (.atom 1) 2) (.atom 1)) (.rat (26/100)))");
    known(Bound.above,"(.add (.sub (.pow (.atom 1) 2) (.atom 1)) (.rat (24/100)))",false);
    // Numbers as values of a logarithm or an exponential function, and squares of a function.
    known(Bound.above,"(.sub (.fn .exp (.atom 0)) (.add .one (.mul (.nat 0) (.atom 1))))");
    known(Bound.above,"(.sub (.fn .log (.nat 2)) (.fn .log (.add .one (.atom 1))))");
    known(Bound.above,"(.add (.add (.pow (.fn .exp (.atom 0)) 2) (.nat 2)) (.mul (.nat 2) (.fn .exp (.atom 0))))");
    void agree(string s, string t, bool found = true, size_t line = __LINE__) {
        auto r = reasons;
        enforce((r.same(Data.read(s),Data.read(t)).length != 0) == found,text(s," and ",t," in line ",line,": ",r.failure));
    }
    agree("(.div (.sub (.pow (.atom 0) 2) (.pow (.atom 1) 2)) (.sub (.atom 0) (.atom 1)))","(.add (.atom 0) (.atom 1))");
    agree("(.fn .log (.div (.atom 0) (.mul (.nat 4) (.atom 1))))","(.sub (.sub (.fn .log (.atom 0)) (.fn .log (.atom 1))) (.mul (.nat 2) (.fn .log (.nat 2))))");
    agree("(.mul (.fn .exp (.atom 0)) (.fn .exp (.neg (.div (.atom 1) (.nat 2)))))","(.fn .exp (.sub (.atom 0) (.div (.atom 1) (.nat 2))))");
    agree("(.div (.atom 0) (.fn .sqrt (.atom 0)))","(.fn .sqrt (.atom 0))");
    agree("(.div .one (.fn .sqrt (.mul (.nat 2) (.fn .pi .zero))))","(.div (.fn .sqrt (.div (.nat 2) (.fn .pi .zero))) (.nat 2))");
    agree("(.fn .erf (.sub (.atom 0) (.atom 1)))","(.neg (.fn .erf (.sub (.atom 1) (.atom 0))))");
    agree("(.fn .erfc (.neg (.atom 0)))","(.add .one (.fn .erf (.atom 0)))");
    agree("(.fn .abs (.sub (.atom 1) (.atom 0)))","(.sub (.atom 0) (.atom 1))");
    agree("(.fn .exp (.mul (.nat 2) (.fn .log (.atom 0))))","(.pow (.atom 0) 2)");
    agree("(.fn .log (.fn .sqrt (.atom 0)))","(.div (.fn .log (.atom 0)) (.nat 2))");
    agree("(.fn .log (.atom 0))","(.fn .log (.atom 1))",false);
    // Functions that stand alone are a group, and every exponential function is a variable if this is enough.
    void grouped(string s, string t, size_t n, size_t line = __LINE__) {
        import std.string : indexOf;
        auto names = reasons.same(Data.read(s),Data.read(t));
        enforce(names.indexOf(text("], ",n,", [")) >= 0,text(names," in line ",line));
    }
    enum e = "(.fn .exp (.atom 0))", f = "(.fn .exp (.atom 1))", g = "(.fn .erf (.atom 0))";
    grouped("(.add " ~ e ~ " (.add " ~ f ~ " " ~ g ~ "))","(.add " ~ g ~ " (.add " ~ f ~ " " ~ e ~ "))",3);
    grouped("(.add (.mul " ~ e ~ " " ~ g ~ ") " ~ f ~ ")","(.add " ~ f ~ " (.mul " ~ g ~ " " ~ e ~ "))",2);
    grouped("(.mul " ~ e ~ " " ~ f ~ ")","(.fn .exp (.add (.atom 0) (.atom 1)))",0);
}
