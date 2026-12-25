/// Results that are not lines in a draw. The range of the draw is cut where the
/// result turns or jumps, and on every part of it the draw is an expression in
/// the result. The certificate is for all values of the other draws, and Lean
/// checks it with `Distribution.Cells.Turn.image`.
module qsym.turning;

import qsym.branches : Branch, Branches, infinite;
import qsym.cellintegral : Choices;
import qsym.celltree : Writer, diff, poles, up;
import qsym.cellproof : mask, mul, sloped;
import qsym.drawdata : Definitions;
import qsym.evidence : End, Range, Reasons, Stated, sample, zero;
import qsym.formalsum : Atom, Part, Power, Sum, Sums;
import qsym.ir : Rational;
import qsym.primitive : Primitive;
import qsym.realdata : Bound, Data;
import std.algorithm : canFind, map, sort;
import std.array : join;
import std.conv : text;
import std.math : abs, isNaN;

@safe:

private alias Q = Rational;

/// The density of the result, as a sum of functions of it and the other draws.
/// The result is the first variable.
package struct Turned {
    string term; // `Turn`
    Data[] parts;
}

package struct Turning {
    Sums a;
    Data w, r;  // the weights and the result over the draw, behind which the others stand
    size_t n;   // of the others
    Definitions definitions;
    string failure;

    private Sum open;        // an expression in the others whose sign is needed
    private Reasons others;  // what is known of them
    private Branches inverses;
    private uint fuel = 24;

    private bool fail(string s) { if (!failure.length) failure = s; return false; }

    bool of(out Turned t) {
        scope(exit) a.at = null;
        return build(null,t);
    }

    private bool build(Stated[] facts, out Turned t) {
        if (!fuel) return fail("too many cases");
        --fuel;
        open = Sum.none;
        others = new Reasons(a,new Range[n],facts);
        inverses = new Branches(a,n,&sign);
        auto found = parts(facts,t);
        if (found) return true;
        if (!open.known) return false;
        // Both signs, one after the other.
        auto e = a.data(open,n);
        if (!sloped(n,e,a.known)) return fail("the sign of " ~ e.toString);
        failure = null;
        Turned x, y;
        auto above = Stated(Bound.above,e) ~ facts, below = Stated(Bound.above,e.negated) ~ facts;
        if (!build(above,x) || !build(below,y)) return false;
        t.term = "(.sign " ~ e.toString ~ " " ~ x.term ~ " " ~ y.term ~ ")";
        foreach (p; x.parts) t.parts ~= mask(Data.of(".lt",zero,up(e)),p);
        foreach (p; y.parts) t.parts ~= mask(Data.of(".lt",up(e),zero),p);
        return true;
    }

    // The sign of an expression in the others for all values that are considered.
    private int sign(Sum c) {
        Q q;
        if (c.number(q)) return q > Q(0) ? 1 : q < Q(0) ? -1 : 0;
        if (auto k = known(c)) return k;
        if (!open.known) open = decisive(c);
        return 0;
    }
    private int known(Sum c) {
        auto k = a.sign(c);
        return k && others.tries(Bound.above,a.data(k > 0 ? c : a.negated(c),n)) ? k : 0;
    }
    // A factor whose sign is not known, if the parts of the sum do not have different signs.
    private Sum decisive(Sum c) {
        auto k = a.sign(c);
        foreach (p; c.parts) if (a.sign(Sum([p])) != k) return c;
        foreach (p; c.parts) foreach (f; p.powers) {
            auto y = Sum([Part([Power(f.atom,1)],Q(1))]);
            if (known(y)) continue;
            auto t = a.atoms[f.atom];
            return t.kind == Atom.Kind.function_ && t.name == ".sqrt" ? decisive(t.argument) : y;
        }
        return c;
    }

    /* The certificate. */

    private End end(Sum s) { return End(false,s,a.value(s)); }
    private static bool between(End e, Branch b) { return e.value > b.lo.value+1e-12L*(1+abs(e.value)) && e.value < b.hi.value-1e-12L*(1+abs(e.value)); }
    private static real between(End lo, End hi, real x = 0.4142L) {
        if (!lo.infinite && !hi.infinite) return lo.value+x*(hi.value-lo.value);
        auto y = 2*(x-0.2L)/(1.02L-x);
        return lo.infinite && hi.infinite ? y : lo.infinite ? hi.value-y-0.3L : lo.value+y+0.3L;
    }
    private static string shown(Data t) { return t.known ? "(some " ~ t.toString ~ ")" : "none"; }

    // The parts of the whole line. Absolute values are different expressions on both sides of zero.
    private bool regions(real[] at, out Branch[] all) {
        // What the result needs of the other draws.
        a.at = at ~ between(infinite(-1),infinite(1));
        if (!settled(r)) return fail("a sign in the result");
        a.at = at.dup;
        auto forms = new Choices(a,Data.of(".term",Data(".one")),r,n+1);
        if (!forms.cells.length) return fail("the forms of the result: " ~ forms.trouble);
        foreach (c; forms.cells) {
            a.at = at ~ c.at;
            Branch[] bs;
            auto s = a.read(r,n+1);
            // The weights have to be zero where there is no inverse.
            if (!s.known || !inverses.of(s,bs)) {
                if (open.known) return false;
                bs = [Branch(c.range.lo,c.range.hi,infinite(-1),infinite(1),true,true)];
            }
            foreach (b; bs) {
                foreach (lower; [true,false]) {
                    auto e = lower ? c.range.lo : c.range.hi;
                    if (e.infinite || !between(e,b)) continue;
                    auto p = split(b,e);
                    b = p[lower];
                }
                if (b.hi.value > c.range.lo.value && b.lo.value < c.range.hi.value) all ~= b;
            }
        }
        return true;
    }
    // The signs of what is divided by, and of what is in a root, a logarithm or an absolute value, if it does not depend on the draw.
    private bool settled(Data t) {
        foreach (x; t.args) if (!settled(x)) return false;
        Data x;
        if (t.head == ".div") x = t.args[1];
        if (t.head == ".inv") x = t.args[0];
        if (t.head == ".fn" && [".abs",".log",".sqrt"].canFind(t.args[0].head)) x = t.args[1];
        if (!x.known || !x.reads((i) => i != 0)) return true;
        auto s = a.read(x,n+1);
        return s.zero || sign(s);
    }
    // The parts on both sides of a value of the draw.
    private Branch[2] split(Branch b, End e) {
        auto p = b, q = b;
        p.hi = q.lo = e;
        if (!b.flat) {
            auto m = end(a.put(b.form,n,e.at));
            if (b.rising) p.to = q.from = m; else p.from = q.to = m;
        }
        return [p,q];
    }

    private bool parts(Stated[] facts, out Turned t) {
        // Where the weights are zero, or where one of their conditions changes,
        // for values of the others at which there are weights.
        real[] at;
        Choices choices;
        bool dead = true;
        for (uint t_; dead && sample(a,n,facts,t_);) {
            at = a.at.dup;
            choices = new Choices(a,w,Data.init,n+1);
            if (!choices.cells.length && !n) return fail("the weights: " ~ choices.trouble);
            foreach (c; choices.cells) if (!c.dead) dead = false;
            if (!n) break;
        }
        if (choices is null) return fail(text("no values of the other draws with ",facts));
        Branch[] bs;
        a.at = at ~ between(infinite(-1),infinite(1));
        if (dead) bs = [Branch(infinite(-1),infinite(1),infinite(-1),infinite(1),true,true)];
        else if (!regions(at,bs)) return false;
        bs.sort!((x,y) => x.lo.value < y.lo.value);
        End[] cuts;
        Q q;
        foreach (c; choices.cells) if (!c.range.lo.infinite && (!n || c.range.lo.at.number(q))) cuts ~= c.range.lo;
        Branch[] all;
        foreach (b; bs) {
            foreach (e; cuts) if (between(e,b)) {
                if ((!b.lo.infinite && !fixed(b.lo)) || (!b.hi.infinite && !fixed(b.hi))) continue;
                a.at = at ~ between(b.lo,b.hi);
                auto p = split(b,e);
                all ~= p[0];
                b = p[1];
            }
            all ~= b;
        }
        string[] texts;
        foreach (i, b; all) {
            auto y = between(b.lo,b.hi);
            auto zero_ = dead;
            foreach (c; choices.cells) if (y > c.range.lo.value-1e-12L && y < c.range.hi.value+1e-12L && c.dead) zero_ = true;
            string s;
            if (zero_ && vanishes(facts,at,b,s)) { texts ~= s; continue; }
            Data d;
            if (b.flat && level(at,b,y,s,d)) { texts ~= s; t.parts ~= d; continue; }
            if (b.flat) {
                // Perhaps there are different reasons for different values of the others.
                a.at = at ~ y;
                if (zero_ && !open.known) undecided(w);
                return fail("no inverse: " ~ inverses.failure);
            }
            if (!part(at,b,y,s,d)) return false;
            texts ~= s;
            t.parts ~= d;
        }
        // The ends are in order.
        a.at = at.dup;
        foreach (i; 1 .. all.length) if (i+1 < all.length && !all[i].hi.infinite)
            if (!others.need(Bound.least,a.data(all[i].hi.at,n).minus(a.data(all[i].lo.at,n)))) return fail("the order of the ends");
        t.term = texts[$-1];
        foreach_reverse (i; 0 .. texts.length-1) t.term = "(.cut " ~ a.data(all[i].hi.at,n).toString ~ " " ~ texts[i] ~ " " ~ t.term ~ ")";
        if (others.notes.length) t.term = "(.note " ~ others.shown ~ " " ~ t.term ~ ")";
        return true;
    }
    private static bool fixed(End e) { Q q; return e.at.number(q); }

    private Stated[] within(Data lo, Data hi) {
        Stated[] all;
        auto x = Data.atom(0);
        if (lo.known) all ~= Stated(Bound.above,x.minus(up(lo)));
        if (hi.known) all ~= Stated(Bound.above,up(hi).minus(x));
        return all;
    }
    private Reasons inside(Range r) {
        auto hs = within(data(r.lo),data(r.hi));
        foreach (h; others.hs) hs ~= Stated(h.bound,up(h.t));
        return new Reasons(a,new Range[n] ~ r,hs);
    }
    private Data data(End e) { return e.infinite ? Data.init : a.data(e.at,n); }

    // A condition on the other draws that does not hold at the sample and that can hold for others, or also the other way around.
    private void undecided(Data t, bool both = false) {
        if (open.known) return;
        if (t.head != ".le" && t.head != ".lt") { foreach (x; t.args) undecided(x,both); return; }
        if (!t.reads((i) => i != 0)) return;
        auto s = a.minus(a.read(t.args[1],n+1),a.read(t.args[0],n+1));
        Q q;
        if (s.known && !s.number(q) && (both || a.sign(s) < 0) && !known(s)) open = s;
    }
    // The weights are zero in a range. Which condition fails everywhere is not known: a reason is one that fails at the sample.
    private bool vanishes(Stated[] facts, real[] at, Branch b, out string s) {
        uint t;
        foreach (_; 0 .. n ? 12 : 1) {
            foreach (x; [0.4142L,0.9L,0.07L]) {
                a.at = at;
                foreach (e; [&b.lo,&b.hi]) if (!e.infinite) e.value = a.value(e.at);
                a.at = at ~ between(b.lo,b.hi,x);
                auto m = inside(Range(b.lo,b.hi));
                auto z = new Writer(a,w,n+1,definitions);
                string way;
                auto value = z.along(m,w,way);
                if (value.head != ".zero" || z.failure.length || m.failure.length) continue;
                s = "(.void " ~ m.shown ~ " " ~ way ~ ")";
                return true;
            }
            if (!sample(a,n,facts,t)) return false;
            at = a.at.dup;
        }
        return false;
    }
    // The weight is a multiple of the slope of the result, for which no inverse is needed.
    private bool level(real[] at, Branch b, real y, out string s, out Data d) {
        a.at = at ~ y;
        auto m = inside(Range(b.lo,b.hi)), old = [others.failure,open.known ? "open" : null];
        auto t = new Writer(a,w,n+1,definitions);
        string way;
        auto weight = t.along(m,w,way);
        if (t.failure.length || m.failure.length) { undecided(w,true); return false; }
        auto slope = a.read(diff(r),n+1), k = slope.known ? a.sign(slope) : 0;
        if (!k) return false;
        if (k < 0) slope = a.negated(slope);
        auto q = a.cancelled(a.over(a.read(weight,n+1),slope));
        if (!q.known || a.has(q,n)) return false;
        auto e = a.data(slope,n+1,true), f = a.data(q,n);
        m.need(Bound.above,e);
        foreach (p; poles(r)) m.need(Bound.apart,p);
        auto first = m.same(weight,up(f).times(e)), second = m.same(diff(r),k > 0 ? e : e.negated);
        // Where the result begins and ends.
        a.at = at.dup;
        others.need(Bound.least,f);
        if (!b.lo.infinite && !b.hi.infinite) others.need(Bound.above,data(b.hi).minus(data(b.lo)));
        Writer.Pole[] left, right;
        auto lo = t.atEnd(others,m,y,r,b.lo,left), hi = t.atEnd(others,m,y,r,b.hi,right);
        if (t.failure.length || m.failure.length || others.failure.length) return false;
        if (k < 0) { auto x = lo; lo = hi; hi = x; }
        auto u = a.read(lo,n), v = a.read(hi,n);
        if (!u.known || !v.known) return false;
        auto from = a.data(u,n), to = a.data(v,n);
        auto third = others.same(lo,from), fourth = others.same(hi,to);
        if (others.failure.length) return false;
        s = "(.level " ~ m.shown ~ " " ~ from.toString ~ " " ~ to.toString ~ " " ~ f.toString ~ " " ~ e.toString ~ " " ~ (k > 0 ? "true" : "false") ~ " " ~ way ~ " " ~
            first ~ " " ~ second ~ " " ~ third ~ " " ~ fourth ~ text(" [",left.map!(z => z.toString).join(", "),"] [",right.map!(z => z.toString).join(", "),"])");
        auto x = Data.atom(0);
        d = mask(Data.of(".and",Data.of(".lt",up(from),x),Data.of(".lt",x,up(to))),Data.of(".term",up(f)));
        return true;
    }
    private static Data placed(Data t, Data g) { return t.put((i) => i ? Data.atom(i) : g); }

    private bool part(real[] at, Branch b, real y, out string s, out Data d) {
        // The draw in its range.
        a.at = at ~ y;
        auto m = inside(Range(b.lo,b.hi));
        auto z = a.value(a.read(r,n+1));
        auto from = data(b.from), to = data(b.to), lo = data(b.lo), hi = data(b.hi);
        if (from.known) m.need(Bound.above,r.minus(up(from)));
        if (to.known) m.need(Bound.above,up(to).minus(r));
        auto weight = w;
        auto way = "none";
        if (!n) {
            string x;
            auto t = new Writer(a,w,1,definitions);
            weight = Data.of(".term",t.along(m,w,x));
            if (t.failure.length) return fail(t.failure);
            way = "(some " ~ x ~ ")";
        }
        // The result between the ends.
        a.at = at ~ z;
        auto g = inverses.back(b,a.variable(n));
        if (!g.known) return fail("the inverse function");
        auto inverse_ = a.data(g,n+1);
        auto slope = (new Primitive(a,n)).slope(g);
        if (!slope.known || a.sign(slope) != (b.rising ? 1 : -1)) return fail("the derivative of the inverse function");
        auto e = a.data(b.rising ? slope : a.negated(slope),n+1,true);
        auto j = inside(Range(b.from,b.to));
        if (lo.known) j.need(Bound.above,inverse_.minus(up(lo)));
        if (hi.known) j.need(Bound.above,up(hi).minus(inverse_));
        auto second = j.same(placed(r,inverse_),Data.atom(0));
        foreach (p; poles(inverse_)) j.need(Bound.apart,p);
        j.need(Bound.least,e);
        auto third = j.same(diff(inverse_),b.rising ? e : e.negated);
        a.at = at ~ y;
        auto first = m.same(placed(inverse_,r),Data.atom(0));
        if (m.failure.length || j.failure.length) return fail(text(m.failure.length ? "for the draw: " ~ m.failure : "for the result: " ~ j.failure," with ",inverse_));
        s = "(.part " ~ m.shown ~ " " ~ j.shown ~ " " ~ shown(from) ~ " " ~ shown(to) ~ " " ~ inverse_.toString ~ " " ~ e.toString ~ " " ~
            (b.rising ? "true" : "false") ~ " " ~ way ~ " " ~ first ~ " " ~ second ~ " " ~ third ~ ")";
        d = mul(Data.of(".term",e),placed(weight,inverse_));
        auto x = Data.atom(0);
        if (from.known || to.known) {
            Data below, above;
            if (from.known) below = Data.of(".lt",up(from),x);
            if (to.known) above = Data.of(".lt",x,up(to));
            d = mask(!below.known ? above : !above.known ? below : Data.of(".and",below,above),d);
        }
        return true;
    }
}

unittest {
    import std.exception : enforce;
    enum x = "(.atom 0)", y = "(.atom 1)";
    string bell(string t) { return "(.term (.fn .exp (.neg (.pow " ~ t ~ " 2))))"; }
    string unit(string t) { return "(.mask (.and (.le .zero " ~ t ~ ") (.le " ~ t ~ " .one)) (.term .one))"; }
    // The parts of the density, and how many cases there are for the sign of something.
    void check(string w, string r, size_t others, string[] parts, size_t signs = 0, size_t line = __LINE__) {
        import std.algorithm : count, map;
        import std.array : array;
        auto t = Turning(new Sums,Data.read(w),Data.read(r),others,Definitions.init);
        Turned d;
        enforce(t.of(d),text("in line ",line,": ",t.failure));
        auto shown = d.parts.map!(p => p.written(["z","y"])).array;
        enforce(shown == parts && d.term.count("(.sign") == signs,text(shown," with ",d.term.count("(.sign")," signs in line ",line));
    }
    check(bell(x),"(.pow " ~ x ~ " 2)",0,["if 0 < z then (1 / (2 * (Real.sqrt z))) * (Real.exp (-((-(Real.sqrt z)) ^ 2))) else 0",
        "if 0 < z then (1 / (2 * (Real.sqrt z))) * (Real.exp (-((Real.sqrt z) ^ 2))) else 0"]);
    check(unit(x),"(.fn .exp " ~ x ~ ")",0,["if (1 < z) ∧ (z < Real.exp 1) then (1 / z) * 1 else 0"]);
    check(unit(x),"(.fn .abs (.sub " ~ x ~ " (.div .one (.nat 3))))",0,["if (0 < z) ∧ (z < 1 / 3) then 1 * 1 else 0","if (0 < z) ∧ (z < 2 / 3) then 1 * 1 else 0"]);
    // The logarithm is not defined where the weights are zero.
    check(unit(x),"(.fn .log " ~ x ~ ")",0,["if z < 0 then (Real.exp z) * 1 else 0"]);
    // The weight is a multiple of the slope of the result or of its negation.
    check(bell(x),"(.fn .erf " ~ x ~ ")",0,["if (-1 < z) ∧ (z < 1) then (Real.sqrt Real.pi) / 2 else 0"]);
    check(bell("(.mul (.nat 2) " ~ x ~ ")"),"(.fn .erfc (.mul (.nat 2) " ~ x ~ "))",0,["if (0 < z) ∧ (z < 2) then (Real.sqrt Real.pi) / 4 else 0"]);
    check("(.term (.inv (.add .one (.pow " ~ x ~ " 2))))","(.fn .atan " ~ x ~ ")",0,["if (-(Real.pi / 2) < z) ∧ (z < Real.pi / 2) then 1 else 0"]);
    check("(.mul " ~ bell(x) ~ " " ~ bell(y) ~ ")","(.add (.fn .erf " ~ x ~ ") " ~ y ~ ")",1,["if ((-1) + y < z) ∧ (z < 1 + y) then ((Real.sqrt Real.pi) * (Real.exp (-(y ^ 2)))) / 2 else 0"]);
    // With another draw, and without a value for one of the signs.
    check("(.mul " ~ bell(x) ~ " " ~ bell(y) ~ ")","(.add (.pow " ~ x ~ " 2) " ~ y ~ ")",1,[
        "if y < z then (1 / (2 * (Real.sqrt (z - y)))) * ((Real.exp (-((-(Real.sqrt (z - y))) ^ 2))) * (Real.exp (-(y ^ 2)))) else 0",
        "if y < z then (1 / (2 * (Real.sqrt (z - y)))) * ((Real.exp (-((Real.sqrt (z - y)) ^ 2))) * (Real.exp (-(y ^ 2)))) else 0"]);
    check("(.mul " ~ bell(x) ~ " " ~ bell(y) ~ ")","(.mul " ~ x ~ " " ~ y ~ ")",1,[
        "if 0 < y then (1 / y) * ((Real.exp (-((z / y) ^ 2))) * (Real.exp (-(y ^ 2)))) else 0","if y < 0 then (-(1 / y)) * ((Real.exp (-((z / y) ^ 2))) * (Real.exp (-(y ^ 2)))) else 0"],1);
}
