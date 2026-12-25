/// Integrals over a half-line with a known value, where a function has no
/// antiderivative among the expressions. `DefiniteTerm.lean` checks them.
module qsym.definite;

import qsym.evidence : fn, nat, one, pow, zero;
import qsym.formalsum : Atom, Part, Power, Sum, Sums;
import qsym.ir : Rational;
import qsym.realdata : Data, bessel;
import std.conv : text;
import std.math : abs;

@safe:

private alias Q = Rational;

/// A function of a positive number `y` with a factor `c`, and its integral over
/// all of these numbers. `a` is positive, and `b` as well unless this is a sector.
package struct Definite {
    /// - bessel: `y^(p·n-1)·exp(-(a·y^p + b/y^p))`
    /// - half: the same with one half and `n` in the place of `n`, for 1 or 2 as `p`
    /// - root: `exp(-a·y²)/√(y²+b)`
    /// - chord: `exp(-a·(y²+b·y))/√(y²+b·y)`
    /// - sector: `exp(-a·y²)·erf(b·y)`
    enum Kind { bessel, half, root, chord, sector }
    Kind kind;
    Sum c, a, b;
    uint p;
    int n;

    // `Special.order`
    private uint order() const { return n < 0 ? -n-1 : n; }

    /// What is positive.
    Sum[] positive() { return kind == Kind.sector ? [a] : [a,b]; }

    /// The integral.
    Sum total(Sums s) {
        auto x = s.sqrt(a);
        final switch (kind) {
            case Kind.bessel:
                auto y = s.sqrt(b);
                return s.mul(s.scale(c,Q(2)/Q(p)),s.mul(s.pow(s.over(y,x),n),s.function_(bessel(abs(n)),s.scale(s.mul(x,y),Q(2)))));
            case Kind.half:
                auto y = s.sqrt(b), t = s.scale(s.mul(x,y),Q(2)), all = s.mul(s.over(s.sqrt(s.pi),x),s.mul(s.pow(s.over(y,x),n),s.exp(s.negated(t))));
                Sum before = s.number(1), last = s.add(before,s.inverse(t));
                foreach (m; 0 .. order) {
                    auto next = s.add(before,s.scale(s.over(last,t),Q(2*m+3)));
                    before = last;
                    last = next;
                }
                return s.mul(s.scale(c,Q(1)/Q(p)),s.mul(all,before));
            case Kind.root, Kind.chord:
                auto t = kind == Kind.root ? s.scale(s.mul(a,b),Q(1)/Q(2)) : s.scale(s.mul(a,s.mul(b,b)),Q(1)/Q(8));
                return s.mul(s.scale(c,Q(1)/Q(2)),s.mul(s.exp(t),s.function_(bessel(0),t)));
            case Kind.sector: return s.mul(c,s.over(s.function_(".atan",s.over(b,x)),s.mul(s.sqrt(s.pi),x)));
        }
    }

    /// The parts of a function of the last variable, where all of them are of these forms.
    static Definite[] of(Sums s, Sum f, size_t v) {
        Definite[] all;
        next: foreach (ref x; f.parts) {
            Definite d;
            if (!d.read(s,x,v)) return null;
            foreach (ref y; all) if (y.kind == d.kind && y.p == d.p && y.n == d.n && Sums.same(y.a,d.a) && Sums.same(y.b,d.b)) { y.c = s.add(y.c,d.c); continue next; }
            all ~= d;
        }
        return all;
    }
    private bool read(Sums s, ref Part x, size_t v) {
        Part front = Part(null,x.factor);
        int k;
        Sum[] under, below, phase; // of a root, of a fraction and of an error function
        foreach (g; x.powers) {
            auto t = s.atoms[g.atom];
            if (!s.has(g.atom,v)) front.powers ~= g;
            else if (t.kind == Atom.Kind.variable) k = g.n;
            else if (g.n != 1) return false;
            else if (t.kind == Atom.Kind.inverse) below ~= t.argument;
            else if (t.name == ".sqrt") under ~= t.argument;
            else if (t.name == ".erf") phase ~= t.argument;
            else return false;
        }
        // The exponent, with powers of the variable from -m on.
        int m;
        foreach (ref y; x.exponent) foreach (g; y.powers) if (s.has(g.atom,v)) {
            if (s.atoms[g.atom].kind != Atom.Kind.variable) return false;
            if (g.n < -m) m = -g.n;
        }
        Sum[] e;
        if (!s.polynomial(s.mul(Sum(x.exponent),s.pow(s.variable(v),m)),v,e)) return false;
        if (m) {
            if (below.length || phase.length || under.length > 1 || e.length != 2*m+1) return false;
            foreach (i, y; e) if (i && i != m && i != 2*m && !y.zero) return false;
            a = s.negated(e[2*m]);
            b = s.negated(e[0]);
            c = s.exp(e[m]);
            p = m;
            if (under.length) {
                // The power is k and one half.
                if (m > 1 || !Sums.same(under[0],s.variable(v))) return false;
                kind = Kind.half;
                n = k+1;
            } else if ((k+1)%m == 0) n = (k+1)/m;
            else {
                if (m != 2) return false;
                kind = Kind.half;
                n = k/2;
            }
            c = s.mul(Sum([front]),c);
            return s.sign(a) > 0 && s.sign(b) > 0;
        }
        if (k || e.length != 3) return false;
        a = s.negated(e[2]);
        c = s.mul(Sum([front]),s.exp(e[0]));
        if (s.sign(a) <= 0) return false;
        if (phase.length) {
            Sum[] l;
            if (under.length || below.length || phase.length > 1 || !e[1].zero || !s.polynomial(phase[0],v,l) || l.length != 2 || !l[0].zero) return false;
            kind = Kind.sector;
            b = l[1];
            return true;
        }
        Q q;
        Sum[] w;
        if (under.length != 1 || below.length != 1 || !Sums.multiple(below[0],under[0],q) || !s.polynomial(under[0],v,w) || w.length != 3 || s.sign(w[2]) <= 0) return false;
        // √w/(q·w) for w = w₂·(y²+b), or w₂·(y²+b·y)
        c = s.scale(s.over(c,s.sqrt(w[2])),q.inverse);
        kind = w[0].zero ? Kind.chord : Kind.root;
        b = s.over(w[w[0].zero],w[2]);
        return s.sign(b) > 0 && (kind == Kind.root ? w[1].zero && e[1].zero : s.minus(e[1],s.mul(e[2],b)).zero);
    }

    /// The same with numbers as Lean has them.
    static struct Written {
        Kind kind;
        Data c, a, b;
        uint p;
        int n;

        static Written[] of(Sums s, Definite[] ds, size_t depth) {
            Written[] all;
            foreach (d; ds) all ~= Written(d.kind,s.data(d.c,depth),s.data(d.a,depth),s.data(d.b,depth),d.p,d.n);
            return all;
        }
        string toString() const {
            auto power = kind == Kind.bessel ? text(" ",p) : text(" ",p == 2), orders = kind <= Kind.half ? text(power," ",n < 0 ? text("(",n,")") : text(n)) : "";
            return "(" ~ c.toString ~ ", ." ~ text(kind) ~ orders ~ " " ~ a.toString ~ " " ~ b.toString ~ ")";
        }
        Data[] positive() { return kind == Kind.sector ? [a] : [a,b]; }

        private static Data up(Data t) { return t.put((i) => Data.atom(i+1)); }
        private static Data mul(Data x, Data y) { return Data.of(".mul",x,y); }
        private static Data over(Data x, Data y) { return Data.of(".div",x,y); }
        private static Data add(Data x, Data y) { return Data.of(".add",x,y); }
        private static Data exp(Data x) { return fn(".exp",Data.of(".neg",x)); }
        private static Data sqrt(Data x) { return fn(".sqrt",x); }
        /// `Term.scaled`
        private static Data scaled(Data r, uint p, Data e, int n) { return n > 0 ? mul(pow(r,p*n),e) : n ? over(e,pow(r,p*-n)) : e; }
        /// `Term.factor`
        private static Data factor(Data s, uint m) {
            auto before = one, last = add(one,Data.of(".inv",s));
            foreach (k; 0 .. m) {
                auto next = add(before,mul(over(nat(2*k+3),s),last));
                before = last;
                last = next;
            }
            return before;
        }

        /// `Definite.body`
        private Data body_(Data y) {
            final switch (kind) {
                case Kind.bessel, Kind.half:
                    auto e = scaled(y,p,exp(add(mul(up(a),pow(y,p)),over(up(b),pow(y,p)))),n);
                    return kind == Kind.bessel ? over(e,y) : p == 2 ? e : over(e,sqrt(y));
                case Kind.root: return over(exp(mul(up(a),pow(y,2))),sqrt(add(pow(y,2),up(b))));
                case Kind.chord:
                    auto q = add(pow(y,2),mul(up(b),y));
                    return over(exp(mul(up(a),q)),sqrt(q));
                case Kind.sector: return mul(exp(mul(up(a),pow(y,2))),fn(".erf",mul(up(b),y)));
            }
        }
        /// `Definite.total`
        private Data total() {
            auto x = sqrt(a), y = sqrt(b), root = sqrt(fn(".pi",zero));
            final switch (kind) {
                case Kind.bessel: return scaled(over(y,x),1,over(mul(nat(2),fn(bessel(abs(n)),mul(nat(2),mul(x,y)))),nat(p)),n);
                case Kind.half:
                    auto s = mul(nat(2),mul(x,y));
                    return scaled(over(y,x),1,mul(over(root,mul(nat(p),x)),exp(s)),n).times(factor(s,n < 0 ? -n-1 : n));
                case Kind.root, Kind.chord:
                    auto t = kind == Kind.root ? over(mul(a,b),nat(2)) : over(mul(a,pow(b,2)),nat(8));
                    return over(mul(fn(".exp",t),fn(bessel(0),t)),nat(2));
                case Kind.sector: return over(fn(".atan",over(b,x)),mul(root,x));
            }
        }
        /// `bodies` and `totals`
        static Data bodies(Data y, Written[] ds) { return ds.length ? up(ds[0].c).times(ds[0].body_(y)).plus(bodies(y,ds[1 .. $])) : zero; }
        static Data totals(Written[] ds) { return ds.length ? ds[0].c.times(ds[0].total).plus(totals(ds[1 .. $])) : zero; }
    }
}

unittest {
    import std.exception : enforce;
    import std.math : exp;
    // Of one variable, for a value of another one, by a sum over many points.
    void check(string w, size_t count, real x = 0.7L) {
        auto s = new Sums;
        s.at = [x,1.1L];
        auto f = s.read(Data.read(w),2);
        auto ds = Definite.of(s,f,1);
        enforce(ds.length == count,"no known integral of " ~ w);
        if (!count) return;
        real sum = 0, step = 1.0L/64;
        foreach (i; -64*60 .. 64*12) { s.at = [x,exp(i*step)]; sum += s.value(f)*exp(i*step)*step; }
        auto total = Sum.init;
        s.at = [x];
        foreach (d; ds) total = s.add(total,d.total(s));
        enforce(abs(s.value(total)-sum) < 1e-12L*sum,text(s.value(total)," for ",sum," of ",w));
        // The same numbers as Lean has them.
        auto data = Definite.Written.of(s,ds,1);
        enforce(abs(s.value(s.read(Definite.Written.totals(data),1))-sum) < 1e-12L*sum);
        s.at = [x,1.3L];
        enforce(abs(s.value(s.read(Definite.Written.bodies(Data.atom(0),data),2))-s.value(f)) < 1e-15L);
    }
    enum x = "(.atom 0)", y = "(.atom 1)", x2 = "(.pow " ~ x ~ " 2)";
    check("(.div (.fn .exp (.sub (.neg (.div (.pow " ~ y ~ " 2) (.mul (.nat 2) " ~ x2 ~ "))) (.div " ~ x2 ~ " (.nat 2)))) " ~ x ~ ")",1);
    check("(.fn .exp (.neg (.add " ~ x ~ " (.div " ~ y ~ " " ~ x ~ "))))",1);
    check("(.mul (.add (.pow " ~ x ~ " 3) " ~ y ~ ") (.fn .exp (.sub .one (.add (.mul (.nat 3) " ~ x ~ ") (.div " ~ y ~ " " ~ x ~ ")))))",2);
    check("(.div (.fn .exp (.neg (.add " ~ x ~ " (.div " ~ y ~ " " ~ x ~ ")))) (.pow " ~ x ~ " 3))",1);
    check("(.fn .exp (.neg (.add (.mul (.nat 3) " ~ x2 ~ ") (.div " ~ y ~ " " ~ x2 ~ "))))",1);
    check("(.div (.fn .exp (.neg (.add (.mul (.nat 3) " ~ x2 ~ ") (.div " ~ y ~ " " ~ x2 ~ ")))) " ~ x2 ~ ")",1);
    check("(.div (.fn .exp (.neg (.add (.mul (.nat 3) " ~ x ~ ") (.div " ~ y ~ " " ~ x ~ ")))) (.fn .sqrt (.mul (.nat 2) " ~ x ~ ")))",1);
    check("(.div (.fn .exp (.neg (.add (.mul (.nat 3) " ~ x ~ ") (.div " ~ y ~ " " ~ x ~ ")))) (.mul " ~ x ~ " (.fn .sqrt " ~ x ~ ")))",1);
    foreach (k; ["(.pow " ~ x ~ " 4)","(.inv (.pow " ~ x ~ " 6))"]) check("(.mul " ~ k ~ " (.fn .exp (.neg (.add (.mul (.nat 3) " ~ x2 ~ ") (.div " ~ y ~ " " ~ x2 ~ ")))))",1);
    foreach (k; ["(.mul (.pow " ~ x ~ " 3) (.fn .sqrt " ~ x ~ "))","(.div (.fn .sqrt " ~ x ~ ") (.pow " ~ x ~ " 4))"]) check("(.mul " ~ k ~ " (.fn .exp (.neg (.add (.mul (.nat 3) " ~ x ~ ") (.div " ~ y ~ " " ~ x ~ ")))))",1);
    check("(.div (.fn .exp (.sub " ~ y ~ " " ~ x2 ~ ")) (.fn .sqrt (.add (.mul (.nat 3) " ~ x2 ~ ") " ~ y ~ ")))",1);
    check("(.div (.fn .exp (.sub .one (.add " ~ x2 ~ " (.mul " ~ y ~ " " ~ x ~ ")))) (.fn .sqrt (.add (.mul (.nat 2) " ~ x2 ~ ") (.mul (.mul (.nat 2) " ~ y ~ ") " ~ x ~ "))))",1);
    check("(.mul (.fn .exp (.sub " ~ y ~ " " ~ x2 ~ ")) (.fn .erf (.mul (.nat 3) (.mul " ~ y ~ " " ~ x ~ "))))",1);
    check("(.fn .exp (.sub " ~ x ~ " (.div " ~ y ~ " " ~ x ~ ")))",0);
    check("(.fn .exp (.neg " ~ x ~ "))",0);
    check("(.mul (.fn .exp (.neg " ~ x2 ~ ")) (.fn .erf (.add " ~ y ~ " " ~ x ~ ")))",0);
}
