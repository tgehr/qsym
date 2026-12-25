/// Integrals over a half-line with a known value, where a function has no
/// antiderivative among the expressions. `DefiniteTerm.lean` checks them.
module qsym.definite;

import qsym.evidence : fn, nat, pow, zero;
import qsym.formalsum : Atom, Part, Power, Sum, Sums;
import qsym.ir : Rational;
import qsym.realdata : Data, bessel;
import std.conv : text;
import std.math : abs;

@safe:

private alias Q = Rational;

/// `c·y^(p·n-1)·exp(-(a·y^p + b/y^p))` for positive `a` and `b`, over all
/// positive `y`. The integral is a Bessel function.
package struct Definite {
    Sum c, a, b;
    uint p;
    int n;

    /// The integral.
    Sum total(Sums s) {
        auto x = s.sqrt(a), y = s.sqrt(b);
        return s.mul(s.scale(c,Q(2)/Q(p)),s.mul(s.pow(s.over(y,x),n),s.function_(bessel(abs(n)),s.scale(s.mul(x,y),Q(2)))));
    }

    /// The parts of a function of the last variable, where all of them are of this form.
    static Definite[] of(Sums s, Sum f, size_t v) {
        Definite[] all;
        next: foreach (ref x; f.parts) {
            Definite d;
            Part front = Part(null,x.factor);
            int k;
            foreach (g; x.powers) {
                if (!s.has(g.atom,v)) front.powers ~= g;
                else if (s.atoms[g.atom].kind == Atom.Kind.variable) k = g.n;
                else return null;
            }
            // The exponent, with powers of the variable from -m on.
            int m;
            foreach (ref y; x.exponent) foreach (g; y.powers) if (s.has(g.atom,v)) {
                if (s.atoms[g.atom].kind != Atom.Kind.variable) return null;
                if (g.n < -m) m = -g.n;
            }
            Sum[] e;
            if (!m || !s.polynomial(s.mul(Sum(x.exponent.dup),s.pow(s.variable(v),m)),v,e) || e.length != 2*m+1) return null;
            foreach (i, y; e) if (i && i != m && i != 2*m && !y.zero) return null;
            d.a = s.negated(e[2*m]);
            d.b = s.negated(e[0]);
            if ((k+1)%m || s.sign(d.a) <= 0 || s.sign(d.b) <= 0) return null;
            d.c = s.mul(Sum([front]),s.exp(e[m]));
            d.p = m;
            d.n = (k+1)/m;
            foreach (ref y; all) if (y.p == d.p && y.n == d.n && Sums.same(y.a,d.a) && Sums.same(y.b,d.b)) { y.c = s.add(y.c,d.c); continue next; }
            all ~= d;
        }
        return all;
    }
}

/// The same with numbers as Lean has them.
package struct Written {
    Data c, a, b;
    uint p;
    int n;

    static Written[] of(Sums s, Definite[] ds, size_t depth) {
        Written[] all;
        foreach (d; ds) all ~= Written(s.data(d.c,depth),s.data(d.a,depth),s.data(d.b,depth),d.p,d.n);
        return all;
    }
    string toString() const { return "(" ~ c.toString ~ ", .bessel " ~ text(p) ~ " " ~ (n < 0 ? text("(",n,")") : text(n)) ~ " " ~ a.toString ~ " " ~ b.toString ~ ")"; }

    /// `Definite.body`
    private Data body_(Data y) {
        static Data up(Data t) { return t.put((i) => Data.atom(i+1)); }
        auto e = fn(".exp",Data.of(".neg",Data.of(".add",Data.of(".mul",up(a),pow(y,p)),Data.of(".div",up(b),pow(y,p)))));
        return n > 0 ? Data.of(".mul",pow(y,p*n-1),e) : Data.of(".div",e,n ? pow(y,p*-n+1) : y);
    }
    /// `Definite.total`
    private Data total() {
        auto x = fn(".sqrt",a), y = fn(".sqrt",b);
        auto k = Data.of(".div",Data.of(".mul",nat(2),fn(bessel(abs(n)),Data.of(".mul",nat(2),Data.of(".mul",x,y)))),nat(p));
        auto r = pow(Data.of(".div",y,x),abs(n));
        return n > 0 ? Data.of(".mul",r,k) : n ? Data.of(".div",k,r) : k;
    }
    /// `bodies` and `totals`
    static Data bodies(Data y, Written[] ds) {
        return ds.length ? ds[0].c.put((i) => Data.atom(i+1)).times(ds[0].body_(y)).plus(bodies(y,ds[1 .. $])) : zero;
    }
    static Data totals(Written[] ds) { return ds.length ? ds[0].c.times(ds[0].total).plus(totals(ds[1 .. $])) : zero; }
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
        foreach (i; -64*12 .. 64*12) { s.at = [x,exp(i*step)]; sum += s.value(f)*exp(i*step)*step; }
        auto total = Sum.init;
        s.at = [x];
        foreach (d; ds) total = s.add(total,d.total(s));
        enforce(abs(s.value(total)-sum) < 1e-12L*sum,text(s.value(total)," for ",sum," of ",w));
        // The same numbers as Lean has them.
        auto data = Written.of(s,ds,1);
        enforce(abs(s.value(s.read(Written.totals(data),1))-sum) < 1e-12L*sum);
        s.at = [x,1.3L];
        enforce(abs(s.value(s.read(Written.bodies(Data.atom(0),data),2))-s.value(f)) < 1e-15L);
    }
    enum x = "(.atom 0)", y = "(.atom 1)";
    check("(.div (.fn .exp (.sub (.neg (.div (.pow " ~ y ~ " 2) (.mul (.nat 2) (.pow " ~ x ~ " 2)))) (.div (.pow " ~ x ~ " 2) (.nat 2)))) " ~ x ~ ")",1);
    check("(.fn .exp (.neg (.add " ~ x ~ " (.div " ~ y ~ " " ~ x ~ "))))",1);
    check("(.mul (.add (.pow " ~ x ~ " 3) " ~ y ~ ") (.fn .exp (.sub .one (.add (.mul (.nat 3) " ~ x ~ ") (.div " ~ y ~ " " ~ x ~ ")))))",2);
    check("(.div (.fn .exp (.neg (.add " ~ x ~ " (.div " ~ y ~ " " ~ x ~ ")))) (.pow " ~ x ~ " 3))",1);
    check("(.fn .exp (.neg (.add (.pow " ~ x ~ " 2) (.div " ~ y ~ " (.pow " ~ x ~ " 2)))))",0);
    check("(.fn .exp (.sub " ~ x ~ " (.div " ~ y ~ " " ~ x ~ ")))",0);
    check("(.fn .exp (.neg " ~ x ~ "))",0);
}
