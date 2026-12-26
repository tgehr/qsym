/// Expressions in one variable as functions with an inverse, on the parts of
/// the line where they have one. An inverse is found step by step: for lines,
/// powers, quotients and the elementary functions.
module qsym.branches;

import qsym.evidence : End;
import qsym.formalsum : Atom, Part, Power, Sum, Sums;
import qsym.ir : Rational;
import qsym.primitive : Primitive;
import std.algorithm : canFind;
import std.conv : text;
import std.math : abs;

@safe:

private alias Q = Rational;

/// A function on an interval between two values.
package struct Branch {
    End lo, hi;   // of the variable
    End from, to; // of the function, the smaller one first
    bool rising;
    bool flat;    // without an inverse
    Sum delegate(Sum) @safe back;
    Sum form;     // the function
}
package End infinite(int side) { End e; e.value = side*real.infinity; return e; }

/// The parts for one variable. The signs of expressions in the others are asked for.
package final class Branches {
    private Sums a;
    private size_t n; // the variable
    private int delegate(Sum) @safe sign;
    string failure;

    this(Sums a, size_t n, int delegate(Sum) @safe sign) { this.a = a; this.n = n; this.sign = sign; }
    private bool fail(string s) { if (!failure.length) failure = s; return false; }
    End end(Sum s) { return End(false,s,a.value(s)); }
    private static Sum delegate(Sum) @safe after(Sum delegate(Sum) @safe f, Sum delegate(Sum) @safe g) { return (Sum z) => f(g(z)); }

    // The parts below and above a value of the function.
    private Branch[] cut(Branch b, Sum v) {
        auto y = end(b.back(v)), m = end(v);
        auto p = b, q = b;
        p.to = m;
        q.from = m;
        if (b.rising) { p.hi = y; q.lo = y; } else { p.lo = y; q.hi = y; }
        return b.rising ? [p,q] : [q,p];
    }
    // Every part is on one side of zero.
    private bool sided(ref Branch[] bs) {
        Branch[] all;
        foreach (b; bs) {
            if (b.flat) { all ~= b; continue; }
            foreach (e; [b.from,b.to]) if (!e.infinite && !e.at.zero && !sign(e.at)) return fail("the sign of an end");
            if (b.from.value < 0 && b.to.value > 0) all ~= cut(b,Sum.init); else all ~= b;
        }
        bs = all;
        return true;
    }
    // Another function behind this one, which has an inverse between the ends.
    private static void then(ref Branch b, End from, End to, bool rising, Sum delegate(Sum) @safe inverse) {
        b.from = rising ? from : to;
        b.to = rising ? to : from;
        b.rising = b.rising == rising;
        b.back = after(b.back,inverse);
    }
    private bool linear(ref Branch[] bs, Sum c, Sum d) {
        auto k = sign(c);
        if (!k) return fail("the sign of a factor");
        End move(End e) { return e.infinite ? infinite(e.value > 0 ? k : -k) : end(a.add(a.mul(c,e.at),d)); }
        foreach (ref b; bs) if (!b.flat) then(b,move(b.from),move(b.to),k > 0,(Sum z) => a.over(a.minus(z,d),c));
        return true;
    }
    private bool power(ref Branch[] bs, int m) {
        if (m == 1) return true;
        uint halves, odd = m;
        for (; odd%2 == 0; odd /= 2) ++halves;
        if (odd > 32) return fail("a root of degree " ~ text(m));
        if (!sided(bs)) return false;
        Sum root(Sum z) {
            foreach (_; 0 .. halves) z = a.sqrt(z);
            return odd == 1 ? z : a.exp(a.scale(a.log(z),Q(1)/Q(odd)));
        }
        End move(End e) { return e.infinite ? infinite(halves || e.value > 0 ? 1 : -1) : end(a.pow(e.at,m)); }
        foreach (ref b; bs) if (!b.flat) {
            auto positive = b.to.value > 0;
            then(b,move(b.from),move(b.to),!halves || positive,positive ? (Sum z) => root(z) :
                (Sum z) => a.negated(root(halves ? z : a.negated(z))));
        }
        return true;
    }
    private bool inverse(ref Branch[] bs) {
        if (!sided(bs)) return false;
        foreach (ref b; bs) if (!b.flat) {
            auto side = b.to.value > 0 ? 1 : -1;
            End move(End e) { return e.infinite ? end(Sum.init) : e.at.zero ? infinite(side) : end(a.inverse(e.at)); }
            then(b,move(b.from),move(b.to),false,(Sum z) => a.inverse(z));
        }
        return true;
    }
    private bool function_(ref Branch[] bs, string f) {
        End image(End e, End low, End high) { return e.infinite ? (e.value > 0 ? high : low) : end(a.function_(f,e.at)); }
        if (f == ".exp") {
            foreach (ref b; bs) if (!b.flat) then(b,image(b.from,end(Sum.init),infinite(1)),image(b.to,end(Sum.init),infinite(1)),true,(Sum z) => a.log(z));
            return true;
        }
        if (![".log",".sqrt",".abs"].canFind(f)) return fail("no inverse of " ~ f);
        if (!sided(bs)) return false;
        foreach (ref b; bs) if (!b.flat) {
            auto positive = b.to.value > 0;
            auto side = (Sum delegate(Sum) @safe g) => positive ? g : (Sum z) => a.negated(g(z));
            End move(End e) {
                if (e.infinite) return infinite(1);
                if (e.at.zero) return f == ".log" ? infinite(-1) : end(Sum.init);
                return end(a.function_(f,positive ? e.at : a.negated(e.at)));
            }
            if (f == ".sqrt" && !positive) { b.flat = true; continue; }
            Sum delegate(Sum) @safe g = (Sum z) => f == ".log" ? a.exp(z) : f == ".sqrt" ? a.mul(z,z) : z;
            then(b,move(b.from),move(b.to),positive,side(g));
        }
        return true;
    }

    // A polynomial in what these parts are for.
    private bool polynomial(ref Branch[] bs, Sum[] c) {
        size_t m = c.length-1;
        bool middle;
        foreach (d; c[1 .. m]) if (!d.zero) middle = true;
        if (!middle) return power(bs,cast(int)m) && linear(bs,c[m],c[0]);
        // A power of a line, and a number.
        auto h = a.over(c[m-1],a.scale(c[m],Q(cast(long)m))), k = c[m];
        foreach_reverse (i; 0 .. m) {
            k = a.scale(a.mul(k,h),Q(cast(long)i+1)/Q(cast(long)(m-i)));
            if (i && i+1 < m && !Sums.same(k,c[i])) return fail("a polynomial of degree " ~ text(m));
        }
        return linear(bs,Sums.number(1),h) && power(bs,cast(int)m) && linear(bs,c[m],a.minus(c[0],k));
    }
    /// The parts of the line on which the sum has an inverse.
    bool of(Sum s, out Branch[] bs) {
        a.signs = null;
        if (!solve(s,bs) || !settled) return false;
        foreach (ref b; bs) b.form = s;
        return true;
    }
    /// The inverse on one of them, with the signs that it is for.
    Sum back(Branch b, Sum z) {
        a.signs = null;
        auto s = b.back(z);
        return s.known && settled ? s : Sum.none;
    }
    // The signs that the last steps have used.
    private bool settled() {
        auto all = a.signs;
        foreach (x; all) if (!a.has(x,n) && !sign(x)) return fail("the sign of an expression");
        return true;
    }
    // (p·t + q)/(r·t + u) for one exponential function t, which is p/r + (q - p·u/r)/(r·t + u).
    private bool quotient(Sum s, out Branch[] bs) {
        Sum[] below;
        auto top = a.numerator(s,below);
        if (!top.known || below.length != 1) return false;
        Sum t;
        foreach (x; below[0].parts) if (a.has(x.exponent,n)) t = Sum(x.exponent);
        if (!t.parts.length) return false;
        // The factor of the function, and the rest.
        bool line(Sum s, out Sum k, out Sum rest) {
            foreach (x; s.parts) {
                auto y = Sum([Part(x.powers,x.factor)]);
                if (a.has(y,n)) return false;
                if (Sums.same(Sum(x.exponent),t)) k = a.add(k,y);
                else if (a.has(x.exponent,n)) return false;
                else rest = a.add(rest,Sum([x]));
            }
            return true;
        }
        Sum p, q, r, u;
        if (!line(top,p,q) || !line(below[0],r,u) || p.zero) return false;
        auto c = a.over(p,r);
        return solve(below[0],bs) && inverse(bs) && linear(bs,a.minus(q,a.mul(c,u)),c);
    }
    // Something over a product that depends on the variable.
    private bool reciprocal(Sum s, out Branch[] bs) {
        Sum[] below, c;
        auto top = a.numerator(s,below);
        if (!top.known || below.length < 2 || a.has(top,n)) return false;
        auto product = Sums.number(1);
        foreach (x; below) product = a.mul(product,x);
        return product.known && a.polynomial(product,n,c) && solve(product,bs) && inverse(bs) && linear(bs,top,Sum.init);
    }
    private bool solve(Sum s, out Branch[] bs) {
        Sum[] c;
        auto base = Branch(infinite(-1),infinite(1),infinite(-1),infinite(1),true,false,(Sum z) => z);
        if (a.polynomial(s,n,c) && c.length > 1) { bs = [base]; return polynomial(bs,c); }
        if (quotient(s,bs) || reciprocal(s,bs)) return true;
        // Several logarithms as one.
        Sum logs, others, above, below;
        Q least;
        foreach (p; s.parts) if (a.has(Sum([p]),n)) logs.parts ~= p; else others.parts ~= p;
        if (logs.parts.length > 1 && a.logarithms(logs,least,above,below))
            return solve(a.over(above,below),bs) && function_(bs,".log") && linear(bs,Sums.number(least),others);
        s = (new Primitive(a,n)).fractions(s);
        if (!s.known) return fail("fractions");
        // One function that depends on the variable, or one exponential function.
        bool exponential, any;
        size_t atom;
        Sum exponent;
        Sum[int] cs;
        // A quotient by a root is an odd power of the root.
        size_t root(size_t i) {
            foreach (ref p; s.parts) foreach (f; p.powers) {
                auto t = a.atoms[f.atom];
                if (t.kind == Atom.Kind.function_ && t.name == ".sqrt" && a.atoms[i].kind == Atom.Kind.inverse && Sums.same(t.argument,a.atoms[i].argument)) return f.atom;
            }
            return i;
        }
        foreach (ref p; s.parts) {
            Part rest = Part(null,p.factor);
            int k;
            Power[] fs;
            foreach (f; p.powers) {
                auto i = root(f.atom);
                if (i != f.atom) f = Power(i,-2*f.n);
                foreach (ref g; fs) if (g.atom == f.atom) { g.n += f.n; f.n = 0; }
                if (f.n) fs ~= f;
            }
            foreach (f; fs) {
                if (!a.has(f.atom,n)) { rest.powers ~= f; continue; }
                if (k || any && (exponential || atom != f.atom)) return fail("more than one function of the variable");
                any = true;
                atom = f.atom;
                k = f.n;
            }
            if (a.has(p.exponent,n)) {
                if (k || any && !(exponential && Sums.same(exponent,Sum(p.exponent)))) return fail("more than one function of the variable");
                any = exponential = true;
                exponent = Sum(p.exponent);
                k = 1;
            } else rest.exponent = p.exponent;
            cs[k] = a.add(k in cs ? cs[k] : Sum.init,Sum([rest]));
        }
        int low, high;
        foreach (k; cs.byKey) { if (k < low) low = k; if (k > high) high = k; }
        if (!any) return fail("no function of the variable");
        if (low && high) return fail("positive and negative powers");
        if (exponential) { if (!solve(exponent,bs) || !function_(bs,".exp")) return false; }
        else {
            auto x = a.atoms[atom];
            if (x.kind == Atom.Kind.variable) bs = [base];
            else if (!solve(x.argument,bs) || !(x.kind == Atom.Kind.inverse ? inverse(bs) : function_(bs,x.name))) return false;
        }
        if (low && !inverse(bs)) return false;
        auto coefficients = new Sum[low ? -low+1 : high+1];
        foreach (k, d; cs) coefficients[abs(k)] = d;
        return polynomial(bs,coefficients);
    }

    /// Where the sum is zero, with the ends of the parts where it is.
    bool roots(Sum s, out End[] all) {
        Branch[] bs;
        if (!of(s,bs)) return false;
        foreach (b; bs) {
            if (b.flat) return fail("no inverse");
            foreach (e; [b.from,b.to]) if (!e.infinite && !e.at.zero && !sign(e.at)) return fail("the sign of an end");
            if (b.from.value < 0 && b.to.value > 0) {
                auto x = back(b,Sum.init);
                if (!x.known) return false;
                all ~= end(x);
            }
            foreach (lower; [true,false]) {
                auto e = lower == b.rising ? b.from : b.to, x = lower ? b.lo : b.hi;
                if (!e.infinite && e.at.zero && !x.infinite) all ~= x;
            }
        }
        return true;
    }
}

unittest {
    import qsym.realdata : Data;
    import std.exception : enforce;
    // Functions of x beside another number y, their parts, and where they are zero.
    void check(string t, size_t parts, real[] roots, real y = 0.7L, size_t line = __LINE__) {
        auto a = new Sums;
        a.at = [y,0.3L];
        Branch[] bs;
        auto all = new Branches(a,1,(Sum s) => a.sign(s));
        auto s = a.read(Data.read(t),2);
        enforce(s.known && all.of(s,bs),text(t,": ",all.failure));
        size_t n;
        foreach (b; bs) {
            if (b.flat) continue;
            ++n;
            auto lo = b.lo.infinite ? b.hi.infinite ? -2.3L : b.hi.value-1.9L : b.lo.value, hi = b.hi.infinite ? lo+3.7L : b.hi.value;
            real before;
            foreach (i; 1 .. 5) {
                a.at = [y,lo+(hi-lo)*i/5];
                auto x = a.at[1], z = a.value(a.read(Data.read(t),2));
                enforce(i == 1 || (z > before) == b.rising,text(t," is not monotone in line ",line));
                enforce(z > b.from.value && z < b.to.value,text(t," is not between its ends in line ",line));
                before = z;
                a.at = [y,z];
                enforce(abs(a.value(all.back(b,a.variable(1)))-x) < 1e-9L,text("wrong inverse of ",t," in line ",line));
            }
        }
        enforce(n == parts,text(n," parts of ",t," in line ",line));
        a.at = [y,0.3L];
        End[] ends;
        enforce(all.roots(s,ends) || !roots.length,text("no zeros of ",t," in line ",line));
        foreach (r; roots) {
            bool found;
            foreach (e; ends) if (abs(e.value-r) < 1e-9L) found = true;
            enforce(found,text("not all zeros of ",t," in line ",line));
        }
    }
    enum x = "(.atom 0)", y = "(.atom 1)";
    check("(.sub (.mul (.nat 3) " ~ x ~ ") " ~ y ~ ")",1,[0.7L/3]);
    check("(.sub (.pow " ~ x ~ " 2) " ~ y ~ ")",2,[-0.836660026534075548L,0.836660026534075548L]);
    check("(.add (.pow " ~ x ~ " 2) " ~ x ~ ")",2,[-1,0]);
    check("(.div " ~ x ~ " (.add " ~ x ~ " " ~ y ~ "))",2,[0]);
    check("(.sub (.fn .exp (.mul " ~ y ~ " " ~ x ~ ")) (.nat 2))",1,[0.990210257942779015L]);
    check("(.sub .one (.div (.nat 2) (.add .one (.fn .exp (.neg " ~ x ~ ")))))",1,[0]);
    check("(.fn .exp (.neg (.pow (.sub " ~ x ~ " " ~ y ~ ") 2)))",2,null);
    check("(.div " ~ y ~ " (.pow " ~ x ~ " 4))",2,null);
    // Odd powers, and a number over a product.
    check("(.sub (.pow " ~ x ~ " 3) " ~ y ~ ")",2,[0.887904001742600689L]);
    check("(.add (.pow (.add " ~ x ~ " .one) 6) " ~ y ~ ")",2,null);
    check("(.inv (.mul " ~ x ~ " (.add " ~ x ~ " .one)))",4,null);
    check("(.sub (.pow (.sub (.mul (.nat 2) " ~ x ~ ") .one) 3) " ~ y ~ ")",2,[0.94395200087130034L]);
}
