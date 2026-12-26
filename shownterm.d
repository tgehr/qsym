/// Real data as expressions of the binding language, for what is shown.
module qsym.shownterm;

import qsym.binding : Bindings, BoundOp, BoundTerm, Scope;
import qsym.formalsum : Sum, Sums;
import qsym.ir : Arena, Builtin, Rational, Sort, Term;
import qsym.realdata : Data, besselIndex, isBessel, isParameter, parameter, parameterIndex;
import qsym.spec : Parameter;
import qsym.text : Syntax;
import std.algorithm : any, count, map;
import std.array : array;
import std.conv : text, to;
import std.range : retro;

@safe:

private alias Q = Rational;

private Data mul(Data x, Data y) { return Data.of(".mul",x,y); }

/// Expressions of the binding language, for what is shown.
package struct Shown {
    Arena a;
    Bindings b;
    /// The parameters of the program, and the names of all variables of the scalar language.
    Term[] parameters;
    const(Parameter)[] variables;
    // Functions that the scalar language does not have are variables, too, with names that show their arguments.
    private Parameter[] special;
    private bool naming;

    /// The variables of the program, the one of a density, and those.
    Syntax syntax() { return Syntax(variables.dup ~ Parameter("@axis@",Sort.real_) ~ special); }
    /// The variable of a density.
    Term axis() { return a.variable(Sort.real_,cast(uint)variables.length); }
    private Term named(string f, Data x) {
        auto before = naming;
        naming = true;
        auto name = (f == ".expint" ? "E1(" : text("besselK(",besselIndex(f),",")) ~ syntax.format(a,b.lower(simple(x,b.empty(),0))) ~ ")";
        naming = before;
        size_t i;
        while (i < special.length && special[i].name != name) ++i;
        if (i == special.length) special ~= Parameter(name,Sort.real_);
        return a.variable(Sort.real_,cast(uint)(variables.length+1+i));
    }

    /// A number.
    string number(Data t) {
        Q q;
        if (rational(t,q)) return q.toString;
        // Without factors that are above and below.
        auto sums = new Sums;
        auto all = sums.read(t,0);
        if (all.known && sums.divides(all)) {
            auto less = sums.cancelled(all);
            if (less.known && !Sums.same(less,all)) t = sums.data(less,0);
            // With parameters, perhaps as one fraction.
            Sum[] below;
            auto top = parameters.length ? sums.numerator(less.known ? less : all,below) : Sum.none;
            if (top.known && below.length) {
                Data under;
                auto c = Q(1);
                foreach (i, d; below) {
                    if (below[0 .. i].any!(x => Sums.same(x,d))) continue;
                    auto n = below.count!(x => Sums.same(x,d)), y = sums.data(d,0);
                    if (n > 1) y = Data.of(".pow",y,Data(n.to!string));
                    y = divisor(y,c);
                    under = under.known ? mul(under,y) : y;
                }
                auto fraction = Data.of(".div",sums.data(Sums.scale(top,c),0),under);
                if (fraction.size < t.size) t = fraction;
            }
        }
        auto s = b.empty(), real_ = a.real_(1);
        if (all.known && !parameters.length && (t.head == ".add" || t.head == ".sub")) {
            // What all parts of a sum have as a factor stands behind it.
            auto rest = sums.divides(all) ? sums.cancelled(all) : all, c = rest.known && rest.parts.length > 1 ? sums.taken(rest) : Sum.none;
            if (c.known && !c.one) {
                q = Sums.content(rest);
                auto x = sums.data(Sums.scale(rest,q.inverse),0), y = sums.data(Sums.scale(c,q),0);
                if (x.size+y.size < t.size) return syntax.format(a,b.lower(b.primitive(a.mul(real_,real_,true),[simple(x,s,0),simple(y,s,0)])));
            }
        }
        if (t.head == ".div") {
            auto c = Q(1);
            auto y = divisor(t.args[1],c);
            t = Data.of(".div",c.one ? t.args[0] : mul(Data.number(c),t.args[0]),y);
        }
        // Both parts of a quotient stay sums.
        auto x = t.head == ".div" && !t.args[1].polynomial.known ? b.primitive(a.mul(real_,real_,true),
            [simple(t.args[0],s,0),b.primitive(a.inv(real_),[simple(t.args[1],s,0)])]) : simple(t,s,0);
        return syntax.format(a,b.lower(x));
    }
    /// A condition on the parameters.
    string condition(Data t) {
        auto x = b.lower(simple(t,b.empty(),0));
        return syntax.format(a,x);
    }
    // A fraction, however it is written.
    private static bool rational(Data x, out Q q) {
        if (!x.closed || x.head[0] != '.' || x.head == ".term" || x.head == ".truth") return false;
        auto p = x.polynomial;
        if (!p.known || p.parts.length > 1 || p.parts.length && p.parts[0].monomial.length) return false;
        q = p.parts.length ? p.parts[0].factor : Q(0);
        return true;
    }

    /// `Term.ask`, `Cond.ask` and `Piece.ask`
    BoundTerm of(Data t, Scope s) {
        auto real_ = a.real_(1), truth = a.boolean(true);
        BoundTerm x(size_t i) { return of(t.args[i],s); }
        BoundTerm number(Q q) { return b.scalar(s,a.real_(q)); }
        BoundTerm sum(BoundTerm p, BoundTerm q) { return b.primitive(a.add(real_,real_,true),[p,q]); }
        BoundTerm product(BoundTerm p, BoundTerm q) { return b.primitive(a.mul(real_,real_,true),[p,q]); }
        BoundTerm inverse(BoundTerm p) { return b.primitive(a.inv(real_),[p]); }
        Q q;
        if (rational(t,q)) return number(q);
        if (t.head == ".mul" || t.head == ".div") {
            // One number in front, and one root of numbers above and below.
            auto c = Q(1);
            BoundTerm[][2] parts;
            Data[2] roots;
            void factors(Data y, bool under) {
                Q r;
                if (y.head == ".mul" || y.head == ".div") { factors(y.args[0],under); factors(y.args[1],under != (y.head == ".div")); }
                else if (rational(y,r)) c = under ? c/r : c*r;
                else if (y.head == ".inv" && y.args[0].form.known) factors(y.args[0],!under);
                else if (y.head == ".fn" && y.args[0].head == ".sqrt" && y.closed) roots[under] = roots[under].known ? mul(roots[under],y.args[1]) : y.args[1];
                else {
                    if (under) { r = Q(1); y = divisor(y,r); c = c*r; }
                    parts[under] ~= of(y,s);
                }
            }
            factors(t,false);
            foreach (i, y; roots) if (y.known) parts[i] = b.primitive(a.call(Builtin.sqrtR,[real_]),[of(y,s)]) ~ parts[i];
            BoundTerm all(BoundTerm[] xs) { auto y = xs[0]; foreach (z; xs[1 .. $]) y = product(y,z); return y; }
            auto above = parts[0];
            if (parts[1].length) above ~= inverse(all(parts[1]));
            return all((c.one && above.length ? null : [number(c)]) ~ above);
        }
        switch (t.head) {
            case ".atom":
                if (!naming) return b.variable(s,cast(uint)t.index);
                assert(!t.index);
                return b.scalar(s,axis);
            case ".neg": return product(number(Q(-1)),x(0));
            case ".inv": return inverse(x(0));
            case ".add": return sum(x(0),x(1));
            case ".sub": return sum(x(0),product(number(Q(-1)),x(1)));
            case ".pow": return b.primitive(a.pow(real_,t.args[1].head.to!uint),[x(0)]);
            case ".fn":
                auto f = t.args[0].head;
                if (f == ".pi") return b.scalar(s,a.call(Builtin.pi,[]));
                if (isParameter(f)) return b.scalar(s,parameters[parameterIndex(f)]);
                if (f == ".expint" || isBessel(f)) return b.scalar(s,named(f,t.args[1]));
                if (f == ".abs") return b.primitive(a.abs(real_),[x(1)]);
                BoundTerm raised(BoundTerm p, BoundTerm q) { return b.primitive(a.call(Builtin.powerR,[real_,real_]),[p,q]); }
                if (f == ".power") return raised(x(1),number(t.args[0].numeral));
                if (f == ".exp") {
                    // Multiples of logarithms are powers.
                    Data rest;
                    BoundTerm[] powers;
                    void split(Data y, bool minus) {
                        if (y.head == ".add" || y.head == ".sub") { split(y.args[0],minus); return split(y.args[1],minus != (y.head == ".sub")); }
                        if (y.head == ".neg") return split(y.args[0],!minus);
                        auto c = Q(minus ? -1 : 1);
                        Data base, others;
                        void factors(Data z, bool under) {
                            Q r;
                            if (z.head == ".mul" || z.head == ".div") { factors(z.args[0],under); factors(z.args[1],under != (z.head == ".div")); }
                            else if (rational(z,r) && !r.zero) c = under ? c/r : c*r;
                            else if (!under && !base.known && z.head == ".fn" && z.args[0].head == ".log") base = z.args[1];
                            else others = under ? Data.of(".div",others.known ? others : Data(".one"),z) : others.known ? mul(others,z) : z;
                        }
                        factors(y,false);
                        Q n;
                        if (base.known && (!others.known || others.closed || rational(base,n) && n > Q(0))) {
                            auto e = others.known ? c.one ? others : mul(Data.number(c),others) : Data.number(c);
                            powers ~= raised(of(base,s),of(e,s));
                            return;
                        }
                        if (minus) y = Data.of(".neg",y);
                        rest = rest.known ? Data.of(".add",rest,y) : y;
                    }
                    split(t.args[1],false);
                    if (powers.length) {
                        auto all = powers[0];
                        foreach (y; powers[1 .. $]) all = product(all,y);
                        return rest.known ? product(all,b.primitive(a.call(Builtin.expR,[real_]),[of(rest,s)])) : all;
                    }
                }
                return b.primitive(a.call(builtin(f),[real_]),[x(1)]);
            case ".truth": return b.scalar(s,a.boolean(t.args[0].head == "true"));
            case ".le": return b.primitive(a.le(real_,real_),[x(0),x(1)]);
            case ".lt": return b.primitive(a.lt(real_,real_),[x(0),x(1)]);
            case ".not": return b.primitive(a.not_(truth),[x(0)]);
            case ".and": return b.primitive(a.and_(truth,truth),[x(0),x(1)]);
            case ".or": return b.primitive(a.or_(truth,truth),[x(0),x(1)]);
            case ".term": return x(0);
            case ".mask": return b.primitive(a.mask(truth,real_),[x(0),x(1)]);
            default: assert(0,"no real expression: " ~ t.head);
        }
    }
    // A polynomial below, or a power of it, with whole coefficients, and without signs that do not matter. The
    // number is for above. A square is completed if this has whole coefficients, too.
    private static Data divisor(Data t, ref Q above) {
        auto n = t.head == ".pow" ? t.args[1].head.to!uint : 1;
        auto p = (t.head == ".pow" ? t.args[0] : t).form;
        static Data place(size_t v) { return v%4 ? Data.of(".fn",Data(parameter(v/4)),Data(".zero")) : Data.atom(v/4); }
        if (!p.known || p.parts.length < 2 || p.parts.length > 12) return t;
        uint degree(size_t i) { uint k; foreach (x; p.parts[i].monomial) k += x.exponent; return k; }
        size_t top;
        foreach (i; 1 .. p.parts.length) if (degree(i) > degree(top)) top = i;
        auto c = Q(0);
        foreach (x; p.parts) c = c.zero ? x.factor < Q(0) ? -x.factor : x.factor : Sums.divisor(c,x.factor < Q(0) ? -x.factor : x.factor);
        bool negative = true;
        foreach (i, x; p.parts) if ((n%2 || degree(i) == degree(top)) && x.factor > Q(0)) negative = false;
        if (negative) c = -c;
        p = p.scaled(c.inverse);
        foreach (_; 0 .. n) above = above/c;
        // From the highest degree to the lowest one.
        Data s;
        void add(Q f, Data x) {
            auto m = f < Q(0) ? -f : f, y = !x.known ? Data.number(m) : m.one ? x : mul(Data.number(m),x);
            s = !s.known ? (f < Q(0) ? Data.of(".neg",y) : y) : Data.of(f < Q(0) ? ".sub" : ".add",s,y);
        }
        Data power(Data x, uint k) { return k == 1 ? x : Data.of(".pow",x,Data(k.to!string)); }
        Q[3] cs = [Q(0),Q(0),Q(0)];
        bool square = degree(top) == 2 && p.parts[top].monomial.length == 1;
        if (square) foreach (x; p.parts) {
            if (x.monomial.length > 1 || x.monomial.length && x.monomial[0].variable != p.parts[top].monomial[0].variable) { square = false; break; }
            cs[x.monomial.length ? x.monomial[0].exponent : 0] = x.factor;
        }
        auto h = square ? cs[1]/(cs[2]*Q(2)) : Q(0);
        if (square && !h.zero && h.integral) {
            auto x = place(p.parts[top].monomial[0].variable);
            add(cs[2],power(Data.of(h < Q(0) ? ".sub" : ".add",x,Data.number(h < Q(0) ? -h : h)),2));
            auto rest = cs[0]-cs[2]*h*h;
            if (!rest.zero) add(rest,Data.init);
        } else foreach_reverse (k; 0 .. degree(top)+1) foreach (i, x; p.parts) if (degree(i) == k) {
            Data m;
            foreach (y; x.monomial) { auto z = power(place(y.variable),y.exponent); m = m.known ? mul(m,z) : z; }
            add(x.factor,m);
        }
        // A power of a sum can be shorter as it is written.
        if (s.size > 3*t.size) { foreach (_; 0 .. n) above = above*c; return t; }
        return n > 1 ? Data.of(".pow",s,Data(n.to!string)) : s;
    }
    /// In the form in which the engine leaves it.
    BoundTerm simple(Data t, Scope s, size_t variables) {
        // The parts of long sums, which are collected.
        if ((t.head == ".add" || t.head == ".sub") && t.toString.length > 2000)
            return b.primitive(a.add(a.real_(1),a.real_(1),true),[simple(t.args[0],s,variables),simple(t.head == ".add" ? t.args[1] : Data.of(".neg",t.args[1]),s,variables)]);
        auto x = of(raised(joined(t)),s);
        foreach (_; 0 .. variables) x = b.lambda(x);
        auto y = b.normalize(x,1024);
        auto z = y.exhausted ? x : y.output;
        foreach (_; 0 .. variables) {
            if (b.node(z).op != BoundOp.lambda) return of(t,s);
            z = b.at(b.node(z).a);
        }
        return b.scalarOnly(z) ? z : of(t,s);
    }
    // A power whose exponent depends on parameters has other powers of the same number in it: `x⁻¹·exp(a·log x)` is `x^(a-1)`.
    private static Data raised(Data t) {
        if (t.head != ".mul" && t.head != ".div") return t.args.length ? Data(t.head,t.args.map!(x => raised(x)).array) : t;
        static struct Factor { Data x; int n; }
        Factor[] all;
        void factors(Data y, int n) {
            switch (y.head) {
                case ".mul", ".div": factors(y.args[0],n); return factors(y.args[1],y.head == ".div" ? -n : n);
                case ".inv": return factors(y.args[0],-n);
                case ".pow": return factors(y.args[0],n*y.args[1].head.to!int);
                default: all ~= Factor(y,n);
            }
        }
        factors(t,1);
        auto changed = false;
        foreach (i, ref f; all) {
            if (f.x.head != ".fn" || f.x.args[0].head != ".exp" || f.n != 1) continue;
            Data[] parts;
            void split(Data y, bool minus) {
                if (y.head == ".add" || y.head == ".sub") { split(y.args[0],minus); return split(y.args[1],minus != (y.head == ".sub")); }
                if (y.head == ".neg") return split(y.args[0],!minus);
                Data e = Data.number(Q(minus ? -1 : 1)), base;
                void visit(Data z) {
                    if (z.head == ".mul") { visit(z.args[0]); visit(z.args[1]); }
                    else if (z.head == ".div") { visit(z.args[0]); e = Data.of(".div",e,z.args[1]); }
                    else if (!base.known && z.head == ".fn" && z.args[0].head == ".log") base = z.args[1];
                    else e = mul(e,z);
                }
                visit(y);
                Q q;
                if (base.known && e.closed && !rational(e,q)) foreach (j, ref g; all) if (j != i && g.n && g.x == base) {
                    e = Data.of(".add",e,Data.number(Q(g.n)));
                    g.n = 0;
                    changed = true;
                    minus = false;
                    y = mul(e,Data.of(".fn",Data(".log"),base));
                }
                parts ~= minus ? Data.of(".neg",y) : y;
            }
            split(f.x.args[1],false);
            auto s = parts[0];
            foreach (y; parts[1 .. $]) s = Data.of(".add",s,y);
            f.x = Data.of(".fn",Data(".exp"),s);
        }
        if (!changed) return Data(t.head,t.args.map!(x => raised(x)).array);
        Data product;
        foreach (f; all) if (f.n) {
            auto y = raised(f.x), n = f.n < 0 ? -f.n : f.n;
            if (n > 1) y = Data.of(".pow",y,Data(n.to!string));
            product = product.known ? Data.of(f.n < 0 ? ".div" : ".mul",product,y) : f.n < 0 ? Data.of(".inv",y) : y;
        }
        return product;
    }
    // Logarithms of numbers are split into those of their factors. Sums of them are one again: `log 2 + log 5` is `log 10`.
    private static Data joined(Data t) {
        if (t.head != ".add" && t.head != ".sub") return t.args.length ? Data(t.head,t.args.map!(x => joined(x)).array) : t;
        // What a sum of logarithms is multiplied by, with the number whose logarithm it is.
        static struct Group { Data factor; Q[] cs, ns; }
        Data[] others;
        Group[] groups;
        void add(Data x, bool minus) {
            if (x.head == ".add" || x.head == ".sub") { add(x.args[0],minus); return add(x.args[1],minus != (x.head == ".sub")); }
            if (x.head == ".neg") return add(x.args[0],!minus);
            auto c = Q(minus ? -1 : 1), n = Q(0);
            Data rest;
            void factors(Data y, bool under) {
                Q r;
                if (y.head == ".mul" || y.head == ".div") { factors(y.args[0],under); factors(y.args[1],under != (y.head == ".div")); return; }
                if (rational(y,r) && !r.zero) { c = under ? c/r : c*r; return; }
                if (!under && n.zero && y.head == ".fn" && y.args[0].head == ".log" && rational(y.args[1],r) && r > Q(0)) { n = r; return; }
                y = joined(y);
                rest = under ? Data.of(".div",rest.known ? rest : Data(".one"),y) : rest.known ? mul(rest,y) : y;
            }
            factors(x,false);
            if (n.zero) { others ~= minus ? Data.of(".neg",joined(x)) : joined(x); return; }
            foreach (ref g; groups) if (g.factor == rest) { g.cs ~= c; g.ns ~= n; return; }
            groups ~= Group(rest,[c],[n]);
        }
        add(t,false);
        foreach (g; groups) {
            // The factor is the greatest number of which all are multiples.
            auto c = g.cs[0] < Q(0) ? -g.cs[0] : g.cs[0], n = Q(1);
            foreach (x; g.cs[1 .. $]) c = Sums.divisor(c,x < Q(0) ? -x : x);
            foreach (i, x; g.cs) {
                auto k = x/c;
                auto few = k <= Q(64) && k >= Q(-64) && n.words < 3;
                if (!few) { n = Q(0); break; }
                foreach (_; 0 .. (k < Q(0) ? -k : k).toString.to!uint) n = k < Q(0) ? n/g.ns[i] : n*g.ns[i];
            }
            if (g.cs.length == 1 || n.zero || n.words > 2) foreach (i, x; g.cs) others ~= times(x,g.factor,g.ns[i]);
            else if (!n.one) others ~= n < Q(1) ? times(-c,g.factor,n.inverse) : times(c,g.factor,n);
        }
        if (!others.length) return Data(".zero");
        auto s = others[0];
        foreach (x; others[1 .. $]) s = Data.of(".add",s,x);
        return s;
    }
    private static Data times(Q c, Data x, Q n) {
        auto y = Data.of(".fn",Data(".log"),Data.number(n));
        if (x.known) y = mul(x,y);
        return c.one ? y : mul(Data.number(c),y);
    }
    /// A value where the condition holds, or everywhere.
    static struct Part { Data condition, value; }
    /// The parts of a function of one variable, with a factor in front of their
    /// sum, or of the only one.
    BoundTerm sum(Part[] parts, Data c, Scope s) {
        auto real_ = a.real_(1);
        // The same expression in several places is written once.
        Part[] different;
        next: foreach (x; parts) {
            Q q;
            if (x.condition.known && !rational(x.value,q)) foreach (ref y; different) if (y.condition.known && y.value == x.value) {
                y.condition = Data.of(".or",y.condition,x.condition);
                continue next;
            }
            different ~= x;
        }
        parts = different;
        auto times = c.head != ".one", many = parts.length > 1;
        BoundTerm all;
        foreach (x; parts.retro) {
            auto t = simple(times && !many ? mul(c,x.value) : x.value,s,1);
            if (x.condition.known) t = b.primitive(a.mask(a.boolean(true),real_),[simple(x.condition,s,1),t]);
            all = all == BoundTerm.init ? t : b.primitive(a.add(real_,real_,true),[t,all]);
        }
        if (all == BoundTerm.init) return b.scalar(s,a.real_(0));
        return times && many ? b.primitive(a.mul(real_,real_,true),[simple(c,s,0),all]) : all;
    }
    private static Builtin builtin(string f) {
        switch (f) {
            case ".exp": return Builtin.expR;
            case ".log": return Builtin.logR;
            case ".sqrt": return Builtin.sqrtR;
            case ".sin": return Builtin.sinR;
            case ".cos": return Builtin.cosR;
            case ".sinh": return Builtin.sinhR;
            case ".cosh": return Builtin.coshR;
            case ".tanh": return Builtin.tanhR;
            case ".atan": return Builtin.atanR;
            case ".erf": return Builtin.erfR;
            case ".erfc": return Builtin.erfcR;
            case ".erfi": return Builtin.erfiR;
            default: assert(0,"no function: " ~ f);
        }
    }
}
