/// Real data as expressions of the binding language, for what is shown.
module qsym.shownterm;

import qsym.binding : Bindings, BoundOp, BoundTerm, Scope;
import qsym.ir : Arena, Builtin, Rational, Sort, Term;
import qsym.realdata : Data, besselIndex, isBessel, isParameter, parameterIndex;
import qsym.spec : Parameter;
import qsym.text : Syntax;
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
        auto s = b.empty();
        // Both parts of a quotient stay sums.
        auto x = t.head == ".div" && !t.args[1].polynomial.known ? b.primitive(a.mul(a.real_(1),a.real_(1),true),
            [simple(t.args[0],s,0),b.primitive(a.inv(a.real_(1)),[simple(t.args[1],s,0)])]) : simple(t,s,0);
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
                else if (y.head == ".fn" && y.args[0].head == ".sqrt" && y.closed) roots[under] = roots[under].known ? mul(roots[under],y.args[1]) : y.args[1];
                else parts[under] ~= of(y,s);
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
                if (f == ".power") return b.primitive(a.call(Builtin.powerR,[real_,real_]),[x(1),number(t.args[0].numeral)]);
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
    /// In the form in which the engine leaves it.
    BoundTerm simple(Data t, Scope s, size_t variables) {
        // The parts of long sums, which are collected.
        if ((t.head == ".add" || t.head == ".sub") && t.toString.length > 2000)
            return b.primitive(a.add(a.real_(1),a.real_(1),true),[simple(t.args[0],s,variables),simple(t.head == ".add" ? t.args[1] : Data.of(".neg",t.args[1]),s,variables)]);
        auto x = of(t,s);
        foreach (_; 0 .. variables) x = b.lambda(x);
        auto y = b.normalize(x,1024);
        auto z = y.exhausted ? x : y.output;
        foreach (_; 0 .. variables) {
            if (b.node(z).op != BoundOp.lambda) return of(t,s);
            z = b.at(b.node(z).a);
        }
        return b.scalarOnly(z) ? z : of(t,s);
    }
    /// A value where the condition holds, or everywhere.
    static struct Part { Data condition, value; }
    /// The parts of a function of one variable, with a factor in front of their
    /// sum, or of the only one.
    BoundTerm sum(Part[] parts, Data c, Scope s) {
        auto real_ = a.real_(1);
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
