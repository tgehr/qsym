/// Laws of real numbers whose densities are integrals of elementary functions.
/// The program is data in Lean, as for `cylinder.d`, but its weights can have
/// functions in them, and its draws need no bounds. A result that is a line in
/// one of the draws takes the place of this draw. What is left are integrals
/// over the other draws at every number. They are found by antiderivatives on
/// parts of the ranges, and Lean checks each of these.
module qsym.densityreport;

import qsym.binding : BindingResult, Bindings, BoundOp, BoundTerm, Scope;
import qsym.cellintegral : Cells, Integral;
import qsym.endpointprofile : Shape;
import qsym.celltree : Writer, up;
import qsym.collected : outcomeType;
import qsym.cylinder : Leaf, Reading;
import qsym.drawdata : Definitions;
import qsym.evidence : Range, Reasons, Stated, one, zero;
import qsym.formalsum : Atom, Sum, Sums;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Rational, Sort;
import qsym.realdata : Bound, Data, nonnegative, nonzero, sure;
import qsym.report : ObservedTerms, Report;
import qsym.spec : Parameter;
import qsym.text : Syntax;
import std.algorithm : all, canFind;
import std.array : join;
import std.conv : text, to;
import std.math : isFinite;
import std.range : retro;
import std.string : replace;

@safe:

private alias Q = Rational;

private Data mul(Data x, Data y) { return Data.of(".mul",x,y); }
private Data mask(Data c, Data x) { return Data.of(".mask",c,x); }

/* The leaves of a program whose results move with a draw. */

/// A function whose first `n` variables are integrated.
private struct Part {
    size_t n;
    Data w;
    string toString() const { return text("(",n,", ",w.toString,")"); }
}
private string list(T)(T[] xs) {
    string[] s;
    foreach (ref x; xs) s ~= x.toString;
    return "[" ~ s.join(", ") ~ "]";
}

/// `Cylinder.factors`
private Data factors(Leaf.Factor[] ws, scope Data delegate(size_t) @safe at) {
    if (!ws.length) return Data.of(".term",one);
    auto x = ws[0].data.put((i) => at(i+ws[0].behind));
    if (ws.length == 1 || !x.known) return x;
    auto y = factors(ws[1 .. $],at);
    return y.known ? mul(x,y) : y;
}

/// `Cylinder.sloped`: a number is not zero for almost all values of the first variables.
private bool sloped(size_t n, Data t) {
    switch (t.head) {
        case ".mul", ".div": if (sloped(n,t.args[0]) && sloped(n,t.args[1])) return true; break;
        case ".neg", ".inv", ".pow": if (sloped(n,t.args[0])) return true; break;
        case ".fn": if (t.args[0].head == ".exp" || t.args[0].head == ".cosh" || t.args[0].head == ".pi") return true; break;
        default: break;
    }
    bool number(Data x) {
        auto p = x.polynomial;
        return p.known && p.parts.length == 1 && !p.parts[0].monomial.length;
    }
    if (number(t)) return true;
    foreach (p; 0 .. n) {
        Data a, b;
        if (t.put((i) => Data.atom(i < p ? i+1 : i == p ? 0 : i)).line(a,b) && a.known && number(a)) return true;
    }
    return false;
}

/// A result that is a line in the draw `p` of `n+1`, in place of this draw.
private struct Line {
    size_t n, p;
    Data slope, rest;

    static bool of(size_t n, size_t p, Data r, out Line x) {
        x.n = n;
        x.p = p;
        auto behind = (size_t i) => Data.atom(i < p ? i+1 : i == p ? 0 : i <= n ? i : i+1);
        bool free(Data t) { return t.reads((i) => i != n); }
        return r.put(behind).line(x.slope,x.rest) && x.slope.known && free(x.slope) && free(x.rest) && sloped(n,x.slope);
    }
    /// `Cylinder.dense`: the density of the result at the variable `n`, before the others are integrated.
    Part dense(Leaf.Factor[] ws) {
        auto draw = Data.of(".div",Data.of(".sub",Data.atom(n),rest),slope);
        auto w = factors(ws,(i) => i < p ? Data.atom(i) : i == p ? draw : i <= n ? Data.atom(i-1) : Data.atom(i));
        return w.known ? Part(n,mask(nonzero(slope),mul(Data.of(".term",Data.of(".inv",Data.of(".fn",Data(".abs"),slope))),w))) : Part.init;
    }
    /// Numbers are the simplest slopes, and then products of draws.
    uint rank() {
        if (slope.closed) return 0;
        auto p = slope.polynomial;
        return p.known && p.parts.length == 1 ? 1 : 2;
    }
}

/* All integrals exist. */

// `Program.compact`: every draw is between polynomials in the ones before it.
private struct Compact {
    Sums a;

    private bool polynomial(Data t) {
        switch (t.head) {
            case ".inv": return number(t.args[0]);
            case ".div": return polynomial(t.args[0]) && number(t.args[1]);
            case ".fn": return false;
            case ".neg", ".pow", ".term": return polynomial(t.args[0]);
            case ".mask": return polynomial(t.args[1]);
            case ".add", ".sub", ".mul": return polynomial(t.args[0]) && polynomial(t.args[1]);
            default: return true;
        }
    }
    private bool number(Data t) {
        auto p = t.polynomial;
        return p.known && (!p.parts.length || p.parts.length == 1 && !p.parts[0].monomial.length);
    }
    // An end of the innermost variable where `d` is not negative.
    private bool linear(Data d, bool upper) {
        enum many = 64;
        Sum[] c;
        Q q;
        return polynomial(d) && a.polynomial(a.read(d,many),many-1,c) && c.length == 2 && c[1].number(q) && (upper ? q < Q(0) : q > Q(0));
    }
    private bool ended(Data w, bool upper) {
        switch (w.head) {
            case ".le", ".lt": return linear(Data.of(".sub",w.args[1],w.args[0]),upper);
            case ".not": auto c = w.args[0]; return (c.head == ".le" || c.head == ".lt") && linear(Data.of(".sub",c.args[0],c.args[1]),upper);
            case ".and", ".mask", ".mul": return ended(w.args[0],upper) || ended(w.args[1],upper);
            case ".add": return ended(w.args[0],upper) && ended(w.args[1],upper);
            default: return false;
        }
    }
    bool of(Data e) {
        switch (e.head) {
            case ".void": return true;
            case ".point":
                foreach (r; e.args[1].args) if (!polynomial(r)) return false;
                return true;
            case ".scale": return polynomial(e.args[0]) && of(e.args[1]);
            case ".choose": return of(e.args[1]) && of(e.args[2]);
            case ".add": return of(e.args[0]) && of(e.args[1]);
            case ".draw": return polynomial(e.args[0]) && ended(e.args[0],false) && ended(e.args[0],true) && of(e.args[1]);
            default: return false;
        }
    }
}

// `Term.capped`: bounded for all values of the variables.
private bool capped(Data t) {
    if (t.closed && t.head != ".mask" && t.head != ".term") return true;
    switch (t.head) {
        case ".mask": return capped(t.args[1]);
        case ".term", ".neg", ".pow": return capped(t.args[0]);
        case ".add", ".sub", ".mul": return capped(t.args[0]) && capped(t.args[1]);
        case ".div": return capped(t.args[0]) && t.args[1].closed;
        case ".fn":
            if (t.args[0].head == ".exp") return sure(null,Data.of(".neg",t.args[1]),Bound.least);
            return [".sin",".cos",".tanh",".atan",".erf",".erfc",".pi"].canFind(t.args[0].head);
        default: return false;
    }
}

/* The certificate. */

private struct Certificate {
    Sums a;
    Definitions definitions;
    Reasons closed; // facts about numbers
    string failure;

    this(Sums a) {
        this.a = a;
        closed = new Reasons(a,null,null);
    }
    private bool fail(string s) { if (!failure.length) failure = s; return false; }

    /// A sum of integrals.
    static struct Total {
        Sum value;
        Data raw = zero; // as Lean finds it
        string[] trees;
    }
    bool total(Part[] ds, out Total t) {
        Data[] raws;
        foreach (d; ds) {
            a.at = null;
            auto i = new Integral(a,d.w,d.n);
            auto r = i.solve(0);
            if (!r.ok) return fail("no integral of " ~ d.w.toString ~ ": " ~ i.trouble);
            a.at = null;
            auto w = new Writer(a,d.w,d.n,definitions);
            auto x = w.write(r.tree,closed);
            if (w.failure.length) return fail(w.failure);
            definitions = w.definitions;
            t.trees ~= x.tree;
            t.value = a.add(t.value,r.value);
            raws ~= x.value;
        }
        foreach (x; raws.retro) t.raw = x.plus(t.raw);
        a.at = null;
        return t.value.known;
    }
    string same(Data s, Data t) { a.at = null; return definitions.brief("names","Option RealTerm.Names",closed.same(s,t)); }

    /// The mass of a draw, if it is the same for all values of the `k` ones before it.
    static struct Drawn {
        Sum value;
        Data mass;
        string term;
    }
    private bool draw(Data w, size_t k, out Drawn d) {
        a.at = null;
        foreach (i; 0 .. k) a.at ~= [0.3141L,-0.7712L,1.6180L,-1.4142L][i%4]*(1+0.1L*i);
        auto at = a.at;
        auto r = (new Integral(a,w,k+1)).solve(k);
        if (!r.ok) return fail("no mass of " ~ w.toString);
        foreach (i; 0 .. k) if (a.has(r.value,i)) return fail("a mass that is not the same everywhere");
        a.at = at;
        auto n = new Reasons(a,new Range[k],null);
        auto t = new Writer(a,w,k+1,definitions);
        auto x = t.write(r.tree,n);
        definitions = t.definitions;
        d.value = r.value;
        d.mass = a.data(r.value,0);
        auto names = n.same(x.value,d.mass);
        if (t.failure.length || n.failure.length) return fail(t.failure.length ? t.failure : n.failure);
        d.term = "⟨" ~ n.shown ~ ", " ~ x.tree ~ ", " ~ d.mass.toString ~ ", " ~ names ~ "⟩";
        a.at = null;
        return true;
    }
    /// `Program.mass`: by the masses of the draws, where both cases of a condition have the same one.
    bool drawn(Data e, size_t k, ref string[] ds, out Sum value, out Data raw) {
        Sum y;
        Data t;
        switch (e.head) {
            case ".point": value = Sums.number(1); raw = one; return true;
            case ".void": raw = zero; return true;
            case ".scale":
                auto c = e.args[0];
                if (c.head != ".term" || !c.args[0].closed || !drawn(e.args[1],k,ds,y,t)) return false;
                value = a.mul(a.read(c.args[0],0),y);
                raw = c.args[0].times(t);
                return value.known;
            case ".choose":
                return drawn(e.args[1],k,ds,y,t) && drawn(e.args[2],k,ds,value,raw) && t == raw;
            case ".add":
                Sum z;
                Data u;
                if (!drawn(e.args[0],k,ds,y,t) || !drawn(e.args[1],k,ds,z,u)) return false;
                value = a.add(y,z);
                raw = t.plus(u);
                return true;
            case ".draw":
                Drawn d;
                if (!draw(e.args[0],k,d)) return false;
                ds ~= d.term;
                if (!drawn(e.args[1],k+1,ds,y,t)) return false;
                value = a.mul(d.value,y);
                raw = d.mass.times(t);
                return true;
            default: return false;
        }
    }
    /// `Program.steady`: weights are bounded, and every draw has the same mass whatever was drawn before.
    bool steady(Data e, size_t k, ref string[] ds) {
        switch (e.head) {
            case ".point", ".void": return true;
            case ".scale": return capped(e.args[0]) && steady(e.args[1],k,ds);
            case ".choose": return steady(e.args[1],k,ds) && steady(e.args[2],k,ds);
            case ".add": return steady(e.args[0],k,ds) && steady(e.args[1],k,ds);
            case ".draw":
                Drawn d;
                if (!draw(e.args[0],k,d)) return false;
                ds ~= d.term;
                return steady(e.args[1],k+1,ds);
            default: return false;
        }
    }
}

/// `CellMean.lean`: the integral of the results of some leaves of a program with bounded draws, and its mean.
private struct Mean {
    Data value;
    string proof;

    static bool of(Leaf[] ls, bool markers, bool normalize, ref Definitions definitions, out Mean m) {
        auto e = Certificate(new Sums);
        e.definitions = definitions;
        auto a = e.a;
        Part[2][] halves;
        Part[] whole;
        foreach (l; ls) {
            auto w = factors(l.ws,(i) => Data.atom(i)), r = l.results[0];
            whole ~= Part(l.k,w);
            halves ~= [Part(l.k,mask(Data.of(".le",zero,r),mul(Data.of(".term",r),w))),Part(l.k,mask(Data.of(".le",r,zero),mul(Data.of(".term",r.negated),w)))];
        }
        Certificate.Total[2] t;
        foreach (i; 0 .. 2) {
            Part[] ds;
            foreach (h; halves) ds ~= h[i];
            if (!e.total(ds,t[i])) return false;
        }
        auto value = Sums.minus(t[0].value,t[1].value), w = a.data(value,0);
        auto names = e.same(t[0].raw.minus(t[1].raw),w);
        auto text = "(w := " ~ w.toString ~ ") (H := ⟨[" ~ t[0].trees.join(", ") ~ "], [" ~ t[1].trees.join(", ") ~ "], " ~ names ~ "⟩)";
        m.value = w;
        if (normalize) {
            Certificate.Total s;
            if (!e.total(whole,s)) return false;
            auto S = a.data(s.value,0);
            if (!e.closed.need(Bound.above,S)) return false;
            m.value = a.data(a.over(value,s.value),0);
            auto same = e.same(s.raw,S), quotient = e.same(S.times(m.value),w);
            text ~= " (S := " ~ S.toString ~ ") (v := " ~ m.value.toString ~ ") (Ts := [" ~ s.trees.join(", ") ~ "]) (N := " ~ same ~ ") (N' := " ~ quotient ~ ")";
        }
        if (e.closed.failure.length || e.failure.length) return false;
        definitions = e.definitions;
        m.proof = "(Distribution.Cells." ~ (markers ? "marked_" : "") ~ (normalize ? "mean" : "moment") ~ " (ns := " ~ e.closed.shown ~ ") " ~ text ~
            "\n    (evaluated γ ξ ρ) rfl rfl" ~ (normalize ? " rfl rfl" : "") ~ ")";
        return true;
    }
}

/// The density of a sum of integrals at a number, piece by piece.
private struct Density {
    /// The value where the condition holds, or everywhere.
    static struct Part { Data condition, value; }
    Part[] parts;
    Data data;   // `Piece`
    string grid; // the cells with the integrals on each of them
    string compact; // single scaled-log density, in the same notation as the product rule
    bool apart;  // whether the factor of the integrals stands in front

    // A density with its open end at zero may contain a power of a
    // logarithm that has been expanded into logs of individual factors.
    // Infer a scale from the opposite endpoint. Accept only if the
    // complete formal polynomial re-expands to a rational multiple.
    private static Data scaledLog(Sums a, Sum value, Sum edge, real sample, out string compact) {
        import qsym.mellin : scaledLogDensity;
        Q end;
        if (value.parts.length < 2 || !edge.number(end) || end.zero) return Data.init;
        int degree;
        foreach (p; value.parts) {
            if (p.exponent.length || !p.powers.length) return Data.init;
            int n;
            foreach (f; p.powers) {
                auto x = a.atoms[f.atom];
                if (x.kind != Atom.Kind.function_ || x.name != ".log" || f.n <= 0 || f.n > 32 - n) return Data.init;
                n += f.n;
            }
            if (degree && n != degree) return Data.init;
            degree = n;
        }
        auto old = a.at, marks = a.signs.length;
        scope(exit) { a.at = old; a.signs.length = marks; }
        a.at = [sample];
        auto arg = a.scale(a.variable(0),end.inverse);
        auto powers = a.pow(a.log(arg),degree);
        Q coefficient;
        if (!Sums.multiple(value,powers,coefficient)) return Data.init;
        compact = scaledLogDensity(end,degree,coefficient);
        auto y = Data.of(".fn",Data(".log"),Data.number(end.inverse).times(Data.atom(0)));
        if (degree > 1) y = Data.of(".pow",y,Data(text(degree)));
        return Data.number(coefficient).times(y);
    }

    /// The integrals have the factor `c`. If this is a product of roots, it is
    /// a part of the values.
    static bool of(ref Certificate e, .Part[] ds, Data c, out Density d, Shape profile) {
        auto a = e.a;
        Integral[] is_;
        foreach (x; ds) is_ ~= new Integral(a,x.w,x.n+1);
        Sum[] thresholds;
        foreach (cut; profile.cuts) {
            auto difference = a.read(cut,1);
            if (!difference.zero) thresholds ~= difference;
        }
        auto grid = new Cells(a,is_,thresholds);
        auto cells = grid.cells;
        if (!cells.length) return e.fail("no density: " ~ grid.trouble);
        auto factor = a.read(c,0);
        d.apart = factor.parts.length != 1 || !factor.parts[0].powers.all!(x => a.atoms[x.atom].kind == Atom.Kind.function_ && [".sqrt",".pi"].canFind(a.atoms[x.atom].name));
        // The value on every cell. Cells with the same one are one piece.
        Sum[] values;
        foreach (x; cells) {
            auto v = Sum.init;
            foreach (f; x.found) v = a.add(v,f.value);
            values ~= d.apart ? v : a.mul(v,factor);
            if (!v.known) return e.fail("no value of the density");
        }
        bool finite(Sum v, Sum at) { return a.put(v,0,at).known && a.value(a.put(v,0,at)).isFinite; }
        for (size_t i; i < cells.length;) {
            auto j = i;
            while (j+1 < cells.length && Sums.same(values[i],values[j+1])) ++j;
            if (!values[i].zero) {
                a.at = null;
                auto lo = cells[i].range.lo, hi = cells[j].range.hi, x = Data.atom(0);
                auto next = j+1 < cells.length && !values[j+1].zero;
                Data above, below;
                if (!hi.infinite) below = Data.of(!next && finite(values[i],hi.at) ? ".le" : ".lt",x,a.data(hi.at,0));
                if (!lo.infinite) above = Data.of(finite(values[i],lo.at) ? ".le" : ".lt",a.data(lo.at,0),x);
                Data value;
                if (!lo.infinite && !hi.infinite &&
                    ((lo.at.zero && above.head == ".lt" && below.head == ".le") ||
                     (hi.at.zero && above.head == ".le" && below.head == ".lt"))) {
                    value = scaledLog(a,values[i],lo.at.zero ? hi.at : lo.at,cells[i].at,d.compact);
                    if (value.known && hi.at.zero) {
                        auto first = below;
                        below = above;
                        above = first;
                    }
                }
                d.parts ~= Part(!above.known ? below : below.known ? Data.of(".and",above,below) : above,
                    value.known ? value : a.data(values[i],1,true));
            }
            i = j+1;
        }
        d.data = Data.of(".term",zero);
        foreach (i, x; d.parts.retro.copied) {
            auto t = Data.of(".term",x.value);
            if (x.condition.known) t = mask(x.condition,t);
            d.data = i ? Data.of(".add",t,d.data) : t;
        }
        if (d.apart) d.data = mul(Data.of(".term",c),d.data);
        // The cells.
        Data[] ends;
        foreach (i, x; cells) {
            ends ~= x.range.hi.infinite ? Data.init : a.data(x.range.hi.at,0);
            a.at = null;
            if (i && !x.range.hi.infinite) e.closed.need(Bound.above,ends[i].minus(ends[i-1]));
        }
        // Use the candidate for every cell identity, including the two tails.
        if (profile.display.length) d.data = profile.piece;
        string[] all;
        string named(string s) { return e.definitions.brief("grid","Distribution.Cells.Grid",s); }
        foreach (x; cells) {
            a.at = [x.at];
            auto shown = new Writer(a,d.data,1,Definitions.init);
            auto hs = shown.within(x.range,0);
            foreach (h; e.closed.hs) hs ~= Stated(h.bound,up(h.t));
            auto n = new Reasons(a,[x.range],hs);
            string[] trees;
            Data[] raws;
            foreach (i, y; ds) {
                auto w = new Writer(a,y.w,y.n+1,e.definitions);
                auto r = w.write(x.found[i].tree,n);
                if (w.failure.length) return e.fail(w.failure);
                e.definitions = w.definitions;
                trees ~= r.tree;
                raws ~= r.value;
            }
            auto raw = zero;
            foreach (y; raws.retro) raw = y.plus(raw);
            a.at = [x.at];
            string way;
            auto u = shown.along(n,d.data,way);
            auto names = n.same(c.times(raw),u);
            if (shown.failure.length || n.failure.length) return e.fail(shown.failure.length ? shown.failure : n.failure);
            all ~= named("(.cell " ~ e.definitions.brief("notes","List RealTerm.Note",n.shown) ~ " [" ~ trees.join(", ") ~ "] " ~ way ~ " " ~
                e.definitions.brief("names","Option RealTerm.Names",names) ~ ")");
        }
        a.at = null;
        if (e.closed.failure.length) return e.fail(e.closed.failure);
        d.grid = all[$-1];
        foreach_reverse (i; 0 .. all.length-1) d.grid = named("(.cut " ~ ends[i].toString ~ " " ~ all[i] ~ " " ~ d.grid ~ ")");
        return true;
    }
}
private auto copied(R)(R xs) {
    typeof(xs.front)[] all;
    foreach (x; xs) all ~= x;
    return all;
}

/// Expressions of the binding language, for what is shown.
private struct Shown {
    Arena a;
    Bindings b;

    /// `Term.ask`, `Cond.ask` and `Piece.ask`
    BoundTerm of(Data t, Scope s) {
        auto real_ = a.real_(1), truth = a.boolean(true);
        BoundTerm x(size_t i) { return of(t.args[i],s); }
        BoundTerm number(Q q) { return b.scalar(s,a.real_(q)); }
        BoundTerm sum(BoundTerm p, BoundTerm q) { return b.primitive(a.add(real_,real_,true),[p,q]); }
        BoundTerm product(BoundTerm p, BoundTerm q) { return b.primitive(a.mul(real_,real_,true),[p,q]); }
        BoundTerm inverse(BoundTerm p) { return b.primitive(a.inv(real_),[p]); }
        // A number, however it is written.
        bool rational(Data x, out Q q) {
            if (!x.closed || x.head[0] != '.' || x.head == ".term" || x.head == ".truth") return false;
            auto p = x.polynomial;
            if (!p.known || p.parts.length > 1 || p.parts.length && p.parts[0].monomial.length) return false;
            q = p.parts.length ? p.parts[0].factor : Q(0);
            return true;
        }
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
            case ".atom": return b.variable(s,cast(uint)t.index);
            case ".neg": return product(number(Q(-1)),x(0));
            case ".inv": return inverse(x(0));
            case ".add": return sum(x(0),x(1));
            case ".sub": return sum(x(0),product(number(Q(-1)),x(1)));
            case ".pow": return b.primitive(a.pow(real_,t.args[1].head.to!uint),[x(0)]);
            case ".fn":
                auto f = t.args[0].head;
                if (f == ".pi") return b.scalar(s,a.call(Builtin.pi,[]));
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
    /// The parts of a function of one variable, with a factor in front of their
    /// sum, or of the only one.
    BoundTerm sum(Density d, Data c, Scope s) {
        auto real_ = a.real_(1);
        auto times = c.head != ".one", many = d.parts.length > 1;
        BoundTerm all;
        foreach (x; d.parts.retro) {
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

/// The report on a program whose results are numbers, or successes that are
/// marked.
Report densityReport(Arena a, FunctionResult result, bool markers, bool normalize, string axis = null) {
    // The same proof must work for the more compact form. Keep the
    // ordinary report if the comparison cuts or the new identity fail.
    auto initial = fromPieces(a,result,markers,normalize,Shape.init);
    if (!markers && initial.law.literal.length && initial.law.display.length) {
        import qsym.sectionprofile : clippedSections;
        import qsym.clipprofile : Profile;
        import qsym.mixedreport : smoothEndpoints;
        auto p = clippedSections(a,result);
        auto profile = p.display.length ?
            Shape(p.display,null,p.literal(),Profile.ns,"List (RealTerm.Term × " ~ Profile.ns ~ "Edge)",
                p.list(),p.piece(),p.cuts) : smoothEndpoints(a,result,axis);
        if (profile.display.length && profile.display.length < initial.law.display.length) {
            auto compact = fromPieces(a,result,markers,normalize,profile);
            if (compact.law.literal.length) return compact;
        }
    }
    return initial;
}

private Report fromPieces(Arena a, FunctionResult result, bool markers, bool normalize, Shape profile) {
    auto b = result.bindings, ctx = b is null ? Scope.init : b.empty();
    if (b is null || !b.integrateContinuous() || outcomeType(result,markers) != b.scalarType(Sort.real_)) return Report.init;
    auto r = Reading(a,b);
    auto e = Certificate(new Sums);
    bool boundedTests;
    r.withFunctions((string term, string args, size_t k) {
        auto tail = Data.read(term);
        if (Compact(new Sums).of(tail)) return "Distribution.Cylinder.Obs.defined" ~ args ~ " hF rfl";
        // Only the draws in this continuation need independent masses.
        // The argument of the continuation is already in scope.
        auto c = Certificate(new Sums);
        c.definitions = e.definitions;
        string[] ds;
        if (!c.steady(tail,k,ds)) return string.init;
        e.definitions = c.definitions;
        boundedTests = true;
        return "Distribution.Cells.defined" ~ args ~ " [" ~ ds.join(", ") ~ "] hM rfl rfl";
    });
    auto p = r.program(result.reduction.output.id,markers);
    if (!p.known || !p.leaves.length) return Report.init;
    foreach (l; p.leaves) if (l.k > 12) return Report.init; // as many integrals are too much
    // A function that is integrated as it is has a report without integrals.
    if (b.node(result.reduction.output).op == BoundOp.distributionWeight) return Report.init;
    foreach (l; p.leaves) foreach (f; l.ws) if (!nonnegative(null,f.data)) return Report.init;

    // Where the leaves go.
    string[] fates;
    Part[] whole, moving, failing;
    static struct Point { Data at; Part[] ds; string[] trees; Certificate.Total mass; }
    Point[] points;
    size_t[] fails;
    size_t[][] stays;
    foreach (n, l; p.leaves) {
        whole ~= Part(l.k,factors(l.ws,(i) => Data.atom(i)));
        if (markers && !l.label.length) {
            fates ~= ".fails";
            failing ~= whole[$-1];
            fails ~= n;
            continue;
        }
        auto x = l.results[0];
        if (x.closed) {
            size_t i;
            while (i < points.length && points[i].at != x) ++i;
            if (i == points.length) { points ~= Point(x); stays ~= null; }
            points[i].ds ~= whole[$-1];
            stays[i] ~= n;
            fates ~= text(".stays ",i);
            continue;
        }
        // The draw with the simplest slope, of which the innermost is taken first.
        Line best;
        bool found;
        foreach (i; 0 .. l.k) {
            Line y;
            if (Line.of(l.k-1,i,x,y) && (!found || y.rank < best.rank)) { best = y; found = true; }
        }
        if (!found) return Report.init;
        auto d = best.dense(l.ws);
        if (!d.w.known) return Report.init;
        fates ~= text("(.moves ",best.p,")");
        moving ~= d;
    }
    if (!moving.length) return Report.init;
    Report none() { debug(cells) { import std.stdio : stderr; () @trusted { stderr.writeln("cells: ",e.failure); }(); } return Report.init; }

    // The mass, by those of the draws or as a sum of integrals that all exist.
    auto s = e.a, program = Data.read(p.term);
    string[] draws;
    Certificate.Total all_;
    string how;
    if (e.drawn(program,0,draws,all_.value,all_.raw)) how = "drawn [" ~ draws.join(",\n    ") ~ "] ";
    else {
        auto first = e.failure;
        e.failure = null;
        all_ = all_.init;
        draws = null;
        if (e.steady(program,0,draws)) how = "(some [" ~ draws.join(",\n    ") ~ "])";
        else if ((Compact(new Sums)).of(program)) how = "none";
        else return none;
        e.failure = null;
        if (!e.total(whole,all_)) return none;
        how = "summed " ~ how ~ " [" ~ all_.trees.join(", ") ~ "] ";
    }
    auto M = s.data(all_.value,0);
    Q total;
    auto rational = all_.value.number(total);
    if (normalize && !e.closed.need(Bound.apart,M)) { e.fail("the mass can be zero"); return none; }
    auto c = !normalize ? one : rational ? Data.number(total.inverse) : Data.of(".inv",M);
    how ~= e.same(all_.raw,M);
    auto unitNames = normalize ? e.same(c.times(M),one) : null;
    // The integrals of some of the leaves were found with the others.
    bool part(size_t[] ns, out Certificate.Total t) {
        Data[] raws;
        foreach (n; ns) {
            Certificate.Total x;
            auto before = e.definitions;
            if (!e.total([whole[n]],x)) return false;
            if (all_.trees.length) { e.definitions = before; x.trees = [all_.trees[n]]; }
            t.trees ~= x.trees;
            t.value = s.add(t.value,x.value);
            raws ~= x.raw;
        }
        foreach (x; raws.retro) t.raw = x.plus(t.raw);
        // Normalize before distributing over a sum. A total supported
        // on one point can itself be a nontrivial sum of integrals.
        // The nonzero premise was established above, and the same
        // equality with the raw integral is still checked in Lean.
        t.value = normalize && Sums.same(t.value,all_.value) ? Sums.number(1) :
            s.mul(s.read(c,0),t.value);
        return true;
    }
    Density density;
    if (profile.display.length && points.length) return none;
    if (!Density.of(e,moving,c,density,profile)) return none;
    string[] atoms, masses, pointTrees;
    Data[] weights;
    foreach (i, ref x; points) {
        if (!part(stays[i],x.mass)) return none;
        weights ~= s.data(x.mass.value,0);
        pointTrees ~= "([" ~ x.mass.trees.join(", ") ~ "], " ~ e.same(c.times(x.mass.raw),weights[$-1]) ~ ")";
    }
    Certificate.Total failure;
    if (markers && !part(fails,failure)) return none;
    auto lost = s.data(failure.value,0);
    auto lostNames = markers ? e.same(c.times(failure.raw),lost) : null;

    if (e.closed.failure.length) { e.fail(e.closed.failure); return none; }

    // As they are shown.
    auto syntax = Syntax([Parameter("@axis@",Sort.real_)]);
    auto terms_ = Shown(a,b);
    string formula(Data t) { return syntax.format(a,b.lower(terms_.simple(t,ctx,0))); }
    auto open = b.push(ctx,b.scalarType(Sort.real_));
    auto pdf = grouped(syntax.format(a,b.lower(b.substitute(terms_.sum(density,density.apart ? c : one,open),ctx,[b.scalar(ctx,a.variable(Sort.real_,0))]))));
    if (!density.apart && density.parts.length == 1 && density.compact.length) pdf = density.compact;
    Report report;
    auto law = &report.law;
    string[] shown;
    if (density.parts.length) shown ~= pdf ~ "·λ[@axis@]";
    string literal;
    foreach_reverse (i, x; points) {
        atoms = "(" ~ weights[i].toString ~ ", " ~ x.at.toString ~ ")" ~ atoms;
        if (weights[i].head == ".zero") continue;
        auto atom = "(Distribution.Uniform.Partition.atom (" ~ weights[i].written(null) ~ ") (" ~ x.at.written(null) ~ "))";
        literal = literal.length ? "(.add " ~ atom ~ " " ~ literal ~ ")" : atom;
    }
    foreach (i, x; points) if (weights[i].head != ".zero") shown ~= (weights[i] == one ? "" : grouped(formula(weights[i])) ~ "·") ~ "δ(" ~ formula(x.at) ~ ")[@axis@]";
    law.display = shown.length ? shown.join("+") : "0";
    if (!literal.length) law.density = pdf;
    auto expression = density.data.written(["x"]);
    law.literal = literal.length ? "some (.add (.density (fun x : ℝ => some (" ~ expression ~ ")) some) " ~ literal ~ ")" :
        "Distribution.Convolution.law (fun x : ℝ => " ~ expression ~ ")";
    law.leanType = "ℝ";
    law.mass = law.successMass = M.written(null);
    law.error = markers ? formula(lost) : "0";
    if (markers) law.leanError = lost.written(null);
    law.score = "fun x => (x : ℝ)";

    // The certificate.
    enum ns = "Distribution.Cylinder.";
    auto name = e.definitions.add("program",ns ~ "Program",p.term);
    string[] staying;
    foreach (x; points) staying ~= list(x.ds);
    auto parts = e.definitions.add("parts",ns ~ "Sorted","⟨" ~ list(moving) ~ ",\n    [" ~ staying.join(", ") ~ "],\n    " ~ list(failing) ~ "⟩");
    auto shape = e.definitions.add("density","RealTerm.Piece",density.data.toString);
    auto grid = e.definitions.add("grid","Distribution.Cells.Grid",density.grid);
    auto facts = e.definitions.add("facts","List RealTerm.Note",e.closed.shown);
    auto mass = e.definitions.add("mass","Distribution.Cells.Mass","." ~ how);
    auto terms = new ObservedTerms;
    terms.definitions = e.definitions.code;
    terms.claim = ns ~ (boundedTests ? "MildReads (" : "Reads (") ~ ns ~ (markers ? "flagged " ~ ns ~ "number" : "number") ~ ") @answer@ " ~ name ~ " []";
    terms.evaluation = (boundedTests ? "(fun t F hM ht => let hF := hM.tame\n    " : "(fun t F hF ht =>\n    ") ~ p.proof ~ ")";
    terms.law = "(Distribution.Cells." ~ (boundedTests ? "BoundedTests." : "") ~ (markers ? "marked_" : "") ~ (normalize ? "report" : "raw") ~ (normalize ? " (c := " ~ c.toString ~ ")" : "") ~ " (M := " ~ M.toString ~
        ") (y := some " ~ shape ~ ") (bs := [" ~ atoms.join(", ") ~ "]) (x := " ~ parts ~ ") (fs := [" ~ fates.join(", ") ~ "])" ~ (markers ? " (p := " ~ lost.toString ~ ")" : "") ~
        "\n    (ns := " ~ facts ~ ") (W := " ~ mass ~ ") (G := " ~ grid ~ ") (ts := [" ~ pointTrees.join(", ") ~ "])" ~
        (markers ? " (t := ([" ~ failure.trees.join(", ") ~ "], " ~ lostNames ~ "))" : "") ~ (normalize ? " (N' := " ~ unitNames ~ ")" : "") ~
        "\n    (evaluated γ ξ ρ) rfl rfl rfl" ~ (markers ? "" : " rfl") ~ " rfl rfl" ~ (markers ? " rfl" : "") ~ (normalize ? " rfl" : "") ~ ")";
    if (!boundedTests && Compact(new Sums).of(program)) {
        Leaf[] kept;
        foreach (l; p.leaves) if (!markers || l.label.length) kept ~= l;
        Mean mean;
        if (Mean.of(kept,markers,normalize,e.definitions,mean)) {
            Q q;
            terms.definitions = e.definitions.code;
            terms.mean = mean.proof;
            law.mean = s.read(mean.value,0).number(q) ? q.toString : formula(mean.value);
            report.leanMean = mean.value.written(null);
        }
    }
    if (profile.display.length) {
        auto pn = profile.ns;
        law.display = profile.display;
        law.literal = profile.literal;
        if (profile.density.length) law.density = profile.density;
        auto xs = e.definitions.add(profile.density.length ? "differences" : "clipped",profile.type,profile.argument);
        terms.definitions = e.definitions.code;
        terms.law = text("(",pn,normalize ? "norm " : "raw ",xs," (y := ",shape,") rfl ",terms.law,")");
    }
    report.relation = (markers ? "Marked" : "") ~ (normalize ? "BoundedNormalized" : "BoundedEq");
    report.indexed = true;
    // An atomic or mixed law has a measure view even when it has no
    // density. Keep the certified outcome instead of reprinting the
    // unreduced integral from the source program.
    if (!markers && !normalize && literal.length)
        report.successView = "Λ(x:ℝ). " ~ law.display.replace("@axis@","x");
    report.terms = terms;
    return report;
}

private string grouped(string s) {
    import qsym.cylinder : grouped;
    uint open;
    foreach (i, c; s) {
        if (c == '(' || c == '[') ++open;
        else if (c == ')' || c == ']') --open;
        else if (!open && s[i .. $].length > 1 && s[i .. i+2] == "·") return "(" ~ s ~ ")";
    }
    return grouped(s);
}

@system unittest {
    import core.exception : AssertError;
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    import std.string : replace;
    auto session = Session.open(), a = session.arena;
    enum unit = "[0≤t∧t≤1]", normal = "exp(-t^2/2)/sqrt(2*π)";
    string draw(string x, string body, string weight = unit) { return "bindD(weightD(λ(t:ℝ)." ~ weight ~ ",lebesgueD()),λ(" ~ x ~ ":ℝ)." ~ body ~ ")"; }
    Report law(string term, bool markers = false, bool normalize = true) {
        FunctionSyntax syntax;
        return densityReport(a,syntax.run(a,term),markers,normalize);
    }
    void check(string term, string shown, string mean = null, bool markers = false, bool normalize = true, string error = "0", size_t line = __LINE__) {
        auto r = law(term,markers,normalize);
        if (r.law.display != shown.replace("z","@axis@") || r.law.mean != mean || r.law.error != error)
            throw new AssertError(r.law.display ~ " with mean " ~ r.law.mean ~ " and error " ~ r.law.error,__FILE__,line);
    }
    // Products and quotients, for which the integrals are logarithms. Means need polynomials between bounds.
    check(draw("x",draw("y",draw("w","δ(x*y+w)"))),"([0<z∧z<1]·(-z·log(z)+z)+[1<z∧z≤2]·(z·log(z-1)-z-log(z-1)+2))·λ[z]","3/4");
    check(draw("x",draw("y","δ(x+y)"),"[1≤t∧t≤2]*t⁻¹"),"(([1≤z∧z<2]·log(z)+[2≤z∧z≤3]·(log(2)-log(z-1)))·log(2)⁻¹)·λ[z]");
    // Results that are not lines in one of the draws have another one that is.
    check(draw("x",draw("y","δ(x^2+y)")),"([0≤z∧z<1]·sqrt(z)+[1≤z∧z≤2]·(-sqrt(z-1)+1))·λ[z]","5/6");
    // Draws without a bound.
    check(draw("x",draw("y","δ(x+y)"),normal),"(1/2·erf(-z·sqrt(2)⁻¹+sqrt(2)⁻¹)+1/2·erf(z·sqrt(2)⁻¹))·λ[z]");
    check(draw("x",draw("y","δ(x+y)"),"[0≤t]*exp(-t)"),"([0≤z∧z<1]·(-exp(-z)+1)+[1≤z]·(exp(-z+1)-exp(-z)))·λ[z]");
    // Points beside the density, and paths that are lost or fail.
    check(draw("x",draw("y","if x<1/2 then δ(x*y) else δ((3:ℝ))")),"([0<z∧z≤1/2]·(-log(2)-log(z)))·λ[z]+(1/2)·δ(3)[z]","25/16");
    check(draw("x","if x<0 then δ(0:ℝ) else δ(x)",normal),"([0≤z]·(sqrt(2·π)⁻¹·exp(-1/2·z^2)))·λ[z]+(1/2)·δ(0)[z]");
    check(draw("x",draw("y","if x*y<1/2 then δ(x+y) else zeroD(ℝ)")),"([0≤z∧z<1]·z+[1≤z∧z<sqrt(2)]·(-z+2)+[sqrt(2)≤z∧z≤3/2]·(-z-sqrt(z^2-2)+2))·λ[z]","3/4",false,false);
    // Nothing beside the density, or no density.
    check(draw("x",draw("y","if x*y<0 then δ(x) else zeroD(ℝ)")),"0","0",false,false);
    check(draw("x",draw("y","if x*y<0 then δ(x) else δ((3:ℝ))")),"δ(3)[z]","3");
    // An integral that is not elementary, and a value that is not defined everywhere.
    assert(!law(draw("x",draw("y","δ(x*y)",normal),normal)).available);
    assert(!law(draw("x",draw("y","δ(x/y)"))).available);
}
