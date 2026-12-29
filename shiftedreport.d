module qsym.shiftedreport;
import qsym.binding : Bindings, BoundNode, BoundOp, BoundTerm;
import qsym.collected : Collected;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, weight;
import qsym.ir : Arena, Op, Rational, Sort;
import qsym.normalreport : exponential;
import qsym.openvalue : OpenEvaluation, OpenValue, gaussianWeight;
import qsym.realterm : RealForm, RealTerms, Closed, rationalForm;
import qsym.report : Report, ObservedTerms;
import qsym.types : TypeKind;
import std.conv : text;
import std.array : join;

@safe:

/// Count distinct bind sites, including repeated applications of a
/// shared finite source. Limit work on programs with no such draws.
package bool mayTranslate(Bindings b, BoundTerm t) {
    if (!b.integrateContinuous()) return false;
    auto p = b.typePool;
    auto ty = b.type(t);
    foreach (_; 0 .. 2) {
        auto d = p.view(ty);
        if (d.kind != TypeKind.distribution) return false;
        ty = d.fields[0];
    }
    Sort s;
    if (!p.scalarSort(ty,s) || s != Sort.real_) return false;
    // Delay distribution only if there is a genuine finite choice.
    // A sum can instead attach an atom to a continuous component.
    // Deferring that sum obstructs ordinary mass and moment reductions.
    bool atom(uint id) {
        for (uint i; i <= 128; ++i) {
            auto n = b.node(b.at(id));
            if (n.op != BoundOp.distributionScale) return n.op == BoundOp.distributionDirac;
            id = n.b;
        }
        return false;
    }
    bool choices, continuous;
    uint binds;
    uint[] pending = [t.id];
    bool[uint] seen;
    while (pending.length && seen.length < 4096) {
        auto i = pending[$-1];
        pending.length--;
        if (i in seen) continue;
        seen[i] = true;
        auto n = b.node(b.at(i));
        // Every binary sum tree of scaled atoms has a pair of leaf siblings.
        if (n.op == BoundOp.distributionAdd && atom(n.a) && atom(n.b)) choices = true;
        if (n.op == BoundOp.distributionWeight) continuous = true;
        if (n.op == BoundOp.distributionBind) ++binds;
        if (binds >= 5 && choices && continuous) return true;
        foreach (child; [n.a,n.b,n.c]) if (child != uint.max) pending ~= child;
    }
    return false;
}

package Report shiftedReport(Arena a, FunctionResult r) {
    return shiftedReport(a,r.bindings,r.reduction.output);
}
package Report shiftedReport(Arena a, Bindings b, BoundTerm t) {
    if (b is null || t == BoundTerm.init || !b.integrateContinuous()) return Report.init;
    auto parser = Parser(a,b);
    return parser.read(t.id);
}

private enum ns = "Distribution.Shift.";
private string lit(Rational x) { return "(" ~ x.toString ~ ")"; }

/// The same data as Shift.Table. All shifts are combined exactly.
private struct Entry {
    Rational mass, shift;
}
private struct Draw {
    Sort sort;
    uint source;
    string name, proof;
    RealForm variable;
    Rational gain;
    Entry[] atoms;
}

private struct Parser {
    Arena a;
    Bindings b;
    Draw[] draws;
    size_t blur = size_t.max;
    Gaussian prior;
    OpenEvaluation e;
    uint budget = 2048;

    BoundNode node(uint id) { return b.node(b.at(id)); }
    alias K = OpenValue.Kind;

    /// Read a masked Boolean as a real indicator. The ordinary evaluator
    /// handles the surrounding operations and all other scalar variables.
    OpenValue value(uint id, uint depth = 0) {
        if (!budget || depth > 128) return OpenValue.init;
        --budget;
        auto n = node(id);
        if (n.op != BoundOp.primitive) return e.term(id);
        auto op = a.view(a.at(n.data));
        if (op.op == Op.mask && op.sort == Sort.natural) {
            auto z = node(n.a);
            if (z.op == BoundOp.variable && z.data < draws.length) {
                auto d = draws[$-1-z.data];
                auto x = e.term(n.b);
                if (d.sort != Sort.boolean || x.kind != K.exact || !x.plain || !x.form.number || !x.form.value.one)
                    return OpenValue.init;
                return OpenValue.number(K.exact,d.variable,text("(",ns,"bitMask ",d.name," ",x.proof,
                    " ",e.reals.equal(x.form,rationalForm(Rational(1))),")"));
            }
        }
        return e.apply(op.op,cast(uint)op.value,op.sort,n.b == uint.max ? 1 : 2,
            (uint i) => value(i ? n.b : n.a,depth+1));
    }

    /// A proof that a closed scalar is the embedding of the stated fraction.
    static string fraction(RealForm f, Rational x) {
        auto n = x.numerator, d = x.denominator;
        auto k = n < 0 ? -n : n;
        auto digits = text("(.nat ",k,")");
        auto rhs = text("(.div ",n < 0 ? "(.neg " ~ digits ~ ")" : digits," (.nat ",d,"))");
        return text("(",ns,n < 0 ? "negFraction " : "fraction ",k," ",d,
            " (RealTerm.equal [] ",f.term," ",rhs," rfl))");
    }

    /// Structured finite laws, including scaled sums and duplicate points.
    /// Only the syntactic position of the Gaussian is special. The atoms
    /// on either side use identical interpretation rules.
    string finite(ref Draw d, uint id, Rational factor, uint depth = 0) {
        if (!budget || depth > 128 || factor.words > 64) return null;
        --budget;
        auto n = node(id);
        if (n.op == BoundOp.distributionAdd) {
            auto l = finite(d,n.a,factor,depth+1), r = finite(d,n.b,factor,depth+1);
            return l.length && r.length ? text("(",ns,"atomSum ",l," ",r,")") : null;
        }
        if (n.op != BoundOp.distributionDirac && n.op != BoundOp.distributionScale) return null;
        auto closed = OpenEvaluation(a,b,new RealTerms,null);
        auto x = closed.term(n.a);
        if (n.op == BoundOp.distributionScale) {
            if (x.kind != K.real_ || !x.plain || !x.form.number) return null;
            auto q = x.form.value;
            if (q < Rational(0)) return null;
            auto h = finite(d,n.b,factor*q,depth+1);
            return h.length ? text("(",ns,"atomScale ",x.proof," ",fraction(x.form,q)," ",h,")") : null;
        }
        string coerce, read;
        if (d.sort == Sort.boolean) {
            if (x.kind != K.truth || !x.value.length) return null;
            coerce = ns ~ "bit";
            read = text("(",ns,x.holds ? "bitTrue " : "bitFalse ",x.proof,")");
            x.form = rationalForm(Rational(x.holds));
        } else {
            if (!x.plain || !x.form.number) return null;
            if (d.sort == Sort.real_ && x.kind == K.real_) {
                coerce = "id";
                read = text("(",ns,"realRead ",x.proof,")");
            } else if (x.kind == K.exact) {
                coerce = OpenEvaluation.castOf(d.sort);
                read = x.proof;
            } else return null;
        }
        auto z = d.gain*x.form.value;
        d.atoms ~= Entry(factor,z);
        auto scaled = closed.reals.multiplied(rationalForm(d.gain),x.form);
        return text("(",ns,"atom ",coerce," ",lit(d.gain)," ",read," ",fraction(scaled,z),")");
    }

    /// Materialize at most a bounded number of support points. A large
    /// product is cheap when its partial sums overlap.
    bool combine(out Entry[] support) {
        support = [Entry(Rational(1),Rational(0))];
        uint work = 1024;
        foreach_reverse (i,ref d; draws) if (i != blur) {
            d.proof = finite(d,d.source,Rational(1));
            if (!d.proof.length) return false;
            Entry[] table;
            foreach (p; d.atoms) foreach (q; support) {
                if (!work) return false;
                --work;
                auto z = Entry(p.mass*q.mass,p.shift+q.shift);
                size_t k;
                while (k < table.length && table[k].shift < z.shift) ++k;
                if (k < table.length && table[k].shift == z.shift)
                    table[k].mass = table[k].mass+z.mass;
                else {
                    if (table.length >= 64) return false;
                    table = table[0 .. k] ~ z ~ table[k .. $];
                }
            }
            support = table;
        }
        return true;
    }

    Report read(uint id) {
        e = OpenEvaluation(a,b,new RealTerms,null);
        auto p = b.typePool;
        auto n = node(id);
        while (n.op == BoundOp.distributionBind) {
            auto k = node(n.b), s = node(n.a);
            if (draws.length == 32 || k.op != BoundOp.lambda) return Report.init;
            auto ty = p.view(b.type(b.at(n.a)));
            Draw d;
            if (ty.kind != TypeKind.distribution || !p.scalarSort(ty.fields[0],d.sort)) return Report.init;
            d.source = n.a;
            d.name = text("t",draws.length);
            Gaussian normal;
            if (weight(a,b,s,normal)) {
                prior = normal;
                if (blur != size_t.max) return Report.init;
                blur = draws.length;
                d.proof = gaussianWeight(a,b,node(s.a).a,cast(uint)blur,prior.mean,prior.variance);
                if (!d.proof.length) return Report.init;
            } else if (s.op != BoundOp.distributionAdd && s.op != BoundOp.distributionScale) return Report.init;
            OpenValue x;
            if (d.sort == Sort.real_) x = e.realVariable(d.name);
            else if (d.sort == Sort.natural || d.sort == Sort.integer || d.sort == Sort.rational)
                x = e.exactVariable(d.name,d.sort);
            else if (d.sort != Sort.boolean) return Report.init;
            d.variable = d.sort == Sort.boolean ? e.realVariable("(" ~ ns ~ "bit " ~ d.name ~ ")").form : x.form;
            e.variables ~= x;
            draws ~= d;
            n = node(k.a);
        }
        if (blur == size_t.max || draws.length < 5 || n.op != BoundOp.distributionDirac ||
            node(n.a).op != BoundOp.distributionDirac) return Report.init;
        auto y = value(node(n.a).a);
        if (y.kind != K.real_ || !y.plain || !y.form.poly.known) return Report.init;
        Rational c;
        foreach (part; y.form.poly.parts) {
            if (!part.monomial.length) { c = part.factor; continue; }
            auto v = part.monomial[0];
            if (part.monomial.length != 1 || v.exponent != 1 || v.variable % 2 ||
                v.variable/2 >= draws.length) return Report.init;
            draws[v.variable/2].gain = part.factor;
        }
        auto gain = draws[blur].gain;
        if (gain.zero) return Report.init;
        c = c+gain*prior.mean;
        Entry[] support;
        if (!combine(support)) return Report.init;
        return report(y,c,support);
    }

    Report report(OpenValue y, Rational c, Entry[] support) {
        auto a0 = lit(draws[blur].gain), u = lit(prior.variance);
        auto v = "(" ~ a0 ~ "*" ~ a0 ~ "*" ~ u ~ ")";
        auto h = Closed.positive(v);
        auto hv = Closed.positive(u), ha = Closed.differ(a0,"0");
        if (!h.length || !hv.length || !ha.length) return Report.init;
        auto variance = draws[blur].gain*draws[blur].gain*prior.variance;
        string[] parts, data;
        Rational sum, moment;
        foreach (z; support) {
            if (z.mass.words > 64 || z.shift.words > 64) return Report.init;
            sum = sum+z.mass;
            moment = moment+z.mass*z.shift;
            data ~= text("(",z.mass,",",z.shift,")");
            if (z.mass.zero) continue;
            parts ~= (z.mass.one ? "" : z.mass.toString ~ "·") ~ exponential(c+z.shift,variance);
        }
        if (!sum.one) return Report.init;
        auto table = "[" ~ data.join(",") ~ "]";
        auto density = "sqrt(" ~ (Rational(2)*variance).toString ~ "·π)⁻¹·(" ~ parts.join("+") ~ ")";
        auto avg = c+moment;
        auto law = Collected("(" ~ density ~ ")·λ[@axis@]","ℝ",
            "(" ~ ns ~ "law " ~ v ~ " " ~ lit(c) ~ " " ~ table ~ ")","1","id",avg.toString,"0","1");
        law.density = density;
        auto r = Report(law,"MarkedBoundedEq",null,null,true);
        auto t = new ObservedTerms;
        r.terms = t;
        auto ctx = rationalForm(c);
        string proof;
        foreach (i,d; draws) {
            if (i == blur) {
                proof ~= text("(",ns,"blur ",lit(prior.mean)," ",u," ",a0," ",ctx.expression,
                    " ",hv," ",ha," ",d.proof);
                ctx = e.reals.subtracted(ctx,e.reals.multiplied(rationalForm(d.gain),rationalForm(prior.mean)));
            } else proof ~= text("(",ns,i < blur ? "before " ~ v ~ " " : "after ",ctx.expression," ",d.proof);
            proof ~= text("\n      (fun ",d.name," => ");
            ctx = e.reals.added(ctx,e.reals.multiplied(rationalForm(d.gain),d.variable));
        }
        if (ctx.poly.key != y.form.poly.key) return Report.init;
        proof ~= text("(",ns,"terminal ",ctx.expression," ",y.proof," ",e.reals.equal(y.form,ctx),")");
        foreach (_; draws) proof ~= "))";
        t.claim = text(ns,"Cloud @answer@ ",v," ",lit(c)," ",table);
        t.evaluation = text("(",ns,"evaluate ",table," ",proof," rfl)");
        t.law = text("(",ns,"reported (evaluated γ ξ ρ) ",h,")");
        t.unit = text("(",ns,"lawUnit (c := ",lit(c),") (q := ",table,") ",h," rfl)");
        t.mean = text("(",ns,"mean (evaluated γ ξ ρ) ",h," rfl ",fraction(rationalForm(moment),moment),
            " ",Closed.equal(lit(c) ~ "+" ~ lit(moment),lit(avg)),")");
        return r;
    }
}
