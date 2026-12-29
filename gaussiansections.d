module qsym.gaussiansections;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, weight;
import qsym.ir : Arena, Builtin, Op, Rational, Session, Sort, Term;
import qsym.openvalue : OpenEvaluation, OpenValue, gaussianWeight;
import qsym.orbit : Reader;
import qsym.randomwalkchecked : Walk;
import qsym.realterm : Closed, RealTerms;
import qsym.report : Report, ObservedTerms;
import qsym.simplify : simplify;
import qsym.spec : Parameter;
import qsym.text : Syntax;
import qsym.types : TypeId, TypeKind;
import std.array : join, split;
import std.conv : text;

@safe:

private alias Q = Rational;
private enum ns = "Distribution.Gaussian.Sections.";
private string q(Q v) { return text("(",v,")"); }
private string list(string[] xs) { return "[" ~ xs.join(", ") ~ "]"; }

private struct Axis {
    Gaussian law;
    uint density;
    Q slope, offset;
    bool strict;
    string test;

    string definition() {
        auto m = q(law.mean), v = q(law.variance), hv = Closed.positive(v);
        if (!hv.length) return null;
        if (!test.length) return text(ns,"whole ",m," ",v," ",hv);
        auto s = q(slope), hs = Closed.differ(s,"0");
        if (!hs.length) return null;
        return text(ns,"restrict ",strict," ",m," ",v," ",s," ",q(offset)," ",hv," ",hs);
    }
}

/// A sequence of independent draws followed by restrictions and a tuple.
/// The comparisons may occur in any order, on either side of a threshold.
/// Keep the source draw order even for the restricted law. Only the scalar
/// normalizer and first moments are evaluated by factoring integrals.
private struct Sections {
    Walk walk;
    alias walk this;
    Axis[] cuts;
    string[] names;
    uint[] comparisons, columns;
    uint[] after;

    bool comparison(uint id) {
        auto d = node(id);
        bool strict = primitive(id,Op.lt);
        if (!strict && !primitive(id,Op.le)) return false;
        auto reader = Reader(a,b);
        Reader.AffineForm!0 l, r;
        auto n = cast(uint)cuts.length;
        if (!reader.affine(d.a,n,l) || !reader.affine(d.b,n,r)) return false;
        uint i = absent;
        foreach (j; 0 .. n) if (r.slope[j] != l.slope[j]) {
            if (i != absent) return false;
            i = n-1-j;
        }
        if (i == absent || cuts[i].test.length) return false;
        auto e = OpenEvaluation(a,b,new RealTerms,names);
        auto u = e.term(d.a), v = e.term(d.b);
        if (u.kind != OpenValue.Kind.real_ || !u.plain ||
            v.kind != OpenValue.Kind.real_ || !v.plain) return false;
        auto s = r.slope[n-1-i] - l.slope[n-1-i], t = r.offset - l.offset;
        auto eq = Closed.equal(text("(",v.form.expression,") - (",u.form.expression,")"),
            text(q(s)," * ",names[i]," + ",q(t)));
        if (!eq.length) return false;
        cuts[i].strict = strict;
        cuts[i].slope = s;
        cuts[i].offset = t;
        cuts[i].test = text("(",ns,strict ? "lt " : "le ",u.proof," ",v.proof," ",eq,")");
        comparisons ~= i;
        after ~= n;
        return true;
    }

    bool read(uint id, uint n, bool checked) {
        foreach (i; 0 .. n) {
            auto draw = node(id);
            Axis c;
            if (draw.op != BoundOp.distributionBind || !weight(a,b,node(draw.a),c.law) ||
                c.law.variance <= Q(0)) return false;
            c.density = inside(node(draw.a).a,BoundOp.lambda);
            if (c.density == absent) return false;
            cuts ~= c;
            names ~= text("x",i);
            id = inside(draw.b,BoundOp.lambda);
            while (node(id).op == BoundOp.conditional) {
                auto choice = node(id);
                if (node(choice.c).op != BoundOp.distributionZero || !comparison(choice.a)) return false;
                id = choice.b;
            }
        }
        if (!comparisons.length) return false;
        id = inside(id,BoundOp.distributionDirac);
        if (checked) id = inside(id,BoundOp.distributionDirac);
        auto used = new bool[n];
        foreach (i; 0 .. n) {
            auto x = node(id), v = node(x.a);
            if (x.op != BoundOp.vectorCons || v.op != BoundOp.variable || v.data >= n ||
                used[v.data]) return false;
            used[v.data] = true;
            columns ~= n-1-v.data;
            id = x.b;
        }
        return node(id).op == BoundOp.vectorNil;
    }

    bool display(ref Collected law, string[] axes, bool normalize) {
        auto session = Session.open();
        auto s = session.arena;
        auto zero = s.real_(0), one = s.real_(1), two = s.real_(2);
        auto pi = s.call(Builtin.pi,[]);
        Parameter[] params;
        string[] measures;
        Term[] means, masses, moments;
        auto prior = one, total = one;
        auto labels = new string[axes.length];
        foreach (i,k; columns) labels[k] = axes[i];
        foreach (i,c; cuts) {
            params ~= Parameter(labels[i],Sort.real_);
            measures ~= "λ[" ~ labels[i] ~ "]";
            auto x = s.variable(Sort.real_,cast(uint)i);
            auto m = s.real_(c.law.mean), v = s.real_(c.law.variance), width = s.mul(two,v);
            Term pdf(Term y) {
                auto exponent = s.neg(s.div(s.pow(s.sub(y,m),2),width));
                return s.div(s.call(Builtin.expR,[exponent]),s.call(Builtin.sqrtR,[s.mul(pi,width)]));
            }
            auto p = pdf(x);
            auto mass = one, drift = zero;
            if (c.test.length) {
                auto g = s.add(s.mul(s.real_(c.slope),x),s.real_(c.offset));
                p = s.mask(c.strict ? s.lt(zero,g) : s.le(zero,g),p);
                auto edge = s.real_(-c.offset/c.slope);
                auto h = s.div(s.sub(edge,m),s.call(Builtin.sqrtR,[width]));
                auto e = s.call(Builtin.erfR,[h]);
                mass = s.div(c.slope > Q(0) ? s.sub(one,e) : s.add(one,e),two);
                drift = s.mul(v,pdf(edge));
                if (c.slope < Q(0)) drift = s.neg(drift);
            }
            total = s.mul(total,mass);
            prior = s.mul(prior,p);
            masses ~= mass;
            means ~= s.add(m,s.div(drift,mass));
            moments ~= s.add(s.mul(m,mass),drift);
        }
        string render(Term t) {
            auto r = simplify(s,t);
            return r.exhausted ? null : Syntax(params).format(s,r.output);
        }
        auto density = render(normalize ? s.div(prior,total) : prior);
        law.successMass = render(total);
        if (!density.length || !law.successMass.length) return false;
        law.mass = normalize ? "1" : law.successMass;
        law.display = "(" ~ density ~ ")·" ~ measures.join("·");
        law.error = "0";
        string[] values;
        foreach (i; columns) {
            auto m = means[i];
            if (!normalize) {
                m = moments[i];
                foreach (j,z; masses) if (i != j) m = s.mul(m,z);
            }
            auto value = render(m);
            if (!value.length) return false;
            values ~= value;
        }
        law.mean = "(" ~ values.join(",") ~ ")";
        return true;
    }

    bool certify(ref Report report, bool checked, bool normalize) {
        auto terms = new ObservedTerms;
        auto n = cast(uint)cuts.length;
        string locals, model, read;
        string[] flags, averages, masses, draws;
        foreach (i,c; cuts) {
            auto def = c.definition();
            auto hp = gaussianWeight(a,b,c.density,cast(uint)i,c.law.mean,c.law.variance);
            if (!def.length || !hp.length) return false;
            auto key = text("cut",i);
            locals ~= text("let ",key," := ",def,"\n  ");
            terms.definitions ~= text("\nnoncomputable def ",key," : ",ns,"Cut := ",def,"\n");
            model ~= text("(",ns,"draw ",key," (fun ",names[i]," =>\n    ");
            draws ~= text("(",ns,"readDraw ",key," ",hp," (fun ",names[i]," =>\n    ");
            flags ~= text(key,".keep ",names[i]);
            averages ~= key ~ ".avg";
            masses ~= key ~ ".mass";
        }
        string close;
        foreach (i; 0 .. n) close ~= "))";
        auto z = "1";
        foreach_reverse (m; masses) z = "(" ~ m ~ " * " ~ z ~ ")";
        string[] pointValues, meanValues;
        foreach (k; columns) {
            pointValues ~= names[k];
            meanValues ~= averages[k];
        }
        model ~= text("(",ns,"finish ",list(flags)," !",list(pointValues),")",close);
        auto ty = report.law.leanType;
        report.law.literal = locals ~ (normalize ? text("Distribution.scaleValue (some ",z,"⁻¹) ",model) : model);
        report.leanMean = locals ~ (normalize ? "!" ~ list(meanValues) :
            text("fun i => ",z," * !",list(meanValues)," i"));
        terms.averageType = ty;
        terms.definitions ~= text("\nnoncomputable def sectionLaw : Option (Distribution.D ",ty,") :=\n  ",model,"\n");
        terms.claim = text(ns,"Read ",checked ? "Distribution.Presentation.dirac" : "id"," @answer@ sectionLaw");
        // If a guard failed before all draws, every continuation of that
        // prefix still integrates to zero. At a surviving leaf all flags hold.
        size_t depth;
        foreach (j,i; comparisons) {
            while (depth < after[j]) read ~= draws[depth++];
            string zero;
            foreach (k; depth .. n)
                zero ~= text("(",ns,"emptyDraw cut",k," (fun ",names[k]," => ");
            zero ~= text("(",ns,"emptyPoint ",list(flags[0 .. i])," ",list(flags[i+1 .. $])," hz)");
            foreach (k; depth .. n) zero ~= "))";
            read ~= text("(",ns,"filter ",cuts[i].test,"\n    (fun hz => ",zero,
                ")\n    (fun ok",i," =>\n    ");
            close ~= "))";
        }
        while (depth < n) read ~= draws[depth++];
        string point = "Known.nil", good = "rfl";
        foreach_reverse (i,c; cuts) {
            point = "(Known.cons rfl " ~ point ~ ")";
            good = text("(",ns,"cons ",c.test.length ? text("ok",i) : "rfl"," ",good,")");
        }
        if (checked) point = "(Known.dirac " ~ point ~ ")";
        terms.evaluation = text(read,"(",ns,"point ",list(flags)," (Known.dirac ",point,") ",good,")",close);
        string score(uint target) {
            string steps;
            foreach (i; 0 .. n) {
                auto arg = text(" cut",i," ",list(flags[0 .. i])," ");
                if (i == target) steps ~= text("(",ns,"coordinate",arg);
                else steps ~= text("(",ns,"constant",arg,
                    target == absent ? "1" : i < target ? averages[target] : names[target]," ");
                steps ~= text("(fun ",names[i]," =>\n    ");
            }
            string leaf = text("(",ns,"leaf ",list(flags)," rfl)");
            foreach (i; 0 .. n) leaf ~= "))";
            return steps ~ leaf;
        }
        auto evaluated = "(evaluated γ ξ ρ)";
        if (normalize || !checked)
            terms.definitions ~= text("\ntheorem sectionMass : ",ns,
                "Score [] sectionLaw (fun _ => 1) ",z," 1 :=\n  ",score(absent),"\n");
        if (!normalize && !checked)
            terms.failure = text("(Distribution.Reported.wholeMass ((",ns,"Read.mass ",evaluated,
                ").trans sectionMass.mass) sectionMass.1.le)");
        if (normalize) {
            terms.law = text("(",ns,checked ? "normalizedMarked " : "normalized ",evaluated," sectionMass)");
        } else terms.law = text("(",ns,checked ? "marked " : "plain ",evaluated,")");
        auto h = text("(",ns,checked ? "success " : "plain ",evaluated,")");
        auto rel = normalize ? "ConditionalMean" : "RawIntegral";
        auto source = checked ? "(Distribution.bindValue @d@ (some some))" : "@d@";
        string[] claims, proofs;
        foreach (i,k; columns) {
            auto f = text("(fun z => z ",i,")");
            claims ~= text("Distribution.",rel," ",source," ",f," (@mean@ ",i,")");
            auto cert = text("(show ",ns,"Score [] sectionLaw ",f," ",z," ",averages[k],
                " from\n    ",score(k),")");
            proofs ~= text("(",ns,normalize ? "mean " : "raw ",h,normalize ? " sectionMass " : " ",cert,")");
        }
        terms.meanClaim = claims.join(" ∧\n    ");
        terms.mean = "⟨" ~ proofs.join(",\n   ") ~ "⟩";
        report.terms = terms;
        return true;
    }
}

package Report gaussianSections(Arena a, FunctionResult result, bool checked, string axis, bool normalize) {
    auto b = result.bindings;
    if (b is null || !b.integrateContinuous() || result.exhausted || result.scalarOnly ||
        result.lowered) return Report.init;
    auto ty = outcomeType(result,checked);
    if (ty == TypeId.init) return Report.init;
    auto t = b.typePool.view(ty);
    if (t.kind != TypeKind.vector || !t.dimension.constant || t.length < 2 || t.length > 16 ||
        b.typePool.view(t.fields[0]).kind != TypeKind.real_) return Report.init;
    auto axes = axis.split(",");
    if (axes.length != t.length) return Report.init;
    auto p = Sections(Walk(a,b));
    if (!p.read(result.reduction.output.id,cast(uint)t.length,checked)) return Report.init;
    auto law = Collected(null,text("(Fin ",t.length," → ℝ)"));
    if (!p.display(law,axes,normalize)) return Report.init;
    auto report = Report(law,normalize ? "Normalized" : "TotalEq",null,null,true);
    return p.certify(report,checked,normalize) ? report : Report.init;
}
