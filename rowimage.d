/// A continuous law mapped into a fixed arrangement of values. Keep one
/// latent coordinate for each draw, even when several entries share it.
module qsym.rowimage;

import qsym.collected : Collected, outcomeType;
import qsym.cylinder : Reading;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : density;
import qsym.ir : Arena, Rational, Sort;
import qsym.openvalue : OpenValue;
import qsym.realdata : Data, parameter;
import qsym.realterm : Closed, Polynomial, RealForm, RealTerms, grouped, rationalForm;
import qsym.report : ObservedTerms, Report;
import qsym.rowvalue : WrittenRows, carrierOf, hasRows;
import qsym.sampletrace : SampleTrace;
import qsym.shownterm : Shown;
import qsym.spec : Parameter;
import qsym.types : TypeId, TypeKind;
import qsym.uniformreport : uniformLaw;
import std.array : join, replace;
import std.conv : text;

@safe:
private enum ns = "Distribution.RowImage.";

/// A row literal includes the entire finite shape. A vector or tuple is
/// distinct from a dynamic array, even if their entries are the same.
private string display(OpenValue v, Reading* r, ref Shown formula) {
    alias K = OpenValue.Kind;
    string[] parts;
    string item(OpenValue x) { return display(x,r,formula); }
    switch (v.kind) {
        case K.real_:
            Data atom(size_t i) {
                auto a = r.e.reals.atoms[i];
                foreach (j,n; r.draws)
                    if (a.expression == n) return Data.of(".fn",Data(parameter(j)),Data(".zero"));
                return Data.init;
            }
            auto t = Data.read(v.form.term).put(&atom);
            return t.known ? formula.number(t) : null;
        case K.exact:
            return v.form.number ? v.form.value.toString : null;
        case K.truth:
            return v.holds ? "1" : v.fails ? "0" : null;
        case K.list:
            foreach (x; v.parts) parts ~= item(x);
            foreach (p; parts) if (!p.length) return null;
            return "[" ~ parts.join(",") ~ "]";
        case K.row: case K.pair:
            for (; v.kind == K.pair; v = v.parts[1]) parts ~= item(v.parts[0]);
            if (v.kind != K.row) return null;
            foreach (x; v.parts) parts ~= item(x);
            foreach (p; parts) if (!p.length) return null;
            return "(" ~ parts.join(",") ~ (parts.length == 1 ? ",)" : ")");
        default: return null;
    }
}

/// The first moment is all we need to integrate an affine expression in
/// this draw. Its coefficients may be polynomials in previous draws.
private struct Draw {
    string mass, shifted;
    RealForm center;
}

private struct ImageMeans {
    Reading* r;
    Draw[] draws;
    bool checked, normalize;
    string unit;
    string[] claims, proofs, numbers;
    size_t budget = 262144;

    /// Integrate in source order, from the innermost kernel out. Collect
    /// coefficients anew at each step and check both equalities, including
    /// the last reduction to the number shown in the output.
    string leaf(RealForm v, string score) {
        if (!v.poly.known || v.poly.parts.length > 64 || proofs.length >= 128) return null;
        RealTerms scope_;
        scope_.atoms = r.e.reals.atoms.dup;
        size_t[] indices;
        foreach (name; r.draws) {
            size_t i;
            while (i < scope_.atoms.length && scope_.atoms[i].expression != name) ++i;
            if (i == scope_.atoms.length) return null;
            indices ~= i;
        }
        import std.algorithm.searching : canFind;
        foreach (i, ref a; scope_.atoms) if (!indices.canFind(i)) a.expression = "0";
        string proof = "rfl";
        foreach_reverse (j,draw; draws) {
            auto i = indices[j];
            Polynomial slope, intercept;
            slope.known = intercept.known = true;
            foreach (part; v.poly.parts) {
                bool reads;
                Polynomial.Power[] other;
                foreach (x; part.monomial) {
                    if (x.variable & 1 || x.exponent != 1 || !indices.canFind(x.variable/2)) return null;
                    if (x.variable/2 == i) reads = true;
                    else other ~= x;
                }
                if (reads) slope.parts ~= Polynomial.Part(other,part.factor);
                else intercept.parts ~= part;
            }
            auto a = scope_.summed(slope), b = scope_.summed(intercept);
            RealForm at(RealForm x) { return RealTerms.added(RealTerms.multiplied(a,x),b); }
            auto h = scope_.equal(v,at(scope_.atomForm(i)));
            proof = text("(",ns,"affine ",draw.mass," ",draw.shifted," ",grouped(a.expression)," ",grouped(b.expression),
                "\n      (fun ",r.draws[j]," => ",ns,"convert ",h," ",proof,"))");
            if (proof.length > budget) return null;
            v = at(draw.center);
            scope_.atoms[i].expression = "0";
        }
        Rational q;
        if (!v.becomes(q) || q.words > 128) return null;
        auto answer = rationalForm(q);
        auto h = scope_.equal(v,answer);
        auto success = checked ? "(evaluated γ ξ ρ).success" : "(evaluated γ ξ ρ)";
        auto target = checked ? "(Distribution.bindValue @d@ (some some))" : "@d@";
        claims ~= text("Distribution.",normalize ? "ConditionalMean " : "RawIntegral ",target," ",score," (@mean@ ",numbers.length,")");
        proofs ~= text("(",ns,normalize ? "mean " : "raw ",success," ",normalize ? unit : "",
            "\n      (",ns,"convert ",h," ",proof,"))");
        if (proofs[$-1].length > budget) return null;
        budget -= proofs[$-1].length;
        numbers ~= answer.expression;
        return q.toString;
    }

    /// A partial array lookup becomes a total scalar score by giving
    /// absent coordinates weight zero. The image proves all selected
    /// positions present; no law is assumed for an arbitrary input row.
    string visit(OpenValue x, string score = "@here@") {
        alias K = OpenValue.Kind;
        string[] parts;
        string extend(string subscore) { return score.replace("@here@",subscore); }
        switch (x.kind) {
            case K.real_: return leaf(x.form,extend("id"));
            case K.list:
                foreach (i,v; x.parts)
                    parts ~= visit(v,extend(text("(Distribution.Rows.place @here@ ",i,")")));
                break;
            case K.row: case K.pair:
                for (; x.kind == K.pair; x = x.parts[1]) {
                    parts ~= visit(x.parts[0],extend("(fun y => @here@ y.1)"));
                    score = extend("(fun y => @here@ y.2)");
                }
                if (x.kind != K.row) return null;
                foreach (i,v; x.parts)
                    parts ~= visit(v,extend(text("(fun y => @here@ (y ",i,"))")));
                break;
            default: return null;
        }
        foreach (p; parts) if (!p.length) return null;
        return x.kind == K.list ? "[" ~ parts.join(",") ~ "]" :
            "(" ~ parts.join(",") ~ (parts.length == 1 ? ",)" : ")");
    }

    bool finish(ref Report report, OpenValue x) {
        report.law.mean = visit(x);
        if (!report.law.mean.length || !numbers.length) return false;
        report.leanMean = "![" ~ numbers.join(", ") ~ "]";
        auto terms = report.terms;
        terms.averageType = text("Fin ",numbers.length," → ℝ");
        terms.meanClaim = claims.join(" ∧\n    ");
        terms.mean = proofs.length == 1 ? proofs[0] : "⟨" ~ proofs.join(",\n    ") ~ "⟩";
        return true;
    }
}

/// Read each coordinate using the existing row evaluator, which proves
/// every in-bounds lookup and the absence of every out-of-bounds entry.
/// The law remains an ordered image. Output coordinates need not be
/// independent and can be nonlinear functions of the input coordinates.
package Report rowImage(Arena a, FunctionResult result, bool checked, bool mean = false, bool normalize = true) {
    auto b = result.bindings;
    auto type = outcomeType(result,checked);
    if (type == TypeId.init || mean && !hasRows(b,type)) return Report.init;
    auto kind = b.typePool.view(type).kind;
    if (kind != TypeKind.vector && kind != TypeKind.tuple) return Report.init;
    SampleTrace trace;
    if (!trace.read(a,result,checked,16,false,true) || trace.guard != trace.absent)
        return Report.init;
    auto r = new Reading(a,b);
    r.withFunctions();
    r.e.variables = trace.evaluation.variables;
    r.e.reals = trace.evaluation.reals;
    r.draws = trace.names;
    auto rows = new WrittenRows(a,b,null,r);
    r.e.rows = &rows.read;
    OpenValue value;
    Data condition;
    if (!r.value(trace.result,value,condition) || condition.known || !value.value.length ||
        !value.proof.length || value.proof.length > 262144 || rows.lengths.length)
        return Report.init;
    Parameter[] names;
    foreach (name; trace.names) names ~= Parameter(name,Sort.real_);
    auto formula = Shown(a,b,null,names);
    foreach (i; 0..names.length) formula.parameters ~= a.variable(Sort.real_,cast(uint)i);
    auto output = display(value,r,formula);
    auto carrier = carrierOf(a,b,type);
    if (!output.length || !carrier.length) return Report.init;

    auto image = "(some (Distribution.Presentation.dirac (" ~ value.value ~ " : " ~ carrier ~ ")))";
    string unit = "rfl";
    string[] measures;
    Draw[] draws;
    size_t normal = trace.normals.length, box = trace.boxes.length;
    foreach_reverse (i,name; trace.names) {
        string literal, law, mass;
        Draw d;
        if (trace.normalDraw[i]) {
            auto g = trace.normals[--normal];
            auto hv = Closed.positive(text("(",g.variance,")"));
            if (!hv.length) return Report.init;
            literal = text("Distribution.Convolution.law (Distribution.Gaussian.pdf (",g.mean,") (",g.variance,"))");
            law = density(g.mean,g.variance,name) ~ "·λ[" ~ name ~ "]";
            mass = text("(Distribution.Gaussian.mass_one (",g.mean,") ",hv,")");
            if (mean) {
                d.center = rationalForm(g.mean);
                d.shifted = text("(Distribution.Gaussian.shift_mean (",g.mean,") ",hv,")");
            }
        } else {
            auto x = trace.boxes[--box];
            auto u = uniformLaw(x);
            if (!x.ordered.length) return Report.init;
            literal = u.literal;
            law = u.display.replace("@axis@",name);
            mass = "(Distribution.Uniform.mass_one " ~ x.ordered ~ ")";
            if (mean) {
                d.center = r.e.reals.divided(RealTerms.added(rationalForm(x.lo),rationalForm(x.hi)),rationalForm(Rational(2)));
                d.shifted = "(Distribution.Uniform.shift_mean " ~ x.ordered ~ ")";
            }
        }
        if (mean) {
            d.mass = mass;
            draws = d ~ draws;
        }
        image = text("(Distribution.bindValue (",literal,") (some (fun ",name," => ",image,")))");
        unit = text("(",ns,"unit ",mass," (fun ",name," => ",unit,"))");
        measures = law ~ measures;
    }
    auto inputs = trace.names.join(",");
    if (trace.names.length > 1) inputs = "(" ~ inputs ~ ")";
    auto shown = text("(",inputs,"↦",output,")∗(",measures.join("·"),")[@axis@]");
    auto law = Collected(shown,carrier,image,"1",null,null,"0","1");
    auto report = Report(law,"TotalEq",null,null,true);
    auto test = trace.finish(value.proof);
    report.terms = new ObservedTerms(checked ? "(" ~ ns ~ "marked " ~ test ~ ")" : test);
    if (mean) {
        auto terms = report.terms;
        terms.claim = (checked ? ns ~ "Maps" : "Distribution.TotalEq") ~ " @answer@ displayed";
        terms.evaluation = test;
        terms.law = checked ? "(" ~ ns ~ "marked (evaluated γ ξ ρ))" : "(evaluated γ ξ ρ)";
        auto moments = ImageMeans(r,draws,checked,normalize,unit);
        if (!moments.finish(report,value)) return Report.init;
    }
    // Raw coordinate proofs are already integrals. Supplying a unit-mass
    // conversion here would treat the whole conjunction as a scalar mean.
    if (!mean || normalize)
        report.terms.unit = checked ? "(" ~ ns ~ "marked_unit " ~ unit ~ ")" : unit;
    return report;
}
