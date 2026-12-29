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
import qsym.rowvalue : WrittenRows, carrierOf, hasRows, isRow;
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

/// The density and moment certificates refer to the very same parameters.
private struct Draw {
    string mass, shifted;
    RealForm center;
    bool normal;
    Rational first, second; // mean and variance, or ordered endpoints
    string valid;

    /// One recurrence prefix serves all powers of a Gaussian in this
    /// score. The nth step retains both consecutive moments, so neither
    /// proofs nor arithmetic expressions branch at the next step.
    private string normalTable(uint degree, out RealForm[] table) {
        auto m = rationalForm(first), v = rationalForm(second);
        table = [rationalForm(Rational(1)),m];
        string lets = text("let μ1 := ",ns,"normalStart ",m.expression," ",valid,"; ");
        RealTerms numbers;
        foreach (n; 1..degree) {
            auto k = rationalForm(Rational(n));
            k.term = text("(.nat ",n,")"); // the Nat cast, also at one
            auto value = RealTerms.added(RealTerms.multiplied(m,table[n]),
                RealTerms.multiplied(RealTerms.multiplied(k,v),table[n-1]));
            if (value.value.words > 128) return null;
            auto next = rationalForm(value.value);
            lets ~= text("let μ",n+1," := ",ns,"normalStep ",next.expression," μ",n,
                " ",numbers.equal(value,next),"; ");
            table ~= next;
        }
        return lets;
    }

    private string uniformPower(uint n, out RealForm answer) {
        auto a = rationalForm(first), b = rationalForm(second);
        auto k = rationalForm(Rational(n+1));
        RealTerms numbers;
        auto numerator = RealTerms.subtracted(RealTerms.raised(b,n+1),RealTerms.raised(a,n+1));
        auto value = numbers.divided(numbers.divided(numerator,k),RealTerms.subtracted(b,a));
        if (value.value.words > 128) return null;
        answer = rationalForm(value.value);
        return text("(",ns,"uniformPower ",valid," ",n," ",numbers.equal(value,answer),")");
    }

    /// Rewrite a univariate polynomial using its coefficients in the
    /// previous variables. Reconstruct both the input expression and the
    /// value of its integral to check the adjacent substitutions in Lean.
    bool eliminate(ref RealTerms reals, size_t i, string name, Polynomial[] coeff,
                   ref RealForm v, ref string proof) {
        auto x = reals.atomForm(i);
        if (coeff.length <= 2) {
            auto a = reals.summed(coeff[1]), b = reals.summed(coeff[0]);
            RealForm at(RealForm t) { return RealTerms.added(RealTerms.multiplied(a,t),b); }
            proof = text("(",ns,"affine ",mass," ",shifted," ",grouped(a.expression)," ",grouped(b.expression),
                "\n      (fun ",name," => ",ns,"convert ",reals.equal(v,at(x))," ",proof,"))");
            v = at(center);
            return true;
        }
        if (first.words > 128 || second.words > 128) return false;
        RealForm[] table;
        string lets;
        if (normal) {
            lets = normalTable(cast(uint)coeff.length-1,table);
            if (!lets.length) return false;
        }
        auto input = rationalForm(Rational(0)), output = input;
        auto integral = "(" ~ ns ~ "empty _)";
        foreach (j,p; coeff) if (p.parts.length) {
            uint n = cast(uint)j;
            auto c = reals.summed(p);
            RealForm moment;
            string value;
            if (!n) {
                moment = rationalForm(Rational(1));
                value = text("(",ns,"powerZero ",mass,")");
            } else if (normal) {
                moment = table[n];
                value = text("(",ns,"normalPower μ",n,")");
            } else {
                value = uniformPower(n,moment);
                if (!value.length) return false;
            }
            integral = text("(",ns,"addPower ",n," ",grouped(c.expression)," ",moment.expression," ",value," ",integral,")");
            input = RealTerms.added(RealTerms.multiplied(c,RealTerms.raised(x,n)),input);
            output = RealTerms.added(RealTerms.multiplied(c,moment),output);
        }
        proof = text("(",lets,ns,"polynomial ",integral,"\n      (fun ",name," => ",
            ns,"convert ",reals.equal(v,input)," ",proof,"))");
        v = output;
        return true;
    }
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
    string leaf(RealForm v, string score, string proof = "rfl") {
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
        foreach_reverse (j,draw; draws) {
            auto i = indices[j];
            auto coeff = new Polynomial[2];
            foreach (part; v.poly.parts) {
                if (part.factor.words > 128) return null;
                uint degree;
                Polynomial.Power[] other;
                foreach (x; part.monomial) {
                    if (x.variable & 1 || x.exponent > 64 || !indices.canFind(x.variable/2)) return null;
                    if (x.variable/2 == i) degree = x.exponent;
                    else other ~= x;
                }
                if (degree >= coeff.length) coeff.length = degree+1;
                coeff[degree].parts ~= Polynomial.Part(other,part.factor);
            }
            foreach (ref p; coeff) p.known = true;
            if (!draw.eliminate(scope_,i,r.draws[j],coeff,v,proof) || proof.length > budget)
                return null;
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
    string visit(OpenValue x, TypeId type, string score = "@here@") {
        alias K = OpenValue.Kind;
        string[] parts;
        auto b = r.b;
        auto pool = b.typePool;
        string extend(string subscore) { return score.replace("@here@",subscore); }
        switch (x.kind) {
            case K.real_: return leaf(x.form,extend("id"));
            case K.exact:
                // The row reader supplies an equality from the embedded
                // value of an exact sort to the RealForm we integrate.
                if (!x.reading.length) return null;
                auto castValue = text("(fun t : ",carrierOf(r.a,b,type)," => (t : ℝ))");
                return leaf(x.form,extend(castValue),"(congrArg some " ~ x.reading ~ ")");
            case K.truth:
                if (!x.holds && !x.fails) return null;
                return leaf(rationalForm(Rational(x.holds ? 1 : 0)),
                    extend("(fun t : Bool => if t then (1 : ℝ) else 0)"));
            case K.list:
                TypeId entry;
                if (!isRow(b,type,entry)) return null;
                foreach (i,v; x.parts)
                    parts ~= visit(v,entry,extend(text("(Distribution.Rows.place @here@ ",i,")")));
                break;
            case K.row: case K.pair:
                for (; x.kind == K.pair; x = x.parts[1]) {
                    auto tuple = pool.view(type);
                    if (tuple.kind != TypeKind.tuple) return null;
                    parts ~= visit(x.parts[0],tuple.fields[0],extend("(fun y => @here@ y.1)"));
                    type = pool.tuple(tuple.fields[1..$]);
                    score = extend("(fun y => @here@ y.2)");
                }
                auto vector = pool.view(type);
                if (x.kind != K.row || vector.kind != TypeKind.vector) return null;
                foreach (i,v; x.parts)
                    parts ~= visit(v,vector.fields[0],extend(text("(fun y => @here@ (y ",i,"))")));
                break;
            default: return null;
        }
        foreach (p; parts) if (!p.length) return null;
        return x.kind == K.list ? "[" ~ parts.join(",") ~ "]" :
            "(" ~ parts.join(",") ~ (parts.length == 1 ? ",)" : ")");
    }

    bool finish(ref Report report, OpenValue x, TypeId type) {
        report.law.mean = visit(x,type);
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
                d.normal = true;
                d.first = g.mean;
                d.second = g.variance;
                d.valid = hv;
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
                d.first = x.lo;
                d.second = x.hi;
                d.valid = x.ordered;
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
        if (!moments.finish(report,value,type)) return Report.init;
    }
    // Raw coordinate proofs are already integrals. Supplying a unit-mass
    // conversion here would treat the whole conjunction as a scalar mean.
    if (!mean || normalize)
        report.terms.unit = checked ? "(" ~ ns ~ "marked_unit " ~ unit ~ ")" : unit;
    return report;
}
