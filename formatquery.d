module qsym.formatquery;

import qsym.binding : Bindings, BoundOp, BoundTerm;
import qsym.collected : outcomeType;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Sort, Term;
import qsym.statistics : numericScore;
import qsym.types : TypeId;
import std.exception : enforce;

@safe:

enum Query { measure, mean, cdf, error }

/// Build the defining query on the original input DAG. In particular, a free
/// scalar can remain in the result when there is no closed numeric report.
/// The returned reduction carries its own exportable certificate, starting
/// at the query itself. Only the ordinary qsym normalizer evaluates it.
FunctionResult project(Arena a, FunctionResult result, bool markers, Query kind,
                       bool normalize = true, Term axis = Term.init) {
    auto ty = outcomeType(result, markers);
    enforce(ty != TypeId.init, "expected a distribution for the requested projection");
    auto b = result.bindings, ctx = b.empty(), original = result.original;
    FunctionResult finish(BoundTerm query) {
        // The projection starts at the original input again, so it
        // must have room to replay the source reduction as well.
        uint budget = result.reduction.steps > 4096 ? 32768 : 4096;
        auto reduction = b.normalize(query,budget,true);
        b.finishScalarChoice(reduction,budget);
        if (!reduction.exhausted && b.integrateContinuous() && b.containsFixed(reduction.output.id))
            reduction = b.eliminatePaths(reduction);
        return FunctionResult(b,query,reduction);
    }
    auto zero = a.real_(0), one = a.real_(1);
    BoundTerm mass(BoundTerm d) {
        return b.distribution(b.context(d), BoundOp.distributionMass, [d]);
    }
    BoundTerm indicator(BoundTerm p) {
        return b.primitive(a.mask(a.boolean(true), one), [p, b.scalar(b.context(p), one)]);
    }
    BoundTerm nonzero(BoundTerm x) {
        return b.primitive(a.nonzero(one), [x]);
    }
    BoundTerm value = original;
    if (kind == Query.error) {
        if (!markers) value = b.scalar(ctx, zero);
        else {
            auto inner = b.push(ctx, b.typePool.distribution(ty));
            auto present = nonzero(mass(b.variable(inner, 0)));
            auto failed = b.primitive(a.not_(a.boolean(true)), [present]);
            value = mass(b.distribution(ctx, BoundOp.distributionWeight,
                                        [b.lambda(indicator(failed)), original]));
        }
    } else if (markers) {
        auto inner = b.push(ctx, b.typePool.distribution(ty));
        value = b.distribution(ctx, BoundOp.distributionBind,
                               [original, b.lambda(b.variable(inner, 0))]);
    }
    // A conditional mean divides by successful mass. The CDF and the law
    // retain their shares of all terminating outcomes, including errors.
    auto denominator = kind == Query.mean ? value : original;
    if (kind == Query.mean) {
        import qsym.statistics : mapScores;
        auto inverse = normalize ? b.primitive(a.inv(one), [mass(denominator)]) : BoundTerm.init;
        auto joint = value;
        value = mapScores(a,b,ty,(score) {
            auto moment = mass(b.distribution(ctx, BoundOp.distributionWeight, [b.lambda(score), joint]));
            return normalize ? b.primitive(a.mul(one,one,true), [moment,inverse]) : moment;
        });
        enforce(value != BoundTerm.init, "expected real numbers or a product of real numbers");
        // Each component already has its own weighted score and divisor.
        return finish(value);
    }
    if (kind == Query.cdf) {
        Sort sort;
        enforce(b.typePool.scalarSort(ty, sort) && sort != Sort.complex,
                "this query requires a real-valued scalar result");
        auto score = numericScore(a, b, ty, sort);
        enforce(axis != Term.init && a.sort(axis) == Sort.real_, "a CDF requires a real axis");
        auto threshold = b.scalar(b.context(score), axis);
        score = indicator(b.primitive(a.le(zero, one), [score, threshold]));
        value = mass(b.distribution(ctx, BoundOp.distributionWeight, [b.lambda(score), value]));
    }
    if (normalize) {
        auto total = mass(denominator);
        auto inverse = b.primitive(a.inv(one), [total]);
        if (kind == Query.measure)
            value = b.distribution(ctx, BoundOp.distributionScale, [inverse, value]);
        else value = b.primitive(a.mul(one, one, true), [value, inverse]);
        // Zero evidence gives an empty success law and unit error probability.
        auto empty = kind == Query.measure ? b.distribution(ctx, BoundOp.distributionZero, [], ty)
                                           : b.scalar(ctx, kind == Query.error ? one : zero);
        value = b.conditional(nonzero(total), value, empty);
    }
    return finish(value);
}

/// Terminal scalar queries already specify the real codomain. Avoid a
/// redundant real type annotation on literal answers and vector entries.
/// Preserve the typed printer inside residual kernels and expressions.
string formatProjection(Arena a, ref FunctionSyntax syntax, FunctionResult result) {
    import qsym.ir : Number;
    import std.array : join;
    auto b = result.bindings;
    string visit(BoundTerm t) {
        auto n = b.node(t);
        Number q;
        if (n.op == BoundOp.scalar && b.type(t) == b.scalarType(Sort.real_) &&
            b.literalNumber(a.at(n.data),q) && q.im.zero) return q.re.toString;
        if (n.op == BoundOp.vectorCons) {
            string[] fields;
            for (; n.op == BoundOp.vectorCons; n = b.node(b.at(n.b)))
                fields ~= visit(b.at(n.a));
            if (n.op == BoundOp.vectorNil)
                return "(" ~ fields.join(",") ~ (fields.length == 1 ? ",)" : ")");
        }
        auto view = result;
        view.reduction.output = t;
        return syntax.format(a,view);
    }
    return visit(result.reduction.output);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    import std.algorithm : canFind;
    auto session = Session.open(), a = session.arena;
    FunctionSyntax syntax;
    syntax.declare("x:ℝ");
    auto input = syntax.run(a, "δ(x^2+1/2)");
    auto mean = project(a, input, false, Query.mean);
    assert(syntax.format(a, mean) == "x^2+1/2");
    assert(syntax.exportCertificate(a, mean).canFind("Binding.Reduction.sound"));
    auto law = syntax.run(a, "addD(scaleD(1/4,δ(δ(true))),scaleD(1/2,δ(zeroD(𝔹))))");
    string view(Query kind, bool normalize = true) {
        auto value = project(a, law, true, kind, normalize, a.real_(1));
        return syntax.format(a, value);
    }
    assert(view(Query.error) == "(2/3:ℝ)");
    assert(view(Query.mean) == "(1:ℝ)");
    assert(view(Query.mean, false) == "(1/4:ℝ)");
    assert(view(Query.cdf) == "(1/3:ℝ)");
}

unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    FunctionSyntax syntax;
    syntax.declare("u:ℝ");
    string mean(string law) {
        auto input = syntax.run(a,law);
        return formatProjection(a,syntax,project(a,input,false,Query.mean));
    }
    assert(mean("δ(1/2)") == "1/2");
    assert(mean("δ((1/2,u))") == "(1/2,u)");
    assert(mean("δ((1,2))") == "(1,2)");
}

/// A higher-order argument is an input kernel. A checked result exposes
/// two scalar coordinates of its law, including on callbacks that reject.
/// Recognize only the constant-one observation and the exact empty-marker
/// indicator. Leave any computed distribution or different score explicit.
package string callbackMass(Arena a, Bindings b, BoundTerm source, out BoundTerm call) {
    import qsym.ir : Op, Builtin, Number;
    import qsym.types : TypeKind;
    auto node = (uint i) => b.node(b.at(i));
    bool primitive(uint i, Op op) {
        auto x = node(i);
        return x.op == BoundOp.primitive && a.view(a.at(x.data)).op == op;
    }
    bool indicator(uint i) {
        if (node(i).op != BoundOp.lambda) return false;
        i = node(i).a;
        while (primitive(i,Op.builtin)) {
            auto op = a.view(a.at(node(i).data)).value;
            if (op != Builtin.castQR && op != Builtin.castZQ && op != Builtin.castNZ) return false;
            i = node(i).a;
        }
        if (!primitive(i,Op.mask)) return false;
        auto one = node(node(i).b);
        Number value;
        if (one.op != BoundOp.scalar || !b.literalNumber(a.at(one.data),value) ||
            !value.re.one || !value.im.zero) return false;
        i = node(i).a;
        if (!primitive(i,Op.not_) || !primitive(node(i).a,Op.nonzero)) return false;
        auto mass = node(node(node(i).a).a);
        return mass.op == BoundOp.distributionMass && node(mass.a).op == BoundOp.variable && node(mass.a).data == 0;
    }
    auto n = b.node(source);
    bool errors = n.op == BoundOp.distributionWeight;
    if (errors && !indicator(n.a)) return null;
    call = errors ? b.at(n.b) : source;
    auto c = b.node(call);
    if (c.op != BoundOp.apply || node(c.a).op != BoundOp.global) return null;
    auto element = b.typePool.view(b.type(call)).fields[0];
    if (b.typePool.view(element).kind != TypeKind.distribution) return null;
    return errors ? ".errorMass" : ".totalMass";
}
