module qsym.gaussianweight;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort, Term;
import qsym.orbit : Reader;
import qsym.report : Report;
import qsym.simplify : simplify;
import qsym.spec : Parameter;
import qsym.text : Syntax;
import std.conv : text;
@safe:

/// Logarithmic coefficients on one axis. Retain every constant scale:
/// the observation is raw, so two proportional densities are distinguishable.
private struct Kernel {
    Reader r;
    Term curvature, linear, constant, squareDenominator;
    uint factors, squares;

    bool rationalRoot(uint id) {
        auto a = r.a;
        auto n = a.view(a.at(id));
        Number x;
        return n.op == Op.builtin && n.value == Builtin.sqrtR &&
            r.b.literalNumber(a.at(n.a),x) && x.re > Rational(0) && x.re.words <= 32;
    }

    // Recognize a closed positive product and count its factors of π.
    bool product(uint id, ref uint circles) {
        if (!r.budget) return false;
        --r.budget;
        auto a = r.a, t = a.at(id), n = a.view(t);
        Number x;
        if (r.b.literalNumber(t,x)) return x.re > Rational(0) && x.re.words <= 32;
        if (n.op == Op.mul) return product(n.a,circles) && product(n.b,circles);
        if (n.op == Op.builtin && n.value == Builtin.pi) { ++circles; return true; }
        return rationalRoot(id);
    }

    bool scale(uint id) {
        if (!r.budget) return false;
        --r.budget;
        auto a = r.a, t = a.at(id), n = a.view(t);
        if (n.op == Op.mul) return scale(n.a) && scale(n.b);
        Number x;
        if (r.b.literalNumber(t,x)) {
            if (x.re <= Rational(0) || x.re.words > 32) return false;
            squareDenominator = a.div(squareDenominator,a.pow(t,2));
            return true;
        }
        if (n.op != Op.inv) return false;
        auto root = a.view(a.at(n.a));
        uint circles;
        if (root.op != Op.builtin || root.value != Builtin.sqrtR || !product(root.a,circles)) return false;
        squareDenominator = a.mul(squareDenominator,a.at(root.a));
        factors += circles;
        return true;
    }

    // Read a scaled square through products. Require the signs of all
    // curvature terms separately before inverting their sum.
    bool exponent(uint id, ref Term k, ref bool minus, ref uint base) {
        if (!r.budget) return false;
        --r.budget;
        auto a = r.a;
        auto n = r.node(id);
        if (n.op == BoundOp.scalar) {
            auto x = a.at(n.data);
            Number q;
            if (r.b.literalNumber(x,q)) {
                if (q.re.zero || q.re.words > 32) return false;
                if (q.re < Rational(0)) minus = !minus;
            } else if (!rationalRoot(n.data)) return false;
            k = a.mul(k,x);
            return true;
        }
        if (n.op != BoundOp.primitive) return false;
        auto op = a.view(a.at(n.data));
        if (op.op == Op.mul) return exponent(n.a,k,minus,base) && exponent(n.b,k,minus,base);
        if (op.op != Op.pow || op.value != 2 || base != uint.max) return false;
        base = n.a;
        return true;
    }

    bool factor(uint id) {
        if (!r.budget) return false;
        --r.budget;
        auto a = r.a;
        auto n = r.node(id);
        if (n.op == BoundOp.scalar) return scale(n.data);
        if (n.op != BoundOp.primitive) return false;
        auto op = a.view(a.at(n.data));
        if (op.op == Op.mul) return factor(n.a) && factor(n.b);
        if (op.op != Op.builtin || op.value != Builtin.expR) return false;
        auto k = a.real_(1);
        bool minus;
        uint base = uint.max;
        Rational b, m;
        if (!exponent(n.a,k,minus,base) || !minus || base == uint.max ||
            !r.linear(base,b,m) || m.zero || b.words > 32 || m.words > 32) return false;
        ++squares;
        curvature = a.sub(curvature,a.mul(k,a.real_(m*m)));
        linear = a.add(linear,a.mul(k,a.real_(Rational(2)*b*m)));
        constant = a.add(constant,a.mul(k,a.real_(b*b)));
        return true;
    }

    // Depend only on the algebraic closure used by the scalar simplifier.
    // Leave other closed forms to the generic terminal observation.
    string literal(Term t, ref uint fuel) {
        if (!fuel) return null;
        --fuel;
        auto a = r.a, n = a.view(t);
        Number x;
        if (r.b.literalNumber(t,x) && x.re.words <= 96) return text("(",x.re," : ℝ)");
        if (n.op == Op.builtin && n.value == Builtin.pi) return "Real.pi";
        if (n.op == Op.mul || n.op == Op.add) {
            auto l = literal(a.at(n.a),fuel), h = literal(a.at(n.b),fuel);
            if (l && h) return text("(",l,n.op == Op.mul ? " * " : " + ",h,")");
        } else if (rationalRoot(t.id)) {
            auto arg = literal(a.at(n.a),fuel);
            if (arg) return "(Real.sqrt " ~ arg ~ ")";
        } else if (n.op == Op.pow) {
            auto arg = literal(a.at(n.a),fuel);
            if (arg && n.value <= 16) return text("(",arg," ^ ",n.value,")");
        }
        return null;
    }

    bool exhausted;

    Term reduce(Term t) {
        auto result = simplify(r.a,t);
        if (result.exhausted) exhausted = true;
        return result.output;
    }

    Report present(bool normalize, Rational slope, Rational offset) {
        if (!squares || !factors) return Report.init;
        auto a = r.a, pi = a.call(Builtin.pi,[]), two = a.real_(2);
        auto p = reduce(a.mul(two,curvature));
        auto v = reduce(a.inv(p));
        auto m = reduce(a.mul(v,linear));
        auto c = reduce(a.add(constant,a.div(a.mul(linear,m),two)));
        auto k = reduce(curvature);
        auto d = reduce(a.div(a.mul(squareDenominator,p),a.mul(two,pi)));
        // The vertex value and total mass are invariant under any
        // invertible affine change of coordinate. Push only the mean
        // and variance forward, and rescale the two curvatures.
        if (!slope.one || !offset.zero) {
            auto s = a.real_(slope*slope);
            m = reduce(a.add(a.mul(a.real_(slope),m),a.real_(offset)));
            v = reduce(a.mul(v,s));
            p = reduce(a.div(p,s));
            k = reduce(a.div(k,s));
        }
        if (exhausted) return Report.init;
        string[] args;
        uint budget = 256;
        foreach (t; [p,v,m,c,k,d]) {
            auto s = literal(t,budget);
            if (!s.length) return Report.init;
            args ~= s;
        }
        import std.array : join;
        auto x = "@axis@";
        auto axis = a.variable(Sort.real_,0);
        auto exponent = a.neg(a.mul(k,a.pow(reduce(a.sub(axis,m)),2)));
        if (exhausted) return Report.init;
        auto prefactor = a.inv(a.call(Builtin.sqrtR,[a.mul(a.mul(two,v),pi)]));
        if (!normalize) {
            exponent = a.add(exponent,c);
            prefactor = a.mul(prefactor,a.inv(a.call(Builtin.sqrtR,[d])));
        }
        auto txt = Syntax([Parameter(x,Sort.real_)]).format(a,
            a.mul(prefactor,a.call(Builtin.expR,[exponent])));
        auto pdf = "(" ~ txt ~ ")";
        auto proof = "qsym_gauss_eval\n  ";
        auto image = text(" (",slope," : ℝ) (",offset," : ℝ)");
        if (normalize) {
            auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",
                "Distribution.Convolution.law (Distribution.Gaussian.pdf " ~
                args[2] ~ " " ~ args[1] ~ ")","1",null,null,"0","1");
            law.density = pdf;
            proof ~= "qsym_gaussian_condition " ~ args[0] ~ " " ~ args[3..$].join(" ") ~ image;
            return Report(law,"MarkedBoundedNormalized",proof,null,true);
        }
        auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",
            "Distribution.Gaussian.Raw.law " ~ args[1..$].join(" "),null,null,null,"0");
        law.density = pdf;
        return Report(law,"MarkedBoundedEq",proof ~ "qsym_raw_gaussian " ~ args[0] ~ image,null,true);
    }
}

package Report gaussianWeight(Arena a, FunctionResult result, bool normalize) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted || !b.integrateContinuous() ||
        b.context(result.reduction.output) != b.empty() ||
        outcomeType(result,true) != b.scalarType(Sort.real_)) return Report.init;
    auto r = Reader(a,b);
    auto n = b.node(result.reduction.output);
    if (n.op != BoundOp.distributionBind || r.node(n.b).op != BoundOp.lambda) return Report.init;
    auto q = r.node(n.a);
    if (q.op != BoundOp.distributionWeight || r.node(q.a).op != BoundOp.lambda ||
        r.node(q.b).op != BoundOp.distributionLebesgue) return Report.init;
    auto z = a.real_(0);
    auto info = Kernel(r,z,z,z,a.real_(1));
    if (!info.factor(r.node(q.a).a)) return Report.init;
    auto p = r.node(r.node(n.b).a);
    if (p.op != BoundOp.distributionScale) return Report.init;
    while (p.op == BoundOp.distributionScale) {
        if (!info.factor(p.a)) return Report.init;
        p = r.node(p.b);
    }
    Rational offset, slope;
    if (p.op != BoundOp.distributionDirac || r.node(p.a).op != BoundOp.distributionDirac ||
        !info.r.linear(r.node(p.a).a,offset,slope) || slope.zero ||
        offset.words > 32 || slope.words > 32) return Report.init;
    return info.present(normalize,slope,offset);
}
