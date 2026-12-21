module qsym.ratios;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, weight;
import qsym.ir : Arena, Builtin, Op, Rational, Session, Sort;
import qsym.orbit : Reader;
import qsym.report : Report;
import qsym.uniformreport : Interval, interval;
import std.conv : text;

@safe:

/// Read an affine function of X / Y, including (a*X+b*Y)/Y.
/// Coefficients of the numerator can share the denominator's draw.
/// The guard and the unique inverse must refer to that same coordinate.
private bool quotient(Reader r, uint id, uint denominator, out Rational slope, out Rational offset) {
    auto scale = Rational(1);
    Reader.Affine numerator;
    bool found, inverse;
    uint[] factors = [id];
    uint budget = 128;
    while (factors.length) {
        if (!budget--) return false;
        auto i = factors[$-1];
        factors.length--;
        auto n = r.node(i);
        Rational c;
        if (r.constant(i,c)) {
            scale = scale*c;
            if (scale.zero || scale.words>64) return false;
        } else if (n.op == BoundOp.primitive && r.a.view(r.a.at(n.data)).op == Op.inv) {
            if (inverse || !r.local(n.a,denominator)) return false;
            inverse = true;
        } else if (n.op == BoundOp.primitive && r.a.view(r.a.at(n.data)).op == Op.mul) {
            factors ~= n.a;
            factors ~= n.b;
        } else {
            if (found || !r.affine(i,2,numerator) || !numerator.offset.zero) return false;
            found = true;
        }
    }
    if (!found || !inverse) return false;
    slope = scale*numerator.slope[1-denominator];
    offset = scale*numerator.slope[denominator];
    return !slope.zero && slope.words<=64 && offset.words<=64;
}

/// Keep the denominator fixed while composing linear postprocessing.
/// Independent applications may reuse a ratio, so combine their slopes
/// before squaring to obtain the scale of the output law.
private bool image(Reader r, uint root, uint denominator, out Rational slope, out Rational offset) {
    struct Term {
        uint id;
        Rational scale;
    }
    Term[] terms = [Term(root,Rational(1))];
    uint budget = 128;
    while (terms.length) {
        if (!budget--) return false;
        auto term = terms[$-1];
        terms.length--;
        auto n = r.node(term.id);
        Rational c,u,v;
        auto mul = n.op==BoundOp.primitive && r.a.view(r.a.at(n.data)).op==Op.mul;
        auto left = mul && r.constant(n.a,c);
        if (n.op==BoundOp.scalar && r.constant(term.id,c)) {
            offset = offset + term.scale*c;
        } else if (n.op==BoundOp.primitive && r.a.view(r.a.at(n.data)).op==Op.add) {
            terms ~= Term(n.a,term.scale);
            terms ~= Term(n.b,term.scale);
        } else if (mul && (left || r.constant(n.b,c))) {
            auto scale = term.scale*c;
            if (scale.words>64) return false;
            terms ~= Term(left ? n.b : n.a,scale);
        } else {
            if (!quotient(r,term.id,denominator,u,v)) return false;
            slope = slope + term.scale*u;
            offset = offset + term.scale*v;
        }
        if (slope.words>64 || offset.words>64) return false;
    }
    return !slope.zero;
}

private string cauchy(Rational offset, Rational d) {
    import qsym.simplify : simplify;
    import qsym.spec : Parameter;
    import qsym.text : Syntax;
    auto session = Session.open(), a = session.arena;
    auto z = a.variable(Sort.real_,0), x = a.sub(z,a.real_(offset));
    auto s = a.real_(d);
    auto p = a.mul(a.call(Builtin.sqrtR,[s]),a.inv(a.add(a.pow(x,2),s)));
    auto density = simplify(a,a.mul(p,a.inv(a.call(Builtin.pi,[]))));
    if (density.exhausted) return null;
    return "(" ~ Syntax([Parameter("@axis@",Sort.real_)]).format(a,density.output) ~ ")";
}

private string symmetric(Rational b, Rational d) {
    enum z = "@axis@";
    auto x = b.zero ? z : text("(",z,b>Rational(0)?"":"+",-b,")");
    auto lo = (b-d).toString, hi = (b+d).toString;
    auto inside = (Rational(4)*d).inverse;
    auto outside = d/Rational(4);
    return text("([",z,"<",lo,"∨",hi,"<",z,"]·((",x,"^2)⁻¹·(",outside,"))+[",
        lo,"≤",z,"∧",z,"≤",hi,"]·(",inside,"))");
}

/// Observe the checked two-coordinate kernel on bounded tests. In
/// particular this cannot justify a mean or a rewrite under another bind.
package Report affineRatioReport(Arena a, FunctionResult result) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted ||
        b.context(result.reduction.output)!=b.empty() ||
        outcomeType(result,true)!=b.scalarType(Sort.real_)) return Report.init;
    auto r = Reader(a,b);
    auto outer = r.node(result.reduction.output.id);
    if (outer.op!=BoundOp.distributionBind || r.node(outer.b).op!=BoundOp.lambda) return Report.init;
    auto inner = r.node(r.node(outer.b).a);
    if (inner.op!=BoundOp.distributionBind || r.node(inner.b).op!=BoundOp.lambda) return Report.init;
    auto row = r.node(r.node(inner.b).a);
    if (row.op!=BoundOp.conditional) return Report.init;
    auto test = r.node(row.a), yes = r.node(row.b), no = r.node(row.c);
    if (test.op!=BoundOp.primitive || a.view(a.at(test.data)).op!=Op.nonzero ||
        no.op!=BoundOp.distributionDirac || r.node(no.a).op!=BoundOp.distributionZero ||
        yes.op!=BoundOp.distributionDirac || r.node(yes.a).op!=BoundOp.distributionDirac)
        return Report.init;
    uint denominator = r.local(test.a,0) ? 0 : r.local(test.a,1) ? 1 : uint.max;
    if (denominator==uint.max) return Report.init;
    auto numeratorDraw = denominator ? inner.a : outer.a;
    auto denominatorDraw = denominator ? outer.a : inner.a;
    Rational slope, shift;
    if (!image(r,r.node(yes.a).a,denominator,slope,shift)) return Report.init;

    Gaussian p,q;
    Interval i,j;
    string kind, name, density;
    Rational v,w,d;
    if (weight(a,b,r.node(numeratorDraw),p) && weight(a,b,r.node(denominatorDraw),q) && p.mean.zero && q.mean.zero) {
        v = p.variance;
        w = q.variance;
        d = slope*slope*v/w;
        kind = "gaussian";
        name = "cauchy";
        density = cauchy(shift,d);
    } else if (interval(a,b,numeratorDraw,i) && interval(a,b,denominatorDraw,j) && i.lo==-i.hi && j.lo==-j.hi) {
        v = i.hi;
        w = j.hi;
        d = (slope<Rational(0) ? -slope : slope)*v/w;
        kind = "uniform";
        name = "symmetric";
        density = symmetric(shift,d);
    } else return Report.init;
    if (!density.length) return Report.init;
    enum ns = "Distribution.AffineRatio.";
    auto args = text(" (",v,") (",w,") (",slope,") (",shift,") (",d,")");
    auto literal = text("Distribution.Convolution.law (",ns,name," (",shift,") (",d,"))");
    auto law = Collected(density ~ "·λ[@axis@]","ℝ",literal,"1",null,null,"0","1");
    law.density = density;
    auto mass = "unfold errorProbability\n  rw [Distribution.Marks.mass]\n  apply " ~ ns ~ kind ~
        "Mass" ~ args ~ " <;> norm_num";
    return Report(law,"MarkedBoundedEq","qsym_ratio_" ~ kind ~ (denominator ? "_reverse" : "") ~ args,null,true,mass);
}
