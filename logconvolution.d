module qsym.logconvolution;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational, Sort;
import qsym.orbit : Reader, LatticeCDF;
import qsym.report : Report;
import qsym.uniformreport : Interval, interval;
import std.algorithm : min, max;
import std.conv : text;

@safe:

/// A uniform axis seen in logarithmic coordinates. The sign of the slope
/// determines which endpoint becomes the lower bound.
package struct Axis {
    Interval box, logs;
    Rational slope, offset;
    bool mapped, used;

    bool input(ref Reader r, uint id) {
        if (interval(r.a,r.b,id,box)) return true;
        auto d = r.node(id);
        if (d.op != BoundOp.distributionBind || !interval(r.a,r.b,d.a,box) ||
            r.node(d.b).op != BoundOp.lambda) return false;
        auto point = r.node(r.node(d.b).a);
        if (point.op != BoundOp.distributionDirac) return false;
        Reader.AffineForm!2 p;
        if (!exponential(r,point.a,1,p) || !transform(p.slope[0],p.offset)) return false;
        mapped = true;
        return true;
    }


    bool transform(Rational m, Rational k) {
        if (m.zero || m.words > 32 || k.words > 32) return false;
        auto l = m*box.lo+k, h = m*box.hi+k;
        if (l.words > 64 || h.words > 64) return false;
        logs = Interval(min(l,h),max(l,h));
        slope = m;
        offset = k;
        return true;
    }

    string proof() const {
        return text("qsym_log_coordinate",box.arguments," (",slope,") (",offset,")");
    }
    string residual() const {
        return mapped ? "id" : text("(fun x => Real.exp ((",slope,")*x+(",offset,")))");
    }
    string lo() const { return text("exp(",logs.lo,")"); }
    string hi() const { return text("exp(",logs.hi,")"); }

    string overlap(ref const Axis other, string z) const {
        return text("log(min(",hi,",",z,"-",other.lo,")/max(",lo,",",z,"-",other.hi,"))");
    }
}

private bool exponential(ref Reader r, uint id, uint n, out Reader.AffineForm!2 p) {
    auto term = r.node(id);
    if (term.op != BoundOp.primitive) return false;
    auto op = r.a.view(r.a.at(term.data));
    return op.op == Op.builtin && op.value == Builtin.expR && r.affine(term.a,n,p);
}

/// An outer log replaces the argument by its exponential. The Jacobian
/// then cancels the reciprocal in the convolution.
package bool logPair(ref Reader r, uint id, ref Axis[2] axes, bool outer, out string density) {
    auto sum = r.node(id);
    if (sum.op != BoundOp.primitive || r.a.view(r.a.at(sum.data)).op != Op.add) return false;
    // Each summand must use exactly one distinct independent coordinate.
    // Affine forms come from the reduced binding DAG, in de Bruijn order.
    foreach (termId; [sum.a,sum.b]) {
        auto term = r.node(termId);
        if (term.op == BoundOp.variable) {
            if (term.data >= 2) return false;
            auto i = 1-term.data;
            if (!axes[i].mapped || axes[i].used) return false;
            axes[i].used = true;
            continue;
        }
        Reader.AffineForm!2 p;
        if (!exponential(r,termId,2,p)) return false;
        auto i = p.slope[0].zero ? 1 : 0;
        if (!p.slope[1-i].zero || axes[1-i].mapped || axes[1-i].used ||
            !axes[1-i].transform(p.slope[i],p.offset)) return false;
        axes[1-i].used = true;
    }
    auto x = axes[0], y = axes[1];
    auto w = x.logs.width*y.logs.width;
    if (w.words > 96) return false;
    auto den = w.integral ? text(w) : text("(",w,")");

    auto z = outer ? "exp(@axis@)" : "@axis@";
    density = text("(if ",x.lo,"+",y.lo,"<",z,"∧",z,"<",x.hi,"+",y.hi,
        " then (",x.overlap(y,z),"+",y.overlap(x,z),")/",den,outer ? "" : "/@axis@"," else 0)");
    return true;
}

/// Condition on the first coordinate. Below the left cut every value
/// of the second coordinate is accepted. Between the cuts integrate its
/// logarithmic CDF against the first density. The same primitive applies
/// to a checked log of the sum after changing the threshold.
package LatticeCDF sumRay(ref const Axis x, ref const Axis y, bool outer, string terminal) {
    auto a = x.logs.lo, b = x.logs.hi, c = y.logs.lo, d = y.logs.hi;
    string at(Rational q) { return q.zero ? "1" : text("exp(",q,")"); }
    string diff(string s, Rational q) {
        if (q.zero) return s;
        return q < Rational(0) ? text(s,"+",-q) : text(s,"-",q);
    }
    auto z = outer ? "exp(@axis@)" : "@axis@";
    auto l = text("max(",at(a),",",z,"-",at(d),")");
    auto h = text("min(",at(b),",",z,"-",at(c),")");
    auto prefix = diff(text("log(",l,")"),a);
    auto width = d-c;
    if (!width.one) prefix = text(width,"·(",prefix,")");
    auto logz = diff(outer ? "@axis@" : "log(@axis@)",c);
    if (!c.zero) logz = "(" ~ logz ~ ")";
    auto area = (b-a)*width;
    auto divisor = area.one ? "" : area.integral ? text("/",area) : text("/(",area,")");
    auto display = text("if ",z,"≤",at(a),"+",at(c)," then 0 else if ",at(b),"+",at(d),"≤",z,
        " then 1 else (",prefix,"+",logz,"·log(",h,"/",l,")+polylog(2,",l,"/",z,
        ")-polylog(2,",h,"/",z,"))",divisor);
    auto limits = x.logs.arguments ~ y.logs.arguments;
    auto literal = text("(fun z => Distribution.LogConvolution.cumulativeSum",limits,
        outer ? " (Real.exp z))" : " z)");
    auto proof = text(outer ? "qsym_log_ray" : "qsym_sum_ray",limits," ",x.residual," ",y.residual," t",
        "\n  · ",x.proof,"\n  · ",y.proof,terminal);
    return LatticeCDF(display,literal,proof);
}

package Report logConvolution(Arena a, FunctionResult result, bool normalize) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted ||
        !b.integrateContinuous() || outcomeType(result,false) != b.scalarType(Sort.real_))
        return Report.init;
    auto r = Reader(a,b);
    Axis[2] axes;
    auto d = r.node(result.reduction.output.id);
    foreach (ref axis; axes) {
        if (d.op != BoundOp.distributionBind || !axis.input(r,d.a) ||
            r.node(d.b).op != BoundOp.lambda) return Report.init;
        d = r.node(r.node(d.b).a);
    }
    if (d.op != BoundOp.distributionDirac) return Report.init;
    string density;
    if (!logPair(r,d.a,axes,false,density)) return Report.init;
    auto x = axes[0], y = axes[1];
    auto display = density ~ "·λ[@axis@]";
    auto literal = text("Distribution.Convolution.law (Distribution.LogConvolution.pdf",
        x.logs.arguments,y.logs.arguments,")");
    auto tactic = text("qsym_log_sum ",x.residual," ",y.residual,
        "\n  · ",x.proof,"\n  · ",y.proof,"\n  · intro x y; qsym_log_point");
    auto law = Collected(display,"ℝ",literal,"1",null,null,"0","1");
    auto report = Report(law,normalize ? "BoundedNormalized" : "BoundedEq",tactic,null,true);
    report.lowerRay = sumRay(x,y,false,"\n  · intro x y; qsym_log_point");
    return report;
}
