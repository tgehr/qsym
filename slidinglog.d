module qsym.slidinglog;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational, Sort;
import qsym.logconvolution : Axis, logPair, sumRay;
import qsym.orbit : Reader;
import qsym.randomwalkchecked : Walk;
import qsym.report : Report;
import qsym.uniformreport : Interval, interval;
import std.algorithm : min, max;
import std.conv : text;

@safe:

/// Evaluate the CDF of the exponential image at exp(z)-shift. When the
/// shift is zero, both logarithms and threshold exponentials cancel.
private string endpoint(Interval logs, Rational shift, bool subtract) {
    enum z = "@axis@";
    auto t = shift.zero ? z : text("exp(",z,")-",shift);
    auto lo = shift.zero ? text(logs.lo,"<",z) : text(logs.lo.zero ?
        text(shift+Rational(1)) : text(shift,"+exp(",logs.lo,")"),"<exp(",z,")");
    auto hi = shift.zero ? text(logs.hi) : text("exp(",logs.hi,")");
    auto arg = shift.zero ? z : "log(" ~ t ~ ")";
    if (!logs.lo.zero) arg = text("(",arg,logs.lo < Rational(0) ? "+" : "-",(logs.lo < Rational(0) ? -logs.lo : logs.lo),")");
    auto r = logs.width.inverse;
    auto middle = subtract ? text("(-",r,"·",arg,")") : text("(",arg,"·(",r,"))");
    return text("[",lo,"]·([",t,"<",hi,"]·",middle,"+[",hi,"≤",t,"]",subtract ? "·-1" : "",")");
}

package Report slidingLog(Arena a, FunctionResult result) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted ||
        !b.integrateContinuous() || outcomeType(result,true) != b.scalarType(Sort.real_))
        return Report.init;
    auto w = Walk(a,b);
    uint source, body;
    bool separate = w.checkedBind(result.reduction.output.id,source,body);
    if (!separate) source = result.reduction.output.id;

    Interval[2] boxes;
    foreach (ref box; boxes) {
        auto d = w.node(source);
        if (d.op != BoundOp.distributionBind || !interval(a,b,d.a,box) ||
            w.node(d.b).op != BoundOp.lambda) return Report.init;
        source = w.node(d.b).a;
    }
    if (!separate) body = source;
    auto check = w.node(body), guard = w.node(check.a), value = w.success(check.b);
    if (check.op != BoundOp.conditional || !w.primitive(check.a,Op.lt) ||
        !w.realLiteral(guard.a,0) || !w.failure(check.c) || !w.builtin(value,Builtin.logR) ||
        w.node(value).a != guard.b || (separate && !w.variable(guard.b,0))) return Report.init;
    auto id = separate ? w.success(source) : guard.b;
    if (!w.primitive(id,Op.add)) return Report.init;
    auto reader = Reader(a,b);
    Axis[2] axes;
    axes[0].box = boxes[0];
    axes[1].box = boxes[1];
    string pair;
    auto terminal = separate ? "\n  · intro x y; qsym_log_point\n  · qsym_sliding_check"
                             : "\n  · qsym_sliding_inline";
    if (logPair(reader,id,axes,true,pair)) {
        auto left = axes[0], right = axes[1];
        auto limits = left.logs.arguments ~ right.logs.arguments;
        auto term = text("Distribution.Convolution.law (Distribution.ImageDensity.logarithm ",
            "(Distribution.LogConvolution.pdf",limits,"))");
        auto witness = text("qsym_outer",limits," ",left.residual," ",right.residual,
            "\n  · ",left.proof,"\n  · ",right.proof,terminal);
        auto mass = text("unfold errorProbability\n  rw [Distribution.Marks.mass]\n  exact ",
            "Distribution.SlidingLog.outerUnit",limits," (by norm_num) (by norm_num)");
        auto resultLaw = Collected(pair ~ "·λ[@axis@]","ℝ",term,"1",null,null,"0","1");
        resultLaw.density = pair;
        auto report = Report(resultLaw,"MarkedBoundedEq",witness,null,true,mass);
        report.lowerRay = sumRay(left,right,true,terminal);
        return report;
    }
    auto sum = w.node(id);
    auto x = sum.a, y = sum.b;
    if (!w.builtin(y,Builtin.expR)) { x = sum.b; y = sum.a; }
    auto u = w.node(x);
    if (u.op != BoundOp.variable || u.data > 1 || !w.builtin(y,Builtin.expR)) return Report.init;
    auto box = boxes[1-u.data], input = boxes[u.data];
    if (box.lo < Rational(0)) return Report.init;
    Reader.AffineForm!2 form;
    if (!reader.affine(w.node(y).a,2,form) || !form.slope[u.data].zero) return Report.init;
    auto m = form.slope[1-u.data], k = form.offset;
    if (m.zero || m.words > 32 || k.words > 32) return Report.init;
    auto l = m*input.lo+k, h = m*input.hi+k;
    if (l.words > 64 || h.words > 64) return Report.init;
    auto logs = Interval(min(l,h),max(l,h));
    auto density = text("((",endpoint(logs,box.lo,false),"+",endpoint(logs,box.hi,true),")·(",
        box.width.inverse,")·exp(@axis@))");
    auto args = box.arguments ~ logs.arguments;
    auto literal = text("Distribution.Convolution.law (Distribution.ImageDensity.logarithm ",
        "(Distribution.SlidingLog.lawPdf",args,"))");
    auto f = text("(fun x => Real.exp ((",m,")*x+(",k,")))");
    auto expStep = text("qsym_log_coordinate",input.arguments," (",m,") (",k,")");
    auto boxStep = "qsym_sliding_box" ~ box.arguments;
    auto proof = text(u.data ? "qsym_sliding_log" : "qsym_sliding_reverse",args," ",f,
        "\n  · ",u.data ? boxStep : expStep,"\n  · ",u.data ? expStep : boxStep,terminal);
    auto unit = text("unfold errorProbability\n  rw [Distribution.Marks.mass]\n  exact ",
        "Distribution.SlidingLog.unit",args," (by norm_num) (by norm_num) (by norm_num)");
    auto law = Collected(density ~ "·λ[@axis@]","ℝ",literal,"1",null,null,"0","1");
    law.density = density;
    return Report(law,"MarkedBoundedEq",proof,null,true,unit);
}
