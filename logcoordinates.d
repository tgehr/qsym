module qsym.logcoordinates;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational, Sort;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.orbit : Reader, LatticeCDF;
import qsym.randomwalkchecked : Walk;
import qsym.realterm : Closed, RealTerms;
import qsym.report : Report, ObservedTerms;
import qsym.uniformreport : Interval, interval;
import std.algorithm : min, max;
import std.conv : text;

@safe:
private alias Q = Rational;
private enum ns = "Distribution.LogConvolution.";
private enum slide = "Distribution.SlidingLog.";

/// Read a uniform source separately from the expression using it. A map
/// may be on this draw already, or under both binders in the return value.
private struct Axis {
    Interval box, logs;
    uint weight, argument = uint.max;
    bool used, mapped, exponential;
    Q slope, offset;

    bool input(ref Reader r, uint id) {
        auto p = r.node(id);
        if (p.op == BoundOp.distributionBind) {
            if (r.node(p.b).op != BoundOp.lambda) return false;
            auto k = r.node(r.node(p.b).a);
            if (k.op != BoundOp.distributionDirac || !Walk(r.a,r.b).builtin(k.a,Builtin.expR))
                return false;
            argument = r.node(k.a).a;
            Reader.AffineForm!2 form;
            if (!r.affine(argument,1,form)) return false;
            slope = form.slope[0];
            offset = form.offset;
            mapped = exponential = true;
            id = p.a;
        }
        if (!interval(r.a,r.b,id,box)) return false;
        weight = r.node(r.node(id).a).a;
        return true;
    }

    /// Evidence for the actual scalar term, including promoted coefficients.
    string value(ref Reader r, string var) const {
        if (argument == uint.max) return "(rfl : some " ~ var ~ " = some " ~ var ~ ")";
        auto reals = new RealTerms;
        auto e = OpenEvaluation(r.a,r.b,reals,mapped ? ["x"] : ["x","y"]);
        auto v = e.term(argument);
        if (v.kind != OpenValue.Kind.real_ || !v.plain) return null;
        auto to = reals.read(text("(",slope,") * ",var," + (",offset,")"));
        if (!v.form.poly.known || v.form.poly.key != to.poly.key) return null;
        if (!exponential) return e.shown(v,to);
        return "(Known.apply Functions.expR " ~ e.shown(v,to) ~ " True.intro)";
    }

    string map() const {
        if (mapped || argument == uint.max) return "id";
        auto affine = text("((",slope,") * x + (",offset,"))");
        return "(fun x => " ~ (exponential ? "Real.exp " : "") ~ affine ~ ")";
    }

    string evidence(ref Reader r) {
        auto hp = OpenEvaluation(r.a,r.b,new RealTerms,null).uniform(weight,box.lo,box.hi);
        auto lh = box.ordered;
        if (!hp.length || !lh.length) return null;
        if (argument == uint.max) return text("(",slide,"box",box.arguments," ",lh," ",hp,")");
        if (slope.zero || slope.words > 32 || offset.words > 32) return null;
        auto l = slope*box.lo+offset, h = slope*box.hi+offset;
        if (l.words > 64 || h.words > 64) return null;
        logs = Interval(min(l,h),max(l,h));
        auto nz = Closed.differ(text("(",slope,")"),"0"), ab = logs.ordered;
        string edge(Q x, Q y) {
            return Closed.equal(text("(",slope,") * (",x,") + (",offset,")"),text("(",y,")"));
        }
        auto low = edge(box.lo,l), high = edge(box.hi,h);
        if (!nz.length || !ab.length || !low.length || !high.length) return null;
        auto ends = l < h ? "(Or.inl (And.intro " ~ low ~ " " ~ high ~ "))" :
            "(Or.inr (And.intro " ~ high ~ " " ~ low ~ "))";
        auto axis = text("(",ns,exponential ? "axis" : "linearAxis",box.arguments," (",slope,") (",offset,")",logs.arguments,
            " ",lh," ",nz," ",ab," ",ends," ",hp,")");
        if (!exponential) box = logs;
        if (!mapped) return axis;
        auto point = value(r,"x");
        if (!point.length) return null;
        return text("(",ns,"mapped (fun x => Real.exp ((",slope,") * x + (",offset,
                    "))) ",axis," (fun x => Known.dirac ",point,"))");
    }
    string lo() const { return text("exp(",logs.lo,")"); }
    string hi() const { return text("exp(",logs.hi,")"); }
    string overlap(ref const Axis other, string z) const {
        return text("log(min(",hi,",",z,"-",other.lo,")/max(",lo,",",z,"-",other.hi,"))");
    }
}
/// Condition on the first coordinate. Below the left cut every value
/// of the second coordinate is accepted. Between the cuts integrate its
/// logarithmic CDF against the first density. The same primitive applies
/// to a checked log of the sum after changing the threshold.
private LatticeCDF sumRay(ref const Axis x, ref const Axis y, bool outer, string proof) {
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
    auto ray = LatticeCDF(display,literal);
    ray.proof = proof;
    return ray;
}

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

/// Both summands must consume different inputs. Prove the pointwise
/// addition in the order of the draws, even for a reversed expression.
private string summands(ref Reader r, uint id, ref Axis[2] axes) {
    auto w = Walk(r.a,r.b);
    if (!w.primitive(id,Op.add)) return null;
    auto sum = r.node(id);
    bool reverse;
    foreach (k, term; [sum.a,sum.b]) {
        auto n = r.node(term);
        uint slot;
        if (n.op == BoundOp.variable) {
            slot = n.data;
        } else {
            bool exponential = w.builtin(term,Builtin.expR);
            auto argument = exponential ? n.a : term;
            Reader.AffineForm!2 p;
            if (!r.affine(argument,2,p)) return null;
            slot = p.slope[0].zero ? 1 : 0;
            if (!p.slope[1-slot].zero || axes[1-slot].mapped) return null;
            auto axis = &axes[1-slot];
            axis.argument = argument;
            axis.exponential = exponential;
            axis.slope = p.slope[slot];
            axis.offset = p.offset;
        }
        if (slot > 1 || axes[1-slot].used) return null;
        axes[1-slot].used = true;
        if (!k) reverse = slot == 0;
    }
    string proof(ref Axis a, string name) {
        if (a.mapped) return "(rfl : some " ~ name ~ " = some " ~ name ~ ")";
        return a.value(r,name);
    }
    auto x = proof(axes[0],"x"), y = proof(axes[1],"y");
    if (!x.length || !y.length) return null;
    return "(" ~ (reverse ? ns ~ "swapped" : "Known.add") ~ " " ~ x ~ " " ~ y ~ ")";
}

package Report logCoordinates(Arena a, FunctionResult result, bool marked) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted ||
        !b.integrateContinuous() || outcomeType(result,marked) != b.scalarType(Sort.real_))
        return Report.init;
    auto w = Walk(a,b);
    auto r = Reader(a,b);
    uint src, body;
    bool separate = marked && w.checkedBind(result.reduction.output.id,src,body);
    if (!separate) src = result.reduction.output.id;
    Axis[2] axes;
    foreach (ref axis; axes) {
        auto d = w.node(src);
        if (d.op != BoundOp.distributionBind || !axis.input(r,d.a) ||
            w.node(d.b).op != BoundOp.lambda) return Report.init;
        src = w.node(d.b).a;
    }
    uint sum;
    bool guard;
    if (marked) {
        if (!separate) body = src;
        auto t = w.node(body);
        guard = t.op == BoundOp.conditional;
        auto inner = w.success(guard ? t.b : body);
        if (!w.builtin(inner,Builtin.logR)) return Report.init;
        auto arg = w.node(inner).a;
        if (guard && (!w.primitive(t.a,Op.lt) || !w.realLiteral(w.node(t.a).a,0) ||
                w.node(t.a).b != arg || !w.failure(t.c))) return Report.init;
        if (separate && (!guard || !w.variable(arg,0))) return Report.init;
        sum = separate ? w.success(src) : arg;
    } else sum = w.inside(src,BoundOp.distributionDirac);
    auto point = summands(r,sum,axes);
    if (!point.length || !axes[0].exponential && !axes[1].exponential) return Report.init;
    auto l = axes[0].evidence(r), h = axes[1].evidence(r);
    if (!l.length || !h.length) return Report.init;
    auto x = axes[0], y = axes[1];
    auto maps = x.map ~ " " ~ y.map;
    auto coord = l ~ " " ~ h;
    string row;
    if (!marked) row = "(fun x y => Known.dirac " ~ point ~ ")";
    else if (separate) row = "(fun x y => Known.dirac (Known.dirac " ~ point ~ ")) " ~ ns ~ "checkedLog";
    else if (guard) row = "(fun x y => " ~ ns ~ "guardedLog " ~ point ~ ")";
    else if (x.exponential && y.exponential && !x.mapped && !y.mapped)
        row = "(fun x y => " ~ ns ~ "positiveLog " ~ point ~ " (add_pos (Real.exp_pos _) (Real.exp_pos _)))";
    else return Report.init;

    string display, pdf, proof, unit;
    LatticeCDF ray;
    auto outer = slide ~ (separate ? "checked " : "inlined ") ~ maps ~ " ";
    if (x.exponential && y.exponential) {
        auto area = x.logs.width*y.logs.width;
        if (area.words > 96) return Report.init;
        auto den = area.integral ? text(area) : text("(",area,")");
        auto z = marked ? "exp(@axis@)" : "@axis@";
        display = text("(if ",x.lo,"+",y.lo,"<",z,"∧",z,"<",x.hi,"+",y.hi,
            " then (",x.overlap(y,z),"+",y.overlap(x,z),")/",den,marked ? "" : "/@axis@"," else 0)");
        auto limits = x.logs.arguments ~ y.logs.arguments;
        auto valid = x.logs.ordered ~ " " ~ y.logs.ordered;
        pdf = "(" ~ ns ~ "pdf" ~ limits ~ ")";
        string lower;
        if (!marked) {
            proof = "(" ~ ns ~ "raw (" ~ ns ~ "report " ~ maps ~ " " ~ valid ~ " " ~ coord ~ " " ~ row ~ "))";
            unit = "(" ~ ns ~ "unit " ~ valid ~ ")";
            lower = ns ~ "directRay " ~ maps ~ " t " ~ y.logs.ordered;
        } else {
            proof = text("(",outer,"(",slide,"shifted",x.logs.arguments,") (",slide,"shifted",y.logs.arguments,") ",
                slide,"nonpos ",coord," (",ns,"finite (Real.exp_pos _) _ _) (",slide,"pairLaw ",valid,") ",row,")");
            unit = "(" ~ slide ~ "outerUnit" ~ limits ~ " " ~ valid ~ ")";
            lower = ns ~ (separate ? "checkedRay " : "inlineRay ") ~ maps ~ " t " ~ valid;
        }
        ray = sumRay(x,y,marked,"(" ~ ns ~ "area " ~ valid ~ " (" ~ lower ~ " " ~ coord ~ " " ~ row ~ "))");
    } else {
        if (!marked) return Report.init;
        auto box = x.exponential ? y.box : x.box, logs = x.exponential ? x.logs : y.logs;
        auto nonneg = Closed.nonnegative(text("(",box.lo,")"));
        if (!nonneg.length) return Report.init;
        display = text("((",endpoint(logs,box.lo,false),"+",endpoint(logs,box.hi,true),")·(",
            box.width.inverse,")·exp(@axis@))");
        auto args = box.arguments ~ logs.arguments;
        pdf = "(" ~ slide ~ "lawPdf" ~ args ~ ")";
        auto boxLaw = "(Distribution.Uniform.pdf" ~ box.arguments ~ ")";
        auto expLaw = "(" ~ slide ~ "shifted" ~ logs.arguments ~ ")";
        auto valid = box.ordered ~ " " ~ logs.ordered;
        proof = text("(",outer,x.exponential ? expLaw : boxLaw," ",x.exponential ? boxLaw : expLaw,
            " (",slide,"positive ",nonneg," ",box.ordered,") ",coord," ",
            x.exponential ? "(Distribution.Uniform.integrable _ _)" : "(" ~ ns ~ "finite (Real.exp_pos _) _ _)",
            " (",slide,x.exponential ? "reverse " : "convolve ",valid,") ",row,")");
        unit = "(" ~ slide ~ "unit" ~ args ~ " " ~ nonneg ~ " " ~ valid ~ ")";
    }
    if (marked) {
        pdf = "(Distribution.ImageDensity.logarithm " ~ pdf ~ ")";
        unit = "(Distribution.Marks.mass.trans " ~ unit ~ ")";
    }
    auto law = Collected(display ~ "·λ[@axis@]","ℝ","Distribution.Convolution.law " ~ pdf,"1",null,null,"0","1");
    law.density = display;
    auto report = Report(law,marked ? "MarkedBoundedEq" : "BoundedEq",null,null,true);
    report.terms = new ObservedTerms(proof);
    report.terms.program = true;
    report.terms.unit = unit;
    report.lowerRay = ray;
    return report;
}
