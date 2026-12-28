/// A Gaussian smoothing kernel turns a sum of intervals into endpoint
/// differences of its primitive. No cell decomposition is needed, even
/// when earlier affine results have been named and used by further binds.
module qsym.smoothreport;

import qsym.binding : BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, kernel;
import qsym.ir : Arena, Rational;
import qsym.mixedreport : smoothExpression;
import qsym.openvalue : OpenEvaluation, OpenValue, gaussianWeight;
import qsym.orbit : Reader;
import qsym.realterm : Closed, RealTerms;
import qsym.report : Report, ObservedTerms;
import qsym.types : TypeKind;
import qsym.uniformreport : Interval, interval, intervalCoordinates;
import std.algorithm : min, max;
import std.array : join;
import std.conv : text;

@safe:

private alias Form = Reader.AffineForm!0;
private enum ns = "Distribution.SmoothShift.";

private string lit(Rational x) { return text("(",x,")"); }
private string linear(Form line) {
    string[] sum;
    foreach (i,c; line.slope) if (!c.zero)
        sum ~= text(lit(c)," * z",line.slope.length-1-i);
    return sum.join(" + ");
}
private string location(Form line) {
    auto shift = linear(line);
    auto m = lit(line.offset);
    return shift.length ? "(" ~ m ~ " + (" ~ shift ~ "))" : m;
}

/// Each draw acts on the complete family of primitives of the remaining
/// computation. A reflected interval contributes its leftmost image.
private struct Family {
    Rational variance, lower, mean;
    Interval[] boxes;
    string profile, center, grouped;

    bool start(Rational v) {
        auto positive = Closed.positive(lit(v));
        if (!positive.length) return false;
        profile = text("(",ns,"normal ",lit(v)," ",positive,")");
        variance = v;
        center = "0";
        grouped = text("(",ns,"Grouped.base (l := 0) rfl)");
        return true;
    }

    bool push(Interval box, Rational c) {
        auto h = box.ordered, nonzero = Closed.differ(lit(c),"0");
        if (!h.length || !nonzero.length) return false;
        auto a = c*box.lo, b = c*box.hi;
        auto step = Interval(min(a,b),max(a,b));
        auto l = lower + step.lo;
        if (boxes.length && boxes[0].width != step.width) grouped = null;
        if (grouped.length) {
            auto positive = c > Rational(0);
            auto sign = positive ? Closed.positive(lit(c)) : Closed.less(lit(c),"0");
            auto width = Closed.equal(lit(step.width),
                text(positive ? "" : "-",lit(c)," * (",lit(box.hi)," - ",lit(box.lo),")"));
            auto low = Closed.equal(text(lit(lower)," + ",lit(c)," * ",lit(positive ? box.lo : box.hi)),lit(l));
            if (!sign.length) return false;
            grouped = text("(",ns,"Grouped.extend (l := ",lit(l),") (t := ",lit(lower),") (",
                positive ? "Or.inl" : "Or.inr"," ⟨",sign,", ",width,", ",low,"⟩) ",grouped,")");
        }
        boxes ~= step;
        lower = l;
        mean = mean + (a+b)/Rational(2);
        center = text("(",lit(c)," * ((",lit(box.lo)," + ",lit(box.hi),") / 2) + ",center,")");
        profile = text("(",ns,"slide ",profile,box.arguments," ",lit(c)," ",h," ",nonzero,")");
        return true;
    }
}

private struct Row {
    Form at;
    string code, evaluation, model, point;
}

/// Simplifying a uniform followed by an affine return can move the
/// location inside both inequalities. Check the mask on x + location,
/// so the shift cancels before the ordinary piecewise equality check.
private string shifted(ref Reader reader, uint weight, uint depth, out Interval box, out Form center) {
    import qsym.realterm : rationalForm;
    uint coordinate = uint.max;
    Form shift;
    bool axis(uint id) {
        if (coordinate != uint.max) return id == coordinate;
        Form row;
        if (!reader.affine(id,depth+1,row) || !row.slope[0].one) return false;
        coordinate = id;
        shift = Form(-row.offset,new Rational[depth]);
        foreach (i, ref x; shift.slope) x = -row.slope[i+1];
        return true;
    }
    Rational height;
    if (!intervalCoordinates(reader.a,reader.b,weight,box,height,false,&axis) ||
        !(box.lo < box.hi) || !(height*box.width).one) return null;
    center = shift;
    auto e = OpenEvaluation(reader.a,reader.b,new RealTerms,null);
    e.realVariable("x");
    foreach (j; 0..depth) e.variables ~= e.realVariable(text("z",j));
    auto m = location(shift);
    auto arg = "(x + " ~ m ~ ")";
    auto input = OpenValue.number(OpenValue.Kind.real_,e.reals.read(arg),
        "(rfl : some " ~ arg ~ " = some " ~ arg ~ ")");
    input.value = arg;
    e.variables ~= input;
    auto w = e.term(weight);
    if (w.kind != OpenValue.Kind.real_) return null;
    return text("(",ns,"weight",box.arguments," ",m," (fun x => Distribution.Uniform.weighted ",
        e.reals.list," 0 ",e.changes("x")," ",w.piece," ",rationalForm(box.lo).term," ",
        rationalForm(box.hi).term," ",w.proof," rfl))");
}

/// Propagate the coefficient of the source draw backwards through
/// arbitrary affine maps, preserving the exact scope of each local.
private bool derive(ref Reader reader, uint root, out Family family, out Row row) {
    auto b = reader.b;
    auto node(uint id) { return reader.node(id); }
    bool realValue(uint id) { return b.typePool.view(b.type(b.at(id))).kind == TypeKind.real_; }
    // A zero slope requests a law. Otherwise the row translates a density
    // already found in the continuation, with the given coefficient.
    bool visit(uint id, uint depth, Rational slope, out Row r, Rational gain = Rational(1)) {
        if (!reader.budget) return false;
        --reader.budget;
        auto n = node(id);
        auto shift = !slope.zero;
        if (n.op == BoundOp.distributionBind) {
            auto k = node(n.b);
            if (k.op != BoundOp.lambda || !b.typePool.view(b.type(b.at(n.a))).fields.length ||
                b.typePool.view(b.typePool.view(b.type(b.at(n.a))).fields[0]).kind != TypeKind.real_)
                return false;
            Row source, body;
            auto z = text("z",depth);
            bool map = !shift && node(k.a).op == BoundOp.distributionDirac;
            if (!visit(k.a,depth+1,map ? gain : slope,body,gain)) return false;
            auto c = body.at.slope[0];
            auto middle = family.profile;
            if (c.zero || !visit(n.a,depth,map ? Rational(0) : c,source,c)) return false;
            auto offset = Form(body.at.offset,body.at.slope[1..$]);
            r.at.offset = source.at.offset+offset.offset;
            r.at.slope = new Rational[depth];
            foreach (i,ref q; r.at.slope) q = source.at.slope[i]+offset.slope[i];
            auto s = location(source.at), t = location(offset);
            auto eq = Closed.equal(s ~ " + " ~ t,location(r.at));
            auto scope_ = " (fun " ~ z ~ " => ";
            r.code = "(Distribution.GraphFibre.realBindValue " ~ source.code ~ " (some" ~ scope_ ~ body.code ~ ")))";
            r.evaluation = "(Known.bindReal " ~ source.evaluation ~ scope_ ~ body.evaluation ~ "))";
            if (map) {
                auto image = Closed.equal(lit(gain) ~ " * " ~ body.point,lit(c) ~ " * " ~ z ~ " + " ~ t);
                r.model = text("(",ns,"HasLaw.affine ",lit(c)," ",t," ",s," ",eq," ",source.model,scope_,
                    "⟨_, rfl, ",image,"⟩))");
            } else {
                auto recenter = Closed.equal(location(body.at),lit(c) ~ " * " ~ z ~ " + " ~ t);
                auto type = ns ~ (shift ? "Shifts." : "HasLaw.");
                r.model = text("(",type,"bind (",shift ? "q" : "p"," := ",middle,") ",lit(c)," ",t," ",s,
                    " ",eq," ",source.model,scope_,type,"atCenter ",recenter," ",body.model,"))");
            }
            return true;
        }
        auto e = OpenEvaluation(reader.a,b,new RealTerms,null);
        if (n.op == BoundOp.distributionDirac) {
            if (!shift || !realValue(n.a) || !reader.affine(n.a,depth,r.at)) return false;
            foreach (j; 0..depth) e.variables ~= e.realVariable(text("z",j));
            auto original = location(r.at);
            r.point = original;
            auto v = e.term(n.a), target = e.reals.read(original);
            if (v.kind != OpenValue.Kind.real_ || !v.plain || !v.form.poly.known ||
                !target.poly.known || target.poly.key != v.form.poly.key) return false;
            r.code = "(some (Distribution.Presentation.dirac " ~ original ~ "))";
            r.evaluation = "(Known.dirac " ~ e.shown(v,target) ~ ")";
            r.at.offset = slope * r.at.offset;
            foreach (ref c; r.at.slope) c = slope*c;
            auto eq = Closed.equal(lit(slope) ~ " * " ~ original,location(r.at));
            r.model = "(" ~ ns ~ "Shifts.point " ~ eq ~ ")";
            return true;
        }
        if (n.op != BoundOp.distributionWeight || node(n.a).op != BoundOp.lambda ||
            node(n.b).op != BoundOp.distributionLebesgue) return false;
        auto weight = node(n.a).a;
        string hw;
        if (shift) {
            Interval box;
            bool fixed = interval(reader.a,b,id,box);
            string m, eq;
            if (fixed) {
                r.at.slope = new Rational[depth];
                e.variables.length = depth;
                hw = e.uniform(weight,box.lo,box.hi);
                r.code = "(Distribution.Convolution.law (Distribution.Uniform.pdf" ~ box.arguments ~ "))";
            } else {
                hw = shifted(reader,weight,depth,box,r.at);
                if (!hw.length) return false;
                m = " " ~ location(r.at);
                r.code = text("(Distribution.Convolution.law (",ns,"translated",box.arguments,m,"))");
                r.at.offset = slope*r.at.offset;
                foreach (ref c; r.at.slope) c = slope*c;
                eq = " " ~ Closed.equal(lit(slope) ~ " *" ~ m,location(r.at));
            }
            if (!family.push(box,slope)) return false;
            r.model = text("(",ns,fixed ? "Shifts.uniform" : "Shifts.moving",box.arguments," ",
                lit(slope),m," ",box.ordered," ",Closed.differ(lit(slope),"0"),eq,")");
        } else {
            Gaussian g;
            if (!kernel(reader.a,b,node(weight),g,depth+1,&r.at) || !family.start(gain*gain*g.variance)) return false;
            auto x = e.realVariable("x");
            foreach (j; 0..depth) e.variables ~= e.realVariable(text("z",j));
            e.variables ~= x;
            auto w = e.term(weight);
            if (w.kind != OpenValue.Kind.real_ || !w.plain) return false;
            auto f = linear(r.at);
            hw = gaussianWeight(e.reals,w.form,(whole) => e.shown(w,whole),
                r.at.offset,g.variance,f.length ? "(" ~ f ~ ")" : null);
            r.code = text("(Distribution.Convolution.law (Distribution.Gaussian.pdf ",location(r.at)," ",lit(g.variance),"))");
            auto m = location(r.at), v = lit(g.variance), hv = Closed.positive(v);
            if (!hv.length) return false;
            if (gain.one) r.model = text("(",ns,"HasLaw.normal ",m," ",v," ",hv,")");
            else {
                // A signed affine map changes variance by the square of
                // its coefficient. Its offset belongs to the outer bind.
                r.at.offset = gain*r.at.offset;
                foreach (ref c; r.at.slope) c = gain*c;
                auto s = lit(gain), h = Closed.differ(s,"0");
                auto hm = Closed.equal(s ~ " * " ~ m,location(r.at));
                auto hw_ = Closed.equal(s ~ "^2 * " ~ v,lit(family.variance));
                if (!h.length) return false;
                r.model = text("(",ns,"HasLaw.scaled ",m," ",v," ",s," ",hv," ",h," ",hm," ",hw_,")");
            }
        }
        r.evaluation = "(Known.density " ~ hw ~ ")";
        return hw.length != 0;
    }
    return visit(root,0,Rational(0),row);
}

package Report smoothReport(Arena a, FunctionResult result, string axis) {
    auto b = result.bindings;
    if (b is null || result.lowered || result.scalarOnly || result.exhausted) return Report.init;
    auto root = result.reduction.output;
    auto ty = b.typePool.view(b.type(root));
    if (ty.kind != TypeKind.distribution || b.typePool.view(ty.fields[0]).kind != TypeKind.real_ ||
        b.context(root) != b.empty() || b.node(root).op != BoundOp.distributionBind) return Report.init;
    Family family;
    Row r;
    auto reader = Reader(a,b);
    // The scalar forms of the first two primitives are shorter than
    // the endpoint expansion and already handled by densityReport.
    if (!derive(reader,root.id,family,r) || family.boxes.length <= 2) return Report.init;
    auto shape = smoothExpression(r.at.offset,family.variance,family.boxes,axis);
    auto m = location(r.at);
    auto mean = family.mean + r.at.offset;
    auto args = family.profile ~ " " ~ m;
    auto shown = ns ~ "law " ~ args;
    string grouped = "rfl";
    if (family.grouped.length) {
        auto l = family.lower + r.at.offset;
        shown = text(ns,"groupLaw ",lit(family.variance)," ",family.boxes.length,
            " ",lit(family.boxes[0].width)," ",lit(l));
        auto eq = Closed.equal(lit(l) ~ " - " ~ m,lit(family.lower));
        grouped = text("(",ns,"group_eq ",args," (Eq.mpr (congrArg (fun t => ",ns,"Grouped ",
            family.profile," ",lit(family.variance)," ",family.boxes.length," ",lit(family.boxes[0].width)," t) ",
            eq,") ",family.grouped,"))");
    }
    auto law = Collected(shape.display,"ℝ",shown,"1","fun x => (x : ℝ)",mean.toString,"0","1");
    law.density = shape.density;
    auto terms = new ObservedTerms;
    auto claim = ns ~ "Result @answer@ (" ~ shown ~ ") " ~ lit(mean);
    auto hr = Closed.equal(m ~ " + " ~ family.center,lit(mean));
    import std.string : replace;
    terms.claim = claim;
    terms.evaluation = text("(Known.transport (P := fun d => ",claim.replace("@answer@","d"),
        ") (b := ",r.code,") ",r.evaluation,"\n    (",ns,"finish ",args," ",r.model," ",grouped," ",hr,"))");
    terms.law = "(evaluated γ ξ ρ).law";
    terms.unit = "(evaluated γ ξ ρ).mass";
    terms.mean = "(evaluated γ ξ ρ).mean";
    auto report = Report(law,"BoundedEq",null,null,true);
    report.terms = terms;
    return report;
}
