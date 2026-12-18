module qsym.intervalimage;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.intervalsweep : IntervalSweep;
import qsym.ir : Arena, Number, Rational, Sort;
import qsym.orbit : Reader;
import qsym.partitionreport : Partition;
import qsym.report : Report;
import qsym.uniformreport : interval, Interval;
import std.algorithm : min, max, sort, uniq;
import std.array : array, join;
import std.conv : text;
import std.string : replace;

@safe:

/// Keep each component's original weight until *all* alternatives have
/// been partitioned. In particular, filtering different fractions of two
/// intervals must change their posterior odds.
package Report intervalImage(Arena a, FunctionResult result, bool normalize) {
    auto b = result.bindings;
    if (b is null || !b.integrateContinuous() ||
        outcomeType(result,false) != b.scalarType(Sort.real_)) return Report.init;
    auto root = result.reduction.output;
    if (b.node(root).op != BoundOp.distributionAdd) return Report.init;

    enum ns = "Distribution.IntervalSweep.";
    enum part = "Distribution.Uniform.Partition.";
    auto reader = Reader(a,b);
    IntervalSweep sweep;
    bool mapped;
    Rational mass;
    uint budget = 128;
    string[] proofs;

    string image(uint kernel, Interval box, Rational factor) {
        auto k = reader.node(kernel);
        if (k.op != BoundOp.lambda) return null;
        auto path = Partition(reader,box);
        path.cuts = [box.lo,box.hi];
        Rational offset, slope;
        bool reject;
        if (!path.read(k.a,box.lo,offset,slope,reject,true)) return null;
        auto cuts = path.cuts.sort.uniq.array;
        if (cuts.length > 17) return null;
        string[] cells, steps;
        bool owned;
        foreach (i; 1..cuts.length) {
            auto l = cuts[i-1], r = cuts[i];
            if (i+1 < cuts.length) steps ~= text("qsym_partition_join (",r,")");
            if (!path.read(k.a,(l+r)/Rational(2),offset,slope,reject,false)) return null;
            if (reject) {
                cells ~= ns ~ "zero";
                steps ~= "qsym_partition_reject";
                owned = false;
                continue;
            }
            if (path.squared || slope.zero || path.weighted) return null;
            // The open-cell proof suffices for integration. Evaluate the
            // actual branch at each cut as well, to display the correct
            // endpoint convention, counting each preimage only once.
            bool included(Rational t) {
                Rational c,d;
                bool skip;
                return path.read(k.a,t,d,c,skip,false) && !skip && !path.squared &&
                    !path.weighted && d == offset && c == slope;
            }
            bool left = !owned && included(l);
            owned = included(r);
            if (!path.budget) return null;
            auto u = offset+slope*l, v = offset+slope*r;
            auto w = (r-l)/box.width;
            auto range = Interval(min(u,v),max(u,v));
            auto height = factor*w/range.width;
            if (height.words > 64) return null;
            sweep.add(range.lo,range.hi,height,u<v ? left : owned,u<v ? owned : left);
            mass = mass+factor*w;
            cells ~= text("(",part,"strip (",w,")",range.arguments," (by norm_num))");
            steps ~= text("qsym_partition_affine (",slope,") (",offset,")");
        }
        auto pieces = cells[$-1];
        foreach_reverse (cell; cells[0..$-1])
            pieces = "(" ~ part ~ "combine " ~ cell ~ " " ~ pieces ~ ")";
        mapped = true;
        proofs ~= "· intro f hf\n    " ~ steps.join("\n    ");
        return text("(",part,"image",box.arguments," ",pieces,
            " (by norm_num) (by qsym_uniform_weight",box.arguments,") (by qsym_partition_domain) ?_)");
    }

    string visit(uint id, Rational factor) {
        if (!budget || factor.words > 64) return null;
        --budget;
        auto n = reader.node(id);
        if (n.op == BoundOp.distributionAdd) {
            auto l = visit(n.a,factor), r = visit(n.b,factor);
            if (!l.length || !r.length) return null;
            return text("(",ns,"add ",l," ",r,")");
        }
        if (n.op == BoundOp.distributionScale) {
            auto w = reader.node(n.a);
            Number q;
            if (w.op != BoundOp.scalar || !b.literalNumber(a.at(w.data),q) || !q.im.zero ||
                q.words > 64 || q.re < Rational(0)) return null;
            auto p = visit(n.b,factor*q.re);
            return p.length ? text("(",ns,"scale ((",q.re,":ℚ):ℝ) ",p,")") : null;
        }
        Interval box;
        if (n.op == BoundOp.distributionBind && interval(a,b,n.a,box))
            return image(n.b,box,factor);
        if (!interval(a,b,id,box)) return null;
        mass = mass+factor;
        sweep.add(box.lo,box.hi,factor/box.width);
        return text("(",ns,"weight",box.arguments," (by norm_num) (by qsym_uniform_weight",box.arguments,"))");
    }
    auto h = visit(root.id,Rational(1));
    if (!h.length || mass.words > 128 || mass <= Rational(0)) return Report.init;
    if (normalize) sweep.scale(mass.inverse);
    auto pdf = sweep.density("@axis@");
    if (!pdf.length) return Report.init;
    auto literal = "Distribution.Convolution.law " ~ sweep.literal();
    auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",literal,mass.toString,null,null,"0",mass.toString);
    law.density = pdf;
    string tactic = "qsym_uniform_eval\n  refine " ~ ns ~ (normalize ? "normalized" : "report") ~
        (mapped ? "_ae " : " ") ~ h ~ (normalize ? " (by norm_num)" : "") ~ " ?_\n  ";
    if (proofs.length) tactic ~= proofs.join("\n  ") ~ "\n  ";
    tactic ~= sweep.proof(mapped);
    return Report(law,normalize ? "BoundedNormalized" : "BoundedEq",tactic,null,true);
}
