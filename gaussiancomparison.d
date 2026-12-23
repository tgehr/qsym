module qsym.gaussiancomparison;

import qsym.binding : BoundOp;
import qsym.collected : outcomeType;
import qsym.functional : FunctionResult;
import qsym.gaussianchain : Information, shape, present;
import qsym.gaussianreport : Gaussian, kernel;
import qsym.ir : Arena, Builtin, Op, Rational, Session, Sort, Term;
import qsym.orbit : Reader;
import qsym.report : Report;
import qsym.types : TypeId, TypeKind;
import std.algorithm : reverse;
import std.array : join, split;
import std.conv : text;

@safe:
private alias Form = Reader.AffineForm!0;

private string affine(ref Form row, size_t n) {
    auto s = text("(",row.offset,")");
    foreach (i,u; row.slope[0..n]) if (!u.zero) s ~= text(" + (",u,")*z",i);
    return s;
}

/// Parameterize each Gaussian by all earlier coordinates. Only the
/// coefficients remaining after a block has been projected determine
/// whether its likelihood still depends on an earlier hidden draw.
private struct Draw {
    Form mean;
    Rational variance;
}

private struct Gate {
    Form score;
    Rational variance;
}

private struct Path {
    Reader r;
    uint n;
    Draw[] draws;
    Gate[] gates;
    string[] proof;
    uint start;

    bool readDraw(uint id) {
        if (draws.length == 24) return false;
        auto d = r.node(id);
        if (d.op != BoundOp.distributionWeight || r.node(d.a).op != BoundOp.lambda ||
            r.node(d.b).op != BoundOp.distributionLebesgue) return false;
        auto center = new Form;
        Gaussian g;
        if (!kernel(r.a,r.b,r.node(r.node(d.a).a),g,cast(uint)draws.length+1,center)) return false;
        reverse(center.slope);
        draws ~= Draw(*center,g.variance);
        return true;
    }

    bool test(uint id, bool negated) {
        auto count = cast(uint)draws.length;
        if (count <= start) return false;
        auto p = r.node(id);
        while (p.op == BoundOp.primitive && r.a.view(r.a.at(p.data)).op == Op.not_) {
            if (!r.budget) return false;
            --r.budget;
            negated = !negated;
            p = r.node(p.a);
        }
        if (p.op != BoundOp.primitive) return false;
        auto op = r.a.view(r.a.at(p.data)).op;
        if (op != Op.lt && op != Op.le) return false;
        Form row, sub;
        if (!r.affine(negated ? p.b : p.a,count,row) || !r.affine(negated ? p.a : p.b,count,sub)) return false;
        row.offset = row.offset-sub.offset;
        foreach (i,ref c; row.slope) c = c-sub.slope[i];
        reverse(row.slope);
        Rational w;
        string[] steps;
        steps.length = count-start;
        foreach_reverse (i; start..count) {
            auto c = row.slope[i];
            auto draw = draws[i];
            steps[i-start] = text("qsym_comparison_step z",i," (",affine(draw.mean,i),") (",
                draw.variance,") (",c,") (",affine(row,i),") (",w,")");
            row.offset = row.offset+c*draw.mean.offset;
            w = w+c*c*draw.variance;
            if (w.words > 80 || row.offset.words > 80) return false;
            foreach (j; 0..i) {
                row.slope[j] = row.slope[j]+c*draw.mean.slope[j];
                if (row.slope[j].words > 80) return false;
            }
        }
        foreach (c; row.slope[n..start]) if (!c.zero) return false;
        if (w <= Rational(0)) return false;
        auto closed = (op == Op.le) != negated;
        proof ~= text("apply Distribution.Gaussian.Comparison.collapse (Set.",
            closed ? "Iic" : "Iio"," 0) (by simp) (by norm_num)");
        proof ~= steps;
        proof ~= "qsym_comparison_guard";
        gates ~= Gate(row,w);
        start = count;
        return true;
    }

    bool read(uint id) {
        start = n;
        auto d = r.node(id);
        proof = ["qsym_comparison"];
        foreach (i; 0..n) proof ~= text("qsym_comparison_retain z",i);
        proof ~= "apply Distribution.Gaussian.Comparison.finish";
        while (d.op != BoundOp.distributionDirac) {
            if (d.op == BoundOp.distributionBind) {
                auto k = r.node(d.b);
                if (k.op != BoundOp.lambda || !readDraw(d.a)) return false;
                d = r.node(k.a);
            } else if (d.op == BoundOp.conditional) {
                bool flip = r.node(d.b).op == BoundOp.distributionZero;
                if (r.node(flip ? d.b : d.c).op != BoundOp.distributionZero ||
                    !test(d.a,flip)) return false;
                d = r.node(flip ? d.c : d.b);
            } else return false;
        }
        proof ~= "qsym_comparison_leaf";
        return gates.length && start == draws.length;
    }

    Term density(Arena a, ref Information info, uint[] order) {
        auto d = info.density(a,order);
        foreach (ref g; gates) {
            auto linear = a.real_(-g.score.offset);
            foreach (i,c; g.score.slope[0..n]) if (!c.zero)
                linear = a.sub(linear,a.mul(a.real_(c),a.variable(Sort.real_,order[i])));
            auto sd = a.call(Builtin.sqrtR,[a.real_(Rational(2)*g.variance)]);
            auto e = a.call(Builtin.erfR,[a.div(linear,sd)]);
            d = a.mul(d,a.mul(a.real_(Rational(2).inverse),a.add(e,a.real_(1))));
        }
        return d;
    }
}

/// Report the original unnormalized measure. The retained prior and
/// conditional likelihood are two separate factors. A normalized query
/// additionally needs a proof of the joint probability of all events.
package Report gaussianComparisons(Arena a, FunctionResult result, string axis) {
    auto b = result.bindings;
    if (b is null || !b.integrateContinuous() || result.lowered || result.exhausted ||
        result.scalarOnly) return Report.init;
    auto ty = outcomeType(result,false);
    if (ty == TypeId.init) return Report.init;
    auto t = b.typePool.view(ty);
    auto scalar = t.kind == TypeKind.real_;
    if (!scalar && (t.kind != TypeKind.vector || !t.dimension.constant || !t.length ||
        t.length > 8 || b.typePool.view(t.fields[0]).kind != TypeKind.real_)) return Report.init;
    uint n = scalar ? 1 : cast(uint)t.length;
    auto names = axis.split(",");
    if (names.length != n) return Report.init;
    auto path = Path(Reader(a,b),n);
    auto root = result.reduction.output.id;
    if (!path.read(root)) return Report.init;
    auto info = shape(a,result,n);
    foreach (i; 0..n) {
        info.linear[i] = path.draws[i].mean.offset;
        info.precision[i][0..i] = path.draws[i].mean.slope[];
        info.precision[i][i] = path.draws[i].variance;
    }
    auto d = path.r.node(root);
    while (d.op != BoundOp.distributionDirac) {
        if (d.op == BoundOp.distributionBind) d = path.r.node(path.r.node(d.b).a);
        else d = path.r.node(path.r.node(d.b).op == BoundOp.distributionZero ? d.c : d.b);
    }
    string[] values;
    auto order = new uint[n];
    order[] = uint.max;
    auto row = path.r.node(d.a);
    foreach (i; 0..n) {
        if (!scalar && row.op != BoundOp.vectorCons) return Report.init;
        auto x = scalar ? row : path.r.node(row.a);
        if (x.op != BoundOp.variable || x.data >= path.start) return Report.init;
        auto j = path.start-1-x.data;
        if (j >= n || order[j] != uint.max) return Report.init;
        order[j] = i;
        values ~= text("z",j);
        if (!scalar) row = path.r.node(row.b);
    }
    if (!scalar && row.op != BoundOp.vectorNil) return Report.init;
    auto point = scalar ? values[0] : "![" ~ values.join(", ") ~ "]";
    string w = "1";
    foreach_reverse (ref g; path.gates)
        w = text("Distribution.Gaussian.Partition.cdf (",affine(g.score,n),") (",g.variance,") 0 * (",w,")");
    string literal = text("some (Distribution.Presentation.scale (",w,") (.dirac ",point,"))");
    foreach_reverse (i; 0..n) literal = info.draw(i,literal);
    auto session = Session.open();
    auto output = present(session.arena,path.density(session.arena,info,order),
        names,literal,path.proof.join("\n  "));
    if (scalar) output.law.leanType = "ℝ";
    output.relation = "TotalEq";
    return output;
}
