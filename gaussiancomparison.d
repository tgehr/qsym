module qsym.gaussiancomparison;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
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

/// A triangular Gaussian density: the means of the draws with the coefficients
/// of earlier ones, and on the diagonal the variances.
private struct Information {
    Reader r;
    Rational[][] precision;
    Rational[] linear;

    Term density(Arena s, uint[] order) {
        auto scale = s.real_(1), exponent = s.real_(0), pi = s.call(Builtin.pi,[]);
        foreach (i,j0; order) {
            auto residual = s.variable(Sort.real_,j0);
            foreach (j; 0..i) if (!precision[i][j].zero)
                residual = s.sub(residual,s.mul(s.real_(precision[i][j]),s.variable(Sort.real_,order[j])));
            residual = s.sub(residual,s.real_(linear[i]));
            auto width = s.real_(Rational(2)*precision[i][i]);
            scale = s.div(scale,s.call(Builtin.sqrtR,[s.mul(width,pi)]));
            exponent = s.sub(exponent,s.div(s.pow(residual,2),width));
        }
        return s.mul(scale,s.call(Builtin.expR,[exponent]));
    }

    string mean(uint i) {
        auto center = linear[i].toString;
        foreach (j; 0..i) if (!precision[i][j].zero)
            center ~= text(" + (",precision[i][j],")*z",j);
        return center;
    }

    string draw(uint i, string body) {
        return text("Distribution.bindValue (Distribution.Convolution.law (Distribution.Gaussian.pdf (",
            mean(i),") (",precision[i][i],"))) (some fun z",i," => ",body,")");
    }

    // The return value must contain all coordinates exactly once.
    string point(uint id, out uint[] order) {
        auto row = r.node(id);
        auto n = cast(uint)linear.length;
        order = new uint[n];
        order[] = uint.max;
        string[] points;
        foreach (uint i; 0..n) {
            if (row.op != BoundOp.vectorCons) return null;
            auto x = r.node(row.a);
            if (x.op != BoundOp.variable || x.data >= n) return null;
            auto j = n-1-x.data;
            if (order[j] != uint.max) return null;
            order[j] = i;
            points ~= text("z",j);
            row = r.node(row.b);
        }
        if (row.op != BoundOp.vectorNil) return null;
        return text("some (Distribution.Presentation.dirac ![",points.join(", "),"])");
    }
}

/// A joint density over named coordinates.
package Report present(Arena s, Term pdf, string[] names, string literal, string proof) {
    import qsym.simplify : simplify;
    import qsym.spec : Parameter;
    import qsym.text : Syntax;
    Parameter[] params;
    string[] measures;
    foreach (name; names) {
        params ~= Parameter(name,Sort.real_);
        measures ~= "λ[" ~ name ~ "]";
    }
    auto simplified = simplify(s,pdf);
    if (simplified.exhausted) return Report.init;
    Collected law;
    law.leanType = text("(Fin ",names.length," → ℝ)");
    law.literal = literal;
    law.display = "(" ~ Syntax(params).format(s,simplified.output) ~ ")·" ~ measures.join("·");
    return Report(law,"Normalized",proof);
}

private Information shape(Arena a, FunctionResult result, uint count) {
    Information info;
    info.r = Reader(a,result.bindings);
    info.linear = new Rational[count];
    info.precision = new Rational[][](count,count);
    return info;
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
