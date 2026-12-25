module qsym.conditionalvariance;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, kernel, square, weight;
import qsym.ir : Arena, Builtin, Op, Rational, Session, Sort, Term;
import qsym.orbit : Reader;
import qsym.randomwalkchecked : Walk;
import qsym.report : Report;
import qsym.statistics : Statistics;
import qsym.types : TypeId, TypeKind;
import std.array : join, split;
import std.conv : text;

@safe:
private alias Row = Reader.Affine;
private alias Q = Rational;

// Gain and translation of a full-rank box image. Carry the inverse
// affine forms through the same elementary row operations as the pivot.
private bool invert(Row[] matrix, out Row[] inverse, out Rational factor) {
    import std.algorithm : swap;
    auto n = matrix.length;
    inverse = new Row[n];
    auto a = matrix.dup;
    factor = Rational(1);
    foreach (i, row; a) {
        inverse[i].slope[i] = Rational(1);
        inverse[i].offset = -row.offset;
    }
    foreach (i; 0..n) {
        auto j = i;
        while (j<n && a[j].slope[i].zero) ++j;
        if (j==n) return false;
        if (j!=i) {
            swap(a[i],a[j]);
            swap(inverse[i],inverse[j]);
        }
        auto p = a[i].slope[i];
        factor = factor / (p<Rational(0) ? -p : p);
        if (factor.words>128) return false;
        foreach (l; 0..n) {
            a[i].slope[l] = a[i].slope[l] / p;
            inverse[i].slope[l] = inverse[i].slope[l] / p;
        }
        inverse[i].offset = inverse[i].offset / p;
        foreach (k; 0..n) if (k!=i) {
            auto q = a[k].slope[i];
            if (q.zero) continue;
            foreach (l; 0..n) {
                a[k].slope[l] = a[k].slope[l] - q*a[i].slope[l];
                inverse[k].slope[l] = inverse[k].slope[l] - q*inverse[i].slope[l];
                if (inverse[k].slope[l].words>128 || a[k].slope[l].words>128) return false;
            }
            inverse[k].offset = inverse[k].offset - q*inverse[i].offset;
        }
    }
    return true;
}

/// A checked Gaussian whose location is itself a Gaussian innovation.
/// Match the guard, the zero-variance atom, the power and the normalization
/// separately. The same variance must occur under different binders.
private struct Conditional {
    Walk w;
    alias w this;
    Gaussian prior, innovation;
    Row center;
    Q slope, offset;

    uint lambda(uint i) { return inside(i,BoundOp.lambda); }

    uint density(uint i) {
        auto d = node(i);
        if (d.op != BoundOp.distributionWeight || node(d.b).op != BoundOp.distributionLebesgue)
            return absent;
        return lambda(d.a);
    }

    bool multiple(uint id, Q q) {
        if (id == absent) return false;
        auto r = Reader(a,b);
        Row v;
        return r.affine(id,3,v) && v.slope[0].zero && v.slope[1].zero &&
            v.slope[2] == slope*q && v.offset == offset*q;
    }

    bool checkSquare(uint id) {
        auto n = node(id);
        if (!primitive(id,Op.pow) || a.view(a.at(n.data)).value != 2) return false;
        auto r = Reader(a,b);
        Row diff;
        return r.affine(n.a,2,diff) && diff.offset.zero &&
            diff.slope[0] == Q(1) && diff.slope[1] == Q(-1);
    }

    bool checkExponent(uint id) {
        auto r = Reader(a,b);
        uint squares, widths;
        Q scalar = Q(1);
        bool visit(uint i, uint depth) {
            if (depth > 6) return false;
            if (primitive(i,Op.mul))
                return visit(node(i).a,depth+1) && visit(node(i).b,depth+1);
            if (checkSquare(i)) return ++squares == 1;
            if (primitive(i,Op.inv) && multiple(node(i).a,Q(2))) return ++widths == 1;
            Q c;
            if (!r.constant(i,c)) return false;
            scalar = scalar*c;
            return scalar.words <= 32;
        }
        return visit(id,0) && squares && widths && scalar == Q(-1);
    }

    bool checkDensity(uint i) {
        if (!primitive(i,Op.mul)) return false;
        auto e = node(i).a, f = node(i).b;
        if (!builtin(e,Builtin.expR)) { e = node(i).b; f = node(i).a; }
        if (!builtin(e,Builtin.expR) || !checkExponent(node(e).a) || !primitive(f,Op.inv))
            return false;
        auto root = node(f).a;
        if (!builtin(root,Builtin.sqrtR) || !primitive(node(root).a,Op.mul)) return false;
        auto arg = node(node(root).a);
        auto c = node(arg.a), v = arg.b;
        if (c.op != BoundOp.scalar) { c = node(arg.b); v = arg.a; }
        Q q;
        int k;
        uint budget = 32;
        return c.op == BoundOp.scalar && square(a,c.data,q,k,budget,true) &&
            k == 1 && q == Q(2) && multiple(v,Q(1));
    }

    bool track(uint i) {
        auto choice = node(i), bound = node(choice.a), tag = node(choice.b);
        if (choice.op != BoundOp.conditional || !failure(choice.c) ||
            !primitive(choice.a,Op.le) || tag.op != BoundOp.distributionBind ||
            !variable(success(lambda(tag.b)),0)) return false;
        auto r = Reader(a,b);
        Row v;
        Q z;
        if (!r.constant(bound.a,z) || !z.zero || !r.affine(bound.b,2,v) ||
            !v.slope[0].zero || v.slope[1].zero) return false;
        slope = v.slope[1];
        offset = v.offset;
        auto shape = node(tag.a), test = node(shape.a);
        return shape.op == BoundOp.conditional && primitive(shape.a,Op.not_) &&
            primitive(test.a,Op.nonzero) && node(test.a).a == bound.b &&
            variable(inside(shape.b,BoundOp.distributionDirac),0) && checkDensity(density(shape.c));
    }

    bool read(uint id, Row[] matrix) {
        auto start = node(id);
        if (start.op != BoundOp.distributionBind || !weight(a,b,node(start.a),prior)) return false;
        uint source, result;
        if (!checkedBind(lambda(start.b),source,result)) return false;
        auto draw = node(source);
        if (draw.op != BoundOp.distributionBind || density(draw.a) == absent ||
            !kernel(a,b,node(density(draw.a)),innovation,2,&center) || !track(lambda(draw.b)))
            return false;
        auto point = node(success(result));
        auto r = Reader(a,b);
        foreach (ref row; matrix) {
            Row raw;
            if (point.op != BoundOp.vectorCons || !r.affine(point.a,3,raw) ||
                !raw.slope[1].zero) return false;
            row.offset = raw.offset;
            row.slope[0] = raw.slope[2];
            row.slope[1] = raw.slope[0];
            point = node(point.b);
        }
        return point.op == BoundOp.vectorNil;
    }

    Term pdf(Arena s, Row[] inverse, Q scale) {
        Term at(Row row) {
            auto z = s.real_(row.offset);
            foreach (j; 0..2) z = s.add(z,s.mul(s.real_(row.slope[j]),s.variable(Sort.real_,j)));
            return z;
        }
        auto x = at(inverse[0]), y = at(inverse[1]);
        auto v = s.add(s.mul(s.real_(slope),x),s.real_(offset));
        auto w = s.add(s.real_(innovation.variance),v);
        auto m = s.add(s.real_(center.offset),s.mul(s.real_(center.slope[0]),x));
        auto width = s.real_(Q(2)*prior.variance);
        auto widthY = s.mul(s.real_(2),w);
        auto pi = s.call(Builtin.pi,[]);
        auto norm = s.div(s.div(s.real_(scale),s.call(Builtin.sqrtR,[s.mul(width,pi)])),
            s.call(Builtin.sqrtR,[s.mul(widthY,pi)]));
        auto d = s.add(s.div(s.pow(s.sub(x,s.real_(prior.mean)),2),width),
            s.div(s.pow(s.sub(y,m),2),widthY));
        return s.mask(s.lt(s.real_(0),v),s.mul(norm,s.call(Builtin.expR,[s.neg(d)])));
    }
}

/// A joint density over named coordinates.
private Report present(Arena s, Term pdf, string[] names, string literal, string proof) {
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

package Report conditionalVariance(Arena a, FunctionResult result, string axis, Statistics* stats) {
    auto b = result.bindings;
    if (b is null || !b.integrateContinuous() || result.exhausted || result.scalarOnly || result.lowered ||
        stats is null || !stats.marked || !stats.evidence.one || stats.surviving.zero) return Report.init;
    auto ty = outcomeType(result,true);
    if (ty == TypeId.init) return Report.init;
    auto t = b.typePool.view(ty);
    if (t.kind != TypeKind.vector || !t.dimension.constant || t.length != 2 ||
        b.typePool.view(t.fields[0]).kind != TypeKind.real_) return Report.init;
    auto names = axis.split(",");
    if (names.length != 2) return Report.init;
    auto p = Conditional(Walk(a,b));
    auto M = new Row[2];
    Row[] inverse;
    Q c;
    if (!p.read(result.reduction.output.id,M) || !invert(M,inverse,c)) return Report.init;
    string pair(Row r) { return text(r.slope[0],", ",r.slope[1]); }
    string sum(Row r) {
        return text("(",r.offset,") + (",r.slope[0],")*z 0 + (",r.slope[1],")*z 1");
    }
    auto matrix = text("(!![",pair(M[0]),"; ",pair(M[1]),"])");
    auto shift = text("(![",M[0].offset,", ",M[1].offset,"])");
    auto back = text("(fun z : Fin 2 → ℝ => ![",sum(inverse[0]),", ",sum(inverse[1]),"])");
    auto mean = text("(fun x : ℝ => (",p.center.offset,") + (",p.center.slope[0],")*x)");
    auto v = text("(fun x : ℝ => (",p.slope,")*x + (",p.offset,"))");
    auto prior = text("(",p.prior.mean,") (",p.prior.variance,")");
    auto proof = text("qsym_conditional_variance ",matrix," ",shift," ",back," (",c,") ",
        prior," (",p.innovation.variance,") ",mean," (",p.slope,") (",p.offset,")");
    auto literal = text("fun z => (",c,") * Distribution.ConditionalVariance.joint ",
        "(Distribution.Gaussian.pdf ",prior,") ",mean," ",v," (",p.innovation.variance,") (",back," z)");
    auto arena = Session.open();
    auto report = present(arena.arena,p.pdf(arena.arena,inverse,c),names,literal,proof);
    if (!report.law.literal.length) return Report.init;
    report.relation = "ConditionalVariance.Marked";
    report.law.error = (Q(1)-stats.surviving).toString;
    report.law.mass = "1";
    report.law.successMass = stats.surviving.toString;
    report.readings = stats;
    return report;
}
