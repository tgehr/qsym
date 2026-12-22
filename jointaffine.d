module qsym.jointaffine;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Rational;
import qsym.orbit : Reader;
import qsym.report : Report;
import qsym.types : TypeId, TypeKind;
import qsym.uniformreport : interval, Interval;
import std.array : join, split;
import std.conv : text;

@safe:

private alias Row = Reader.Affine;

// Gain and translation of a full-rank box image. Carry the inverse
// affine forms through the same elementary row operations as the pivot.
package bool invert(Row[] matrix, out Row[] inverse, out Rational factor) {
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

private string support(Row[] inverse, string[] names, Rational factor) {
    import std.algorithm : sort;
    struct Strip { string lo, hi; size_t count, first; Rational lower, last; }
    Strip[] strips;
    foreach (row; inverse) {
        string form;
        size_t count, first;
        Rational only;
        foreach (i, x; names) {
            auto c = row.slope[i];
            if (c.zero) continue;
            if (!count++) first=i;
            only=c;
            if (c<Rational(0)) { form~="-"; c=-c; }
            else if (form.length) form~="+";
            form~=x;
            if (!c.one) form~=text("·(",c,")");
        }
        auto lo = -row.offset, hi = Rational(1)-row.offset;
        if (count==1) {
            form=names[first];
            lo=lo/only;
            hi=hi/only;
            if (hi<lo) { auto t=hi; hi=lo; lo=t; }
        }
        strips~=Strip(text(lo,"≤",form),text(form,"≤",hi),count,first,lo,only);
    }
    // List coordinate bounds first. Break ties by the lower endpoint
    // and then the signed coefficient of the final coordinate.
    strips.sort!((x,y) => x.count!=y.count ? x.count<y.count :
        x.first!=y.first ? x.first<y.first : x.lower!=y.lower ? x.lower<y.lower : x.last<y.last);
    string[] tests;
    foreach (q; strips) tests~=[q.lo,q.hi];
    auto guard=tests[$-1];
    foreach_reverse (i,x; tests[0..$-1]) {
        guard=x ~ "∧" ~ guard;
        if (i) guard="(" ~ guard ~ ")";
    }
    string density="([" ~ guard ~ "]" ~ (factor.one ? "" : text("·(",factor,")")) ~ ")";
    foreach (name; names) density~="·λ[" ~ name ~ "]";
    return density;
}

/// A terminal law on independent uniform coordinates. The original
/// bind order is part of the source proof. Singular maps must retain
/// their lower-dimensional support and cannot use this rule.
package Report jointAffine(Arena a, FunctionResult result, string axis) {
    auto b=result.bindings;
    auto ty=outcomeType(result,false);
    if (ty==TypeId.init || !b.integrateContinuous()) return Report.init;
    auto outType=b.typePool.view(ty);
    if (outType.kind!=TypeKind.vector || b.typePool.view(outType.fields[0]).kind!=TypeKind.real_)
        return Report.init;
    auto names=axis.split(",");
    auto n=cast(uint)names.length;
    // Determinant expansion in the generated proof is currently limited
    // to two and three dimensions. The underlying theorem is polymorphic.
    if (n<2 || n>3 || n!=outType.length) return Report.init;
    auto r=Reader(a,b);
    auto id=result.reduction.output.id;
    auto d=r.node(id);
    bool identity;
    if (d.op==BoundOp.distributionBind && r.node(d.b).op==BoundOp.lambda) {
        auto k=r.node(r.node(d.b).a);
        if (k.op==BoundOp.distributionDirac && r.local(k.a)) {
            identity=true;
            d=r.node(d.a);
        }
    }
    auto boxes=new Interval[n];
    foreach (ref w; boxes) {
        if (d.op!=BoundOp.distributionBind || !interval(a,b,d.a,w) ||
            r.node(d.b).op!=BoundOp.lambda) return Report.init;
        d=r.node(r.node(d.b).a);
    }
    if (d.op!=BoundOp.distributionDirac) return Report.init;
    d=r.node(d.a);
    auto rows=new Row[n];
    foreach (ref row; rows) {
        Row output;
        if (d.op!=BoundOp.vectorCons || !r.affine(d.a,n,output)) return Report.init;
        row.offset=output.offset;
        foreach (j,box; boxes) {
            auto s=output.slope[n-1-j];
            row.slope[j]=s*box.width;
            row.offset=row.offset+s*box.lo;
            if (row.slope[j].words>64 || row.offset.words>64) return Report.init;
        }
        d=r.node(d.b);
    }
    if (d.op!=BoundOp.vectorNil) return Report.init;
    Row[] inv;
    Rational scale;
    if (!invert(rows,inv,scale)) return Report.init;
    string[] matrix, shift, back;
    foreach (i,row; rows) {
        string[] coeff;
        auto form=inv[i].offset.toString;
        foreach (j; 0..n) {
            coeff~=row.slope[j].toString;
            if (!inv[i].slope[j].zero) form~=text(" + (",inv[i].slope[j],") * z ",j);
        }
        matrix~=coeff.join(", ");
        shift~=row.offset.toString;
        back~=form;
    }
    auto invMap=text("(fun z : Fin ",n," → ℝ => ![",back.join(", "),"])");
    auto literal=text("Set.indicator (",invMap," ⁻¹' Set.Icc 0 1) (fun _ => (",scale," : ℝ))");
    auto proof=text("qsym_joint_affine (!![",matrix.join("; "),"]) (![",shift.join(", "),"]) ",invMap," (",scale,")");
    if (identity) proof~="\n  apply Distribution.JointAffine.identity";
    foreach (i,w; boxes) proof~=text("\n  qsym_joint_draw u",i,w.arguments);
    proof~="\n  qsym_joint_point";
    auto law=Collected(support(inv,names,scale),text("Fin ",n," → ℝ"),literal,"1",null,null,"0","1");
    auto report=Report(law,"JointDensity",proof);
    if (n==2) {
        import qsym.jointcdf : jointCDF;
        Row[] planes;
        foreach (row; inv) {
            auto lo=row;
            lo.offset= -lo.offset;
            foreach (ref c; lo.slope) c= -c;
            row.offset=row.offset-Rational(1);
            planes~=[lo,row];
        }
        report.lowerRay=jointCDF(planes,scale,names);
    }
    return report;
}
