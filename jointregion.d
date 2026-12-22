module qsym.jointregion;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Op, Rational;
import qsym.jointaffine : invert;
import qsym.orbit : Reader;
import qsym.report : Report;
import qsym.statistics : statistics;
import qsym.types : TypeId, TypeKind;
import qsym.uniformreport : interval, Interval;
import std.array : join, split;
import std.conv : text;

@safe:

private alias Row = Reader.Affine;
private struct Cut {
    Row form;  // form(x) ≤ 0 (or < 0)
    bool strict;
}

// Eliminate one variable by pairing every lower with every upper bound.
// Failure to show redundancy just retains the inequality. The emitted
// support is independently checked against the original affine guards.
private bool implied(Row target, Row[] others, uint n) {
    Cut[] work;
    foreach (q; others) work ~= Cut(q);
    target.offset = -target.offset;
    foreach (ref c; target.slope) c = -c;
    work ~= Cut(target,true);
    foreach (i; 0..n) {
        Cut[] next;
        foreach (x; work) {
            auto a=x.form.slope[i];
            if (a.zero) next ~= x;
            if (a >= Rational(0)) continue;
            foreach (y; work) {
                auto b=y.form.slope[i];
                if (b <= Rational(0)) continue;
                if (next.length>=64) return false;
                Row row;
                row.offset = b*x.form.offset-a*y.form.offset;
                if (row.offset.words>128) return false;
                foreach (k; i+1..n) {
                    row.slope[k] = b*x.form.slope[k]-a*y.form.slope[k];
                    if (row.slope[k].words>128) return false;
                }
                next ~= Cut(row,x.strict || y.strict);
            }
        }
        work = next;
    }
    foreach (q; work)
        if (q.form.offset > Rational(0) || q.strict && q.form.offset.zero) return true;
    return false;
}

private bool bounded(Row row) {
    if (row.offset.words>64) return false;
    foreach (q; row.slope) if (q.words>64) return false;
    return true;
}

private Row expand(Row form, Row[] inverse) {
    Row r;
    r.offset = form.offset;
    foreach (i,back; inverse) {
        auto c=form.slope[i];
        r.offset = r.offset + c*back.offset;
        foreach (j; 0..inverse.length)
            r.slope[j] = r.slope[j]+c*back.slope[j];
    }
    return r;
}

private string leanForm(Row row,string name="u",bool scalar=false) {
    string s = "(" ~ row.offset.toString ~ ")";
    foreach (i,c; row.slope) if (!c.zero)
        s ~= text(" + (",c,") * ",name,scalar ? "" : text(" ",i));
    return s;
}

private string predicate(Cut[] cuts, uint n) {
    if (!cuts.length) return "Set.univ";
    string[] tests;
    foreach (q; cuts)
        tests ~= leanForm(q.form,"u",!n) ~ (q.strict ? " < 0" : " ≤ 0");
    return text("({u : ",n ? text("Fin ",n," → ℝ") : "ℝ"," | ",tests.join(" ∧ "), "})");
}

private string inequality(Row row,string[] names) {
    string s;
    size_t count, index;
    bool negative;
    foreach (i,x; names) {
        auto c=row.slope[i];
        if (c.zero) continue;
        if (!count++) {
            index=i;
            auto k=c<Rational(0) ? -c : c;
            row.offset=row.offset/k;
            foreach (ref w; row.slope) w=w/k;
            c=row.slope[i];
        }
        negative=c<Rational(0);
        if (negative) { s~="-"; c= -c; }
        else if (s.length) s~="+";
        s~=x;
        if (!c.one) s~=text("·(",c,")");
    }
    if (count==1 && negative) return text(row.offset,"≤",names[index]);
    return text(s,"≤",-row.offset);
}

private struct Draw {
    Interval box, clip;
    Cut[] local;
    int position = -1;
}

/// Independent uniform draws with a polyhedral observation and an
/// invertible affine image of the retained coordinates. Drop only
/// coordinates with separate one-dimensional restrictions. Neither
/// the sampler order nor intermediate partial-score semantics change.
package Report jointRegion(Arena a, FunctionResult result, string axis, bool normalize) {
    auto b=result.bindings, ty=outcomeType(result,false);
    if (ty==TypeId.init || !b.integrateContinuous()) return Report.init;
    auto t=b.typePool.view(ty);
    if (t.kind!=TypeKind.vector || b.typePool.view(t.fields[0]).kind!=TypeKind.real_)
        return Report.init;
    auto names=axis.split(",");
    auto n=cast(uint)names.length;
    if (n<2 || n>3 || n!=t.length) return Report.init;
    auto r=Reader(a,b);
    auto d=r.node(result.reduction.output.id);
    bool identity;
    if (d.op==BoundOp.distributionBind && r.node(d.b).op==BoundOp.lambda) {
        auto k=r.node(r.node(d.b).a);
        if (k.op==BoundOp.distributionDirac && r.local(k.a)) {
            identity=true;
            d=r.node(d.a);
        }
    }
    Draw[] draws;
    while (d.op==BoundOp.distributionBind) {
        Interval box;
        if (draws.length>=8 || !interval(a,b,d.a,box) ||
            r.node(d.b).op!=BoundOp.lambda) return Report.init;
        draws~=Draw(box,box);
        d=r.node(r.node(d.b).a);
    }
    auto count=cast(uint)draws.length;
    if (count<n) return Report.init;
    Cut[] guards;
    bool collect(uint id, uint depth=0) {
        auto p=r.node(id);
        if (depth>=8 || p.op!=BoundOp.primitive || guards.length>=8) return false;
        auto kind=a.view(a.at(p.data)).op;
        if (kind==Op.and_) return collect(p.a,depth+1) && collect(p.b,depth+1);
        Row x,y;
        if ((kind!=Op.le && kind!=Op.lt) || !r.affine(p.a,count,x) ||
            !r.affine(p.b,count,y)) return false;
        x.offset=x.offset-y.offset;
        foreach (i; 0..count) x.slope[i]=x.slope[i]-y.slope[i];
        if (x.fixed || !bounded(x)) return false;
        guards~=Cut(x,kind==Op.lt);
        return true;
    }
    while (d.op==BoundOp.conditional) {
        if (r.node(d.c).op!=BoundOp.distributionZero || !collect(d.a)) return Report.init;
        d=r.node(d.b);
    }
    if (!guards.length || d.op!=BoundOp.distributionDirac) return Report.init;
    d=r.node(d.a);
    auto outputs=new Row[n];
    bool[8] used;
    foreach (ref row; outputs) {
        if (d.op!=BoundOp.vectorCons || !r.affine(d.a,count,row)) return Report.init;
        foreach (i; 0..count) if (!row.slope[count-1-i].zero) used[i]=true;
        d=r.node(d.b);
    }
    if (d.op!=BoundOp.vectorNil) return Report.init;
    int pos=0;
    foreach (i,ref draw; draws) if (used[i]) draw.position=pos++;
    if (pos!=n) return Report.init;

    Row toUnit(Row q) {
        Row row;
        row.offset=q.offset;
        foreach (j,draw; draws) if (draw.position>=0) {
            auto c=q.slope[count-1-j];
            row.slope[draw.position]=c*draw.box.width;
            row.offset=row.offset+c*draw.box.lo;
        }
        return row;
    }
    Cut[] active;
    foreach (q; guards) {
        bool dropped;
        foreach (i,ref draw; draws) if (!used[i]) {
            auto c=q.form.slope[count-1-i];
            if (c.zero) continue;
            // The filter must not couple an omitted coordinate to another.
            foreach (j; 0..count) if (j!=count-1-i && !q.form.slope[j].zero)
                return Report.init;
            auto bound= -q.form.offset/c;
            if (c<Rational(0)) {
                if (bound>draw.clip.lo) draw.clip.lo=bound;
            } else if (bound<draw.clip.hi) draw.clip.hi=bound;
            if (draw.clip.hi<=draw.clip.lo) return Report.init;
            Row local;
            local.offset=q.form.offset;
            local.slope[0]=c;
            draw.local~=Cut(local,q.strict);
            dropped=true;
        }
        if (!dropped) {
            auto unit=toUnit(q.form);
            if (!bounded(unit)) return Report.init;
            active~=Cut(unit,q.strict);
        }
    }
    auto mass=Rational(1);
    foreach (draw; draws) if (draw.position<0)
        mass=mass*(draw.clip.width/draw.box.width);
    foreach (ref row; outputs) {
        row=toUnit(row);
        if (!bounded(row)) return Report.init;
    }
    Row[] inverse;
    Rational jacobian;
    if (!invert(outputs,inverse,jacobian)) return Report.init;
    Row[] faces;
    foreach (q; active) faces~=q.form;
    foreach (i; 0..n) {
        Row lo,hi;
        lo.slope[i]=Rational(-1);
        hi.slope[i]=Rational(1);
        hi.offset=Rational(-1);
        faces~=[lo,hi];
    }
    foreach_reverse (i; 0..faces.length) {
        auto others=faces[0..i]~faces[i+1..$];
        if (implied(faces[i],others,n)) faces=others;
    }
    string[] tests;
    Cut[] outCuts;
    foreach (face; faces) {
        auto back=expand(face,inverse);
        if (!bounded(back)) return Report.init;
        tests~=inequality(back,names);
        outCuts~=Cut(back);
    }
    if (!tests.length) return Report.init;
    auto support=tests[$-1];
    foreach_reverse (i,test; tests[0..$-1]) {
        support=test~"∧"~support;
        if (i) support="("~support~")";
    }

    auto stats=normalize ? statistics(a,result,false,false) : null;
    if (normalize && (stats is null || stats.evidence<=Rational(0))) return Report.init;
    auto z=normalize ? stats.evidence : Rational(1);
    auto scale=mass*jacobian/z;
    auto value=scale.integral ? scale.toString : text("(",scale,")");
    string display="(["~support~"]"~(scale.one ? "" : "·"~value)~")";
    foreach (name; names) display~="·λ["~name~"]";
    auto literal=text("Set.indicator ",predicate(outCuts,n)," (fun _ => (",scale," : ℝ))");
    string[] matrix,shift;
    foreach (row; outputs) {
        string[] coeff;
        foreach (j; 0..n) coeff~=row.slope[j].toString;
        matrix~=coeff.join(", ");
        shift~=row.offset.toString;
    }
    auto proof=text("qsym_region (!![",matrix.join("; "),"]) (![",shift.join(", "),"]) ",
        predicate(active,n)," (",mass,") (",z,")\n  · ");
    string[] away;
    foreach (q; active) if (q.strict) {
        string[] witness;
        bool pick=q.form.offset.zero;
        foreach (j; 0..n) {
            auto take=pick && !q.form.slope[j].zero;
            witness~=take?"1":"0";
            if (take) pick=false;
        }
        away~=text("qsym_region_face (fun u : Fin ",n," → ℝ => ",leanForm(q.form),") (![",
            witness.join(", "),"])");
    }
    if (away.length) proof~="filter_upwards ["~away.join(", ")~"] with v";
    else proof~="apply Filter.Eventually.of_forall; intro v";
    foreach (i; 0..away.length) proof~=text(" hface",i);
    proof~="\n    qsym_region_support";
    if (identity) proof~="\n  apply Distribution.JointRegion.identity";
    foreach (i,draw; draws) {
        if (draw.position>=0) proof~=text("\n  qsym_region_draw u",i,draw.box.arguments);
        else proof~=text("\n  qsym_region_discard u",i,draw.box.arguments,draw.clip.arguments,
            " ",predicate(draw.local,0));
    }
    proof~="\n  qsym_region_point";
    auto law=Collected(display,text("Fin ",n," → ℝ"),literal,z.toString,null,null,"0",z.toString);
    auto report=Report(law,normalize ? "JointRegionConditional" : "JointRegionDensity 1",proof);
    if (n==2) {
        import qsym.jointcdf : jointCDF;
        Row[] planes;
        foreach (cut; outCuts) planes~=cut.form;
        report.lowerRay=jointCDF(planes,scale,names);
    }
    report.readings=stats;
    return report;
}
