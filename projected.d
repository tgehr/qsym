module qsym.projected;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, weight;
import qsym.ir : Arena, Op, Rational;
import qsym.orbit : Reader;
import qsym.report : Report;
import qsym.statistics : statistics;
import qsym.types : TypeId, TypeKind;
import qsym.uniformreport : Interval, interval;
import std.array : join, split;
import std.conv : text;

@safe:

private struct Endpoint {
    Rational x;
    bool strict, present;
}

// Intersections retain the actual boundary tests. The density is
// transformed by an invertible map on each *distinct* live coordinate.
private struct Bounds {
    Endpoint lo, hi;
    void cut(Rational x, bool lower, bool strict) {
        auto old = lower ? lo : hi;
        if (old.present && (lower ? x<old.x : x>old.x)) return;
        auto e = Endpoint(x,strict || old.present && old.x==x && old.strict,true);
        if (lower) lo=e;
        else hi=e;
    }
    bool empty() { return lo.present && hi.present && lo.x>=hi.x; }
    Bounds image(Rational m, Rational b) {
        auto r=this;
        if (r.lo.present) r.lo.x=m*r.lo.x+b;
        if (r.hi.present) r.hi.x=m*r.hi.x+b;
        return m<Rational(0) ? Bounds(r.hi,r.lo) : r;
    }
    string[] tests(string x, bool lean) {
        string[] list;
        if (lo.present) list~=text(lean?"(":"",lo.x,lean?") ":"",lo.strict?"<":"≤",lean?" ":"",x);
        if (hi.present) list~=text(x,lean?" ":"",hi.strict?"<":"≤",lean?" (":"",hi.x,lean?")":"");
        return list;
    }
    string intervalSet() {
        if (!lo.present && !hi.present) return "Set.univ";
        if (!lo.present) return text("(Set.Ii",hi.strict?"o":"c"," (",hi.x,"))");
        if (!hi.present) return text("(Set.I",lo.strict?"o":"c","i (",lo.x,"))");
        return text("(Set.I",lo.strict?"o":"c",hi.strict?"o":"c"," (",lo.x,") (",hi.x,"))");
    }
}

private struct Draw {
    Gaussian g;
    Interval box;
    bool normal;
    Bounds cuts;
    string axis;
    Rational slope, shift;
    Bounds clipped() {
        auto outBounds=cuts;
        if (!normal) {
            outBounds.cut(box.lo,true,false);
            outBounds.cut(box.hi,false,false);
        }
        return outBounds;
    }
}

private string density(Rational scale, Gaussian[] images, string[] names) {
    import qsym.ir : Builtin, Session, Sort;
    import qsym.simplify : simplify;
    import qsym.spec : Parameter;
    import qsym.text : Syntax;
    auto session=Session.open(), a=session.arena;
    Parameter[] parameters;
    auto d=a.real_(scale);
    foreach (i,g; images) {
        parameters~=Parameter(names[i],Sort.real_);
        auto x=a.variable(Sort.real_,cast(uint)i);
        auto t=a.sub(x,a.real_(g.mean)), w=a.real_(Rational(2)*g.variance);
        auto bell=a.call(Builtin.expR,[a.div(a.neg(a.pow(t,2)),w)]);
        auto root=a.call(Builtin.sqrtR,[a.mul(w,a.call(Builtin.pi,[]))]);
        d=a.mul(d,a.div(bell,root));
    }
    auto simple=simplify(a,d);
    if (simple.exhausted) return null;
    return Syntax(parameters).format(a,simple.output);
}

// A row may contain one coordinate, a constant, or repeated affine
// images of the same coordinate. A nonzero coefficient in two distinct
// columns would require a different change of variables.
private int column(Reader.Affine row, uint n) {
    int source=-1;
    if (row.offset.words>64) return -2;
    foreach (i; 0..n) {
        auto x=row.slope[n-1-i];
        if (x.zero) continue;
        if (source!=-1 || x.words>64) return -2;
        source=cast(int)i;
    }
    return source;
}

package Report projected(Arena a, FunctionResult result, bool marked, string axis, bool normalize) {
    auto b=result.bindings;
    if (b is null || result.exhausted || result.lowered || !b.integrateContinuous()) return Report.init;
    auto ty=outcomeType(result,marked);
    if (ty==TypeId.init) return Report.init;
    auto t=b.typePool.view(ty);
    if (t.kind!=TypeKind.vector || !t.dimension.constant || b.typePool.view(t.fields[0]).kind!=TypeKind.real_)
        return Report.init;
    auto names=axis.split(",");
    if (!names.length || names.length>8 || names.length!=t.length) return Report.init;
    auto r=Reader(a,b);
    auto d=r.node(result.reduction.output.id);
    Draw[] draws;
    uint tests;
    bool collect(uint id) {
        auto p=r.node(id);
        if (++tests>16 || p.op!=BoundOp.primitive) return false;
        auto kind=a.view(a.at(p.data)).op;
        if (kind==Op.and_) return collect(p.a) && collect(p.b);
        Reader.Affine x,y;
        auto n=cast(uint)draws.length;
        if ((kind!=Op.le && kind!=Op.lt) || !r.affine(p.a,n,x) || !r.affine(p.b,n,y)) return false;
        x.offset=x.offset-y.offset;
        foreach (i; 0..n) x.slope[i]=x.slope[i]-y.slope[i];
        auto j=column(x,n);
        if (j<0) return false;
        auto m=x.slope[n-1-j];
        draws[j].cuts.cut(-x.offset/m,m<Rational(0),kind==Op.lt);
        return true;
    }
    while (d.op==BoundOp.distributionBind || d.op==BoundOp.conditional) {
        if (d.op==BoundOp.conditional) {
            if (r.node(d.c).op!=BoundOp.distributionZero || !collect(d.a)) return Report.init;
            d=r.node(d.b);
        } else {
            Draw draw;
            if (draws.length>=8 || r.node(d.b).op!=BoundOp.lambda) return Report.init;
            draw.normal=weight(a,b,r.node(d.a),draw.g);
            if (!draw.normal && !interval(a,b,d.a,draw.box)) return Report.init;
            draws~=draw;
            d=r.node(r.node(d.b).a);
        }
    }
    if (!tests || !draws.length || d.op!=BoundOp.distributionDirac) return Report.init;
    d=r.node(d.a);
    if (marked) {
        if (d.op!=BoundOp.distributionDirac) return Report.init;
        d=r.node(d.a);
    }
    auto n=cast(uint)draws.length;
    string[] fields,atoms;
    foreach (name; names) {
        Reader.Affine row;
        if (d.op!=BoundOp.vectorCons || !r.affine(d.a,n,row)) return Report.init;
        d=r.node(d.b);
        auto j=column(row,n);
        if (j == -2) return Report.init;
        if (j<0) {
            fields~=text("(",row.offset,")");
            atoms~=text("δ(",row.offset,")[",name,"]");
            continue;
        }
        auto m=row.slope[n-1-j], c=row.offset;
        auto y=text("y",j);
        if (!draws[j].axis.length) {
            draws[j].axis=name;
            draws[j].slope=m;
            draws[j].shift=c;
            fields~=y;
        } else {
            auto k=m/draws[j].slope, h=c-k*draws[j].shift;
            fields~=text("(",k,") * ",y," + (",h,")");
            auto term=(k.one?"":text("(",k,")·"))~draws[j].axis;
            if (!h.zero) term~=text(h<Rational(0)?"":"+",h);
            atoms~=text("δ(",term,")[",name,"]");
        }
    }
    if (d.op!=BoundOp.vectorNil) return Report.init;
    string[] bounds,guards,binds,measures,images;
    Gaussian[] normals;
    auto scale=Rational(1), discarded=Rational(1);
    string proof;
    foreach (i,draw; draws) {
        auto clip=draw.clipped();
        if (clip.empty) return Report.init;
        auto args=draw.normal ? text(" (",draw.g.mean,") (",draw.g.variance,")") : draw.box.arguments;
        auto kind=draw.normal ? "gaussian" : "uniform";
        if (!draw.axis.length) {
            Rational mass;
            string more;
            if (draw.normal) {
                if (clip.lo.present && clip.hi.present ||
                    clip.lo.present && clip.lo.x!=draw.g.mean ||
                    clip.hi.present && clip.hi.x!=draw.g.mean) return Report.init;
                mass=clip.lo.present || clip.hi.present ? Rational(1)/Rational(2) : Rational(1);
            } else {
                mass=(clip.hi.x-clip.lo.x)/draw.box.width;
                more=Interval(clip.lo.x,clip.hi.x).arguments;
            }
            proof~=text("\n  qsym_project_drop_",kind," x",i,args,more," ",draw.cuts.intervalSet," (",mass,")");
            discarded=discarded*mass;
            continue;
        }
        auto m=draw.slope,c=draw.shift, y=text("y",i);
        bounds~=clip.image(m,c).tests(draw.axis,false);
        guards~=draw.cuts.image(m,c).tests(y,true);
        Rational left,right;
        if (draw.normal) {
            left=m*draw.g.mean+c;
            right=m*m*draw.g.variance;
            normals~=Gaussian(left,right);
            images~=draw.axis;
        } else {
            left=m*draw.box.lo+c;
            right=m*draw.box.hi+c;
            if (right<left) { auto v=left; left=right; right=v; }
            scale=scale/(right-left);
        }
        measures~="λ["~draw.axis~"]";
        auto pdf=draw.normal?"Gaussian.pdf":"Uniform.pdf";
        binds~=text("Distribution.bindValue (Distribution.Convolution.law (Distribution.",pdf,
            " (",left,") (",right,"))) (some fun ",y," =>\n    ");
        proof~=text("\n  qsym_project_",kind," x",i,args," (",m,") (",c,") (",left,") (",right,")");
    }
    if (!binds.length) return Report.init;
    auto stats=normalize ? statistics(a,result,marked,false) : null;
    if (normalize && (stats is null || stats.evidence<=Rational(0))) return Report.init;
    auto z=normalize ? stats.evidence : Rational(1);
    scale=scale*discarded/z;
    auto pdf=density(scale,normals,images);
    if (!pdf.length) return Report.init;
    auto display=normals.length || !scale.integral ? "("~pdf~")" : pdf;
    if (bounds.length) {
        auto support=bounds[$-1];
        foreach_reverse (i,test; bounds[0..$-1]) {
            support=test~"∧"~support;
            if (i) support="("~support~")";
        }
        display="(["~support~"]"~(scale.one && !normals.length?"":"·"~display)~")";
    }
    display~="·"~(measures~atoms).join("·");
    string literal="some (.dirac (!["~fields.join(", ")~"]))";
    if (guards.length) literal="if "~guards.join(" ∧ ")~" then "~literal~" else Distribution.zeroValue";
    foreach_reverse (s; binds) literal=s~literal~")";
    literal=text("Distribution.scaleValue (some (",discarded,")) (",literal,")");
    auto start="qsym_project_eval";
    if (normalize) {
        literal=text("Distribution.scaleValue (some ((",z," : ℝ)⁻¹)) (",literal,")");
        start~=text("\n  apply Distribution.Projected.",marked?"checkedRescale":"rescale"," ((",z," : ℝ)⁻¹)");
    }
    start~=text("\n  apply Distribution.Projected.",marked?"checked":"raw"," (",discarded,") (by norm_num)");
    auto law=Collected(display,text("(Fin ",names.length," → ℝ)"),literal,z.toString,null,null,"0",z.toString);
    auto report=Report(law,normalize?"Projected.Conditional":"TotalEq",start~proof~"\n  qsym_project_point");
    report.readings=stats;
    return report;
}

/// Opaque product continuations can hide a small finite projection.
/// Request the normal, separately translated short fold when all rows
/// have constant length and scalar continuous cells. A long or symbolic
/// row stays compact.
bool retryProjection(Arena a, FunctionResult result, Report rows) {
    import qsym.ir : Sort;
    import qsym.prefixloop : PrefixLoop;
    import qsym.randomwalkchecked : Walk;
    auto b=result.bindings;
    if (rows.relation!="Factored" || b is null) return false;
    auto ty=outcomeType(result,true);
    if (ty==TypeId.init) return false;
    auto t=b.typePool.view(ty), realType=b.scalarType(Sort.real_);
    if (t.kind!=TypeKind.vector || !t.dimension.constant || t.length>8 || t.fields[0]!=realType)
        return false;
    auto w=Walk(a,b), id=result.reduction.output.id, remaining=Rational(8);
    bool found;
    while (id!=w.absent) {
        auto d=w.node(id);
        if (d.op==BoundOp.apply) {
            auto loop=PrefixLoop(w);
            if (!loop.read(id) || b.type(b.at(loop.initialValue))!=realType || !a.isNumber(loop.count))
                return false;
            auto n=a.number(loop.count).re;
            if (n<=Rational(0) || n>remaining) return false;
            remaining=remaining-n;
            id=loop.exitId;
            found=true;
        } else if (d.op==BoundOp.distributionBind && !remaining.zero) {
            remaining=remaining-Rational(1);
            id=w.inside(d.b,BoundOp.lambda);
        } else break;
    }
    return found;
}
