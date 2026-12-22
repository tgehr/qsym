module qsym.jointcdf;

import qsym.ir : Rational;
import qsym.orbit : Reader, LatticeCDF;
import std.conv : text;

@safe:

private alias Row = Reader.Affine;
private alias R = Rational;
private struct Line {
    R b,k; // b + k*x
    R eval(R x) const { return b+k*x; }
    string args() const { return text(" (",b,") (",k,")"); }
}
private struct Band {
    R l,r;
    Line lo,hi;
}
private bool compact(R x) { return x.words <= 64; }

// A bounded intersection of closed half-planes. On consecutive vertex
// abscissae each envelope is one line. The support proof checks every
// selected line, the order of the endpoints and the bounding rectangle.
private Band[] sections(Row[] cuts, out R bottom, out R top) {
    import std.algorithm : sort;
    R[] knots;
    if (cuts.length > 12) return null;
    foreach (i,p; cuts) foreach (q; cuts[0..i]) {
        auto a=p.slope[0], b=p.slope[1], c=q.slope[0], d=q.slope[1];
        auto det=a*d-b*c;
        if (det.zero) continue;
        auto x=(b*q.offset-d*p.offset)/det;
        auto y=(c*p.offset-a*q.offset)/det;
        if (!compact(x) || !compact(y)) return null;
        bool inside=true;
        foreach (f; cuts)
            if (f.offset+f.slope[0]*x+f.slope[1]*y > R(0)) { inside=false; break; }
        if (!inside) continue;
        if (!knots.length || y<bottom) bottom=y;
        if (!knots.length || y>top) top=y;
        knots~=x;
    }
    if (knots.length<2) return null;
    knots.sort;
    Band[] result;
    foreach (i; 1..knots.length) {
        auto l=knots[i-1], r=knots[i];
        if (l==r) continue;
        auto mid=(l+r)/R(2);
        Line lo,hi;
        bool lower,upper;
        foreach (f; cuts) {
            auto k=f.slope[1];
            if (k.zero) continue;
            auto g=Line(-f.offset/k,-f.slope[0]/k);
            if (!compact(g.b) || !compact(g.k)) return null;
            if (k < R(0)) {
                if (!lower || g.eval(mid)>lo.eval(mid)) lo=g;
                lower=true;
            } else {
                if (!upper || g.eval(mid)<hi.eval(mid)) hi=g;
                upper=true;
            }
        }
        if (!lower || !upper || lo.eval(l)>hi.eval(l) || lo.eval(r)>hi.eval(r)) return null;
        result~=Band(l,r,lo,hi);
    }
    return result;
}

private string plus(R c) {
    return c.zero ? "" : (c<R(0) ? "" : "+")~c.toString;
}

private string positive(string s) { return "max(0,"~s~")"; }

private string formula(Band[] bands,R scale,string x,string y) {
    // Adjacent edges can contribute the same square at a shared vertex.
    // Combine those coefficients while retaining the geometric traversal order.
    string[] terms;
    R[string] weights;
    void add(R c,string s) {
        if (s !in weights) terms~=s;
        weights[s]=weights.get(s,R(0))+c;
    }
    foreach (f; bands) {
        auto a=positive(x~plus(-f.l)), b=positive(x~plus(-f.r));
        auto dx="("~a~"-"~b~")";
        foreach (i,line; [f.lo,f.hi]) {
            auto c=i ? -scale : scale;
            if (line.k.zero) {
                add(c,dx~"·"~positive(y~plus(-line.b)));
                continue;
            }
            auto start= -line.eval(f.l);
            auto step=line.k==R(-1) ? "+"~a~"-"~b :
                line.k.one ? "-"~a~"+"~b : plus(-line.k)~"·"~dx;
            auto weight=c/(R(2)*line.k);
            add(weight,positive(y~plus(start))~"^2");
            add(-weight,positive(y~step~plus(start))~"^2");
        }
    }
    string result;
    foreach (s; terms) {
        auto c=weights[s];
        if (c.zero) continue;
        if (c < R(0)) { result~="-"; c= -c; }
        else if (result.length) result~="+";
        if (!c.one) result~=text(c,"·");
        result~=s;
    }
    return result;
}

/// CDF of a constant planar density, including conditioned affine images.
/// The density observer has already justified the removal of strict faces.
package LatticeCDF jointCDF(Row[] cuts,R scale,string[] names) {
    if (names.length!=2 || scale<=R(0)) return LatticeCDF.init;
    R bottom,top;
    auto bands=sections(cuts,bottom,top);
    if (!bands.length) return LatticeCDF.init;
    auto proof=text("  unfold displayed\n  refine Distribution.Orthant.sweep (",bands[0].l,
        ") (",bands[$-1].r,") (",bottom,") (",top,") (by norm_num) ?_ ?_ ?_\n",
        "  · qsym_cdf_measurable\n  · qsym_cdf_box\n  ·\n");
    auto literal="";
    foreach (i,band; bands) {
        if (i+1 < bands.length) proof~=text("    refine Distribution.Orthant.join (",band.r,") ?_ ?_\n    · ");
        else proof~="    ";
        proof~=text("exact Distribution.Orthant.band",band.lo.args,band.hi.args,
            " (by norm_num) (by qsym_cdf_slice) (by qsym_cdf_order)\n");
        auto area=text("Distribution.Orthant.area (",band.l,") (",band.r,")");
        literal~=text("(",area,band.lo.args," x y - ",area,band.hi.args," x y)");
        if (i+1<bands.length) literal~=" + (";
    }
    foreach (i; 1..bands.length) literal~=")";
    return LatticeCDF(formula(bands,scale,names[0],names[1]),text("(",scale,") * (",literal,")"),
        proof);
}
