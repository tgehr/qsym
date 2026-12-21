module qsym.gaussiantrial;

import qsym.affinekernel : AffineBand;
import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, weight;
import qsym.ir : Arena, Rational, Sort;
import qsym.orbit : Reader;
import qsym.report : Report;
import std.conv : text;
@safe:

private void term(ref string display, Rational c, string value = null) {
    if (c.zero) return;
    if (c < Rational(0)) { display ~= "-"; c = -c; }
    else if (display.length) display ~= "+";
    if (!value.length) display ~= c.toString;
    else display ~= (c.one ? "" : text(c,"·")) ~ value;
}

private struct Formula {
    Gaussian g;
    AffineBand w;
    Rational width, root;
    // A missing rational root leaves the radical symbolic.
    string radical() { return text("sqrt(",width,"·π)⁻¹"); }
    string kernel(Rational x) {
        auto d = x-g.mean;
        auto e = d*d/width;
        return e.zero ? "" : text("·exp(-",e,")");
    }
    string density() {
        string x;
        term(x,w.slope,"@axis@");
        term(x,w.offset);
        if (!w.offset.zero) x = "("~x~")";
        return x;
    }
    // Integral of (a·x+b)·p over [l,u] is (a·m+b) times the CDF
    // difference, plus a·v times the drop in density across the cell.
    string mass(bool total) {
        auto m = total ? w.at(g.mean) : Rational(0);
        auto l = w.left, h = w.right;
        string area;
        Rational[Rational] erf;
        void add(Rational x, Rational q) {
            if (x < Rational(0)) { x = -x; q = -q; }
            if (!x.zero) erf[x] = erf.get(x,Rational(0))+q;
        }
        add(w.hi-g.mean,m-h);
        add(w.lo-g.mean,l-m);
        import std.algorithm : sort;
        foreach (d; erf.keys.sort()) {
            auto v = root.zero ? text(d,"/sqrt(",width,")") : text(d/root);
            term(area,erf[d]/Rational(2),"erf("~v~")");
        }
        term(area,(l+h)/Rational(2));
        if (total && kernel(w.lo) != kernel(w.hi)) {
            auto c = w.slope*g.variance;
            if (!root.zero) c = c/root;
            auto f = root.zero ? radical : "sqrt(π)⁻¹";
            term(area,c,f~kernel(w.lo));
            term(area,-c,f~kernel(w.hi));
        }
        return area;
    }
    Report report() {
        auto z = "("~mass(true)~")⁻¹";
        auto e = mass(false);
        auto error = e.length ? z~"·("~e~")" : "0";
        auto factor = root.zero ? radical : "sqrt(π)⁻¹"~(root.one ? "" : text("·(",root.inverse,")"));
        string x = "@axis@";
        if (!g.mean.zero) {
            term(x,-g.mean);
            x = "("~x~")";
        }
        auto pdf = text("([",w.lo,"≤@axis@∧@axis@≤",w.hi,"]·(",density,"·",z,"·",factor,
            "·exp(",width.one ? "-" : text("-",width.inverse,"·"),x,"^2)))");
        enum ns = "Distribution.Gaussian.Trial.";
        auto args = text(" (",g.mean,") (",g.variance,") (",w.lo,") (",w.hi,") (",
            w.slope,") (",w.offset,") (",w.left,") (",w.right,")");
        auto law = Collected(pdf~"·λ[@axis@]","ℝ",ns~"law"~args,"1",null,null,error);
        law.density = pdf;
        auto kind = "Set.I"~(w.closedLo ? "c" : "o")~(w.closedHi ? "c" : "o");
        auto proof = "qsym_gauss_eval\n  qsym_gaussian_trial"~args~" "~kind;
        auto result = Report(law,"Gaussian.Trial.Observed (errorProbability ξ)",proof,null,true);
        result.leanError = ns~"share"~args;
        return result;
    }
}

package Report gaussianTrial(Arena a, FunctionResult result) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted ||
        !b.integrateContinuous() || outcomeType(result,true) != b.scalarType(Sort.real_) ||
        b.context(result.reduction.output) != b.empty()) return Report.init;
    auto r = Reader(a,b);
    auto top = r.node(result.reduction.output.id);
    Formula f;
    if (top.op != BoundOp.distributionBind || r.node(top.b).op != BoundOp.lambda ||
        !weight(a,b,r.node(top.a),f.g)) return Report.init;
    if (!f.w.read(r,r.node(top.b).a) || f.w.slope.zero) return Report.init;
    import qsym.budget : Budget, Limit;
    import qsym.elementary : Elementary;
    f.width = Rational(2)*f.g.variance;
    try {
        if (!(new Elementary(a,new Budget(100_000,8,64))).root(f.width,2,f.root)) f.root = Rational(0);
    } catch (Limit) { return Report.init; }
    return f.report();
}
