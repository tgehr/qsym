module qsym.ellipsoid;

import qsym.binding : BoundOp;
import qsym.budget : Budget, Limit;
import qsym.collected : Collected, outcomeType;
import qsym.elementary : Elementary;
import qsym.functional : FunctionResult;
import qsym.quadraticform : Form, polynomial;
import qsym.ir : Arena, Op, Rational, Sort;
import qsym.orbit : Reader;
import qsym.report : Report;
import qsym.uniformreport : Interval, interval;
import std.conv : text;

@safe:
private alias Q = Rational;
private enum ns = "Distribution.Ellipsoid.";

// Subtract the two forms before looking for mixed terms. Multiplication,
// repeated coordinates, offsets and either ordering of the comparison
// are handled by the same polynomial reader as the Gaussian projections.
private bool section(ref Reader r, uint id, uint n, out Form q, out bool inside, out bool strict) {
    auto test = r.node(id);
    if (test.op != BoundOp.primitive) return false;
    auto op = r.a.view(r.a.at(test.data)).op;
    if (op != Op.lt && op != Op.le) return false;
    Form[3] basis;
    foreach (i; 0..n) basis[n-1-i].linear[i] = Q(1);
    string term;
    Form other;
    if (!polynomial(r,test.a,basis[0..n],q,term) ||
        !polynomial(r,test.b,basis[0..n],other,term) ||
        !other.combine(Form(Q(-1)),false) || !q.combine(other,true)) return false;
    inside = q.matrix[0][0] > Q(0);
    strict = (op == Op.lt) == inside;
    if (!inside && !q.combine(Form(Q(-1)),false)) return false;
    foreach (i; 0..n) {
        if (q.matrix[i][i] <= Q(0)) return false;
        foreach (j; 0..i) if (!q.matrix[i][j].zero) return false;
    }
    return true;
}

// With the squares completed, each side of each axis must either be
// wholly available or end at the centre. Partial caps require a different
// section integral. Check containment exactly, before taking square roots.
package Report uniformQuadratic(Arena a, FunctionResult result, bool normalize) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted ||
        !b.integrateContinuous() || outcomeType(result,false) != b.scalarType(Sort.boolean))
        return Report.init;
    auto r = Reader(a,b);
    Interval[3] box;
    auto d = r.node(result.reduction.output.id);
    uint n;
    while (n < box.length && d.op == BoundOp.distributionBind) {
        if (r.node(d.b).op != BoundOp.lambda || !interval(a,b,d.a,box[n])) return Report.init;
        d = r.node(r.node(d.b).a);
        ++n;
    }
    Form q;
    bool inside, strict;
    if (n < 2 || d.op != BoundOp.distributionDirac ||
        !section(r,d.a,n,q,inside,strict)) return Report.init;
    Q[3] center;
    auto total = -q.constant;
    foreach (i; 0..n) {
        center[i] = -q.linear[i] / (Q(2)*q.matrix[i][i]);
        total = total + q.matrix[i][i]*center[i]*center[i];
    }
    if (total <= Q(0) || total.words > 64) return Report.init;

    string axes, fits, weights;
    Q radicand = Q(1);
    Q coefficient = Q(n==2 ? 4 : 6).inverse;
    auto calc = new Elementary(a,new Budget(4_000_000,64,192));
    foreach (i,interval; box[0..n]) {
        auto c = center[i], lo = interval.lo, hi = interval.hi;
        if (lo.words > 64 || hi.words > 64 || lo > c || hi < c) return Report.init;
        auto sq = total / q.matrix[i][i];
        if (sq.words > 64 || lo < c && (c-lo)*(c-lo) < sq ||
            c < hi && (hi-c)*(hi-c) < sq) return Report.init;
        coefficient = coefficient * Q(c==lo || c==hi ? 1 : 2) / interval.width;
        Q radius;
        bool exact;
        try exact = calc.root(sq,2,radius); catch (Limit) { return Report.init; }
        string rad;
        if (exact) {
            rad = text("(",radius,")");
            coefficient = coefficient * radius;
        } else {
            rad = text("Real.sqrt (",sq,")");
            radicand = radicand * sq;
        }
        axes ~= text(" ⟨(",lo,"),(",hi,"),(",c,"),",rad,"⟩");
        fits ~= "\n  · qsym_ellipsoid_fits";
        weights ~= text("\n  · qsym_uniform_weight (",lo,") (",hi,")");
    }
    // Accumulating the squares before taking a root also catches rational
    // volumes built from individually irrational semiaxes.
    string radicals, roots;
    if (!radicand.one) {
        Q product;
        try {
            if (calc.root(radicand,2,product)) coefficient = coefficient * product;
            else {
                radicals = text("·sqrt(",radicand,")");
                roots = text(" * Real.sqrt (",radicand,")");
            }
        } catch (Limit) { return Report.init; }
    }
    auto factor = coefficient.one ? "" : coefficient.toString ~ "·";
    auto volume = factor ~ "π" ~ radicals;
    auto inverse = "-" ~ volume ~ "+1";
    auto p = inside ? volume : inverse;
    auto lean = text("(",coefficient,") * Real.pi",roots);
    if (!inside) lean = "1 - (" ~ lean ~ ")";
    auto shown = text("(",inside ? inverse : volume,")·δ(0)[@axis@]+(",p,")·δ(1)[@axis@]");
    auto law = Collected(shown,"Bool",ns ~ "coin (" ~ lean ~ ")","1",
        "fun x : Bool => if x then 1 else 0",p,"0","1");
    auto tactic = (normalize ? "apply " ~ ns ~ "normalized\n  " : "") ~
        text("qsym_uniform_eval\n  apply ",ns,"report",n,axes," ",strict," ",inside,fits,weights,
            "\n  · qsym_ellipsoid_volume\n  · qsym_ellipsoid_point");
    auto report = Report(law,normalize ? "Normalized" : "TotalEq",tactic,null,true);
    report.meanFromLaw = true;
    report.leanMean = lean;
    report.meanTactic = "exact " ~ ns ~ (normalize ? "mean" : "raw") ~ " (reported γ ξ ρ)";
    return report;
}

// Test this projection directly so that a successful fallback to a different
// integration rule cannot hide a false positive or a false negative.
unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;

    enum unit = "weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD())";
    enum wide = "weightD(λ(t:ℝ).[-2≤t∧t≤2]*(1/4),lebesgueD())";
    enum clipped = "weightD(λ(t:ℝ).[0≤t∧t≤1/2]*2,lebesgueD())";
    enum scaled = "weightD(λ(t:ℝ).[0≤t∧t≤1]*2,lebesgueD())";
    void check(string label, bool supported, string expression, string left=unit,
               string right=unit) {
        auto session=Session.open(), a=session.arena;
        FunctionSyntax syntax;
        syntax.preserveInputOrder=true;
        auto source="bindD("~left~",λ(x:ℝ)."~
            (right.length?"bindD("~right~",λ(y:ℝ).":"")~"δ("~expression~")"~
            (right.length?")":"")~")";
        auto result=syntax.run(a,source);
        assert(!result.exhausted, label);
        auto report=uniformQuadratic(a,result,true);
        assert((report.law.literal.length != 0) == supported, label);
    }
    check("quarter disk", true,"x*x+y*y≤1");
    check("cancel mixed terms",true,"x*x+x*y+y*y<1+y*x");
    check("scaled exterior",true,"4<x*x+4*y*y",wide,wide);
    check("partial cap",false,"x*x+y*y≤1",clipped);
    check("centre outside box",false,"(x+1)*(x+1)+y*y≤1");
    check("mixed term",false,"x*x+x*y+y*y<1");
    check("indefinite",false,"x*x≤1+y*y");
    check("zero radius",false,"x*x+y*y≤0");
    check("shared coordinate",false,"x*x+x*x≤1",unit,"");
    check("unnormalized weight",false,"x*x+y*y≤1",scaled);
}
