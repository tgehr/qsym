/// Means of the results of programs over real numbers. They are integrals like
/// the masses, so that they can be found where there is no density, or none that
/// is elementary.
module qsym.meanreport;

import qsym.cellproof : Certificate, NumberProgram, Part, mul;
import qsym.formalsum : Sum, Sums;
import qsym.functional : FunctionResult;
import qsym.ir : Arena;
import qsym.realdata : Bound, Data;
import qsym.report : ObservedTerms, Report;
import qsym.shownterm : Shown;
import std.array : join;

@safe:

/// `CellMean.lean`: the integral of the results of some leaves of a program, and its mean.
package struct Mean {
    Data value;
    string proof;

    /// The mass of a program without markers is given, with its name.
    static bool of(ref Certificate e, NumberProgram p, bool normalize, Sum mass, string shown, out Mean m) {
        auto a = e.a;
        auto markers = p.markers;
        string evidence;
        if (!e.exist(p.data,true,evidence)) return false;
        Part[] first, whole;
        foreach (l; p.leaves) if (!p.fails(l)) {
            whole ~= p.whole(l);
            first ~= Part(l.k,mul(Data.of(".term",l.results[0]),whole[$-1].w));
        }
        Certificate.Total t, s;
        if (!e.total(first,t)) return false;
        auto w = m.value = a.data(t.value,0);
        auto text = "(E := " ~ evidence ~ ") (w := " ~ w.toString ~ ") (Us := [" ~ t.trees.join(", ") ~ "]) (N := " ~ e.same(t.raw,w) ~ ")";
        if (normalize) {
            if (markers) {
                if (!e.total(whole,s)) return false;
                mass = s.value;
            }
            auto M = a.data(mass,0);
            if (!e.closed.need(Bound.above,M)) return false;
            m.value = a.data(a.over(t.value,mass),0);
            shown = !markers ? "(W := " ~ shown ~ ")" : "(Ts := [" ~ s.trees.join(", ") ~ "]) (N₀ := " ~ e.same(s.raw,M) ~ ")";
            text ~= "\n    (M := " ~ M.toString ~ ") " ~ shown ~ " (v := " ~ m.value.toString ~ ") (N' := " ~ e.same(M.times(m.value),w) ~ ")";
        }
        if (e.closed.failure.length || e.failure.length) return false;
        m.proof = "(Distribution.Cells." ~ (markers ? "marked_" : "") ~ (normalize ? "mean" : "moment") ~ " (ns := " ~ e.closed.shown ~ ") " ~ text ~
            "\n    (evaluated γ ξ ρ) rfl rfl rfl" ~ (normalize ? " rfl rfl" : "") ~ ")";
        return true;
    }
    void write(Shown shown, ref Report report) {
        report.terms.mean = proof;
        report.law.mean = shown.number(value);
        report.leanMean = value.written(null);
        report.law.score = "fun x => (x : ℝ)";
        report.law.leanType = "ℝ";
    }
}

private Report none(ref Certificate e) {
    debug(cells) { import std.stdio : stderr; () @trusted { stderr.writeln("mean: ",e.failure,e.closed.failure); }(); }
    return Report.init;
}

/// The mean alone.
Report meanReport(Arena a, FunctionResult result, bool markers, bool normalize) {
    NumberProgram p;
    if (!NumberProgram.of(a,result,markers,p)) return Report.init;
    auto e = Certificate(new Sums);
    Certificate.Total all;
    string mass;
    if (normalize && !markers) {
        Part[] whole;
        foreach (l; p.leaves) whole ~= p.whole(l);
        if (!e.mass(p.data,whole,all,mass)) return none(e);
    }
    Mean mean;
    if (!Mean.of(e,p,normalize,all.value,mass,mean)) return none(e);
    Report report;
    report.relation = "Mean";
    report.terms = new ObservedTerms;
    p.evaluated(report.terms,e.definitions.add("program","Distribution.Cylinder.Program",p.term));
    report.terms.definitions = e.definitions.code;
    mean.write(Shown(a,result.bindings),report);
    return report;
}

@system unittest {
    import core.exception : AssertError;
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    enum unit = "[0≤t∧t≤1]", normal = "exp(-t^2/2)/sqrt(2*π)", rate = "[0≤t]*exp(-t)";
    string draw(string x, string weight, string body) { return "bindD(weightD(λ(t:ℝ)." ~ weight ~ ",lebesgueD()),λ(" ~ x ~ ":ℝ)." ~ body ~ ")"; }
    void check(string term, string mean, string evidence, bool markers = false, bool normalize = true, size_t line = __LINE__) {
        import std.algorithm : canFind;
        FunctionSyntax syntax;
        auto r = meanReport(a,syntax.run(a,term),markers,normalize);
        if (r.law.mean != mean || mean.length && !r.terms.mean.canFind("(E := " ~ evidence))
            throw new AssertError(r.law.mean ~ (r.available ? " by " ~ r.terms.mean : ""),__FILE__,line);
    }
    // Draws between polynomials in the ones before them, and draws that have the moments.
    check(draw("x",unit,"δ(x^3)"),"1/4",".bounds");
    check(draw("x",normal,draw("y","exp(-(t-x)^2/2)/sqrt(2*π)","δ(x*y)")),"1","(.moments");
    check(draw("x",normal,draw("y",normal,"if x<y then δ(y) else δ(x)")),"sqrt(π)⁻¹","(.moments");
    check(draw("x",normal,draw("y","[x≤t∧t≤x+1]","δ(x+y)")),"1/2","(.moments");
    // Results that are bounded only where they are needed, or that have no density.
    check(draw("x",rate,"δ([0≤x]*exp(-x))"),"1/2","(.trees");
    check(draw("x",unit,"if x<2 then δ(x) else δ(1/x)"),"1/2","(.trees");
    // A mass that is not one, and paths that fail.
    check(draw("x","[0≤t]*exp(-2*t)","δ(x)"),"1/2","(.moments");
    check(draw("x","[0≤t]*exp(-2*t)","δ(x)"),"1/4","(.moments",false,false);
    check(draw("x",rate,"if x<1 then δ(zeroD(ℝ)) else δ(δ(x))"),"2","(.moments",true);
    // There is no mean, or the integral is not elementary.
    check(draw("x","[1≤t]*(t^2)⁻¹","δ(x)"),null,null);
    check(draw("x",normal,"δ(exp(x)/(1+exp(x)))"),null,null);
}
