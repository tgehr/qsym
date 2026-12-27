/// Means of the results of programs over real numbers. They are integrals like
/// the masses, so that they can be found where there is no density, or none that
/// is elementary.
module qsym.meanreport;

import qsym.cellproof : Certificate, NumberProgram, Part, Shares, mul, quotient;
import qsym.drawdata : Definitions;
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

    /// The mass of a program without markers is given.
    static bool of(ref Certificate e, NumberProgram p, bool normalize, Shares shares, out Mean m) {
        auto markers = p.markers;
        if (markers || !normalize) {
            // The mass is that of the successes, or it is not used.
            auto x = e.another;
            if (!found(x,p,normalize,shares,m)) return false;
            e.definitions = x.definitions;
            return true;
        }
        return found(e,p,normalize,shares,m);
    }
    private static bool found(ref Certificate e, NumberProgram p, bool normalize, Shares shares, out Mean m) {
        auto a = e.a;
        auto markers = p.markers;
        string evidence;
        if (!e.exist(p.data,true,evidence)) return false;
        Part[] first, whole;
        foreach (l; p.leaves) if (!p.fails(l)) {
            whole ~= p.whole(l);
            first ~= Part(l.k,mul(Data.of(".term",l.results[0]),whole[$-1].w));
        }
        Certificate.Total t, mass;
        string weight;
        if (normalize && !markers) mass = shares.all;
        if (normalize && markers && !e.weigh(whole,true,mass,weight)) return false;
        if (!e.total(first,t)) return false;
        auto w = m.value = a.data(t.value,0);
        auto trees = "[" ~ t.trees.join(", ") ~ "]", names = e.same(t.raw,w), ratio = "none";
        auto M = a.data(mass.value,0);
        if (normalize) {
            if (!e.closed.need(Bound.above,M)) return false;
            m.value = quotient(a,t.value,mass.value);
            // One of the results can be a shorter way to write it.
            foreach (l; p.leaves) if (!p.fails(l) && l.results[0].closed && l.results[0].size < m.value.size) {
                auto before = e.closed.failure;
                if (e.closed.same(l.results[0],m.value).length) m.value = l.results[0];
                e.closed.failure = before;
            }
            if (m.value != Data.of(".div",w,M)) ratio = e.same(M.times(m.value),w);
        }
        if (e.closed.failure.length || e.failure.length) return false;
        auto facts = !normalize ? "(Distribution.Cells.known_holds " ~ e.closed.shown ~ ")" : !markers ? shares.massive(e) :
            "(Distribution.Cells.kept_value (M := " ~ M.toString ~ ") (ns := " ~ e.given ~ ") (ks := " ~ e.closed.shown ~ ") (W := " ~ weight ~ ") rfl)";
        // Lean computes closed terms faster.
        auto known = !normalize ? "(Distribution.Cells.known " ~ e.closed.shown ~ ")" : !markers ? "(" ~ shares.facts(e) ~ ")" :
            "(Distribution.Cells.signed (Distribution.Cells.Weight.positive " ~ weight ~ ") " ~ M.toString ~ " " ~ e.given ~ " " ~ e.closed.shown ~ ")";
        string computed(string name, string f, string rest) {
            return e.program.length ? e.definitions.claim(name,"Distribution.Cells." ~ f ~ " " ~ known ~ " " ~ rest ~ " = true") : "rfl";
        }
        auto first_ = computed("brings","brings",(markers ? "Distribution.Cylinder.succeeds " : "Distribution.Cylinder.everyone ") ~ e.program ~ " " ~ trees ~ " " ~ names ~ " " ~ w.toString);
        auto text = "(E := " ~ evidence ~ ") (w := " ~ w.toString ~ ") (Us := " ~ trees ~ ") (N := " ~ names ~ ")" ~ (normalize ? " (v := " ~ m.value.toString ~ ") (N' := " ~ ratio ~ ")" : "");
        m.proof = "(Distribution.Cells." ~ (markers ? "marked_" : "") ~ (normalize ? "mean" : "moment") ~ " " ~ text ~
            "\n    " ~ facts ~ "\n    " ~ e.reads ~ " rfl " ~ first_ ~ (normalize ? " " ~ computed("ratio","ratio",M.toString ~ " " ~ w.toString ~ " " ~ ratio ~ " " ~ m.value.toString) : "") ~ ")";
        return true;
    }
    void write(Shown shown, const string[] parameters, ref Report report) {
        report.terms.mean = proof;
        report.law.mean = shown.number(value);
        report.leanMean = value.written(null,parameters);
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
    Definitions definitions;
    if (!NumberProgram.of(a,result,markers,p,definitions) || p.parameters.length) return Report.init;
    auto e = Certificate(new Sums);
    e.definitions = definitions;
    Shares shares;
    if (normalize && !markers && !Shares.of(e,p,true,shares)) return none(e);
    Mean mean;
    if (!Mean.of(e,p,normalize,shares,mean)) return none(e);
    Report report;
    report.relation = "Mean";
    report.terms = new ObservedTerms;
    p.evaluated(report.terms,e.definitions.add("program","Distribution.Cylinder.Program",p.term));
    report.terms.definitions = e.definitions.code;
    mean.write(Shown(a,result.bindings),null,report);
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
    // Functions that are bounded on bounded sets.
    check(draw("x",unit,draw("y",unit,"δ(exp(x+y))")),"-2·e+exp(2)+1",".bounds");
    // Factors of the draws outside do not matter, and most of the conditions on them.
    check(draw("x",unit,draw("y",unit,"if 0<x then if 0<y then δ(log(x)*log(y)) else zeroD(ℝ) else zeroD(ℝ)")),"1","(.trees [(.free [false, true] (.tree ");
    check(draw("x",unit,draw("y",unit,"if 0<x then if x<y then δ(1/y) else zeroD(ℝ) else zeroD(ℝ)")),"2","(.trees [(.split ");
    // The result is bounded where there are weights, although the integral of the bound is not found.
    check(draw("x",rate,draw("y",rate,"if 0<x∧0<y then δ(x/(x+y)) else zeroD(ℝ)")),null,null);
    // A mass that is not one, and paths that fail.
    check(draw("x","[0≤t]*exp(-2*t)","δ(x)"),"1/2","(.moments");
    check(draw("x","[0≤t]*exp(-2*t)","δ(x)"),"1/4","(.moments",false,false);
    check(draw("x",rate,"if x<1 then δ(zeroD(ℝ)) else δ(δ(x))"),"2","(.moments",true);
    // A mass that is a sum, and is positive as the weights are so somewhere.
    check(draw("x",rate,draw("y",normal,"if x<y then δ(x) else zeroD(ℝ)")),"(-sqrt(π)⁻¹·sqrt(2)+1)·(exp(1/2)·erf(sqrt(2)⁻¹)-exp(1/2)+1)⁻¹","(.moments");
    check(draw("x",rate,draw("y","[x≤t∧t≤x+1]","if y<1/2 then δ(x*y) else zeroD(ℝ)")),"(19/4·exp(-1/2)-23/8)·(exp(-1/2)-1/2)⁻¹","(.moments");
    // There is no mean, or the integral is not elementary.
    check(draw("x","[1≤t]*(t^2)⁻¹","δ(x)"),null,null);
    check(draw("x",normal,"δ(exp(x)/(1+exp(x)))"),null,null);
}
