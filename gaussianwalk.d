module qsym.gaussianwalk;

import qsym.collected : Collected;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Rational, Term;
import qsym.loopproof : RankedLoop;
import qsym.mixedreport : gaussianDensity;
import qsym.normalreport : Round;
import qsym.orbit : Reader, AffineRank;
import qsym.orderedpath : CountedPath;
import qsym.randomwalkchecked : Walk;
import qsym.realterm : rationalForm;
import qsym.report : ObservedTerms, Report;
import qsym.rowproduct : lengthNames;
import qsym.types : TypeKind;
import std.conv : text;
import std.string : indexOf, replace;

@safe:

private string paren(string x) { return "(" ~ x ~ ")"; }
private string literal(Rational x) { return " " ~ paren(x.toString); }

private string factor(string expression) {
    int depth;
    foreach (ch; expression) {
        if (ch == '(') ++depth;
        else if (ch == ')') --depth;
        else if ((ch == '+' || ch == '-') && !depth) return paren(expression);
    }
    return expression;
}

/// A loop whose rounds and whose end move the state by normal draws.
package Report countedGaussian(Arena a, FunctionResult result, FunctionSyntax* syntax) {
    auto b = result.bindings;
    if (b is null || result.lowered || result.exhausted || result.scalarOnly || !b.integrateContinuous()) return Report.init;
    auto root = result.reduction.output;
    auto ty = b.typePool.view(b.type(root));
    if (ty.kind != TypeKind.distribution || b.typePool.view(ty.fields[0]).kind != TypeKind.real_) return Report.init;
    CountedPath path;
    auto walk = Walk(a,b);
    Rational seed;
    uint initial, ignored;
    if (!path.scalarHeader(walk,root.id) || path.vector || !walk.pair(walk.node(root.id).b,ignored,initial) || !Reader(a,b).constant(initial,seed)) return Report.init;
    AffineRank length;
    Term[] lengths;
    string N;
    length.symbolic = !a.isNumber(path.count);
    if (length.symbolic) {
        if (syntax is null || !lengthNames(a,path.count,*syntax,lengths,length.n,N)) return Report.init;
    } else {
        length.count = a.number(path.count).re;
        length.n = N = length.count.toString;
    }
    RankedLoop loop;
    Round exit, step;
    if (!loop.open(a,b,root.id,path.count,lengths) || !Round.of(loop,RankedLoop.Rank.last,exit) || !Round.of(loop,RankedLoop.Rank.next,step) ||
        step.variance.zero && exit.variance.zero) return Report.init;
    auto start = loop.started("(" ~ seed.toString ~ ")");
    if (!start.length) return Report.init;

    enum normal = "Distribution.Normal.", ns = "Distribution.Gaussian.Walk.";
    auto terms = new ObservedTerms;
    string number(Rational q) { return rationalForm(q).term; }
    string program(string name, Round r) {
        return "\nnoncomputable def " ~ name ~ " : " ~ normal ~ "Program :=\n  " ~ r.term ~ "\ntheorem " ~ name ~ "_moves : " ~ normal ~ "Moves " ~ name ~ " " ~
            number(r.slope) ~ " " ~ number(r.offset) ~ " " ~ number(r.variance) ~ " :=\n  " ~ r.moves ~ "\n";
    }
    terms.definitions = program("ends",exit) ~ program("step",step);
    auto from = text(" (",N,") (",seed.toString,")");
    terms.claim = normal ~ "Counts @answer@" ~ from ~ " ends step";
    terms.evaluation = loop.counted(normal ~ "Counts.of",start,exit.proof,step.proof);
    auto w = step.variance, c = exit.slope, d = exit.offset, v = exit.variance;
    // Lean compares real numbers fast only if it knows the terms for them.
    string known(string name, Rational q) { return " (" ~ name ~ " := " ~ number(q) ~ ")"; }
    auto numbers = known("a",step.slope) ~ known("b",step.offset) ~ known("w",w) ~ known("c",c) ~ known("d",d) ~ known("v",v);
    enum moves = " step_moves ends_moves)";
    terms.law = "(" ~ normal ~ "Counts.reported" ~ numbers ~ " (evaluated γ ξ ρ) rfl" ~ moves;
    terms.mean = "(" ~ normal ~ "Counts.average" ~ numbers ~ " (evaluated γ ξ ρ) rfl" ~ moves;
    terms.unit = "(" ~ normal ~ "Counts.unit" ~ numbers ~ from ~ moves;

    auto line = from ~ literal(step.slope) ~ literal(step.offset), finish = literal(c) ~ literal(d);
    auto args = line ~ literal(w) ~ finish ~ literal(v);
    string mean, pdf, display;
    enum measure = "·λ[@axis@]";
    string closed(Rational m, Rational q) {
        return q.zero ? "δ" ~ paren(m.toString) ~ "[@axis@]" : gaussianDensity(m,q) ~ measure;
    }
    string split(string zero, string positive) {
        return zero == positive ? zero : text("if ",length.n,"=0 then ",zero," else ",positive);
    }
    if (step.slope.zero && length.symbolic) {
        // A reset forgets the initial state at the first step, including
        // when the return value itself contains an independent draw.
        auto first = c*seed+d, last = c*step.offset+d;
        mean = split(first.toString,last.toString);
        display = split(closed(first,v),closed(last,c*c*w+v));
    } else {
        Rational center, twice;
        auto mu = length.orbit(seed,step.slope,step.offset,c,d,center);
        // The exponent and normalizer both use twice the variance.
        auto width = length.orbit(Rational(0),step.slope*step.slope,w,Rational(2)*c*c,Rational(2)*v,twice);
        mean = mu.length ? mu : center.toString;
        if (!width.length && twice.zero) display = "δ" ~ paren(mean) ~ "[@axis@]";
        else {
            if (!mu.length && !width.length) pdf = gaussianDensity(center,twice/Rational(2));
            else {
                string z = "@axis@";
                if (mu.length) z = paren(z ~ "-" ~ factor(mu));
                else if (!center.zero)
                    z = paren(z ~ (center > Rational(0) ? "-" ~ center.toString : "+" ~ (-center).toString));
                auto size = width.length ? width : twice.toString;
                pdf = text("(sqrt(π·",factor(size),")⁻¹·exp(-",z,"^2/",paren(size),"))");
            }
            display = pdf ~ measure;
            if (length.symbolic && v.zero) {
                display = split(closed(c*seed+d,v),display);
                pdf = null;
            }
        }
    }
    auto law = Collected(display,"ℝ",ns ~ "law" ~ args,"1","fun x => (x : ℝ)",mean,"0","1");
    law.density = pdf;
    auto report = Report(law,"BoundedEq",null,null,true);
    report.terms = terms;
    report.symbolicLaw = length.symbolic;
    report.scalarParameters = lengths;
    report.leanMean = ns ~ "center" ~ line ~ finish;
    return report;
}

unittest {
    import qsym.ir : Session;
    import std.algorithm : canFind;
    auto session = Session.open(), a = session.arena;
    Report check(string source) {
        auto syntax = new FunctionSyntax;
        syntax.preserveInputOrder = syntax.unfinished = true;
        syntax.declare("n:ℕ");
        auto r = syntax.run(a,source);
        assert(!r.exhausted);
        r.bindings.beforePaths(r.reduction);
        return countedGaussian(a,r,syntax);
    }
    enum draw = "weightD(λ(z:ℝ).exp(-(z-(2*get(s,1)+1))^2/4)/sqrt(4*π),lebesgueD())";
    enum loop = "(μ₀(k:(ℕ×ℝ)→Distribution(ℝ)).λ(s:ℕ×ℝ)." ~
        "if ¬nonzeroZ((get(s,0):ℤ)) then δ(get(s,1)) else " ~
        "bindD(" ~ draw ~ ",λ(y:ℝ).k(get(s,0) sub 1,y)))(n,1:ℝ)";
    auto report = check(loop);
    assert(report.available && report.law.mean == "2^(n+1)-1",report.law.display);
    assert(report.law.literal.canFind(" (1) (2) (1) (2) (1) (0) (0)"));
    assert(!check(loop.replace("2*get(s,1)","get(s,1)*get(s,1)")).available);
    assert(!check(loop.replace("2*get(s,1)","(get(s,0):ℝ)")).available);
    assert(!check(loop.replace("sqrt(4*π)","sqrt(2*π)")).available);
    assert(!check(loop.replace("sub 1,y","sub 2,y")).available);
    assert(!check(loop.replace("δ(get(s,1))","δ(get(s,1)*get(s,1))")).available);
}
