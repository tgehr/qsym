module qsym.gaussianwalk;

import qsym.collected : Collected;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Rational, Term;
import qsym.mixedreport : affineBranch, GaussianPlan, gaussianDensity;
import qsym.orbit : Reader;
import qsym.orderedpath : CountedPath;
import qsym.report : Report;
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

/// Present both moments with the same scalar recurrence: apply z ↦ a*z+b
/// n times, then z ↦ c*z+d. If a power is too large to display expanded,
/// preserve its exact factored form instead.
private struct Length {
    string n;
    bool symbolic;
    Rational count;

    string atom() {
        if (n.indexOf('+') >= 0 || n.indexOf('·') >= 0 || n.indexOf('^') >= 0 ||
            n.indexOf(' ') >= 0 || n.indexOf('-') >= 0) return paren(n);
        return n;
    }

    string orbit(Rational seed, Rational a, Rational b, Rational c, Rational d, out Rational value) {
        Rational k, r;
        string t;
        if (a.one) {
            k = c*b;
            r = c*seed+d;
            t = atom();
            if (!symbolic) {
                value = k*count+r;
                return null;
            }
        } else {
            auto fixed = b/(Rational(1)-a);
            k = c*(seed-fixed);
            r = c*fixed+d;
            if (!symbolic && count.small) {
                auto p = Rational(1), base = a;
                bool expand = true;
                for (auto j=count.integer; j>0; j>>=1) {
                    if (j&1) p = p*base;
                    if (p.words > 2048 || base.words > 2048) { expand = false; break; }
                    if (j > 1) base = base*base;
                }
                if (expand) {
                    value = k*p+r;
                    return null;
                }
            }
            auto base = a.integral && a >= Rational(0) ? a.toString : paren(a.toString);
            if (k == a && a > Rational(0)) {
                k = Rational(1);
                t = base ~ "^" ~ paren(n ~ "+1");
            } else t = base ~ "^" ~ atom();
        }
        if (k.zero) { value = r; return null; }
        auto result = (k.one ? "" : (-k).one ? "-" : k.toString ~ "·") ~ t;
        if (!r.zero) result ~= (r > Rational(0) ? "+" : "") ~ r.toString;
        return result;
    }
}

package Report countedGaussian(Arena arena, FunctionResult result, FunctionSyntax* syntax) {
    auto terms = result.bindings;
    if (terms is null || result.lowered || result.exhausted || result.scalarOnly ||
        !terms.integrateContinuous()) return Report.init;
    auto root = result.reduction.output;
    auto ty = terms.typePool.view(terms.type(root));
    if (ty.kind != TypeKind.distribution || terms.typePool.view(ty.fields[0]).kind != TypeKind.real_)
        return Report.init;
    CountedPath path;
    if (!path.read(arena,terms,root.id)) return Report.init;
    Rational seed;
    GaussianPlan step, exit;
    if (!Reader(arena,terms).constant(path.initial,seed) ||
        !affineBranch(arena,result,path.transition,false,step,true) || step.singleton ||
        !affineBranch(arena,result,path.stop,false,exit,true) || exit.singleton ||
        (!step.sampled && !exit.sampled)) return Report.init;
    Length length;
    Term[] lengths;
    string N;
    length.symbolic = !arena.isNumber(path.count);
    if (length.symbolic) {
        if (syntax is null || !lengthNames(arena,path.count,*syntax,lengths,length.n,N)) return Report.init;
    } else {
        length.count = arena.number(path.count).re;
        length.n = N = length.count.toString;
    }

    auto a = step.slope, b = step.image.mean, w = step.image.variance;
    auto c = exit.slope, d = exit.image.mean, v = exit.image.variance;
    auto start = " " ~ paren(N) ~ literal(seed) ~ literal(a) ~ literal(b);
    auto finish = literal(c) ~ literal(d);
    auto args = start ~ literal(w) ~ finish ~ literal(v);
    auto state = path.upward ? "(Distribution.Uniform.Spline.up (" ~ N ~ " : ℤ))" :
                               "Distribution.Uniform.Spline.down";
    auto tactic = "qsym_gaussian_walk" ~ args ~ " " ~ state ~ " x\n  · " ~
        exit.proof.replace("\n","\n    ") ~ "\n  · " ~ step.proof.replace("\n","\n    ");
    enum ns = "Distribution.Gaussian.Walk.";

    string mean, pdf, display;
    enum measure = "·λ[@axis@]";
    string closed(Rational m, Rational q) {
        return q.zero ? "δ" ~ paren(m.toString) ~ "[@axis@]" : gaussianDensity(m,q) ~ measure;
    }
    string split(string zero, string positive) {
        return zero == positive ? zero : text("if ",length.n,"=0 then ",zero," else ",positive);
    }
    if (a.zero && length.symbolic) {
        // A reset forgets the initial state at the first step, including
        // when the return value itself contains an independent draw.
        auto first = c*seed+d, last = c*b+d;
        mean = split(first.toString,last.toString);
        display = split(closed(first,v),closed(last,c*c*w+v));
    } else {
        Rational center, twice;
        auto mu = length.orbit(seed,a,b,c,d,center);
        // The exponent and normalizer both use twice the variance.
        auto width = length.orbit(Rational(0),a*a,w,Rational(2)*c*c,Rational(2)*v,twice);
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
    auto report = Report(law,"BoundedEq",tactic,tactic,true,"qsym_walk_mass");
    report.symbolicLaw = length.symbolic;
    report.lengths = lengths;
    report.leanMean = ns ~ "center" ~ start ~ finish;
    return report;
}

unittest {
    import qsym.ir : Session;
    import std.algorithm : canFind;
    auto session = Session.open(), a = session.arena;
    Report check(string source) {
        auto syntax = new FunctionSyntax;
        syntax.preserveInputOrder = true;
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
    assert(report.tactic.length && report.law.mean == "2^(n+1)-1",report.law.display);
    assert(report.law.literal.canFind(" (1) (2) (1) (2) (1) (0) (0)"));
    assert(!check(loop.replace("2*get(s,1)","get(s,1)*get(s,1)")).tactic.length);
    assert(!check(loop.replace("2*get(s,1)","(get(s,0):ℝ)")).tactic.length);
    assert(!check(loop.replace("sqrt(4*π)","sqrt(2*π)")).tactic.length);
    assert(!check(loop.replace("sub 1,y","sub 2,y")).tactic.length);
    assert(!check(loop.replace("δ(get(s,1))","δ(get(s,1)*get(s,1))")).tactic.length);
}
