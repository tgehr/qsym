module qsym.rowdensity;

import qsym.binding : Bindings;
import qsym.gaussianreport : Gaussian, density, exponentialDensity, weight;
import qsym.ir : Arena, Rational;
import qsym.uniformreport : Interval, interval, uniformLaw;

@safe:

/// The scalar recognizer establishes that the *whole* kernel has unit mass.
/// The product law instantiates its Lean witness afresh at each valid index.
package struct RowDensity {
    string kernel, display, tactic;
}

package RowDensity rowDensity(Arena a, Bindings b, uint id) {
    static RowDensity factor(string pdf, string args, string display, string tactic) {
        return RowDensity("(fun _ => Distribution.IndependentProduct.realFactor (Distribution." ~
            pdf ~ args ~ "))",display,tactic ~ " @N@" ~ args);
    }

    if (!b.integrateContinuous()) return RowDensity.init;
    Interval x;
    if (interval(a,b,id,x))
        return factor("Uniform.pdf",x.arguments,uniformLaw(x).display,"qsym_uniform_product");
    Gaussian g;
    if (weight(a,b,b.node(b.at(id)),g))
        return factor("Gaussian.pdf"," (" ~ g.mean.toString ~ ") (" ~ g.variance.toString ~ ")",
            density(g.mean,g.variance) ~ "·λ[@axis@]","qsym_gaussian_product");
    Rational m, rate;
    bool bilateral;
    if (exponentialDensity(a,b,b.node(b.at(id)),m,rate,bilateral)) {
        auto height = bilateral ? rate/Rational(2) : rate;
        string arg = "@axis@";
        if (bilateral) {
            if (!m.zero) arg ~= m < Rational(0) ? "+" ~ (-m).toString : "-" ~ m.toString;
            arg = "abs(" ~ arg ~ ")";
        }
        string pdf = (bilateral ? "" : "[0≤@axis@]·") ~ (height.one ? "" : height.toString ~ "·") ~
            "exp(-" ~ (rate.one ? "" : rate.toString ~ "·") ~ arg ~ ")·λ[@axis@]";
        auto name = bilateral ? "laplace" : "exponential";
        auto args = (bilateral ? " (" ~ m.toString ~ ")" : "") ~ " (" ~ rate.toString ~ ")";
        return factor("IndependentProduct." ~ name,args,pdf,"qsym_" ~ name ~ "_product");
    }
    return RowDensity.init;
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    RowDensity check(string pdf) {
        FunctionSyntax syntax;
        auto r = syntax.run(a,"weightD(λ(t:ℝ)." ~ pdf ~ ",lebesgueD())");
        return rowDensity(a,r.bindings,r.reduction.output.id);
    }
    assert(check("exp(-(t-1)^2/4)/sqrt(4*π)").tactic == "qsym_gaussian_product @N@ (1) (2)");
    assert(check("[0≤t]*(2*exp(-2*t))").tactic == "qsym_exponential_product @N@ (2)");
    assert(check("exp(-abs(t-3)/2)/4").tactic == "qsym_laplace_product @N@ (3) (1/2)");
    assert(!check("exp(-(t-1)^2/4)").kernel.length);
    assert(!check("[0≤t]*(2*exp(-t))").kernel.length);
    assert(!check("2*exp(-2*t)").kernel.length);
    assert(!check("exp(-abs(t-3)/2)/3").kernel.length);
}
