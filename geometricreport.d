module qsym.geometricreport;

import qsym.binding : BoundNode, BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Rational;
import qsym.orbit : Reader, LatticeCDF, LatticeLaw;
import qsym.types : TypeKind;

@safe:

/// A terminal observation, checked in QSym.GeometricImage against the
/// original fixed point. Substitute the result name for @axis@ in display.
struct GeometricReport {
    Collected law;
    string tactic;
    LatticeCDF cumulative;
}

// The point at depth i is a + k·t^i when the multiplier differs
// from one, and a + k·i for a translation. The mean needs a separate
// convergence test even for a normalized geometric law.
private GeometricReport affineOrbit(Reader r, BoundNode root, TypeKind carrier, string axis) {
    Reader.ReturnMap map;
    bool forward = root.op == BoundOp.apply;
    if (forward) {
        if (!r.affineKernel(root,map)) return GeometricReport.init;
    } else {
        if (root.op != BoundOp.distributionFixed) return GeometricReport.init;
        auto body = r.node(root.a);
        if (body.op != BoundOp.lambda || !r.affineReturn(body.a,map)) return GeometricReport.init;
    }
    if (map.initial.zero || map.ratio.zero || map.ratio >= Rational(1)) return GeometricReport.init;
    auto one = Rational(1), t = map.slope;
    auto p = one - map.ratio, mass = map.initial / p;
    string number(Rational x) { return "(" ~ x.toString ~ ")"; }
    auto q = number(map.ratio), initial = number(map.initial);
    auto mode = forward ? "qsym_forward_law" : "qsym_image_law";
    auto i = axis == "i" ? "i'" : "i";
    auto weight = p == map.ratio ? q ~ "^(i+1)" : p.toString ~ " * " ~ q ~ "^i";
    auto type = carrier == TypeKind.natural ? "ℕ" : carrier == TypeKind.integer ? "ℤ" : "ℝ";
    auto view = "Distribution.OrbitView." ~
        (carrier == TypeKind.natural ? "nat" : carrier == TypeKind.integer ? "int" : "real");
    string literal(string point) {
        // Decoding is proved exact by induction on the original trajectory.
        if (carrier != TypeKind.real_)
            point = "⌊(" ~ point ~ " : ℝ)⌋" ~ (carrier == TypeKind.natural ? "₊" : "");
        return "Distribution.seriesD (fun i => (" ~ weight ~ ") •ᵐ δᵐ (" ~ point ~ "))";
    }
    auto score = "fun x => (x : ℝ)";
    auto args = mode ~ " " ~ view ~ " " ~ initial ~ " " ~ q ~ " ";
    if (t.one) {
        if (map.offset.zero) return GeometricReport.init;
        auto law = LatticeLaw(map.start,map.offset,map.initial,map.ratio);
        auto a = number(map.start), k = number(map.offset);
        auto point = (map.start.zero ? "" : a ~ " + ") ~ (map.offset.one ? "i" : k ~ "*i");
        auto reported = Collected(law.measure(axis,true),type,literal(point),mass.toString,
            score,(law.moment/mass).toString,"0",mass.toString);
        reported.latticePMF = law.pmf(axis,true);
        reported.scalarPMF = law.pmf(axis,true,true);
        auto line = args ~ a ~ " " ~ k;
        auto answer = GeometricReport(reported,"qsym_geometric_line " ~ line);
        if (map.offset > Rational(0))
            answer.cumulative = LatticeCDF(law.cdf(axis,true),law.leanCumulative,
                "qsym_geometric_lower " ~ line ~ " t",true,law.cdf(axis,true,true));
        return answer;
    }
    auto a = map.offset/(one-t), k = map.start-a;
    // Stationary atoms are handled by the invariant-emission rule.
    if (k.zero) return GeometricReport.init;
    auto growth = map.ratio*t;
    string mean;
    if (-one < growth && growth < one) mean = (a+p*k/(one-growth)).toString;
    auto factor = k.one ? "" : k == -one ? "-" : k.toString ~ "·";
    auto base = t.integral && t > Rational(0) ? t.toString : number(t);
    auto point = factor ~ base ~ "^" ~ i ~
        (a.zero ? "" : (a < Rational(0) ? "" : "+") ~ a.toString);
    auto w = p == map.ratio ? q ~ "^(" ~ i ~ "+1)" : p.toString ~ "·" ~ q ~ "^" ~ i;
    auto series = "∑(" ~ i ~ ":ℕ). " ~ w ~ "·";
    auto display = series ~ "δ(" ~ point ~ ")[" ~ axis ~ "]";
    auto reported = Collected(display,type,literal(number(a) ~ "+" ~ number(k) ~ "*" ~ number(t) ~ "^i"),
        mass.toString,score,mean,"0",mass.toString);
    // No injectivity assumption. All visits to the same outcome contribute.
    reported.latticePMF = series ~ "[" ~ axis ~ "=" ~ point ~ "]";
    return GeometricReport(reported,"qsym_geometric_power " ~ args ~
        number(a) ~ " " ~ number(k) ~ " " ~ number(t));
}

GeometricReport geometricReport(Arena a, FunctionResult result, string axis = "@axis@") {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted)
        return GeometricReport.init;
    auto d = result.reduction.output;
    auto type = b.typePool.view(b.type(d));
    if (b.context(d) != b.empty() || type.kind != TypeKind.distribution)
        return GeometricReport.init;
    auto carrier = b.typePool.view(type.fields[0]).kind;
    return affineOrbit(Reader(a,b),b.node(d),carrier,axis);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    GeometricReport report(string source, string axis = "@axis@") {
        FunctionSyntax syntax;
        return geometricReport(a,syntax.run(a,source),axis);
    }
    enum sample = "μ(d:Distribution(ℕ)). 1/2·δ(0)+1/2·bindD(d,λ(x:ℕ).δ(x+1))";
    auto counter = report(sample);
    assert(report(sample,"x").law.scalarPMF == "[x=floorN(x)]·(1/2)^(floorN(x)+1)");
    assert(report(sample,"i").law.display == "∑(i':ℕ). (1/2)^(i'+1)·δ(i')[i]");
    assert(counter.law.literal == "Distribution.seriesD (fun i => ((1/2)^(i+1)) •ᵐ δᵐ (⌊(i : ℝ)⌋₊))");
    assert(counter.law.display == "∑(i:ℕ). (1/2)^(i+1)·δ(i)[@axis@]");
    assert(counter.law.mean == "1" && counter.law.mass == "1");
    assert(counter.tactic == "qsym_geometric_line qsym_image_law Distribution.OrbitView.nat (1/2) (1/2) (0) (1)");

    // Preserve the original mass in the proof while conditioning the display.
    auto shifted = report("μ(d:Distribution(ℕ)). 1/6·δ(4)+2/3·bindD(d,λ(x:ℕ).δ(2+x))");
    assert(shifted.law.display == "∑(i:ℕ). 1/3·(2/3)^i·δ(4+2·i)[@axis@]");
    assert(shifted.law.mass == "1/2" && shifted.law.mean == "8");
    assert(shifted.tactic == "qsym_geometric_line qsym_image_law Distribution.OrbitView.nat (1/6) (2/3) (4) (2)");

    auto loop = report("(μ₀(k:ℕ→Distribution(ℝ)).λ(x:ℕ).1/3·δ(x:ℝ)+2/3·k(x+2))(4)");
    assert(loop.law.leanType == "ℝ" && loop.law.mean == "8");
    assert(loop.law.display == shifted.law.display);

    // An affine observation of the running state and an affine return
    // can give the same orbit, despite different operational semantics.
    auto forward = report("(μ₀(k:ℕ→Distribution(ℕ)).λ(x:ℕ).3/4·δ(2*x+1)+1/4·k(2*x+1))(1)");
    auto backward = report("μ₀(d:Distribution(ℕ)). 3/4·δ(3)+1/4·bindD(d,λ(x:ℕ).δ(2*x+1))");
    assert(forward.law.display == "∑(i:ℕ). 3/4·(1/4)^i·δ(4·2^i-1)[@axis@]");
    assert(backward.law.display == forward.law.display);
    assert(forward.law.mean == "5" && backward.law.mean == "5");

    auto realShift = report("μ(d:Distribution(ℝ)). 1/2·δ(7:ℝ)+1/2·bindD(d,λ(x:ℝ).δ(x+1))","r");
    assert(realShift.law.display == "∑(i:ℕ). (1/2)^(i+1)·δ(7+i)[r]");
    assert(realShift.law.mean == "8");
    auto descending = report("μ₀(d:Distribution(ℝ)). 1/2·δ(7:ℝ)+1/2·bindD(d,λ(x:ℝ).δ(x-3))","r");
    assert(descending.law.display == "∑(i:ℕ). (1/2)^(i+1)·δ(7-3·i)[r]");
    assert(descending.law.mean == "4");

    assert(!report("δ(1)").tactic.length);
    auto critical = report("μ₀(d:Distribution(ℕ)). 1/3·δ(2)+1/2·bindD(d,λ(x:ℕ).δ(2*x))");
    assert(critical.law.display == "∑(i:ℕ). (1/2)^(i+1)·δ(2·2^i)[@axis@]");
    assert(critical.law.mass == "2/3" && !critical.law.mean.length);
    assert(critical.law.latticePMF == "∑(i:ℕ). (1/2)^(i+1)·[@axis@=2·2^i]");
    assert(!report("μ₀(d:Distribution(ℕ)). 1/3·δ(2)+1/2·bindD(d,λ(x:ℕ).δ(x*x))").tactic.length);
    assert(!report("μ₀(d:Distribution(ℕ)). 1/3·δ(2)+3/2·bindD(d,λ(x:ℕ).δ(x+1))").tactic.length);
    auto signedLaw = report("μ₀(d:Distribution(ℤ)). 1/3·δ(-1)+2/3·bindD(d,λ(x:ℤ).δ(x+1))");
    assert(signedLaw.law.display == "∑(i:ℕ). 1/3·(2/3)^i·δ(-1+i)[@axis@]");
    assert(signedLaw.law.leanType == "ℤ" && signedLaw.law.mean == "1");
}
