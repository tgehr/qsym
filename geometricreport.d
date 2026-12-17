module qsym.geometricreport;

import qsym.binding : BoundNode, BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Sort;
import qsym.orbit : Reader, LatticeLaw, latticeLaw;
import qsym.types : TypeKind;

@safe:

/// A terminal observation, checked in QSym.GeometricLaw against the
/// original fixed point. Substitute the result name for @axis@ in display.
struct GeometricReport {
    Collected law;
    string tactic;
}

// latticeLaw also recognizes general affine images, convolutions and
// truncation. Check the forms covered by the proof before using its result.
// The fixed point shifts a recursive value, or a kernel carries the state
// forward and returns the current counter as a real.
private bool supported(Reader r, BoundNode root, bool realOutput) {
    bool literal(uint id, Sort sort) {
        auto n = r.node(id);
        if (n.op != BoundOp.scalar) return false;
        auto value = r.a.node(r.a.at(n.data));
        return value.op == Op.numberLit && value.sort == sort;
    }
    bool builtin(BoundNode n, Builtin code) {
        if (n.op != BoundOp.primitive) return false;
        auto op = r.a.view(r.a.at(n.data));
        return op.op == Op.builtin && op.value == code;
    }
    bool shift(uint id) {
        auto sum = r.node(id);
        return builtin(sum,Builtin.addN) &&
            (r.local(sum.a) && literal(sum.b,Sort.natural) ||
             r.local(sum.b) && literal(sum.a,Sort.natural));
    }

    bool counter = realOutput && root.op == BoundOp.apply;
    if (counter) {
        if (!literal(root.b,Sort.natural)) return false;
        root = r.node(root.a);
        if (root.op != BoundOp.distributionKernel) return false;
    } else if (root.op != BoundOp.distributionFixed) return false;
    auto body = r.node(root.a);
    if (realOutput && !counter) return body.op == BoundOp.lambda && r.b.realShift(body.a);
    foreach (_; 0 .. (counter ? 2 : 1)) {
        if (body.op != BoundOp.lambda) return false;
        body = r.node(body.a);
    }
    if (body.op != BoundOp.distributionAdd) return false;
    auto seed = r.node(body.a), tail = r.node(body.b);
    if (seed.op != BoundOp.distributionScale || tail.op != BoundOp.distributionScale ||
        !literal(seed.a,Sort.real_) || !literal(tail.a,Sort.real_)) return false;
    auto point = r.node(seed.b), step = r.node(tail.b);
    if (point.op != BoundOp.distributionDirac) return false;
    if (counter) {
        auto x = r.node(point.a);
        foreach (code; [Builtin.castQR, Builtin.castZQ, Builtin.castNZ]) {
            if (!builtin(x,code)) return false;
            x = r.node(x.a);
        }
        return x.op == BoundOp.variable && !x.data &&
            step.op == BoundOp.apply && r.local(step.a,1) && shift(step.b);
    }
    if (step.op != BoundOp.distributionBind || !r.local(step.a)) return false;
    auto move = r.node(step.b);
    if (move.op != BoundOp.lambda) return false;
    auto target = r.node(move.a);
    return literal(point.a,Sort.natural) && target.op == BoundOp.distributionDirac && shift(target.a);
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
    bool realOutput = carrier == TypeKind.real_;
    if ((!realOutput && carrier != TypeKind.natural) ||
            !supported(Reader(a,b),b.node(d),realOutput)) return GeometricReport.init;

    LatticeLaw law;
    bool realShift = realOutput && b.node(d).op == BoundOp.distributionFixed;
    if (!latticeLaw(a,b,d,law,0,realShift) || law.ratio.zero) return GeometricReport.init;
    auto mass = law.mass;
    auto q = "(" ~ law.ratio.toString ~ ")";
    auto p = law.initial / mass;
    auto start = law.origin.toString, stride = law.stride.toString;
    if (realShift) {
        start = "(" ~ start ~ ")";
        stride = "(" ~ stride ~ ")";
    }
    auto point = (law.origin.zero ? "" : start ~ " + ") ~
                 (law.stride.one ? "i" : stride ~ "*i");
    auto weight = p == law.ratio ? q ~ "^(i+1)" : p.toString ~ " * " ~ q ~ "^i";
    auto literal = "Distribution.seriesD (fun i => (" ~ weight ~ ") •ᵐ δᵐ (" ~ point ~ "))";
    auto reported = Collected(law.measure(axis,true), realOutput ? "ℝ" : "ℕ", literal,
        mass.toString, "fun x => (x : ℝ)", (law.moment / mass).toString, "0", mass.toString);
    reported.latticePMF = law.pmf(axis,true);
    reported.scalarPMF = law.pmf(axis,true,true);
    auto tactic = realShift ? "qsym_geometric_real" : "qsym_geometric";
    return GeometricReport(reported, tactic ~ " (" ~ law.initial.toString ~ ") " ~
        q ~ " " ~ start ~ " " ~ stride);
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
    assert(counter.law.literal == "Distribution.seriesD (fun i => ((1/2)^(i+1)) •ᵐ δᵐ (i))");
    assert(counter.law.display == "∑(i:ℕ). (1/2)^(i+1)·δ(i)[@axis@]");
    assert(counter.law.mean == "1" && counter.law.mass == "1");
    assert(counter.tactic == "qsym_geometric (1/2) (1/2) 0 1");

    // Preserve the original mass in the proof while conditioning the display.
    auto shifted = report("μ(d:Distribution(ℕ)). 1/6·δ(4)+2/3·bindD(d,λ(x:ℕ).δ(2+x))");
    assert(shifted.law.display == "∑(i:ℕ). 1/3·(2/3)^i·δ(4+2·i)[@axis@]");
    assert(shifted.law.mass == "1/2" && shifted.law.mean == "8");
    assert(shifted.tactic == "qsym_geometric (1/6) (2/3) 4 2");

    auto loop = report("(μ₀(k:ℕ→Distribution(ℝ)).λ(x:ℕ).1/3·δ(x:ℝ)+2/3·k(x+2))(4)");
    assert(loop.law.leanType == "ℝ" && loop.law.mean == "8");
    assert(loop.law.display == shifted.law.display);

    auto realShift = report("μ(d:Distribution(ℝ)). 1/2·δ(7:ℝ)+1/2·bindD(d,λ(x:ℝ).δ(x+1))","r");
    assert(realShift.law.display == "∑(i:ℕ). (1/2)^(i+1)·δ(7+i)[r]");
    assert(realShift.law.mean == "8");
    auto descending = report("μ₀(d:Distribution(ℝ)). 1/2·δ(7:ℝ)+1/2·bindD(d,λ(x:ℝ).δ(x-3))","r");
    assert(descending.law.display == "∑(i:ℕ). (1/2)^(i+1)·δ(7-3·i)[r]");
    assert(descending.law.mean == "4");

    assert(!report("δ(1)").tactic.length);
    assert(!report("μ₀(d:Distribution(ℕ)). 1/3·δ(2)+1/2·bindD(d,λ(x:ℕ).δ(2*x))").tactic.length);
    assert(!report("μ₀(d:Distribution(ℕ)). 1/3·δ(2)+3/2·bindD(d,λ(x:ℕ).δ(x+1))").tactic.length);
    assert(!report("μ₀(d:Distribution(ℤ)). 1/3·δ(-1)+2/3·bindD(d,λ(x:ℤ).δ(x+1))").tactic.length);
}
