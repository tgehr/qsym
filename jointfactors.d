module qsym.jointfactors;

import qsym.binding : BoundOp, BoundTerm, BindingResult;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational, Sort, Term;
import qsym.orbit : Reader;
import qsym.report : Report;
import qsym.simplify : simplify;
import qsym.spec : Parameter;
import qsym.text : Syntax;
import qsym.types : TypeId, TypeKind;
import std.array : split;
import std.conv : text;

@safe:

/// Reconstruct the same scalar tree for ordinary simplification of the
/// product and for the two factor witnesses. Global parameters are not
/// coordinates. In particular a conditional second draw cannot be used.
private struct Factor {
    BoundTerm source;
    Term density;
    string pdf;
    BindingResult mass;
}

private struct Pair {
    Reader r;
    Factor[2] factors;
    bool reverse;
    uint fuel = 512;

    private Term scalar(uint id, Term x) {
        if (!fuel) return Term.init;
        --fuel;
        auto n = r.node(id);
        if (n.op == BoundOp.scalar) {
            auto v = r.a.at(n.data);
            auto nodes = r.a.postorder(v);
            if (nodes.length > 64) return Term.init;
            foreach (i; nodes)
                if (r.a.node(r.a.at(i)).op == Op.variable) return Term.init;
            return v;
        }
        if (r.local(id)) return x;
        if (n.op != BoundOp.primitive) return Term.init;
        auto a = scalar(n.a,x);
        if (a == Term.init) return a;
        Term[] args = [a];
        if (n.b != uint.max) {
            auto b = scalar(n.b,x);
            if (b == Term.init) return b;
            args ~= b;
        }
        return r.a.viewRebuild(r.a.at(n.data),args,true);
    }

    private string literal(Term t, bool joint = false) {
        if (!fuel) return null;
        --fuel;
        auto a = r.a, op = a.view(t);
        if (a.isNumber(t)) {
            auto v = a.number(t);
            if (v.words > 64 || !v.im.zero) return null;
            return text("(",v.re," : ℝ)");
        }
        if (op.op == Op.variable) return joint ? text("(z ",op.value,")") : "x";
        if (op.op == Op.builtin && op.value == Builtin.pi) return "Real.pi";
        if (op.arity > 2 || !op.arity) return null;
        auto l = literal(a.at(op.a),joint), v = op.arity == 2 ? literal(a.at(op.b),joint) : null;
        if (!l.length || op.arity == 2 && !v.length) return null;
        switch (op.op) {
            case Op.mask: return text("(if ",l," then ",v," else 0)");
            case Op.and_: return text("(",l," ∧ ",v,")");
            case Op.lt: return text("(",l," < ",v,")");
            case Op.le: return text("(",l," ≤ ",v,")");
            case Op.add: return text("(",l," + ",v,")");
            case Op.mul: return text("(",l," * ",v,")");
            case Op.inv: return text("(",l,")⁻¹");
            case Op.pow: return op.value <= 4096 ? text("(",l," ^ ",op.value,")") : null;
            case Op.builtin:
                if (op.value == Builtin.castNZ || op.value == Builtin.castZQ || op.value == Builtin.castQR) return l;
                if (op.value == Builtin.sqrtR) return text("(Real.sqrt ",l,")");
                if (op.value == Builtin.expR) return text("(Real.exp ",l,")");
                return null;
            default: return null;
        }
    }

    private BoundTerm source(uint id) {
        auto b = r.b, n = r.node(id), d = b.at(id);
        if (n.op != BoundOp.distributionWeight || r.node(n.a).op != BoundOp.lambda ||
            r.node(n.b).op != BoundOp.distributionLebesgue) return BoundTerm.init;
        auto depth = b.depth(b.context(d));
        if (!depth) return d;
        if (depth != 1 || b.depends(d,0) || b.type(b.variable(b.context(d),0)) != b.scalarType(Sort.real_))
            return BoundTerm.init;
        return b.substitute(d,b.empty(),[b.scalar(b.empty(),r.a.real_(0))]);
    }

    private bool zero(uint id) {
        auto n = r.node(id);
        Rational c;
        return n.op == BoundOp.distributionScale && r.constant(n.a,c) && c.zero;
    }

    private uint core(uint id) {
        while (fuel) {
            --fuel;
            auto n = r.node(id);
            Rational c;
            if (n.op == BoundOp.distributionScale && r.constant(n.a,c) && c.one) id = n.b;
            else if (n.op == BoundOp.distributionAdd && zero(n.a)) id = n.b;
            else if (n.op == BoundOp.distributionAdd && zero(n.b)) id = n.a;
            else if (n.op == BoundOp.distributionBind && r.node(n.b).op == BoundOp.lambda &&
                    r.local(r.node(n.b).a)) id = n.a;
            else return id;
        }
        return id;
    }

    bool read(uint id) {
        auto a = r.a, b = r.b;
        foreach (ref factor; factors) {
            auto n = r.node(core(id));
            if (n.op != BoundOp.distributionBind || r.node(n.b).op != BoundOp.lambda) return false;
            factor.source = source(n.a);
            if (factor.source == BoundTerm.init) return false;
            id = r.node(n.b).a;
        }
        auto point = r.node(core(id));
        if (point.op != BoundOp.distributionDirac) return false;
        auto pair = r.node(point.a);
        if (pair.op == BoundOp.distributionDirac) pair = r.node(pair.a);
        if (pair.op != BoundOp.vectorCons || r.node(pair.b).op != BoundOp.vectorCons) return false;
        reverse = r.local(pair.a);
        if (!r.local(pair.a,reverse ? 0 : 1) || !r.local(r.node(pair.b).a,reverse ? 1 : 0)) return false;
        foreach (i,ref factor; factors) {
            auto x = a.variable(Sort.real_,cast(uint)(reverse ? 1-i : i));
            factor.density = scalar(r.node(b.node(factor.source).a).a,x);
            if (factor.density == Term.init) return false;
            auto body = literal(factor.density);
            if (!body.length) return false;
            factor.pdf = "(fun x : ℝ => " ~ body ~ ")";
        }
        foreach (ref factor; factors) {
            auto query = b.distribution(b.empty(),BoundOp.distributionMass,[factor.source]);
            factor.mass = b.normalize(query,4096,true);
            Rational c;
            if (factor.mass.exhausted || !r.constant(factor.mass.output.id,c) || !c.one) return false;
        }
        return true;
    }

    // Walk null branches as well. Every addition, zero scale, and
    // higher-order join has its own strict test in the source order.
    struct Test { string script, value; }
    enum ns = "Distribution.JointFactors.";
    Test proof(uint id, uint depth = 0, bool dead = false, bool flat = false, bool second = false) {
        if (!fuel || depth > 2) return Test.init;
        --fuel;
        auto n = r.node(id);
        if (n.op == BoundOp.distributionScale) {
            Rational c;
            if (!r.constant(n.a,c) || !c.one && !c.zero) return Test.init;
            auto t = proof(n.b,depth,dead || c.zero,flat,second);
            if (!t.script.length) return Test.init;
            if (c.one) return Test("apply " ~ ns ~ "unit\n  " ~ t.script,t.value);
            if (!t.value.length) return Test.init;
            return Test("apply " ~ ns ~ "erase (" ~ t.value ~ ")\n  " ~ t.script,"0");
        }
        if (n.op == BoundOp.distributionAdd) {
            auto l = proof(n.a,depth,dead,flat,second), h = proof(n.b,depth,dead,flat,second);
            if (!l.script.length || !h.script.length || l.value != "0" && h.value != "0")
                return Test.init;
            bool keep = h.value == "0";
            return Test("apply " ~ ns ~ (keep ? "left" : "right") ~ "\n  " ~ l.script ~ "\n  " ~ h.script,
                keep ? l.value : h.value);
        }
        if (n.op == BoundOp.distributionDirac) {
            auto p = r.node(n.a);
            if (flat && p.op == BoundOp.distributionDirac) p = r.node(p.a);
            if (p.op != BoundOp.vectorCons || r.node(p.b).op != BoundOp.vectorCons) return Test.init;
            string coordinate(uint v) {
                if (r.local(v) && depth) return second ? "y" : "x";
                if (r.local(v,1) && depth == 2) return "x";
                Rational c;
                return r.constant(v,c) && c.small ? text("(",c," : ℝ)") : null;
            }
            auto x = coordinate(p.a), y = coordinate(r.node(p.b).a);
            if (!x.length || !y.length) return Test.init;
            return Test("qsym_factor_point",text("f ![",x,",",y,"]"));
        }
        if (n.op != BoundOp.distributionBind || r.node(n.b).op != BoundOp.lambda) return Test.init;
        auto next = r.node(n.b).a;
        if (r.local(next) && !flat) {
            auto t = proof(n.a,depth,dead,true,second);
            if (!t.script.length) return Test.init;
            return Test("apply " ~ ns ~ "flatten\n  " ~ t.script,t.value);
        }
        if (depth == 2) return Test.init;
        auto draw = source(n.a);
        if (draw == BoundTerm.init) return Test.init;
        auto child = proof(next,depth+1,dead,flat,depth != 0 || dead);
        if (!child.script.length) return Test.init;
        if (!depth && !dead) {
            if (draw != factors[0].source) return Test.init;
            return Test("apply " ~ ns ~ "draw hp hi\n  intro x\n  " ~ child.script);
        }
        if (draw != factors[1].source || !child.value.length) return Test.init;
        import std.string : startsWith;
        if (!child.value.startsWith("f ![")) return Test.init;
        auto point = "(fun y : ℝ => " ~ child.value[2..$] ~ ")";
        return Test("apply " ~ ns ~ "row hq hf hb " ~ point ~ " (by qsym_factor_map)\n  intro y\n  " ~ child.script,
            ns ~ "average " ~ factors[1].pdf ~ " (fun y => " ~ child.value ~ ")");
    }
}

package Report jointFactors(Arena a, FunctionResult result, string axis, bool marked) {
    auto ty = outcomeType(result,marked), b = result.bindings;
    if (ty == TypeId.init || !b.integrateContinuous()) return Report.init;
    auto v = b.typePool.view(ty);
    if (v.kind != TypeKind.vector || v.length != 2 || b.typePool.view(v.fields[0]).kind != TypeKind.real_)
        return Report.init;
    auto names = axis.split(",");
    if (names.length != 2) return Report.init;
    auto pair = Pair(Reader(a,b)), id = result.reduction.output.id;
    if (!pair.read(id)) return Report.init;
    auto t = pair.proof(id,0,false,marked);
    if (!t.script.length) return Report.init;
    auto p = pair.factors[0], q = pair.factors[1];
    auto first = pair.reverse ? q : p, second = pair.reverse ? p : q;
    auto product = simplify(a,a.mul(first.density,second.density,true));
    auto printer = Syntax([Parameter(names[0],Sort.real_),Parameter(names[1],Sort.real_)]);
    auto display = text("(",printer.format(a,product.output),")·λ[",names[0],"]·λ[",names[1],"]");
    auto literal = text("fun z => ",first.pdf," (z 0) * ",second.pdf," (z 1)");
    // Certify the simplified chart pointwise against the product that
    // appears in the Fubini theorem, including points off both supports.
    auto combined = pair.literal(product.output,true);
    string chart;
    if (combined.length) {
        auto shown = "fun z : Fin 2 → ℝ => " ~ combined;
        chart = text("have chart : (",shown,") = (",literal,") := by\n",
            "    clear * -\n    funext z\n    try simp only [ite_and, Real.exp_add]\n",
            "    try split_ifs\n    all_goals ring_nf\n  rw [chart]\n  ");
        literal = shown;
    }
    auto proof = text(chart,"qsym_factor_eval at m0\n  qsym_factor_eval at m1\n  qsym_factor_eval\n  ",
        "have hp := ",Pair.ns,"good ",p.pdf," m0 (by qsym_factor_weight)\n  ",
        "have hq := ",Pair.ns,"good ",q.pdf," m1 (by qsym_factor_weight)\n  ",
        "apply ",Pair.ns,pair.reverse ? "reversed" : "ordered"," hp hq\n  ",
        "intro f hf hb hi\n  ",marked ? "apply " ~ Pair.ns ~ "flatten\n  " : "",t.script);
    auto law = Collected(display,"Fin 2 → ℝ",literal,"1",null,null,"0","1");
    auto report = Report(law,"JointDensity",proof);
    report.factorMass = [p.mass,q.mass];
    if (marked) {
        auto total = b.distribution(b.empty(),BoundOp.distributionMass,[result.reduction.output]);
        auto mass = b.normalize(total,4096,true);
        Rational c;
        if (mass.exhausted || !pair.r.constant(mass.output.id,c) || !c.one) return Report.init;
        report.factorMass ~= mass;
        report.relation = "JointFactors.Marked";
        report.tactic = "refine ⟨rfl, m2, ?_⟩\n  " ~ proof;
    }
    return report;
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    bool law(string weight, string point) {
        FunctionSyntax syntax;
        auto result = syntax.run(a,"bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(x:ℝ)." ~
            "bindD(weightD(λ(t:ℝ)." ~ weight ~ ",lebesgueD()),λ(y:ℝ).δ((" ~ point ~ "))))");
        return jointFactors(a,result,"x,y",false).relation.length != 0;
    }
    assert(law("[0≤t∧t≤1]","x,y"));
    assert(law("[0≤t∧t≤1]","y,x"));
    assert(!law("[x≤t∧t≤x+1]","x,y"));
    assert(!law("[0≤t∧t≤1]","x,x"));
    assert(!law("[0≤t∧t≤2]","x,y"));
}
