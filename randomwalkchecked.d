module qsym.randomwalkchecked;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.ir : Arena, Builtin, Op, Rational, Sort;

@safe:

package struct Walk {
    Arena a;
    Bindings b;
    enum absent = uint.max;
    BoundNode node(uint i) { return i == absent ? BoundNode.init : b.node(b.at(i)); }
    uint inside(uint i, BoundOp op) {
        auto n = node(i);
        return n.op == op ? n.a : absent;
    }
    bool variable(uint i, uint index) {
        auto n = node(i);
        return n.op == BoundOp.variable && n.data == index;
    }
    bool primitive(uint i, Op op) {
        auto n = node(i);
        return n.op == BoundOp.primitive && a.view(a.at(n.data)).op == op;
    }
    bool builtin(uint i, Builtin op) {
        return primitive(i,Op.builtin) && a.view(a.at(node(i).data)).value == op;
    }
    bool scalar(uint i, Op op, Sort sort) {
        auto n = node(i);
        if (i == absent || n.op != BoundOp.scalar) return false;
        auto s = a.view(a.at(n.data));
        return s.op == op && s.sort == sort;
    }
    bool natural(uint i, out uint value) {
        if (!scalar(i,Op.numberLit,Sort.natural)) return false;
        auto r = a.number(a.at(node(i).data)).re;
        if (!r.small || r.integer < 0 || r.integer > uint.max) return false;
        value = cast(uint)r.integer;
        return true;
    }
    bool realLiteral(uint i, long value) {
        return scalar(i,Op.realLit,Sort.real_) && a.view(a.at(node(i).data)).value == value;
    }
    bool boolean(uint i, bool value) {
        return scalar(i,Op.boolLit,Sort.boolean) && a.view(a.at(node(i).data)).value == value;
    }
    bool pair(uint i, out uint left, out uint right) {
        auto p = node(i), tail = node(p.b);
        if (p.op != BoundOp.pair || tail.op != BoundOp.vectorCons ||
            node(tail.b).op != BoundOp.vectorNil) return false;
        left = p.a;
        right = tail.a;
        return true;
    }
    bool parameter(uint i, uint depth) {
        auto p = node(i);
        uint j;
        return p.op == BoundOp.get && variable(inside(p.a,BoundOp.rest),depth) &&
            natural(p.b,j) && j == 0;
    }
    uint success(uint i) {
        return inside(inside(i,BoundOp.distributionDirac),BoundOp.distributionDirac);
    }
    bool failure(uint i) {
        return node(inside(i,BoundOp.distributionDirac)).op == BoundOp.distributionZero;
    }
    // bindD(source, λ d. if massD(d)=0 then δ(0) else bindD(d,λ x. body)).
    // In body, x and d have de Bruijn indices 0 and 1, respectively.
    bool checkedBind(uint i, out uint source, out uint body) {
        auto bind = node(i);
        if (bind.op != BoundOp.distributionBind) return false;
        auto test = node(inside(bind.b,BoundOp.lambda)), inner = node(test.c);
        if (test.op != BoundOp.conditional || !failure(test.b) ||
            inner.op != BoundOp.distributionBind || !variable(inner.a,0) ||
            !primitive(test.a,Op.not_)) return false;
        auto nz = node(test.a).a;
        if (!primitive(nz,Op.nonzero) ||
            inside(node(nz).a,BoundOp.distributionMass) != inner.a) return false;
        source = bind.a;
        body = inside(inner.b,BoundOp.lambda);
        return body != absent;
    }
    bool bernoulli(uint i) {
        auto choice = node(i);
        if (choice.op != BoundOp.conditional || !failure(choice.c) ||
            !primitive(choice.a,Op.and_)) return false;
        auto bounds = node(choice.a), lo = node(bounds.a), hi = node(bounds.b);
        auto p = lo.b;
        if (!primitive(bounds.a,Op.le) || !primitive(bounds.b,Op.le) ||
            !realLiteral(lo.a,0) || !parameter(p,2) || hi.a != p || !realLiteral(hi.b,1)) return false;
        auto sum = node(choice.b), no = node(sum.a), yes = node(sum.b);
        if (sum.op != BoundOp.distributionAdd || no.op != BoundOp.distributionScale ||
            yes.op != BoundOp.distributionScale || yes.a != p ||
            !boolean(success(no.b),false) || !boolean(success(yes.b),true)) return false;
        auto w = node(no.a);
        return primitive(no.a,Op.add) && w.a == hi.b &&
            primitive(w.b,Op.mul) && realLiteral(node(w.b).a,-1) && node(w.b).b == p;
    }
    bool scaledBit(uint i, out uint value) {
        auto mask = node(i);
        return primitive(i,Op.mask) && variable(mask.a,0) && natural(mask.b,value);
    }

    bool predecessor(uint i, uint n) {
        uint amount;
        return builtin(i,Builtin.subN) && node(i).a == n && natural(node(i).b,amount) && amount == 1;
    }
    bool product(uint i, out uint value) {
        return builtin(i,Builtin.mulN) && variable(node(i).b,0) && natural(node(i).a,value);
    }
    bool addAtom(uint i, out Rational weight, out uint shift) {
        auto scale = node(i);
        if (scale.op != BoundOp.distributionScale || !(scalar(scale.a,Op.numberLit,Sort.real_) ||
            scalar(scale.a,Op.realLit,Sort.real_))) return false;
        weight = a.number(a.at(node(scale.a).data)).re;
        auto outcome = inside(scale.b,BoundOp.distributionDirac);
        return builtin(outcome,Builtin.addN) && variable(node(outcome).a,0) &&
            natural(node(outcome).b,shift);
    }
}

/// A fixed-probability walk after finite atomic binds have distributed.
/// Both branches must contribute all their mass, including the branch
/// whose digit is zero. An arbitrary pair of weights is not a Bernoulli law.
package bool fixedWalk(Arena a, Bindings b, uint application,
    out uint count, out Rational probability, out uint multiplier, out uint seed, out uint increment) {
    auto w = Walk(a,b);
    auto app = w.node(application);
    if (app.op != BoundOp.apply || !w.scalar(app.b,Op.variable,Sort.natural)) return false;
    count = app.b;
    auto branch = w.node(w.inside(w.inside(app.a,BoundOp.fixed),BoundOp.lambda));
    if (branch.op != BoundOp.conditional || !w.primitive(branch.a,Op.not_) ||
        !w.natural(w.inside(branch.b,BoundOp.distributionDirac),seed)) return false;
    auto positive = w.node(branch.a).a, n = w.node(positive).a;
    if (!w.builtin(positive,Builtin.nonzeroN) || !w.variable(n,0)) return false;
    auto step = w.node(branch.c);
    if (step.op != BoundOp.distributionBind) return false;
    auto sum = w.node(w.inside(step.b,BoundOp.lambda));
    Rational complement;
    uint zero;
    if (sum.op != BoundOp.distributionAdd || !w.addAtom(sum.a,complement,zero) || zero != 0 ||
        !w.addAtom(sum.b,probability,increment) || probability < Rational(0) ||
        complement < Rational(0) || !(probability + complement).one) return false;
    auto call = w.node(step.a);
    multiplier = 1;
    if (call.op == BoundOp.distributionBind) {
        auto mapped = w.inside(call.b,BoundOp.lambda);
        if (!w.product(w.inside(mapped,BoundOp.distributionDirac),multiplier)) return false;
        call = w.node(call.a);
    }
    return call.op == BoundOp.apply && w.variable(call.a,1) && w.predecessor(call.b,n);
}

/// Recognize a checked countdown with an invariant real parameter. Work on
/// the reduced terms, including all tests for failed computations. In
/// particular the guard on the probability belongs to the step, not the
/// initial state: the seed succeeds even for probabilities outside [0,1].
package bool checkedWalk(Arena a, Bindings b, uint application,
    out uint count, out uint probability, out uint multiplier, out uint seed, out uint increment) {
    auto w = Walk(a,b);
    auto app = w.node(application);
    if (app.op != BoundOp.apply || !w.pair(app.b,count,probability) ||
        !w.scalar(count,Op.variable,Sort.natural) || !w.scalar(probability,Op.variable,Sort.real_)) return false;
    auto kernel = w.inside(app.a,BoundOp.distributionKernel);
    auto branch = w.node(w.inside(w.inside(kernel,BoundOp.lambda),BoundOp.lambda));
    if (branch.op != BoundOp.conditional || !w.primitive(branch.a,Op.not_) ||
        !w.natural(w.success(branch.b),seed)) return false;
    auto positive = w.node(branch.a).a, n = w.node(positive).a;
    if (!w.builtin(positive,Builtin.nonzeroN) || !w.variable(w.inside(n,BoundOp.first),0)) return false;

    // Peel the two operands of the final sum, then any separate scaling
    // maps. These maps contribute their own checks, even for finite atoms.
    uint previous, step, bits, combine;
    if (!w.checkedBind(branch.c,previous,step) || !w.checkedBind(step,bits,combine)) return false;
    auto result = w.success(combine);
    if (!w.builtin(result,Builtin.addN) || !w.variable(w.node(result).a,2)) return false;
    auto term = w.node(result).b;
    if (w.variable(term,0)) {
        uint source, mapped;
        if (!w.checkedBind(bits,source,mapped) || !w.scaledBit(w.success(mapped),increment)) return false;
        bits = source;
    } else if (!w.scaledBit(term,increment)) return false;
    if (!w.bernoulli(bits)) return false;

    uint source, mapped;
    if (!w.checkedBind(previous,source,mapped)) return false;
    multiplier = 1;
    if (w.node(mapped).op != BoundOp.apply) {
        if (!w.product(w.success(mapped),multiplier) || !w.checkedBind(source,previous,mapped)) return false;
        source = previous;
    }
    auto call = w.node(mapped), guard = w.node(source);
    if (call.op != BoundOp.apply || !w.variable(call.a,3) || !w.variable(call.b,0) ||
        guard.op != BoundOp.guard || guard.a != positive) return false;
    uint pred, forwarded;
    return w.pair(w.success(guard.b),pred,forwarded) && w.parameter(forwarded,0) &&
        w.predecessor(pred,n);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    import qsym.simplify : DensityMode, Options;
    import std.string : replace;

    auto session = Session.open(), a = session.arena;
    uint n, p, m, seed, increment;
    Rational weight;
    bool matches(string source, bool markers) {
        FunctionSyntax syntax;
        syntax.preserveInputOrder = true;
        syntax.declare("n:ℕ,p:ℝ");
        auto r = syntax.run(a,source,[],Options(DensityMode.preserve,true));
        assert(!r.exhausted);
        return markers ?
            checkedWalk(a,r.bindings,r.reduction.output.id,n,p,m,seed,increment) :
            fixedWalk(a,r.bindings,r.reduction.output.id,n,weight,m,seed,increment);
    }
    enum fixed = "(μ₀(k:ℕ→Distribution(ℕ)).λ(t:ℕ).if ¬nonzeroN(t) then δ(5) else " ~
        "bindD(bindD(k(t sub 1),λ(x:ℕ).δ(3*x)),λ(y:ℕ)." ~
        "addD(scaleD(3/5,δ(y+0)),scaleD(2/5,δ(y+4)))))(n)";
    enum pending = "guard(nonzeroN(get(s,0)),δ(δ(((get(s,0) sub 1,get(s,1)):ℕ×ℝ))))";
    enum call = "bindD(" ~ pending ~ ",λ(d:Distribution(ℕ×ℝ)). if massD(d)=0 then δ(zeroD(ℕ)) " ~
        "else bindD(d,λ(q:ℕ×ℝ).k(q)))";
    enum bit = "(λ(z:ℝ).if 0≤z∧z≤1 then addD(scaleD((1:ℝ)+(-1:ℝ)*z,δ(δ(false)))," ~
        "scaleD(z,δ(δ(true)))) else δ(zeroD(𝔹)))(get(s,1))";
    enum checked = "(μ₀(k:(ℕ×ℝ)→Distribution(Distribution(ℕ))).λ(s:ℕ×ℝ)." ~
        "if ¬nonzeroN(get(s,0)) then δ(δ(0)) else bindD(" ~ call ~ ",λ(u:Distribution(ℕ))." ~
        "if massD(u)=0 then δ(zeroD(ℕ)) else bindD(u,λ(x:ℕ).bindD(" ~ bit ~
        ",λ(v:Distribution(𝔹)).if massD(v)=0 then δ(zeroD(ℕ)) else " ~
        "bindD(v,λ(h:𝔹).δ(δ(x+([h]:ℕ))))))))(n,p)";
    assert(matches(fixed,false) && weight == Rational(2)/Rational(5) &&
        m == 3 && seed == 5 && increment == 4);
    assert(!matches(fixed.replace("2/5","1/5"),false));
    assert(!matches(fixed.replace("sub 1","sub 2"),false));
    assert(!matches(fixed.replace("y+0","y+1"),false));

    assert(matches(checked,true) && m == 1 && seed == 0 && increment == 1);
    assert(!matches(checked.replace("sub 1,get(s,1)","sub 1,p"),true));
    assert(!matches(checked.replace("massD(v)=0","massD(v)=1"),true));
    assert(!matches(checked.replace("z≤1","z≤2"),true));
    assert(!matches(checked.replace("scaleD(z,","scaleD(z/2,"),true));
}
