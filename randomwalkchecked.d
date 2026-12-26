module qsym.randomwalkchecked;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort, Term;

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
    bool naturalTerm(uint i) {
        auto n = node(i);
        return i != absent && n.op == BoundOp.scalar && a.sort(a.at(n.data)) == Sort.natural;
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
    // The negation of a test, as it is or as the opposite order.
    bool negation(uint i, uint test) {
        if (i == absent || test == absent) return false;
        return primitive(i,Op.not_) && node(i).a == test || b.opposite(test) == b.at(i);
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
    // A finite iterator builds a callback from the preceding stage and
    // then runs it on the initial state. Both row writers and consumers
    // use this encoding. The caller must check the stage count.
    bool iterator(uint root, out uint initial, out uint body, out Term stages) {
        auto launch = node(root), run = node(inside(launch.b,BoundOp.lambda));
        if (launch.op != BoundOp.distributionBind || run.op != BoundOp.apply || !variable(run.a,0)) return false;
        initial = run.b;
        auto iter = node(launch.a);
        if (iter.op != BoundOp.apply || node(iter.b).op != BoundOp.scalar) return false;
        auto condition = node(inside(inside(iter.a,BoundOp.fixed),BoundOp.lambda));
        auto zero = node(condition.a), nz = node(zero.a), build = node(condition.c), prev = node(build.a);
        if (condition.op != BoundOp.conditional || !primitive(condition.a,Op.not_) ||
            !builtin(zero.a,Builtin.nonzeroZ) || !builtin(nz.a,Builtin.castNZ) || !variable(node(nz.a).a,0) ||
            node(inside(inside(condition.b,BoundOp.distributionDirac),BoundOp.lambda)).op != BoundOp.distributionZero ||
            build.op != BoundOp.distributionBind || prev.op != BoundOp.apply || !variable(prev.a,1) ||
            !builtin(prev.b,Builtin.subN) || !variable(node(prev.b).a,0)) return false;
        uint decrement;
        if (!natural(node(prev.b).b,decrement) || decrement != 1) return false;
        body = inside(inside(inside(build.b,BoundOp.lambda),BoundOp.distributionDirac),BoundOp.lambda);
        stages = a.at(node(iter.b).data);
        return body != absent;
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
    bool predecessor(uint i, uint n) {
        uint amount;
        return builtin(i,Builtin.subN) && node(i).a == n && natural(node(i).b,amount) && amount == 1;
    }
    bool scaleWeight(uint i, out Rational weight) {
        auto scale = node(i);
        if (scale.op != BoundOp.distributionScale || !(scalar(scale.a,Op.numberLit,Sort.real_) ||
            scalar(scale.a,Op.realLit,Sort.real_))) return false;
        weight = a.number(a.at(node(scale.a).data)).re;
        return true;
    }
    // Read m*x+c using only literals and the designated register. The
    // linearity check excludes products of two state-dependent factors.
    // Natural and signed loops have different register layouts.
    struct Form { Rational m, c; }
    bool readForm(uint root, Sort sort, scope bool delegate(uint) @safe register,
                  out Form result, scope bool delegate(uint, out Form) @safe prior = null) {
        if (root == absent) return false;
        // Shared terms can have exponentially many occurrences. Walk
        // the DAG once for this register and this choice of input.
        Form[uint] done;
        uint[] pending = [root];
        while (pending.length) {
            auto i = pending[$-1], n = node(i);
            Form value;
            if (register(i)) value.m = Rational(1);
            else if (n.op == BoundOp.scalar) {
                auto t = a.at(n.data);
                Number x;
                if (a.sort(t) != sort || !b.literalNumber(t,x) || !x.im.zero || !x.re.small) return false;
                value.c = x.re;
            } else if (prior is null || !prior(i,value)) {
                bool add = builtin(i,sort == Sort.integer ? Builtin.addZ : Builtin.addN);
                if (!add && !builtin(i,sort == Sort.integer ? Builtin.mulZ : Builtin.mulN)) return false;
                if (n.a !in done) { pending ~= n.a; continue; }
                if (n.b !in done) { pending ~= n.b; continue; }
                auto x = done[n.a], y = done[n.b];
                if (!add && !x.m.zero && !y.m.zero) return false;
                value = add ? Form(x.m+y.m,x.c+y.c) : Form(x.m*y.c+y.m*x.c,x.c*y.c);
                if (!value.m.small || !value.c.small) return false;
            }
            done[i] = value;
            pending.length--;
        }
        result = done[root];
        return true;
    }

    // A bind exposes the previous value directly. A loop or row scan
    // stores it in the second field of (index, accumulator).
    bool affine(uint[2] branches, bool direct, out uint multiplier, out uint offset,
                out uint jump, out bool flipped, bool delegate(uint) @safe register = null) {
        Form[2] step;
        bool state(uint i) { return register !is null ? register(i) : direct ? variable(i,0) : parameter(i,0); }
        foreach (bit, term; branches)
            if (!readForm(term,Sort.natural,&state,step[bit])) return false;
        return affineSteps(step,multiplier,offset,jump,flipped);
    }

    static bool affineSteps(Form[2] step, out uint multiplier, out uint offset,
                            out uint jump, out bool flipped) {
        foreach (f; step)
            if (cast(ulong)f.m.integer > uint.max || cast(ulong)f.c.integer > uint.max) return false;
        if (step[0].m.zero || step[0].m != step[1].m || step[0].c == step[1].c) return false;
        multiplier = cast(uint)step[0].m.integer;
        flipped = step[0].c > step[1].c;
        offset = cast(uint)step[flipped].c.integer;
        jump = cast(uint)step[!flipped].c.integer - offset;
        return true;
    }
}
