module qsym.randomwalkchecked;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort, Term;

@safe:

/// Constant lower cutoff and a single decreasing recursive argument.
/// The number of transitions determines the length of the path.
package struct WalkPlan {
    uint cutoff, stride, radix, shift;
}

/// The order is part of the program whose value the proof computes.
package enum ShiftOrder { absent, before, after }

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
    // A precondition can retain exact injections even when the corresponding
    // coefficient has already folded to a literal of the reals.
    bool realFromNatural(uint i, uint value) {
        if (node(i).op != BoundOp.scalar) return false;
        auto t = a.at(node(i).data);
        foreach (op; [Builtin.castQR,Builtin.castZQ,Builtin.castNZ]) {
            auto v = a.view(t);
            if (v.op != Op.builtin || v.value != op) return false;
            t = a.viewChild(t,0);
        }
        return t == a.natural_(value);
    }
    bool bernoulli(uint i, bool castBounds = false) {
        auto choice = node(i);
        if (choice.op != BoundOp.conditional || !failure(choice.c) ||
            !primitive(choice.a,Op.and_)) return false;
        auto bounds = node(choice.a), lo = node(bounds.a), hi = node(bounds.b);
        auto p = lo.b;
        if (!primitive(bounds.a,Op.le) || !primitive(bounds.b,Op.le) ||
            !parameter(p,2) || hi.a != p) return false;
        if (castBounds ? !realFromNatural(lo.a,0) || !realFromNatural(hi.b,1) :
                         !realLiteral(lo.a,0) || !realLiteral(hi.b,1)) return false;
        auto sum = node(choice.b), no = node(sum.a), yes = node(sum.b);
        if (sum.op != BoundOp.distributionAdd || no.op != BoundOp.distributionScale ||
            yes.op != BoundOp.distributionScale || yes.a != p ||
            !boolean(success(no.b),false) || !boolean(success(yes.b),true)) return false;
        auto w = node(no.a);
        return primitive(no.a,Op.add) && realLiteral(w.a,1) &&
            primitive(w.b,Op.mul) && realLiteral(node(w.b).a,-1) && node(w.b).b == p;
    }
    bool scaledBit(uint i, out uint value) {
        auto mask = node(i);
        return primitive(i,Op.mask) && variable(mask.a,0) && natural(mask.b,value);
    }

    // Either branch can be terminal. Preserve the distinction between a
    // strict and an inclusive bound when the comparison is reversed.
    bool splitAt(BoundNode branch, out uint n, out uint seed, out uint step, out WalkPlan plan) {
        if (branch.op != BoundOp.conditional) return false;
        uint cond = branch.a;
        bool reversed = primitive(cond,Op.not_);
        if (reversed) cond = node(cond).a;
        auto test = node(cond);
        if (builtin(cond,Builtin.nonzeroN)) {
            plan.cutoff = 1;
            n = test.a;
            reversed = !reversed;
        } else {
            bool inclusive = builtin(cond,Builtin.leN);
            if (!inclusive && !builtin(cond,Builtin.ltN)) return false;
            n = test.a;
            if (!natural(test.b,plan.cutoff)) {
                if (!natural(test.a,plan.cutoff)) return false;
                n = test.b;
                reversed = !reversed;
                inclusive = !inclusive;
            }
            if (inclusive) ++plan.cutoff;
            if (!plan.cutoff) return false;
        }
        seed = reversed ? branch.c : branch.b;
        step = reversed ? branch.b : branch.c;
        return true;
    }

    // Reject calls that can repeat forever or underflow on a live row.
    bool descent(uint arg, uint n, ref WalkPlan plan) {
        auto value = node(arg);
        if (builtin(arg,Builtin.subN))
            return value.a == n && natural(value.b,plan.stride) &&
                plan.stride > 0 && plan.stride <= plan.cutoff;
        if (!builtin(arg,Builtin.divN) || !natural(value.b,plan.radix) || plan.radix < 2) return false;
        if (value.a == n) return true;
        if (!builtin(value.a,Builtin.addN)) return false;
        auto sum = node(value.a);
        auto c = sum.a == n ? sum.b : sum.a;
        return (sum.a == n || sum.b == n) && natural(c,plan.shift) &&
            plan.shift < cast(ulong)(plan.radix-1)*plan.cutoff;
    }

    bool predecessor(uint i, uint n) {
        uint amount;
        return builtin(i,Builtin.subN) && node(i).a == n && natural(node(i).b,amount) && amount == 1;
    }
    bool product(uint i, out uint value) {
        return builtin(i,Builtin.mulN) && variable(node(i).b,0) && natural(node(i).a,value);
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

/// A fixed-probability walk after finite atomic binds have distributed.
/// Both branches must contribute all their mass, including the branch
/// whose digit is zero. An arbitrary pair of weights is not a Bernoulli law.
package bool fixedWalk(Arena a, Bindings b, uint application,
    out uint count, out Rational probability, out uint multiplier, out uint seed, out uint increment,
    out uint offset, out WalkPlan plan) {
    auto w = Walk(a,b);
    auto app = w.node(application);
    if (app.op != BoundOp.apply || !w.naturalTerm(app.b)) return false;
    count = app.b;
    auto fixed = w.node(app.a).op == BoundOp.distributionKernel ?
        w.inside(w.inside(app.a,BoundOp.distributionKernel),BoundOp.lambda) :
        w.inside(app.a,BoundOp.fixed);
    auto branch = w.node(w.inside(fixed,BoundOp.lambda));
    uint n, terminal, update;
    if (!w.splitAt(branch,n,terminal,update,plan) || !w.variable(n,0) ||
        !w.natural(w.inside(terminal,BoundOp.distributionDirac),seed)) return false;
    auto step = w.node(update);
    if (step.op != BoundOp.distributionBind) return false;
    auto sum = w.node(w.inside(step.b,BoundOp.lambda));
    Rational complement;
    if (sum.op != BoundOp.distributionAdd || !w.scaleWeight(sum.a,complement) ||
        !w.scaleWeight(sum.b,probability) || probability < Rational(0) ||
        complement < Rational(0) || !(probability + complement).one) return false;
    uint[2] outcomes = [w.inside(w.node(sum.a).b,BoundOp.distributionDirac),
                        w.inside(w.node(sum.b).b,BoundOp.distributionDirac)];
    bool flipped;
    if (!w.affine(outcomes,true,multiplier,offset,increment,flipped)) return false;
    if (flipped) probability = complement;
    auto call = w.node(step.a);
    if (call.op == BoundOp.distributionBind) {
        auto mapped = w.inside(call.b,BoundOp.lambda);
        uint factor;
        if (!w.product(w.inside(mapped,BoundOp.distributionDirac),factor) ||
            !factor || multiplier > uint.max / factor) return false;
        multiplier *= factor;
        call = w.node(call.a);
    }
    return call.op == BoundOp.apply && w.variable(call.a,1) && w.descent(call.b,n,plan);
}

/// The same affine walk written as a tail recursion. Both alternatives
/// must advance the same counter, pass the same scaled state and differ
/// only by a constant translation. The terminal observation is the state.
package bool forwardWalk(Arena a, Bindings b, uint application,
    out Term count, out Rational probability, out uint multiplier, out uint seed, out uint increment,
    bool checked, out uint parameter, out uint offset, out bool flipped, out bool countdown) {
    auto w = Walk(a,b);
    import qsym.orderedpath : CountedPath;
    CountedPath path;
    if (!path.scalarHeader(w,application)) return false;
    count = path.count;
    countdown = !path.upward;
    // A homogeneous countdown stores its payload at index 1. A signed
    // ascending counter has a separate tuple containing the payload.
    if (countdown != path.vector) return false;
    bool register(uint id, uint depth) {
        if (!path.vector) return w.parameter(id,depth);
        auto q = w.node(id);
        uint index;
        return q.op == BoundOp.get && w.variable(q.a,depth) &&
            w.natural(q.b,index) && index == 1;
    }
    bool singleton(uint tail, out uint value) {
        auto q = w.node(tail);
        value = q.a;
        return q.op == BoundOp.vectorCons && w.node(q.b).op == BoundOp.vectorNil;
    }
    uint initial;
    auto state = checked ? w.success(path.stop) : w.inside(path.stop,BoundOp.distributionDirac);
    if (!singleton(path.seed,initial) || !w.natural(initial,seed) || !register(state,0)) return false;
    bool moved(uint id, uint depth, out uint payload) {
        return path.validCall(w,id,depth) && singleton(path.nextOf(b,id),payload);
    }

    // A checked expression elsewhere can leave a marker on a fixed
    // walk even after proving every length and probability check.
    parameter = Walk.absent;
    if (checked && w.node(path.row).op == BoundOp.distributionBind) {
        uint update, callId, choice, term;
        if (!w.checkedBind(path.row,update,callId)) return false;
        uint payload;
        if (!moved(callId,3,payload) || !w.variable(payload,0)) return false;
        // A chain of checked binds maps a single sampled bit to a register
        // update. Validate every failure arm and collect the success maps.
        uint[] stages;
        while (w.checkedBind(update,choice,term)) {
            auto value = w.success(term);
            if (value == Walk.absent) return false;
            stages ~= value;
            update = choice;
        }
        auto flip = w.node(update);
        auto arms = w.node(flip.b), no = w.node(arms.a), yes = w.node(arms.b);
        if (flip.op != BoundOp.conditional || !w.failure(flip.c) ||
            arms.op != BoundOp.distributionAdd || no.op != BoundOp.distributionScale ||
            yes.op != BoundOp.distributionScale || !w.scalar(yes.a,Op.variable,Sort.real_) ||
            !w.boolean(w.success(no.b),false) || !w.boolean(w.success(yes.b),true) ||
            w.node(flip.a).op != BoundOp.scalar || w.node(no.a).op != BoundOp.scalar) return false;
        parameter = yes.a;
        auto p = a.at(w.node(parameter).data);
        auto valid = a.and_(a.le(a.real_(0),p),a.le(p,a.real_(1)));
        auto q = a.add(a.real_(1),a.mul(a.real_(-1),p));
        if (a.at(w.node(flip.a).data) != valid || a.at(w.node(no.a).data) != q) return false;

        // Evaluate each success map on both possible bits. The same
        // affine test as an explicit pair of branches checks that their
        // slopes agree and extracts the common translation.
        Walk.Form[2] step;
        bool oldState(uint id) { return register(id,2); }
        foreach_reverse (i, value; stages) {
            foreach (bit, ref current; step) {
                bool prior(uint id, out Walk.Form previous) {
                    if (i+1 == stages.length) {
                        uint scale;
                        if (!w.scaledBit(id,scale)) return false;
                        if (bit) previous.c = Rational(scale);
                        return true;
                    }
                    if (!w.variable(id,0)) return false;
                    previous = current;
                    return true;
                }
                Walk.Form next;
                if (!w.readForm(value,Sort.natural,&oldState,next,&prior)) return false;
                current = next;
            }
        }
        return Walk.affineSteps(step,multiplier,offset,increment,flipped) && !flipped;
    }
    bool transition(uint id, out Rational weight, out uint payload) {
        if (!w.scaleWeight(id,weight)) return false;
        return moved(w.node(id).b,1,payload);
    }
    bool stateRegister(uint id) { return register(id,0); }
    auto sum = w.node(path.row);
    Rational complement;
    uint base, shifted;
    if (sum.op != BoundOp.distributionAdd || !transition(sum.a,complement,base) ||
        !transition(sum.b,probability,shifted) || probability <= Rational(0) || complement <= Rational(0) ||
        !(probability+complement).one) return false;
    if (!w.affine([base,shifted],false,multiplier,offset,increment,flipped,&stateRegister)) return false;
    if (flipped) probability = complement;
    return true;
}

/// Recognize a checked countdown with an invariant real parameter. Work on
/// the reduced terms, including all tests for failed computations. In
/// particular the guard on the probability belongs to the step, not the
/// initial state: the seed succeeds even for probabilities outside [0,1].
package bool checkedWalk(Arena a, Bindings b, uint application,
    out uint count, out uint probability, out uint multiplier, out uint seed, out uint increment, out WalkPlan plan,
    ShiftOrder* shifted = null) {
    auto w = Walk(a,b);
    auto app = w.node(application);
    if (app.op != BoundOp.apply || !w.pair(app.b,count,probability) ||
        !w.naturalTerm(count) || !w.scalar(probability,Op.variable,Sort.real_)) return false;
    auto kernel = w.inside(app.a,BoundOp.distributionKernel);
    auto branch = w.node(w.inside(w.inside(kernel,BoundOp.lambda),BoundOp.lambda));
    uint n, terminal, update;
    if (!w.splitAt(branch,n,terminal,update,plan) ||
        !w.variable(w.inside(n,BoundOp.first),0) || !w.natural(w.success(terminal),seed)) return false;

    // Peel the two operands of the final sum, then any separate scaling
    // maps. These maps contribute their own checks, even for finite atoms.
    uint previous, step, bits, combine;
    if (!w.checkedBind(update,previous,step) || !w.checkedBind(step,bits,combine)) return false;
    auto result = w.success(combine);
    if (!w.builtin(result,Builtin.addN) || !w.variable(w.node(result).a,2)) return false;
    auto term = w.node(result).b;
    if (w.variable(term,0)) {
        uint source, mapped;
        if (!w.checkedBind(bits,source,mapped) || !w.scaledBit(w.success(mapped),increment)) return false;
        bits = source;
    } else if (!w.scaledBit(term,increment)) return false;
    uint next, forwarded;
    if (!w.bernoulli(bits)) {
        // The shifted argument may occur on either side of the addition.
        // Only use this transition witness for the direct counted step.
        auto call = w.node(previous);
        if (shifted is null || w.variable(term,0) || !w.bernoulli(bits,true) ||
            !w.builtin(branch.a,Builtin.ltN) || w.node(branch.a).a != n ||
            call.op != BoundOp.apply || !w.variable(call.a,1) || !w.pair(call.b,next,forwarded) ||
            !w.parameter(forwarded,0) || !w.descent(next,n,plan) || !plan.shift) return false;
        *shifted = w.node(w.node(next).a).b == n ? ShiftOrder.before : ShiftOrder.after;
        multiplier = 1;
        return true;
    }

    // Total arguments can reach the call directly. A partial subtraction
    // must pass the actual domain check before invoking the recursive kernel.
    uint source, mapped;
    multiplier = 1;
    if (w.checkedBind(previous,source,mapped) && w.node(mapped).op != BoundOp.apply) {
        if (!w.product(w.success(mapped),multiplier) || !multiplier) return false;
        previous = source;
    }
    auto call = w.node(previous);
    if (call.op == BoundOp.apply)
        return w.variable(call.a,1) && w.pair(call.b,next,forwarded) && w.parameter(forwarded,0) &&
            w.descent(next,n,plan);
    if (!w.checkedBind(previous,source,mapped)) return false;
    call = w.node(mapped);
    auto guard = w.node(source);
    if (call.op != BoundOp.apply || !w.variable(call.a,3) || !w.variable(call.b,0) ||
        guard.op != BoundOp.guard || !w.pair(w.success(guard.b),next,forwarded) ||
        !w.parameter(forwarded,0) || !w.descent(next,n,plan) || !plan.stride) return false;
    auto check = w.node(guard.a);
    return plan.stride == 1 && w.builtin(guard.a,Builtin.nonzeroN) && check.a == n ||
        w.builtin(guard.a,Builtin.leN) && check.a == w.node(next).b && check.b == n;
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    import qsym.simplify : DensityMode, Options;
    import std.string : replace;

    auto session = Session.open(), a = session.arena;
    uint n, p, m, seed, increment, offset;
    bool flipped;
    WalkPlan plan;
    Rational weight;
    bool matches(string source, bool markers) {
        FunctionSyntax syntax;
        syntax.preserveInputOrder = true;
        syntax.declare("n:ℕ,p:ℝ");
        auto r = syntax.run(a,source,[],Options(DensityMode.preserve,true));
        assert(!r.exhausted);
        return markers ?
            checkedWalk(a,r.bindings,r.reduction.output.id,n,p,m,seed,increment,plan) :
            fixedWalk(a,r.bindings,r.reduction.output.id,n,weight,m,seed,increment,offset,plan);
    }
    enum fixed = "(μ₀(k:ℕ→Distribution(ℕ)).λ(t:ℕ).if ¬nonzeroN(t) then δ(5) else " ~
        "bindD(bindD(k(t sub 1),λ(x:ℕ).δ(3*x)),λ(y:ℕ)." ~
        "addD(scaleD(3/5,δ(y+0)),scaleD(2/5,δ(y+4)))))(n)";
    enum forward = "(μ(k:ℤ×ℕ→Distribution(ℕ)).λ(s:ℤ×ℕ).if get(s,0)<n then " ~
        "addD(scaleD(3/5,k(get(s,0)+1,3*get(s,1))),scaleD(2/5,k(get(s,0)+1,3*get(s,1)+4))) " ~
        "else δ(get(s,1)))(0:ℤ,5)";
    enum descending = "(μ₀(k:ℕ^2→Distribution(ℕ)).λ(s:ℕ^2).if ¬nonzeroZ((get(s,0):ℤ)) then δ(get(s,1)) else " ~
        "addD(scaleD(3/5,k(get(s,0) sub 1,3*get(s,1))),scaleD(2/5,k(get(s,0) sub 1,3*get(s,1)+4))))(n,5)";
    bool countdown;
    bool climbs(string source, bool markers=false) {
        FunctionSyntax syntax;
        syntax.preserveInputOrder = true;
        syntax.declare("n:ℕ,p:ℝ");
        auto r = syntax.run(a,source,[],Options(DensityMode.preserve,true));
        assert(!r.exhausted);
        // The matcher consumes the same certified prefix as queryReport.
        // Also check that the exact, context-independent rewrite survives.
        auto path = r.reduction.output;
        bool lifted = r.bindings.beforePaths(r.reduction);
        if (source == forward || source == descending) {
            assert(lifted && r.bindings.node(path).op == (source == forward ?
                BoundOp.distributionPathUp : BoundOp.distributionPathDown));
            assert(r.bindings.node(r.reduction.output).op == BoundOp.apply);
        }
        Term count;
        return forwardWalk(a,r.bindings,r.reduction.output.id,count,weight,m,seed,increment,markers,p,offset,flipped,countdown);
    }
    assert(climbs(descending) && countdown && weight == Rational(2)/Rational(5) &&
        m == 3 && seed == 5 && increment == 4);
    assert(!climbs(descending.replace("sub 1","sub 2")));
    assert(!climbs(descending.replace("δ(get(s,1))","δ(get(s,0))")));
    assert(!climbs(descending.replace("3*get(s,1)+4","3*get(s,0)+4")));
    assert(!climbs(descending.replace("3*get(s,1)+4","get(s,1)*get(s,1)+4")));
    assert(!climbs(descending.replace("2/5","1/5")));
    string doubled = "get(s,1)";
    foreach (i; 0..8) doubled = "(" ~ doubled ~ "+" ~ doubled ~ ")";
    assert(climbs(descending.replace("3*get(s,1)",doubled)) && m == 256 && increment == 4);
    assert(climbs(forward) && !countdown && weight == Rational(2)/Rational(5) &&
        m == 3 && seed == 5 && increment == 4);
    assert(climbs(forward.replace("3*get(s,1)+4","4+3*get(s,1)")));
    auto drift = forward.replace("3*get(s,1))","3*get(s,1)+7)");
    assert(climbs(drift) && offset == 4 && increment == 3 && flipped && weight == Rational(3)/Rational(5));
    assert(!climbs(drift.replace("3*get(s,1)+7","get(s,1)*get(s,1)+7")));
    assert(!climbs(forward.replace("2/5","1/5")));
    assert(!climbs(forward.replace("3*get(s,1)+4","2*get(s,1)+4")));
    assert(!climbs(forward.replace("get(s,0)+1","get(s,0)+2")));
    assert(!climbs(forward.replace("0:ℤ","1:ℤ")));
    assert(!climbs(forward.replace("δ(get(s,1))","δ(0)")));

    auto marked = forward.replace("→Distribution(ℕ)","→Distribution(Distribution(ℕ))")
        .replace("δ(get(s,1))","δ(δ(get(s,1)))");
    assert(climbs(marked,true) && p == uint.max && weight == Rational(2)/Rational(5));
    assert(!climbs(marked,false));
    assert(!climbs(forward,true));
    assert(!climbs(marked.replace("δ(δ(get(s,1)))","δ(zeroD(ℕ))"),true));

    enum guarded = "(μ(k:ℤ×ℕ→Distribution(Distribution(ℕ))).λ(s:ℤ×ℕ).if get(s,0)<n then " ~
        "bindD(bindD(if 0≤p∧p≤1 then addD(scaleD(1-p,δ(δ(false))),scaleD(p,δ(δ(true)))) " ~
        "else δ(zeroD(𝔹)),λ(v:Distribution(𝔹)).if massD(v)=0 then δ(zeroD(ℕ)) else " ~
        "bindD(v,λ(h:𝔹).δ(δ(get(s,1)+([h]:ℕ))))),λ(u:Distribution(ℕ))." ~
        "if massD(u)=0 then δ(zeroD(ℕ)) else bindD(u,λ(y:ℕ).k(get(s,0)+1,y))) " ~
        "else δ(δ(get(s,1))))(0:ℤ,5)";
    assert(climbs(guarded,true) && m == 1 && seed == 5 && increment == 1);
    assert(!climbs(guarded.replace("p≤1","p≤2"),true));
    assert(!climbs(guarded.replace("1-p","1-p/2"),true));
    assert(!climbs(guarded.replace("massD(u)=0","massD(u)=1"),true));
    assert(!climbs(guarded.replace("0)+1,y","0)+1,0"),true));
    assert(!climbs(guarded.replace("get(s,1)+","5+"),true));
    assert(climbs(guarded.replace("get(s,1)+","3*(get(s,1)+2)+"),true) &&
        m == 3 && offset == 6 && increment == 1);
    assert(!climbs(guarded.replace("get(s,1)+","get(s,1)*"),true));
    assert(!climbs(guarded.replace("get(s,1)+","get(s,1)*get(s,1)+"),true));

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
    auto byThree = fixed.replace("¬nonzeroN(t)","t<5").replace("sub 1","sub 3");
    assert(matches(byThree,false) && plan.cutoff == 5 && plan.stride == 3);
    assert(!matches(byThree.replace("t<5","t<2"),false));
    assert(!matches(byThree.replace("sub 3","sub 0"),false));
    auto halve = byThree.replace("t sub 3","divN(t+1,2)");
    assert(matches(halve,false) && plan.radix == 2 && plan.shift == 1);
    assert(!matches(halve.replace("t+1","t+5"),false));
    assert(!matches(halve.replace("divN(t+1,2)","divN(t,1)"),false));
    auto shifted = checked.replace("¬nonzeroN(get(s,0))","get(s,0)<5")
        .replace("guard(nonzeroN(get(s,0))","guard(3≤get(s,0)").replace("sub 1","sub 3");
    assert(matches(shifted,true) && plan.cutoff == 5 && plan.stride == 3);
    assert(!matches(shifted.replace("3≤get(s,0)","6≤get(s,0)"),true));
    assert(matches(fixed.replace("y+0","y+1"),false) && offset == 1 && increment == 3);
    assert(matches(fixed.replace("y+0","y+6"),false) && offset == 4 && increment == 2 &&
        weight == Rational(3)/Rational(5));
    assert(!matches(fixed.replace("y+0","2*y+1"),false));
    assert(!matches(fixed.replace("y+0","y*y+1"),false));

    assert(matches(checked,true) && m == 1 && seed == 0 && increment == 1);
    assert(!matches(checked.replace("sub 1,get(s,1)","sub 1,p"),true));
    assert(!matches(checked.replace("massD(v)=0","massD(v)=1"),true));
    assert(!matches(checked.replace("z≤1","z≤2"),true));
    assert(!matches(checked.replace("scaleD(z,","scaleD(z/2,"),true));
}
