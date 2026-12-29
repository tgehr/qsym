module qsym.uniformpassage;

import qsym.binding : BoundOp, BoundTerm;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, BigInt, Builtin, Op, Rational, Sort;
import qsym.orbit : Reader;
import qsym.passagecost : Cost;
import qsym.randomwalkchecked : Walk;
import qsym.types : TypeKind;
import qsym.uniformreport : Interval, interval;

@safe:

/// A counter emitted on the first crossing of a real threshold.
/// Distances here are in program units, before division by the draw width.
struct Passage {
    bool found, ascending, realFirst;
    Rational width, start, boundary;
    BigInt initial, stride;
    bool left, drawFirst;
    enum Route { chart, direct, copied }
    Route route;
    Cost cost;
}

private struct Crossing {
    Walk w;
    alias w this;

    // The heterogeneous pair has a homogeneous one-element suffix.
    bool coordinate(uint i, uint depth, bool first) {
        return first ? variable(inside(i,BoundOp.first),depth) : parameter(i,depth);
    }

    bool counter(uint i, out BigInt value) {
        Rational q;
        if (!naturalTerm(i) || !Reader(a,b).constant(i,q) || !q.integral || q < Rational(0)) return false;
        value = q.numerator;
        return true;
    }

    bool distance(uint i, ref Passage p) {
        if (!primitive(i,Op.add)) return false;
        auto sum = node(i);
        auto realFirst = p.realFirst, ascending = p.ascending;
        bool addend(uint state, uint delta) {
            if (!coordinate(state,1,realFirst)) return false;
            if (ascending) return variable(delta,0);
            if (!primitive(delta,Op.mul)) return false;
            auto product = node(delta);
            return realLiteral(product.a,-1) && variable(product.b,0) ||
                   realLiteral(product.b,-1) && variable(product.a,0);
        }
        p.drawFirst = addend(sum.b,sum.a);
        return p.drawFirst || addend(sum.a,sum.b);
    }

    bool advance(uint i, ref Passage p) {
        if (!builtin(i,Builtin.addN)) return false;
        auto sum = node(i);
        p.left = coordinate(sum.b,1,!p.realFirst);
        if (!p.left && !coordinate(sum.a,1,!p.realFirst)) return false;
        return counter(p.left ? sum.a : sum.b,p.stride);
    }

    // Do not read the overshoot. The terminal expression can reuse the
    // counter any number of times. Keep its syntax for Lean conversion.
    Cost exitCost(uint i, bool realFirst, ref uint remaining) {
        if (i == absent || !remaining) return Cost.init;
        --remaining;
        if (coordinate(i,0,!realFirst)) return Cost.variable();
        BigInt n;
        if (counter(i,n)) return Cost.literal(n);
        auto op = node(i);
        if (primitive(i,Op.pow)) {
            auto power = a.view(a.at(op.data)).value;
            auto x = exitCost(op.a,realFirst,remaining);
            return x.valid && power <= uint.max ? x.power(cast(uint)power) : Cost.init;
        }
        if (builtin(i,Builtin.powNN)) {
            uint power;
            if (!natural(op.b,power)) return Cost.init;
            auto x = exitCost(op.a,realFirst,remaining);
            return x.valid ? x.power(power) : Cost.init;
        }
        bool add = builtin(i,Builtin.addN);
        if (!add && !builtin(i,Builtin.mulN)) return Cost.init;
        auto x = exitCost(op.a,realFirst,remaining);
        if (!x.valid) return Cost.init;
        auto y = exitCost(op.b,realFirst,remaining);
        if (!y.valid) return Cost.init;
        return add ? x.add(y) : x.mul(y);
    }

    // The guard and exit read the current state. Both bind continuations
    // introduce one more variable, putting the state at 1 and self at 2.
    bool read(uint body, uint argument, ref Passage p) {
        uint position, count;
        if (!pair(argument,position,count)) return false;
        p.realFirst = b.type(b.at(position)) == b.scalarType(Sort.real_);
        if (!p.realFirst) {
            import std.algorithm : swap;
            swap(position,count);
        }
        auto r = Reader(a,b);
        if (!r.constant(position,p.start) || !counter(count,p.initial)) return false;
        auto branch = node(inside(inside(body,BoundOp.lambda),BoundOp.lambda));
        if (branch.op != BoundOp.conditional || !primitive(branch.a,Op.lt)) return false;
        uint remaining = 256; // Limit expansion of shared arithmetic subterms.
        p.cost = exitCost(inside(branch.c,BoundOp.distributionDirac),p.realFirst,remaining);
        if (!p.cost.valid) return false;
        auto test = node(branch.a);
        p.ascending = coordinate(test.a,0,p.realFirst);
        if (!p.ascending && !coordinate(test.b,0,p.realFirst)) return false;
        if (!r.constant(p.ascending ? test.b : test.a,p.boundary) ||
            (p.ascending ? p.start >= p.boundary : p.start <= p.boundary)) return false;

        auto step = node(branch.b);
        if (step.op != BoundOp.distributionBind) return false;
        auto back = node(inside(step.b,BoundOp.lambda));
        uint left, right;
        if (back.op != BoundOp.apply || !variable(back.a,2) || !pair(back.b,left,right) ||
            !advance(p.realFirst ? right : left,p)) return false;
        auto pos = p.realFirst ? left : right;
        Interval support;
        auto move = node(step.a);
        if (move.op == BoundOp.distributionBind) {
            // A simple assignment can retain a real identity chart.
            if (!variable(pos,0)) return false;
            auto chart = inside(inside(move.b,BoundOp.lambda),BoundOp.distributionDirac);
            if (variable(chart,0)) {
                p.route = Passage.Route.copied;
                move = node(move.a);
                if (move.op != BoundOp.distributionBind) return false;
                chart = inside(inside(move.b,BoundOp.lambda),BoundOp.distributionDirac);
            }
            if (!distance(chart,p) || !interval(a,b,move.a,support)) return false;
        } else {
            // A named draw can feed the back edge without a chart.
            p.route = Passage.Route.direct;
            if (!distance(pos,p) || !interval(a,b,step.a,support)) return false;
        }
        p.width = support.width;
        return support.lo.zero;
    }

    // A pure let can also be written bindD((λ x. δ(v))(u), k).
    // Distribution.bind_diracValue makes this a strict application
    // k((λ x. v)(u)), including when either u or v is undefined.
    BoundTerm point(uint id) {
        auto source = node(id);
        if (source.op == BoundOp.distributionDirac) return b.at(source.a);
        if (source.op != BoundOp.apply) return BoundTerm.init;
        auto value = inside(inside(source.a,BoundOp.lambda),BoundOp.distributionDirac);
        if (value == absent) return BoundTerm.init;
        return b.apply(b.lambda(b.at(value)),b.at(source.b));
    }

    // Simplify the body and initial state independently. A reduction of a
    // previously undefined fixed point need not preserve its finite stages.
    // Retain the strict let prefix on both terms, even for unused arguments.
    bool kernel(BoundTerm input, ref Passage p) {
        auto root = node(input.id);
        BoundTerm[] args;
        while (true) {
            if (root.op == BoundOp.apply && node(root.a).op == BoundOp.lambda) {
                args ~= b.at(root.b);
                root = node(node(root.a).a);
            } else if (root.op == BoundOp.distributionBind && node(root.b).op == BoundOp.lambda) {
                auto arg = point(root.a);
                if (arg == BoundTerm.init) return false;
                args ~= arg;
                root = node(node(root.b).a);
            } else break;
        }
        if (root.op != BoundOp.apply || node(root.a).op != BoundOp.distributionKernel) return false;
        auto body = b.at(node(root.a).a), argument = b.at(root.b);
        auto state = b.typePool.view(b.type(argument));
        if (state.kind != TypeKind.tuple || state.fields.length != 2) return false;
        auto n = b.scalarType(Sort.natural), x = b.scalarType(Sort.real_);
        if (state.fields != [x,n] && state.fields != [n,x]) return false;
        foreach_reverse (arg; args) {
            body = b.apply(b.lambda(body),arg);
            argument = b.apply(b.lambda(argument),arg);
        }
        auto seed = b.normalizeInput(argument);
        if (seed.exhausted) return false;
        auto transition = b.normalizeInput(body);
        return !transition.exhausted && read(transition.output.id,seed.output.id,p);
    }
}

Passage passage(Arena arena, ref FunctionResult result) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.domainQuery || b.dependent || b.telescope ||
        result.reduction.input == BoundTerm.init) return Passage.init;
    auto t = b.typePool.view(b.type(result.reduction.input));
    if (t.kind != TypeKind.distribution || t.fields[0] != b.scalarType(Sort.natural)) return Passage.init;
    Passage p;
    if (!Crossing(Walk(arena,b)).kernel(result.reduction.input,p)) return Passage.init;
    p.found = true;
    return p;
}
