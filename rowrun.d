module qsym.rowrun;

import qsym.automaton : Automaton, exactMachineLength, machineLaw;
import qsym.binding : BoundOp, BoundTerm;
import qsym.booleanevent : BooleanEvent;
import qsym.ir : Builtin, Number, Op, Rational, Sort, Term;
import qsym.machineproof : machineCertificate;
import qsym.randomwalkchecked : Walk;
import std.conv : text, to;
import std.string : join;

@safe:

/// Interpret a scalar state scan of an independent binary row. For each
/// reachable state, simplify the two updates and their exit tests in qsym.
/// An early return is absorbing. Only continuing states need a counter
/// value, so even an unbounded counter type can have a finite table.
package struct RunScan {
    // A producer evidence term can be reused by multiple observations.
    enum Draw { other, staged, append }
    Walk w;
    Draw source;
    alias w this;
    Automaton machine;
    private struct State {
        Term value;  // Counter in an active state, Boolean answer in a sink.
        bool stopped;
    }
    private State[] states;
    private Sort counterSort;
    // A consuming scan carries the unread suffix as a third register.
    // The two payload registers can occur in either order.
    private bool split, suffixLast, stagedConsumer, packed;

    private enum Indexed { none, direct, bound }
    private Indexed indexed;
    private bool indexedPath;
    private bool path, flipped, survive, unreachable;
    private long barrier;
    private uint seed, multiplier, offset, jump;
    @property bool numeric() const { return jump != 0; }
    private uint initialHeight, finalHeight;

    @property bool available() const { return path || machine.next.length != 0; }

    private bool literal(uint i, Term t) {
        if (i == absent || node(i).op != BoundOp.scalar) return false;
        auto value = a.at(node(i).data);
        if (value == t) return true;
        // Constants may retain their embeddings, e.g. castNZ(1).
        Number x, y;
        return a.sort(value) == a.sort(t) && b.literalNumber(value,x) &&
            b.literalNumber(t,y) && x == y;
    }

    private bool field(uint id, uint slot, bool last) {
        if (!last) return variable(inside(inside(id,BoundOp.first),BoundOp.rest),slot);
        auto n = node(id);
        return n.op == BoundOp.get && literal(n.b,a.natural_(0)) &&
            variable(inside(inside(n.a,BoundOp.rest),BoundOp.rest),slot);
    }

    // A homogeneous (ℤ × ℤ) tuple is represented as a vector.
    private bool register(uint id, uint slot, uint position) {
        if (split) return position ? field(id,slot,!suffixLast) : variable(inside(id,BoundOp.first),slot);
        if (counterSort != Sort.integer)
            return position ? parameter(id,slot) : variable(inside(id,BoundOp.first),slot);
        auto n = node(id);
        return n.op == BoundOp.get && variable(n.a,slot) && literal(n.b,a.natural_(position));
    }

    private bool fields(uint id, out uint index, out uint value) {
        if (pair(id,index,value)) return true;
        auto n = node(id), tail = node(n.b);
        if (n.op != BoundOp.vectorCons || tail.op != BoundOp.vectorCons ||
            node(tail.b).op != BoundOp.vectorNil) return false;
        index = n.a;
        value = tail.a;
        return true;
    }

    private bool length(uint id, uint slot) {
        return field(inside(id,BoundOp.first),slot,suffixLast);
    }

    private bool lookup(uint id, uint slot) {
        auto get = node(id);
        return get.op == BoundOp.get && literal(get.b,a.natural_(0)) &&
            field(inside(get.a,BoundOp.rest),slot,suffixLast);
    }

    private bool shorter(uint n, uint depth) {
        return builtin(n,Builtin.subN) && length(node(n).a,depth) && literal(node(n).b,a.natural_(1));
    }

    // The nonempty suffix is a product row. Its head is in the domain
    // and its length has a predecessor, even for a partial lookup.
    private bool hasHead(uint id, uint slot) {
        auto check = node(id);
        return check.op == BoundOp.member && lookup(inside(check.a,BoundOp.domain),slot) &&
            literal(check.b,a.natural_(0));
    }

    // Head and suffix projections may carry each other's domain
    // guards when both components were assigned at once. On a visited
    // step the same nonempty suffix accounts for either projection,
    // even if the guard was floated onto the whole next state.
    private bool covered(uint id, uint slot) {
        auto arg = inside(id,BoundOp.defined);
        return variable(arg,slot) || shorter(arg,slot) || hasHead(id,slot) ||
            hasHead(inside(id,BoundOp.holds),slot) ||
            builtin(id,Builtin.nonzeroN) && length(node(id).a,slot) ||
            builtin(id,Builtin.leN) && literal(node(id).a,a.natural_(1)) && length(node(id).b,slot);
    }

    private uint onStep(uint id, uint slot) {
        while (node(id).op == BoundOp.guard && covered(node(id).a,slot)) id = node(id).b;
        return id;
    }

    // If the register is drop(i,xs), this update is drop(i+1,xs).
    // Check both the new length and the partial function, including its
    // out-of-bounds behaviour. A rotation or a stale head is not a scan.
    private bool tail(uint id, uint slot) {
        id = onStep(id,slot);
        uint len, fn;
        if (!pair(id,len,fn) || !shorter(len,slot)) return false;
        auto body = node(inside(fn,BoundOp.lambda)), range = node(body.a), read = node(body.b);
        bool guarded = body.op == BoundOp.guard || body.op == BoundOp.conditional && node(body.c).op == BoundOp.bottom;
        if (!guarded || !builtin(body.a,Builtin.ltN) ||
            !variable(range.a,0) || !shorter(range.b,slot+1) ||
            read.op != BoundOp.apply || !lookup(read.a,slot+1) || !builtin(read.b,Builtin.addN))
            return false;
        auto j = node(read.b);
        return j.a == range.a && literal(j.b,a.natural_(1)) ||
            j.b == range.a && literal(j.a,a.natural_(1));
    }

    private uint onState(uint id) {
        auto n = node(id);
        return n.op == BoundOp.guard && variable(inside(n.a,BoundOp.defined),0) ? n.b : id;
    }

    // At exit the entire row was consumed. An explicit empty check is
    // optional. No other suffix-dependent postcondition may be erased.
    private uint finish(uint id) {
        id = onState(id);
        auto n = node(id);
        if (n.op != BoundOp.conditional) return success(id);
        auto nz = node(n.a).a, arg = node(nz).a;
        if (!failure(n.c) || !primitive(n.a,Op.not_) ||
            !(builtin(nz,Builtin.nonzeroN) && length(arg,0) ||
              builtin(nz,Builtin.nonzeroZ) && builtin(arg,Builtin.castNZ) && length(node(arg).a,0))) return absent;
        return success(n.b);
    }

    /// Require the same in-bounds read in the comparison, domain
    /// predicate, mass check and selected branch. The current loop state
    /// is (i,t) at index 0 and the sampled row is at index 2.
    private bool cell(uint i, out uint read, out uint result, out uint lookup, out uint index) {
        auto bounds = node(i), test = node(bounds.a);
        if (bounds.op != BoundOp.conditional || !failure(bounds.c) ||
            !builtin(bounds.a,Builtin.ltN) || !variable(inside(test.b,BoundOp.first),2)) return false;
        index = test.a;
        auto realArg = node(index).a, ratio = node(realArg).a;
        if (!builtin(index,Builtin.floorN) || !builtin(realArg,Builtin.castQR) ||
            !builtin(ratio,Builtin.castZQ) || !register(node(ratio).a,0,0)) return false;
        read = bounds.b;
        uint source, continuation;
        while (checkedBind(read,source,continuation)) read = source;
        auto mask = node(read), domain = node(mask.a);
        lookup = inside(domain.a,BoundOp.domain);
        if (mask.op != BoundOp.guard || domain.op != BoundOp.member || domain.b != index ||
            node(lookup).op != BoundOp.get || !variable(inside(node(lookup).a,BoundOp.rest),2) ||
            !literal(node(lookup).b,a.natural_(0))) return false;
        auto checked = node(mask.b), nz = node(checked.a).a;
        auto mass = node(node(nz).a), ok = node(checked.c);
        if (checked.op != BoundOp.conditional || !failure(checked.b) ||
            !primitive(checked.a,Op.not_) || !primitive(nz,Op.nonzero) ||
            mass.op != BoundOp.guard || mass.a != mask.a || !realLiteral(mass.b,1) ||
            ok.op != BoundOp.guard || ok.a != mask.a) return false;

        result = ok.b;
        return true;
    }

    // Specialize only the current cell, indexed directly or through the
    // suffix. Other reads survive specialization and fail the locality check.
    private uint update(uint step, bool bit) {
        uint bounds = absent, read = absent, result, access, index;
        if (!split) {
            bounds = step;
            uint source, continuation;
            while (checkedBind(bounds,source,continuation)) bounds = source;
            if (!cell(bounds,read,result,access,index)) return absent;
        }
        uint fuel = 512;
        uint visit(uint i) {
            if (!fuel || i == absent) return absent;
            --fuel;
            if (split && covered(i,0))
                return b.scalar(b.context(b.at(i)),a.boolean(true)).id;
            if (i == bounds) i = node(bounds).b;
            if (i == read) i = result;
            auto n = node(i);
            auto t = b.at(i);
            if (n.op == BoundOp.apply && (split ? lookup(n.a,0) && literal(n.b,a.natural_(0)) :
                n.a == access && n.b == index))
                return b.scalar(b.context(t),a.boolean(bit)).id;
            if (n.op == BoundOp.distributionBind) {
                uint lhsId, rhsId;
                if (!checkedBind(i,lhsId,rhsId)) return absent;
                auto lhs = reduced(visit(lhsId));
                if (lhs == absent || success(lhs) == absent) return absent;
                return resume(rhsId,lhs);
            }
            if (n.op != BoundOp.conditional && n.op != BoundOp.primitive &&
                n.op != BoundOp.distributionDirac && n.op != BoundOp.guard && n.op != BoundOp.defined) return i;
            BoundTerm[] args;
            foreach (id; [n.a,n.b,n.c]) if (id != absent) {
                auto child = visit(id);
                if (child == absent) return absent;
                args ~= b.at(child);
            }
            return b.rebuild(t,b.context(t),args).id;
        }
        return reduced(visit(step));
    }

    // A decision depending on the current state can remain after the
    // input bit is fixed. Preserve that decision until state exploration.
    private uint outcome(uint i, ref uint fuel) {
        if (!fuel) return absent;
        --fuel;
        auto n = node(i);
        if (n.op != BoundOp.conditional) return success(i);
        auto yes = outcome(n.b,fuel), no = outcome(n.c,fuel);
        if (yes == absent || no == absent) return absent;
        return b.conditional(b.at(n.a),b.at(yes),b.at(no)).id;
    }

    private uint reduced(uint i) {
        if (i == absent) return absent;
        auto r = b.normalize(b.at(i),512,true);
        return r.exhausted ? absent : r.output.id;
    }

    // Evaluate a checked continuation with its two bound values in the
    // original loop context. No substitution crosses the fixed point.
    private uint resume(uint body, uint draw) {
        auto value = success(draw);
        if (value == absent) return absent;
        auto ctx = b.context(b.at(draw));
        BoundTerm[] env = [b.at(value),b.at(node(draw).a)];
        foreach (j; 0..b.depth(ctx)) env ~= b.variable(ctx,j);
        return reduced(b.substitute(b.at(body),ctx,env).id);
    }

    /// The update may inspect the counter but never the index, other row
    /// positions or a previous draw. The exit test sees the new value.
    private bool local(uint i, uint slot, bool counter) {
        uint fuel = 256;
        bool visit(uint id) {
            if (!fuel || id == absent) return false;
            --fuel;
            if (counter ? register(id,slot,1) : variable(id,slot)) return true;
            auto n = node(id);
            switch (n.op) {
            case BoundOp.scalar:
                Number value;
                return b.literalNumber(a.at(n.data),value) || a.view(a.at(n.data)).op == Op.boolLit;
            case BoundOp.primitive, BoundOp.conditional, BoundOp.guard, BoundOp.distributionDirac:
                foreach (child; [n.a,n.b,n.c])
                    if (child != absent && !visit(child)) return false;
                return true;
            default:
                return false;
            }
        }
        return visit(i);
    }

    private uint specialize(uint i, uint slot, BoundTerm value) {
        auto t = b.at(i), ctx = b.context(t);
        BoundTerm[] env;
        foreach (j; 0 .. b.depth(ctx)) {
            auto ty = b.type(b.variable(ctx,j));
            if (j == slot && ty != b.type(value)) return absent;
            env ~= j == slot ? value : b.bottom(b.empty(),ty);
        }
        auto result = b.normalize(b.substitute(t,b.empty(),env),512,true);
        return result.exhausted ? absent : result.output.id;
    }

    private bool decode(uint i, out Term value) {
        if (i == absent || node(i).op != BoundOp.scalar) return false;
        auto t = a.at(node(i).data);
        if (a.sort(t) != counterSort) return false;
        if (counterSort == Sort.boolean) {
            if (a.view(t).op != Op.boolLit) return false;
            value = t;
        } else {
            Number n;
            if (!b.literalNumber(t,n)) return false;
            value = a.number(n,counterSort);
        }
        return true;
    }

    private struct Scan {
        uint[2] branches;
        uint finish, test = uint.max, early;
        bool invert;
    }

    private bool evaluate(uint i, BoundTerm value, out bool result) {
        auto answer = specialize(i,0,value);
        result = boolean(answer,true);
        return result || boolean(answer,false);
    }

    /// Close the reachable set under both inputs, using qsym's existing
    /// ground simplifier. In particular a partially defined update cannot
    /// silently count as a transition, even on a zero-probability edge.
    private bool explore(Term start, Scan row) {
        import std.algorithm : countUntil;
        if (!local(row.finish,0,true) || !local(row.branches[0],0,true) ||
            !local(row.branches[1],0,true)) return false;
        if (row.test != absent && (!local(row.test,0,false) || !local(row.early,0,false))) return false;
        // Bound the search even for counters with an infinite orbit.
        enum stateLimit = 128;
        State[] pending = [State(start)];
        uint[][] transitions;
        bool[] accepting;
        auto ctx = b.empty();
        for (uint j; j < pending.length; ++j) {
            auto state = pending[j];
            if (state.stopped) {
                accepting ~= state.value == a.boolean(true);
                transitions ~= [j,j];
                continue;
            }
            // The first field cannot be inspected by a local update or exit.
            auto index = b.scalar(ctx,a.integer(0)), value = b.scalar(ctx,state.value);
            auto pair = b.tuple(ctx,[index,value]);
            if (split) {
                auto nat = b.scalarType(Sort.natural);
                auto empty = b.tuple(ctx,[b.scalar(ctx,a.natural_(0)),
                    b.lambda(b.bottom(b.push(ctx,nat),b.scalarType(Sort.boolean)))]);
                pair = b.tuple(ctx,suffixLast ? [index,value,empty] : [index,empty,value]);
            }
            bool accept;
            if (!evaluate(row.finish,pair,accept)) return false;
            accepting ~= accept;
            uint[] edges;
            foreach (branch; row.branches) {
                auto next = specialize(branch,0,pair);
                State dest;
                if (!decode(next,dest.value)) return false;
                if (row.test != absent) {
                    bool selected;
                    if (!evaluate(row.test,b.at(next),selected)) return false;
                    if (selected != row.invert) {
                        bool result;
                        if (!evaluate(row.early,b.at(next),result)) return false;
                        dest = State(a.boolean(result),true);
                    }
                }
                auto found = pending.countUntil(dest);
                if (found == -1) {
                    if (pending.length >= stateLimit) return false;
                    found = pending.length;
                    pending ~= dest;
                }
                edges ~= cast(uint)found;
            }
            transitions ~= edges;
        }
        machine = Automaton(transitions,accepting);
        states = pending;
        return true;
    }

    private uint payload(uint i, uint depth) {
        auto call = node(i);
        uint index, value;
        if (call.op != BoundOp.apply || !variable(call.a,depth+1)) return absent;
        if (split) {
            auto state = node(onStep(call.b,depth));
            uint x, y;
            if (state.op != BoundOp.pair || !pair(state.b,x,y)) return absent;
            auto rest = suffixLast ? y : x;
            if (!tail(rest,depth)) return absent;
            // Only the proof of the original callback needs to know
            // whether the tail is still guarded by the head projection.
            packed = node(rest).op == BoundOp.guard;
            index = state.a;
            value = suffixLast ? x : y;
        } else if (!fields(call.b,index,value)) return absent;
        if (!builtin(index,Builtin.addZ) || !register(node(index).a,depth,0) ||
            !literal(node(index).b,a.integer(1))) return absent;
        return value;
    }

    private bool bounds(uint i, Term count, bool staged) {
        auto test = node(i);
        if (!register(test.a,0,0)) return false;
        if (builtin(i,Builtin.ltZ)) {
            if (literal(test.b,a.call(Builtin.castNZ,[count]))) return true;
            // Projection of the length from (n,xs) retains defined(xs).
            auto n = node(node(test.b).a);
            return staged && builtin(test.b,Builtin.castNZ) && n.op == BoundOp.guard &&
                variable(inside(n.a,BoundOp.defined),4) && literal(n.b,count);
        }
        if (!builtin(i,Builtin.leZ) || !a.isNumber(count)) return false;
        auto n = a.number(count).re;
        return n.small && literal(test.b,a.integer(n.integer - 1));
    }

    // A skip-free walk has an unbounded reachable set. Check its transition
    // algebraically before exploring a finite table. Translate heights
    // by the first allowed level, so hitting -1 is absorbing.
    private bool walk(Term start, Scan row) {
        if (counterSort != Sort.integer || row.invert || !boolean(row.early,false) ||
            !builtin(row.test,Builtin.leZ) || !variable(node(row.test).a,0)) return false;
        Term threshold;
        if (!decode(node(row.test).b,threshold)) return false;
        auto bottom = a.number(threshold).re, h = a.number(start).re;
        if (!bottom.small || bottom.integer == long.max || !h.small) return false;
        barrier = bottom.integer + 1;
        bool height(long level, out uint distance) {
            if (level < barrier || cast(ulong)level - cast(ulong)barrier > uint.max) return false;
            distance = cast(uint)(level - barrier);
            return true;
        }
        if (!height(h.integer,initialHeight)) return false;
        bool state(uint id) { return register(id,0,1); }
        foreach (bit, branch; row.branches) {
            Walk.Form step;
            if (!readForm(branch,Sort.integer,&state,step) || !step.m.one) return false;
            if (!bit) flipped = step.c.one;
            if (step.c.integer != ((bit != 0) != flipped ? 1 : -1)) return false;
        }
        if (boolean(row.finish,true)) {
            survive = true;
            return !initialHeight;
        }
        if (!primitive(row.finish,Op.not_) || !builtin(node(row.finish).a,Builtin.nonzeroZ))
            return false;
        // Equality is represented as a zero test of the difference.
        // Either operand may contain the register. Only exact integer
        // roots within the allowed interval are terminal states.
        Walk.Form finish;
        if (!readForm(node(node(row.finish).a).a,Sort.integer,&state,finish) || finish.m.zero)
            return false;
        auto level = -finish.c / finish.m;
        return level.small && height(level.integer,finalHeight);
    }

    // Read the shape of the checked subscript separately from solving
    // the walk. The walk verifies the two increments and the barrier.
    private bool indexedMove(uint step, uint next, uint finish) {
        uint choice, bit, lookup, position, source, result;
        if (!cell(step,choice,bit,lookup,position) ||
            !checkedBind(node(step).b,source,result) || choice != source) return false;
        auto add = success(result);
        if (!builtin(add,Builtin.addZ) || !register(node(add).a,2,1) || !variable(node(add).b,0)) return false;
        auto test = node(bit), take = node(test.a);
        if (test.op != BoundOp.conditional || take.op != BoundOp.apply || take.a != lookup ||
            take.b != position || !literal(success(test.b),a.call(Builtin.castNZ,[a.natural_(1)])) ||
            !literal(success(test.c),a.integer(-1))) return false;
        if (!primitive(finish,Op.not_) || !builtin(node(finish).a,Builtin.nonzeroZ)) return false;
        auto diff = node(node(finish).a).a;
        return builtin(diff,Builtin.addZ) && register(node(diff).a,0,1) && node(node(diff).b).op == BoundOp.scalar &&
            node(next).op == BoundOp.conditional && builtin(node(next).a,Builtin.leZ);
    }

    // In an indexed scan the bounds and domain tests enclose either
    // the complete update, or just the contribution of the current bit.
    // Retain this evidence separately from the affine recurrence.
    private Indexed indexedStep(uint step) {
        uint bounds, copy, read, result, access, index;
        bool bound = checkedBind(step,bounds,copy);
        if (bound && !variable(success(copy),0)) return Indexed.none;
        if (!bound) bounds = step;
        if (!cell(bounds,read,result,access,index)) return Indexed.none;
        uint inner, next;
        if (bound) {
            if (!checkedBind(node(bounds).b,inner,next) || inner != read) return Indexed.none;
        } else if (node(bounds).b != read) return Indexed.none;
        auto add = success(bound ? next : result);
        if (!builtin(add,Builtin.addN)) return Indexed.none;
        auto scale = node(add).a, depth = bound ? 2u : 0u;
        uint m = 1, b;
        if (builtin(scale,Builtin.mulN)) {
            if (!natural(node(scale).a,m) || m == 1) return Indexed.none;
            scale = node(scale).b;
        }
        if (!register(scale,depth,1) || (bound && !variable(node(add).b,0))) return Indexed.none;
        auto mask = bound ? success(result) : node(add).b;
        if (!primitive(mask,Op.mask) || !natural(node(mask).b,b)) return Indexed.none;
        auto arg = node(node(mask).a);
        if (arg.op != BoundOp.apply || arg.a != access || arg.b != index) return Indexed.none;
        return bound ? Indexed.bound : Indexed.direct;
    }

    bool read(uint i, Term count) {
        indexed = Indexed.none;
        machine = Automaton.init;
        path = flipped = survive = unreachable = packed = false;
        initialHeight = finalHeight = jump = 0;
        barrier = 0;
        if (count == Term.init || a.sort(count) != Sort.natural) return false;
        auto app = node(i);
        uint index, initial, state, body;
        bool staged = stagedConsumer = app.op == BoundOp.distributionBind;
        if (staged) {
            import qsym.simplify : simplify;
            Term stages;
            if (!iterator(i,state,body,stages)) return false;
            auto fuel = simplify(a,a.call(Builtin.addN,[count,a.natural_(1)]));
            if (fuel.exhausted || fuel.output != stages) return false;
            // The outer fixed point keeps the callback suspended. Reduce
            // just one open step, with the recursive continuation abstract.
            callback = body;
            body = reduced(body);
            // Projecting the row length may float defined(xs) around
            // the step. The checked row is bound in slot four.
            auto outer = node(body);
            if (outer.op == BoundOp.guard && variable(inside(outer.a,BoundOp.defined),4))
                body = outer.b;
        } else {
            if (app.op != BoundOp.apply) return false;
            state = app.b;
            body = inside(inside(inside(app.a,BoundOp.distributionKernel),BoundOp.lambda),BoundOp.lambda);
        }
        auto init = node(state);
        split = init.op == BoundOp.pair && node(init.b).op == BoundOp.pair;
        if (split) {
            uint x, y;
            if (!pair(init.b,x,y)) return false;
            suffixLast = variable(y,staged ? 1 : 0);
            if (!suffixLast && !variable(x,staged ? 1 : 0)) return false;
            index = init.a;
            initial = suffixLast ? x : y;
        } else if (staged || !fields(state,index,initial)) return false;
        Term start;
        if (node(initial).op != BoundOp.scalar || !literal(index,a.call(Builtin.castNZ,[a.natural_(0)]))) return false;
        counterSort = a.sort(a.at(node(initial).data));
        if (counterSort != Sort.natural && counterSort != Sort.boolean && counterSort != Sort.integer) return false;
        if (!decode(initial,start)) return false;
        auto loop = node(body);
        if (loop.op != BoundOp.conditional || !bounds(loop.a,count,staged)) return false;
        Scan row;
        row.finish = split ? finish(loop.c) : success(loop.c);
        if (row.finish == absent) return false;
        uint active = loop.b;
        if (split) {
            // Reassignment can keep the domain checks around the whole
            // continuation. Follow only a branch forced for both heads.
            while (true) {
                auto n = node(active);
                if (n.op != BoundOp.guard && n.op != BoundOp.conditional) break;
                auto test = update(n.a,false);
                if (test == absent || test != update(n.a,true)) break;
                if (boolean(test,true)) active = n.b;
                else if (n.op == BoundOp.conditional && boolean(test,false)) active = n.c;
                else break;
            }
        }
        uint step, after;
        if (checkedBind(active,step,after)) {
            // A let-bound element and an inline subscript differ in where
            // the bind occurs. Evaluate the same transition once per bit.
            uint nested, rest;
            bool bound = checkedBind(after,nested,rest);
            uint depth = bound ? 4 : 2;
            auto tail = bound ? rest : after;
            auto value = payload(tail,depth);
            if (!bound && !split && builtin(loop.a,Builtin.ltZ) && variable(value,0)) indexed = indexedStep(step);
            if (value == absent) {
                indexedPath = !bound && !split && counterSort == Sort.integer && !staged &&
                    builtin(loop.a,Builtin.ltZ) && literal(initial,a.call(Builtin.castNZ,[a.natural_(0)])) &&
                    indexedMove(step,tail,row.finish);
                auto exit = node(tail);
                if (exit.op != BoundOp.conditional) return false;
                row.invert = variable(payload(exit.b,depth),0);
                if (!row.invert && !variable(payload(exit.c,depth),0)) return false;
                row.early = success(row.invert ? exit.c : exit.b);
                row.test = exit.a;
            }
            foreach (bit, ref branch; row.branches) {
                auto draw = update(step,bit != 0);
                if (draw == absent) return false;
                if (bound) {
                    if (value != absent && !variable(value,0)) return false;
                    draw = resume(nested,draw);
                    if (draw == absent) return false;
                }
                uint fuel = 512;
                branch = value == absent || variable(value,0) ? outcome(draw,fuel) : resume(value,draw);
                if (branch == absent) return false;
            }
        } else {
            // A pure head update may have no bind left.
            if (!split) return false;
            auto value = payload(active,0);
            if (value == absent) return false;
            foreach (bit, ref branch; row.branches) {
                branch = update(value,bit != 0);
                if (branch == absent) return false;
            }
        }
        bool counter(uint id) { return register(id,0,1); }
        if (row.test == absent && counterSort == Sort.natural && register(row.finish,0,1))
            return natural(initial,seed) && w.affine(row.branches,false,multiplier,offset,jump,flipped,&counter);
        if (row.test != absent && walk(start,row)) {
            if (!survive && a.isNumber(count)) {
                // A skip-free walk reaches the endpoint only after the
                // mandatory displacement and a whole number of step pairs.
                auto displacement = initialHeight > finalHeight ?
                    initialHeight-finalHeight : finalHeight-initialHeight;
                auto steps = a.number(count).re.numerator;
                unreachable = steps < displacement || (steps-displacement)%2 != 0;
            }
            return path = true;
        }
        return explore(start,row);
    }

    private BooleanEvent pathLaw(string n, string N, bool symbolic, Rational p) {
        auto q = Rational(1)-p, down = flipped ? p : q, up = flipped ? q : p;
        bool fair = q == p;
        if (survive && !fair) return BooleanEvent.init;
        auto k = finalHeight, i = initialHeight;
        auto exp = text("divN(",n,",2)");
        import std.algorithm : all;
        import std.uni : isAlphaNum;
        auto fairDen = n.all!(c => isAlphaNum(c) || c == '_') ? "2^" ~ n : text("2^(",n,")");
        auto args = text(" ",N," (",q,") (",p,") ",i);
        auto law = "Distribution.Ballot.";
        auto weights = text(" (",down,") (",up,")");
        BooleanEvent e;
        e.symbolic = symbolic;
        auto suffix = flipped ? "_flip" : "";
        auto shift = barrier ? text(" (",barrier,")") : "";
        if (barrier) suffix ~= "_at";
        if (survive) {
            e.expression(text("choose(",n,",",exp,")/",fairDen),law ~ "survive " ~ N);
            e.proof = "qsym_path_survive" ~ suffix ~ args ~ shift;
        } else {
            if (unreachable) {
                // The guard in Ballot.probability reduces by conversion.
                // Retain its complementary weight for the law theorem.
                e.exact(Rational(0));
                e.leanMiss = "1 - 0";
            } else if (!i && !k) {
                auto num = text("[2·",exp,"=",n,"]·choose(",n,",",exp,")");
                auto value = fair ? text(num,"/((",exp,"+1)·",fairDen,")") :
                    text(num,"/(",exp,"+1)·(",down*up,")^",exp);
                e.expression(value,law ~ "balanced " ~ N ~ weights);
            } else {
                auto larger = i > k ? i : k, smaller = i > k ? k : i;
                auto excess = larger-smaller;
                // A total floor quotient even outside the reachable band.
                auto fewer = excess ? text("floorN((",n,"-",excess,")/2)") : exp;
                auto more = excess ? text("divN(",n,"+",excess,",2)") : exp;
                auto rise = i > k ? fewer : more, fall = i > k ? more : fewer;
                auto total = text(n,"+",cast(ulong)i+k);
                auto reflected = text("divN(",total,",2)+1");
                auto band = excess ? text(excess,"≤",n,"∧") : "";
                auto value = text("[",band,"2·divN(",total,",2)=",total,"]·(choose(",n,",",more,
                    ")-choose(",n,",",reflected,"))");
                value ~= fair ? "/" ~ fairDen : text("·(",down,")^",fall,"·(",up,")^",rise);
                e.expression(value,text(law,"probability ",N," ",i," ",k,weights));
            }
            e.proof = text("qsym_path_scan",suffix,args," ",k,shift);
        }
        return e;
    }

    // Preserve the open callback for the term printer. Normalizing before
    // extraction can erase let bindings, commute additions and cancel
    // nonzero factors in the exit test. These details matter for conversion
    // against the original program but never for solving its transition.
    private uint callback = uint.max;

    // Bindings of the head and tail can be followed by further
    // destructuring. Track their actual depth when reading a register.
    private uint stepExpression(out uint depth) {
        auto active = node(node(callback).b).b;
        while (node(active).op == BoundOp.apply) {
            active = inside(node(active).a,BoundOp.lambda);
            ++depth;
        }
        return depth < 2 ? absent : active;
    }

    private string pathCertificate(string N, string draw) {
        if (!path || survive || barrier || initialHeight || unreachable || flipped) return null;
        uint delta, next, before, result, depth;
        if (!checkedBind(stepExpression(depth),delta,next)) return null;
        bool reversed = checkedBind(delta,before,result) && variable(success(result),0);
        auto finish = node(inside(node(node(callback).c).a,BoundOp.lambda));
        if (finish.op != BoundOp.conditional) return null;
        auto term = node(finish.b);
        enum ns = "Distribution.Automaton.";
        if (!finalHeight && term.op == BoundOp.distributionDirac)
            return text("(",ns,"zeroLaw ",N," ",reversed," ",draw,")");
        if (term.op != BoundOp.apply || !finalHeight) return null;
        // Keep the coefficients before normalizing the zero test.
        auto tested = success(inside(term.a,BoundOp.lambda));
        if (!primitive(tested,Op.not_) || !builtin(node(tested).a,Builtin.nonzeroZ)) return null;
        auto add = node(node(tested).a).a;
        Term m, c;
        if (!builtin(term.b,Builtin.mulZ) || !decode(node(term.b).a,m) ||
            !builtin(add,Builtin.addZ) || !variable(node(add).a,0) || !decode(node(add).b,c))
            return null;
        auto slope = a.number(m).re, offset = a.number(c).re;
        if (slope.zero || !(slope*Rational(finalHeight)+offset).zero) return null;
        return text("(",ns,"scaledLaw ",N," ",reversed," ",finalHeight," (",slope,") (",offset,") ",
            "(of_decide_eq_true rfl) (of_decide_eq_true rfl) ",draw,")");
    }

    private string streakCertificate(string N, Rational p, bool symbolic) {
        if (counterSort != Sort.natural || states.length == 0 || source == Draw.other ||
            !stagedConsumer || !split || suffixLast) return null;
        uint choices, after, threshold, increment, reset, depth;
        if (!checkedBind(stepExpression(depth),choices,after)) return null;
        auto select = node(choices), add = node(select.b), test = node(after);
        if (select.op != BoundOp.conditional || add.op != BoundOp.apply ||
            !variable(success(inside(add.a,BoundOp.lambda)),0) ||
            !builtin(add.b,Builtin.addN) || !register(node(add.b).a,depth,1) ||
            !natural(node(add.b).b,increment) || !natural(success(select.c),reset) ||
            test.op != BoundOp.apply || !builtin(test.b,Builtin.leN) ||
            !natural(node(test.b).a,threshold) || !variable(node(test.b).b,0)) return null;
        auto c = machineCertificate(machine,p,N,"",false,!symbolic);
        string[] values;
        foreach (s; states) {
            if (s.stopped != (s.value == a.boolean(true))) return null;
            values ~= a.number(s.stopped ? states[0].value : s.value).re.toString;
        }
        auto q = Rational(1)-p;
        enum ns = "Distribution.Automaton.";
        enum rows = "Distribution.IndependentProduct.";
        enum decide = "(of_decide_eq_true rfl)";
        auto draw = text("(",rows,source == Draw.append ? "drawAppend " : "StagedRow.draw ",
            N," (",q,") (",p,")",source == Draw.append ? "" : " " ~ decide,")");
        auto ratio = text("(",ns,"ratioDraw ",p.denominator-p.numerator," ",p.numerator," ",p.denominator,
            " ",draw," ",decide," ",decide,")");
        import std.string : replace;
        return text("(",c.definitions.replace("\n  ","; "),ns,"streakLaw ",N," ",values[0]," ",
            threshold," ",increment," ",reset," step accept ![",values.join(", "),"] 0 rfl rfl ",
            decide," ",decide," ",ratio," ",c.sum," (",c.term,"))");
    }

    auto observed(BooleanEvent observation, string axis, string N, Rational p, bool normalize, bool mean) {
        auto result = mean && normalize ? observation.expectation(axis) : observation.report(axis,normalize);
        auto draw = fairDraw(N,p);
        if (!normalize) return result;
        auto law = path ? (draw.length ? pathCertificate(N,draw) : null) :
            streakCertificate(N,p,observation.symbolic);
        if (path && indexedPath && !survive && !flipped && !unreachable && initialHeight &&
            source == Draw.staged && (p+p).one) {
            enum ns = "Distribution.Automaton.";
            law = text("(",ns,"Indexed.pathLaw ",N," ",initialHeight," ",finalHeight,
                " (",barrier,") (",cast(long)initialHeight-finalHeight,") rfl rfl (",ns,"stagedFair ",N,"))");
        }
        if (!law.length) return result;
        import qsym.report : ObservedTerms;
        auto terms = new ObservedTerms;
        terms.program = true;
        terms.law = law ~ ".1";
        terms.failure = law ~ ".2.2";
        if (mean) terms.mean = "(Distribution.Automaton.projectedMean " ~ law ~ ")";
        result.leanError = "0";
        result.relation = "Normalized";
        result.tactic = result.meanTactic = null;
        result.terms = terms;
        return result;
    }

    private string fairDraw(string N, Rational p) {
        if (!(p+p).one || !stagedConsumer || !split || suffixLast) return null;
        if (source == Draw.append) return text("(Distribution.IndependentProduct.appendFair ",N,")");
        if (source == Draw.staged) return text("(Distribution.Automaton.stagedFair ",N,")");
        return null;
    }

    private auto indexedDistribution(string axis, string n, string N, Rational p) {
        import qsym.randomwalk : binaryLaw, WalkSource;
        import qsym.report : ObservedTerms;
        enum ns = "Distribution.Automaton.Indexed.";
        enum walk = "Distribution.BinaryWalk.";
        bool fair = (p+p).one;
        auto a = (Rational(1)-p).numerator, c = p.numerator, d = p.denominator;
        string castR(string x) { return text("((",x," : ℕ) : ℝ)"); }
        auto bias = fair ? "(1/2)" : text("(",castR(text(c)),"/",castR(text(d)),")");
        auto draw = fair ? text("(",ns,"fair ",N,")") :
            text("(",ns,"fractions ",N," ",a," ",c," ",d," (of_decide_eq_true rfl))");
        auto m = multiplier;
        auto report = binaryLaw(axis,n,N,p,m,seed,jump,WalkSource.row,null,bias);
        auto step = text("(",ns,indexed == Indexed.direct ? "inlineUpdate " : "boundUpdate ",m," ",jump,")");
        auto args = text(seed," ",m <= 2 ? "" : text(m," "),jump," ");
        auto kind = m == 1 ? "count" : m == 2 ? "bits" : "digits";
        auto weights = text("(",walk,kind,fair ? "_half " : " ",args,fair ? "" : bias ~ " ",N,")");
        auto law = text("(",ns,"law ",N," ",seed," ",m," ",jump," ",bias," ",draw," ",step," ",weights,")");
        auto mean = m == 1 ? text("(",walk,"mean_one ",seed," ",jump," ",bias," ",N,")") :
            text("(",walk,"mean_geometric ",seed," ",m," ",jump," ",bias," ",N," (of_decide_eq_true rfl))");
        auto terms = new ObservedTerms;
        terms.program = true;
        terms.mean = text("(",ns,"mean ",weights," ",law," ",mean,")");
        if (m == 1 && fair) law = text("(",walk,"markedChoose ",law,")");
        terms.law = law ~ ".1";
        terms.failure = law ~ ".2.2";
        auto initial = castR(text(seed)), increment = castR(text(jump)), radix = castR(text(m));
        report.leanMean = m == 1 ? text(initial,"+",increment,"*",bias,"*",castR(N)) :
            text(initial,"*",radix,"^",N,"+",increment,"*",bias,"*((",radix,"^",N,"-1)/(",radix,"-1))");
        report.relation = "Normalized";
        report.tactic = report.meanTactic = null;
        report.terms = terms;
        return report;
    }

    auto distribution(string axis, string n, string N, Rational p, bool normalize) {
        if (normalize && source == Draw.staged && indexed != Indexed.none && !flipped &&
            !offset && p > Rational(0) && p < Rational(1)) return indexedDistribution(axis,n,N,p);
        import qsym.randomwalk : binaryLaw, WalkSource;
        auto report = binaryLaw(axis,n,N,flipped ? Rational(1)-p : p,multiplier,seed,jump,
            normalize ? WalkSource.row : WalkSource.rowRaw,null,null,offset,flipped);
        // The stride comes from the same pair of affine updates for each
        // encoding. Distinguish when the contribution is checked and which
        // side of the state contains the unread suffix.
        if (normalize && split && multiplier == 1 && !flipped && (p+p).one && source != Draw.other) {
            enum ns = "Distribution.Automaton.Stride.";
            string reads;
            bool strict = !stagedConsumer || builtin(node(callback).a,Builtin.ltZ);
            if (strict && stagedConsumer && suffixLast && offset)
                reads = text("(",ns,"drift ",N," ",seed," ",offset," ",jump,")");
            else if (strict && !suffixLast && !offset && jump > 1) {
                if (stagedConsumer)
                    reads = text("(",ns,"accumulate ",N," ",seed," ",jump,")");
                else if (jump == 2)
                    reads = text("(",ns,packed ? "sharedLaw true " : "twice ",N," ",seed,")");
            }
            if (reads.length) {
                import qsym.report : ObservedTerms;
                auto producer = source == Draw.staged ? "Distribution.Automaton.stagedFair " :
                    "Distribution.IndependentProduct.appendFair ";
                auto law = text("(",ns,"law (",producer,N,") ",reads,")");
                auto terms = new ObservedTerms;
                terms.program = true;
                terms.law = law ~ ".1";
                terms.failure = law ~ ".2.2";
                terms.mean = text("(",ns,"mean ",N," ",seed," ",offset," ",jump," ",law,")");
                report.leanMean = text("((",seed," : ℕ) : ℝ) + (((",offset," : ℕ) : ℝ) + ((",
                    jump," : ℕ) : ℝ)*(1/2))*((",N," : ℕ) : ℝ)");
                report.relation = "Normalized";
                report.tactic = report.meanTactic = null;
                report.terms = terms;
                return report;
            }
        }
        auto draw = fairDraw(N,p);
        if (normalize && draw.length && multiplier == 1 && !offset && jump == 1 && !flipped) {
            import qsym.report : ObservedTerms;
            enum ns = "Distribution.Automaton.";
            auto name = builtin(node(callback).a,Builtin.leZ) ? "literalCountLaw " : "countLaw ";
            auto law = text("(",ns,name,N," ",seed," ",draw,")");
            auto terms = new ObservedTerms;
            terms.program = true;
            terms.law = law ~ ".1";
            terms.failure = law ~ ".2.2";
            terms.mean = text("(",ns,"countMean ",N," ",seed," ",law,")");
            report.leanMean = text("((",seed," : ℕ) : ℝ) + 1*(1/2)*",N);
            report.relation = "Normalized";
            report.tactic = report.meanTactic = null;
            report.terms = terms;
        }
        return report;
    }

    BooleanEvent event(string n, string N, bool symbolic, Rational p, bool joined = false, bool mean = false) {
        if (path) return pathLaw(n,N,symbolic,p);
        auto weights = machineLaw(machine,[Rational(1)-p,p]);
        auto c = machineCertificate(machine,p,symbolic ? N : n,"",false,!symbolic);
        BooleanEvent e;
        e.symbolic = symbolic;
        auto steps = symbolic ? 0UL : n.to!ulong;
        if (!symbolic && exactMachineLength(machine.next.length,p,steps))
            e.exact(weights.probability(steps));
        else e.expression(weights.formula(n),c.value);
        e.leanHit = c.value;
        e.leanMiss = c.miss;
        string[] values, flags;
        foreach (s; states) {
            auto value = s.stopped ? states[0].value : s.value;
            values ~= counterSort == Sort.boolean ? (value == a.boolean(true)).to!string : a.number(value).re.toString;
            flags ~= s.stopped.to!string;
        }
        auto verify = counterSort == Sort.integer ? "qsym_verify_scan_int" : "qsym_verify_scan_with";
        e.proof = c.proof ~ text("\n  let stop : Fin ",states.length," → Bool := ![",flags.join(", "),"]") ~
            (mean ? "\n  apply Distribution.Automaton.report_marked result " ~ c.sum ~ "\n  " :
                    "\n  apply Distribution.Automaton.report_raw result\n  ") ~
            (joined ? "qsym_rows_steps " : "qsym_sampled_row ") ~ N ~ " " ~ c.q ~ " " ~ c.p ~ " " ~ c.event ~
            text("\n  ",verify," step accept stop (0 : Fin ",states.length,") ![",values.join(", "),"]");
        return e;
    }
}

@system unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    import std.string : replace;
    auto session = Session.open(), a = session.arena;
    enum access = "(get(xs,1))(floorN(get(s,0)))";
    enum read = "(if floorN(get(s,0))<get(xs,0) then δ(δ(" ~ access ~ ")) else δ(zeroD(𝔹)))";
    enum advance = "k(((get(s,0)+1),v))";
    string loop(string ty, string yes, string no, string next, string done, string result = "𝔹") {
        auto state = "(ℤ×" ~ ty ~ ")";
        auto step = "bindD(" ~ read ~ ",λ(d:Distribution(𝔹)).if massD(d)=0 then δ(zeroD(" ~ ty ~ ")) else " ~
            "bindD(d,λ(b:𝔹).if b then δ(δ(" ~ yes ~ ")) else δ(δ(" ~ no ~ "))))";
        auto initial = ty == "𝔹" ? "false" : "(0:" ~ ty ~ ")";
        return "λ(xs:(ℕ×(ℕ→𝔹))).(μ₀(k:(" ~ state ~ "→Distribution(Distribution(" ~ result ~ ")))).λ(s:" ~ state ~ ")." ~
            "if get(s,0)<n then bindD(" ~ step ~ ",λ(h:Distribution(" ~ ty ~ ")).if massD(h)=0 then δ(zeroD(" ~ result ~ ")) else " ~
            "bindD(h,λ(v:" ~ ty ~ ")." ~ next ~ ")) else δ(δ(" ~ done ~ ")))((((0:ℕ):ℤ)," ~ initial ~ "))";
    }
    RunScan scan;
    bool matches(string source, long size = -1) {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        syntax.declare("n:ℕ");
        auto r = syntax.run(a,source);
        scan = RunScan(Walk(a,r.bindings));
        auto count = size < 0 ? a.variable(Sort.natural,0) : a.natural_(size);
        return scan.read(scan.inside(r.reduction.output.id,BoundOp.lambda),count);
    }
    enum stop = "if v≥(3:ℕ) then δ(δ(true)) else " ~ advance;
    auto kernel = loop("ℕ","get(s,1)+(1:ℕ)","(0:ℕ)",stop,"false");
    assert(matches(kernel));
    assert(scan.machine.next == [[0u,1],[0u,2],[0u,3],[3u,3]]);
    assert(scan.machine.accepting == [false,false,false,true]);
    assert(matches(loop("ℕ","get(s,1)+(1:ℕ)","get(s,1)",stop,"false")));
    assert(scan.machine.next == [[0u,1],[1u,2],[2u,3],[3u,3]]);
    assert(matches(kernel.replace("<n","≤4"),5));
    auto law = scan.event("5","5",false,Rational(1)/Rational(3));
    assert(law.concrete && law.probability == Rational(7)/Rational(81));
    assert(!matches(kernel.replace("<n","≤5"),5));
    assert(!matches(kernel.replace(access,"(get(xs,1))((0:ℕ))")));
    assert(!matches(kernel.replace("get(s,0)+1","get(s,0)+2")));
    assert(!matches(kernel.replace("<n","<n+1")));
    assert(!matches(kernel.replace("get(s,1)+(1:ℕ)","get(s,1) sub (1:ℕ)")));
    assert(!matches(kernel.replace("get(s,1)+(1:ℕ)","floorN(get(s,0))")));

    assert(matches(loop("𝔹","¬get(s,1)","get(s,1)",advance,"get(s,1)")));
    assert(scan.machine.next == [[0u,1],[1u,0]] && scan.machine.accepting == [false,true]);
    // A homogeneous integer pair has vector projections and this loop
    // tests the final state, with no early exit or absorbing state.
    assert(matches(loop("ℤ","-1-get(s,1)","get(s,1)",advance,"get(s,1)= -1")));
    assert(scan.machine.next == [[0u,1],[1u,0]] && scan.machine.accepting == [false,true]);

    enum kill = "if v<(0:ℤ) then δ(δ(false)) else " ~ advance;
    auto bridge = loop("ℤ","get(s,1)+(1:ℤ)","get(s,1)-(1:ℤ)",kill,"get(s,1)=(0:ℤ)");
    assert(matches(bridge) && scan.path && !scan.flipped);
    auto reversed = loop("ℤ","(1:ℤ)+get(s,1)","(-1:ℤ)+get(s,1)",kill,"(0:ℤ)=get(s,1)");
    assert(matches(reversed) && scan.path && !scan.flipped && !scan.finalHeight);
    assert(matches(reversed.replace("(0:ℤ)=get(s,1)","(6:ℤ)=(2:ℤ)*get(s,1)")) &&
        scan.path && scan.finalHeight == 3);
    assert(!matches(reversed.replace("(0:ℤ)=get(s,1)","(5:ℤ)=(2:ℤ)*get(s,1)")));
    assert(!matches(reversed.replace("(1:ℤ)+get(s,1)","(1:ℤ)+get(s,1)*get(s,1)")));
    assert(matches(bridge.replace("v<(0:ℤ)","v<(-2:ℤ)")) && scan.path &&
        scan.initialHeight == 2 && scan.finalHeight == 2);
    auto fixedBridge = bridge.replace("get(s,0)<n","get(s,0)<(3:ℤ)");
    assert(matches(fixedBridge,3) && scan.unreachable);
    assert(matches(fixedBridge.replace("get(s,1)=(0:ℤ)","get(s,1)=(1:ℤ)"),3) && !scan.unreachable);
    assert(matches(fixedBridge.replace("get(s,1)=(0:ℤ)","get(s,1)=(5:ℤ)"),3) && scan.unreachable);
    assert(!matches(bridge.replace("get(s,1)+(1:ℤ)","get(s,1)+(2:ℤ)")));
    assert(!matches(bridge.replace("get(s,0)+1","get(s,0)+2")));
    assert(!matches(bridge.replace(access,"(get(xs,1))((0:ℕ))")));

    auto tally = loop("ℕ","get(s,1)+(1:ℕ)","get(s,1)",advance,"get(s,1)","ℕ");
    assert(matches(tally) && scan.numeric && scan.multiplier == 1 && scan.jump == 1);
    assert(!matches(tally.replace("get(s,1)+(1:ℕ)","(2:ℕ)*get(s,1)+(1:ℕ)")));
    assert(!matches(tally.replace("get(s,1)+(1:ℕ)","get(s,1)*get(s,1)+(1:ℕ)")));
    assert(!matches(tally.replace("get(s,1)+(1:ℕ)","floorN(get(s,0))")));
    assert(!matches(tally.replace(access,"(get(xs,1))((1:ℕ))")));
    assert(!matches(tally.replace("get(s,0)+1","get(s,0)+2")));

    // A row-consuming state carries the unread suffix. The successor
    // must advance both the traversal index and the partial lookup.
    enum rowType = "(ℕ×(ℕ→𝔹))";
    enum triple = "(ℤ×" ~ rowType ~ "×ℕ)";
    enum length = "get(get(s,1),0)";
    enum at = "(get(get(s,1),1))";
    enum remaining = "(" ~ length ~ " sub 1)";
    enum suffix = "(" ~ remaining ~ ",λ(j:ℕ).if j<" ~ remaining ~ " then " ~ at ~ "(1+j) else undefined(𝔹))";
    enum count = "get(s,2)+([" ~ at ~ "(0)]:ℕ)";
    enum consume = "λ(xs:" ~ rowType ~ ").(μ₀(k:(" ~ triple ~ "→Distribution(Distribution(ℕ)))).λ(s:" ~ triple ~ ")." ~
        "if get(s,0)<n then (if 1≤" ~ length ~ " then k((get(s,0)+1," ~ suffix ~ "," ~ count ~
        ")) else δ(zeroD(ℕ))) else (if " ~ length ~ "=0 then δ(δ(get(s,2))) else δ(zeroD(ℕ))))" ~
        "(((0:ℤ),xs,(0:ℕ)))";
    assert(matches(consume) && scan.numeric && scan.jump == 1);
    assert(matches(consume.replace("1+j","j+1")));
    assert(!matches(consume.replace("1+j","j")));
    assert(!matches(consume.replace("1+j","2+j")));
    assert(!matches(consume.replace("j<","j≤")));
    assert(!matches(consume.replace("sub 1","sub 2")));
    assert(!matches(consume.replace(suffix,"get(s,1)")));
    assert(!matches(consume.replace(at ~ "(0)",at ~ "(1)")));
    assert(!matches(consume.replace("get(s,0)+1","get(s,0)+2")));
    assert(!matches(consume.replace(length ~ "=0",length ~ "=1")));
    assert(!matches(consume.replace("<n","<n+1")));
}
