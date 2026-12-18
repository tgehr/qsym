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
    Walk w;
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
    private bool split, suffixLast;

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

    // If the register is drop(i,xs), this update is drop(i+1,xs).
    // Check both the new length and the partial function, including its
    // out-of-bounds behaviour. A rotation or a stale head is not a scan.
    private bool tail(uint id, uint slot) {
        auto checked = node(id);
        if (checked.op == BoundOp.guard && hasHead(checked.a,slot)) id = checked.b;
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
        if (!failure(n.c) || !primitive(n.a,Op.not_) || !builtin(nz,Builtin.nonzeroZ) ||
            !builtin(arg,Builtin.castNZ) || !length(node(arg).a,0)) return absent;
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
            if (split) {
                auto arg = inside(i,BoundOp.defined);
                // Before the next step i < count, so drop(i,xs) is nonempty.
                if (variable(arg,0) || shorter(arg,0) || hasHead(i,0) || hasHead(inside(i,BoundOp.holds),0) ||
                    builtin(i,Builtin.leN) && literal(node(i).a,a.natural_(1)) && length(node(i).b,0))
                    return b.scalar(b.context(b.at(i)),a.boolean(true)).id;
            }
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
            auto state = node(call.b);
            uint x, y;
            if (state.op != BoundOp.pair || !pair(state.b,x,y) || !tail(suffixLast ? y : x,depth)) return absent;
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
        uint fuel = 256;
        foreach (bit, branch; row.branches) {
            Walk.Form step;
            if (!readForm(branch,Sort.integer,&state,fuel,step) || !step.m.one) return false;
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
        if (!readForm(node(node(row.finish).a).a,Sort.integer,&state,fuel,finish) || finish.m.zero)
            return false;
        auto level = -finish.c / finish.m;
        return level.small && height(level.integer,finalHeight);
    }

    bool read(uint i, Term count) {
        machine = Automaton.init;
        path = flipped = survive = unreachable = false;
        initialHeight = finalHeight = jump = 0;
        barrier = 0;
        if (count == Term.init || a.sort(count) != Sort.natural) return false;
        auto app = node(i);
        uint index, initial, state, body;
        bool staged = app.op == BoundOp.distributionBind;
        if (staged) {
            import qsym.simplify : simplify;
            Term stages;
            if (!iterator(i,state,body,stages)) return false;
            auto fuel = simplify(a,a.call(Builtin.addN,[count,a.natural_(1)]));
            if (fuel.exhausted || fuel.output != stages) return false;
            // The outer fixed point keeps the callback suspended. Reduce
            // just one open step, with the recursive continuation abstract.
            body = reduced(body);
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
            if (value == absent) {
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

    auto distribution(string axis, string n, string N, Rational p, bool normalize) {
        import qsym.randomwalk : binaryLaw, WalkSource;
        return binaryLaw(axis,n,N,flipped ? Rational(1)-p : p,multiplier,seed,jump,
            normalize ? WalkSource.row : WalkSource.rowRaw,null,null,offset,flipped);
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
            (mean ? "\n  apply Distribution.Automaton.report_marked result (by norm_num)\n  " :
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
