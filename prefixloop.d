module qsym.prefixloop;

import qsym.register : Register;
import qsym.binding : BoundOp;
import qsym.ir : Builtin, Number, Op, Rational, Sort, Term;
import qsym.randomwalkchecked : Walk;

@safe:

// A counted kernel overwrites a preallocated row. At prefix length i the
// state must contain i, the prefix followed by the seed, and optionally
// a natural register determined by i. No part of the sampled prefix may
// enter a factor or influence the next address or register.
package struct PrefixLoop {
    Walk w;
    alias w this;
    Term count;
    bool carried, rowLast;
    Register register;
    uint initialValue, seedGuard, transition;
    // The exit still lives under the two binders for the recursive call
    // and state. Consumers open it only after validating the transition.
    uint exitId;
    bool literal(uint i, long k) {
        auto t = node(i);
        Number x;
        return i != absent && t.op == BoundOp.scalar && b.literalNumber(a.at(t.data),x) && x == Number(k);
    }
    bool first(uint i, uint depth) {
        return variable(inside(i,BoundOp.first),depth);
    }
    bool slot(uint i, uint depth, bool last) {
        if (!carried) return parameter(i,depth);
        if (!last) return variable(inside(inside(i,BoundOp.first),BoundOp.rest),depth);
        auto t = node(i);
        return t.op == BoundOp.get && literal(t.b,0) &&
            variable(inside(inside(t.a,BoundOp.rest),BoundOp.rest),depth);
    }
    bool size(uint i, uint depth) {
        return slot(inside(i,BoundOp.first),depth,rowLast);
    }
    bool position(uint i, uint depth) {
        // A short range can infer a Boolean index. Its injection into
        // the naturals equals the signed counter on the reachable prefix.
        if (primitive(i,Op.mask) && a.isNumber(count) && a.number(count).re.one) {
            auto t = node(i);
            return a.sort(a.at(t.data)) == Sort.natural && literal(t.b,1) &&
                builtin(t.a,Builtin.nonzeroZ) && first(node(t.a).a,depth);
        }
        if (!builtin(i,Builtin.floorN)) return false;
        auto r = node(i).a, q = node(r).a;
        return builtin(r,Builtin.castQR) && builtin(q,Builtin.castZQ) && first(node(q).a,depth);
    }
    // Test the same address difference on both sides of an overwrite.
    // A miss is nonzero, also when the negations of the equality have
    // cancelled. Track polarity independently of the mask payload.
    bool atIndex(uint i, uint depth, bool hit = true) {
        while (primitive(i,Op.not_)) {
            hit = !hit;
            i = node(i).a;
        }
        if (hit || !builtin(i,Builtin.nonzeroZ)) return false;
        auto diff = node(i).a;
        auto d = node(diff), neg = node(d.b);
        return builtin(diff,Builtin.addZ) &&
            builtin(d.a,Builtin.castNZ) && variable(node(d.a).a,0) && builtin(d.b,Builtin.mulZ) &&
            literal(neg.a,-1) && builtin(neg.b,Builtin.castNZ) && position(node(neg.b).a,depth);
    }

    // Recover the value on a hit, and verify that every other lookup
    // still refers to the old row at that same address. A conditional
    // may survive, or have lowered to complementary masks. The neutral
    // and unit cases can lose one operand during simplification.
    struct Stored {
        uint value = Walk.absent;
        bool unit;
    }

    bool write(uint i, uint depth, out Stored stored) {
        return writeAt(i,depth,stored,(uint id, uint d) => slot(id,d,rowLast));
    }

    // Only the projection used to access a row depends on the packing
    // of the loop state. Reuse the same overwrite proof in a larger state.
    bool writeAt(uint i, uint depth, out Stored stored,
                 scope bool delegate(uint,uint) @safe row) {
        uint len, fn;
        if (!pair(i,len,fn) || !row(inside(len,BoundOp.first),depth)) return false;
        auto check = node(inside(fn,BoundOp.lambda)), test = node(check.a);
        ++depth;
        if (check.op != BoundOp.guard || !builtin(check.a,Builtin.ltN) ||
            !variable(test.a,0) || !row(inside(test.b,BoundOp.first),depth)) return false;

        auto id = check.b, select = node(id);
        uint oldAt;
        if (select.op == BoundOp.conditional) {
            if (!atIndex(select.a,depth)) return false;
            stored.value = select.b;
            oldAt = select.c;
        } else {
            auto keep = id, hit = absent;
            if (primitive(id,Op.or_) || primitive(id,Op.add) || builtin(id,Builtin.addN) ||
                builtin(id,Builtin.addZ) || builtin(id,Builtin.addQ)) {
                hit = select.a;
                keep = select.b;
                if ((primitive(hit,Op.mask) || primitive(hit,Op.and_)) && atIndex(node(hit).a,depth,false)) {
                    hit = select.b;
                    keep = select.a;
                }
            }
            auto other = node(keep);
            if (!(primitive(keep,Op.mask) || primitive(keep,Op.and_)) ||
                !atIndex(other.a,depth,false)) return false;
            if (atIndex(hit,depth)) stored.unit = true;
            else if (hit != absent) {
                auto update = node(hit);
                if (!(primitive(hit,Op.mask) || primitive(hit,Op.and_)) || !atIndex(update.a,depth))
                    return false;
                stored.value = update.b;
            }
            oldAt = other.b;
        }
        auto old = node(oldAt), read = node(old.a);
        return old.op == BoundOp.apply && old.b == test.a && read.op == BoundOp.get &&
            literal(read.b,0) && row(inside(read.a,BoundOp.rest),depth);
    }

    // depth counts surrounding draw/marker binders. This proof obligation
    // has no dependency on the type, probability, or use of the result.
    bool advance(uint id, uint depth, out Stored stored) {
        auto call = node(id);
        if (call.op == BoundOp.conditional) {
            auto guard = node(call.a);
            if (!failure(call.c) || !builtin(call.a,Builtin.ltN) ||
                !position(guard.a,depth) || !size(guard.b,depth)) return false;
            call = node(call.b);
        }
        if (call.op != BoundOp.apply || !variable(call.a,depth+1)) return false;
        uint counter, row;
        if (!carried) {
            if (!pair(call.b,counter,row)) return false;
        } else {
            auto args = node(call.b);
            uint update;
            if (args.op != BoundOp.pair || !pair(args.b,update,row)) return false;
            counter = args.a;
            if (!rowLast) { auto tmp = update; update = row; row = tmp; }
            if (!register.solve(w,update,(uint x) => slot(x,depth,!rowLast))) return false;
        }
        return builtin(counter,Builtin.addZ) && first(node(counter).a,depth) &&
            literal(node(counter).b,1) && write(row,depth,stored);
    }

    // Find the recurrence before projecting any of the kernel. Every
    // reachable tail call is rechecked by advance during extraction.
    private bool solveRegister(uint id, uint depth, ref uint fuel) {
        if (id == absent || !fuel) return false;
        --fuel;
        auto v = node(id);
        if (v.op == BoundOp.apply) {
            Stored stored;
            return advance(id,depth,stored);
        }
        if (v.op == BoundOp.distributionBind)
            return solveRegister(inside(v.b,BoundOp.lambda),depth+1,fuel);
        if (v.op == BoundOp.distributionAdd)
            return solveRegister(v.a,depth,fuel) || solveRegister(v.b,depth,fuel);
        if (v.op == BoundOp.conditional)
            return solveRegister(v.b,depth,fuel) || solveRegister(v.c,depth,fuel);
        if (v.op == BoundOp.distributionScale || v.op == BoundOp.guard)
            return solveRegister(v.b,depth,fuel);
        return false;
    }

    Term indexed(uint id, uint depth, Term index) {
        if (position(id,depth)) return index;
        if (!carried) return Term.init;
        return register.project(w,id,index,(uint x) => slot(x,depth,!rowLast));
    }

    bool initializer(uint row) {
        uint len, fn;
        if (!pair(row,len,fn) || !naturalTerm(len)) return false;
        count = a.at(node(len).data);
        auto check = node(inside(fn,BoundOp.lambda)), bound = node(check.a);
        if (check.op != BoundOp.guard) return false;
        // At n = 1, j < n simplifies to j = 0. Treat it as the
        // same bounded initializer as j < n or j ≤ n - 1.
        auto singleton = primitive(check.a,Op.not_) && builtin(bound.a,Builtin.nonzeroN) &&
            variable(node(bound.a).a,0) && a.isNumber(count) && a.number(count).re.one;
        if (!singleton) {
            if (!variable(bound.a,0) || !naturalTerm(bound.b)) return false;
            auto limit = a.at(node(bound.b).data);
            // The initial lookup can use j ≤ m for a row of length m+1.
            // Compare in the natural-number domain, without subtracting one
            // from an arbitrary length (which would lose the empty case).
            if (!(builtin(check.a,Builtin.ltN) && limit == count) &&
                !(builtin(check.a,Builtin.leN) &&
                  (a.call(Builtin.addN,[limit,a.natural_(1)]) == count ||
                   a.isNumber(limit) && a.isNumber(count) &&
                   a.number(limit).re + Rational(1) == a.number(count).re))) return false;
        }
        initialValue = check.b;
        seedGuard = check.a;
        return true;
    }

    bool read(uint root) {
        auto app = node(root);
        if (app.op != BoundOp.apply) return false;
        auto loop = node(inside(inside(inside(app.a,BoundOp.distributionKernel),BoundOp.lambda),BoundOp.lambda));
        auto args = node(app.b), test = node(loop.a);
        if (loop.op != BoundOp.conditional || !builtin(loop.a,Builtin.ltZ) || !first(test.a,0) ||
            node(test.b).op != BoundOp.scalar || args.op != BoundOp.pair || !literal(args.a,0)) return false;
        uint index, row;
        carried = !pair(app.b,index,row);
        if (carried) {
            uint start;
            if (!pair(args.b,start,row)) return false;
            rowLast = register.initial(w,start);
            if (!rowLast) {
                if (!register.initial(w,row)) return false;
                row = start;
            }
        }
        if (!initializer(row)) return false;
        exitId = loop.c;
        auto end = a.at(node(test.b).data);
        if (a.castTo(count,Sort.integer) != end &&
            !(a.isNumber(count) && a.isNumber(end) && a.number(count) == a.number(end))) return false;
        transition = loop.b;
        uint fuel = 8192;
        return !carried || solveRegister(transition,0,fuel);
    }
}
