module qsym.prefixloop;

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
    uint seed, step;
    bool geometric;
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
        if (!builtin(i,Builtin.floorN)) return false;
        auto r = node(i).a, q = node(r).a;
        return builtin(r,Builtin.castQR) && builtin(q,Builtin.castZQ) && first(node(q).a,depth);
    }
    bool atIndex(uint i, uint depth) {
        auto nz = node(i).a, diff = node(nz).a;
        auto d = node(diff), neg = node(d.b);
        return primitive(i,Op.not_) && builtin(nz,Builtin.nonzeroZ) && builtin(diff,Builtin.addZ) &&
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
        uint len, fn;
        if (!pair(i,len,fn) || !size(len,depth)) return false;
        auto check = node(inside(fn,BoundOp.lambda)), test = node(check.a);
        ++depth;
        if (check.op != BoundOp.guard || !builtin(check.a,Builtin.ltN) ||
            !variable(test.a,0) || !size(test.b,depth)) return false;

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
                if (primitive(node(hit).a,Op.not_) && atIndex(node(node(hit).a).a,depth)) {
                    hit = select.b;
                    keep = select.a;
                }
            }
            auto other = node(keep), eq = node(other.a).a;
            if (!(primitive(keep,Op.mask) || primitive(keep,Op.and_)) ||
                !primitive(other.a,Op.not_) || !atIndex(eq,depth)) return false;
            if (hit == eq) stored.unit = true;
            else if (hit != absent) {
                auto update = node(hit);
                if (!(primitive(hit,Op.mask) || primitive(hit,Op.and_)) || update.a != eq)
                    return false;
                stored.value = update.b;
            }
            oldAt = other.b;
        }
        auto old = node(oldAt), read = node(old.a);
        return old.op == BoundOp.apply && old.b == test.a && read.op == BoundOp.get &&
            literal(read.b,0) && slot(inside(read.a,BoundOp.rest),depth,rowLast);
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
            auto op = node(update);
            geometric = builtin(update,Builtin.mulN);
            if (!geometric && !builtin(update,Builtin.addN)) return false;
            if (!slot(op.a,depth,!rowLast)) { auto tmp = op.a; op.a = op.b; op.b = tmp; }
            if (!slot(op.a,depth,!rowLast)) return false;
            if (!geometric && op.a == op.b) {
                geometric = true;
                step = 2;
            } else if (!natural(op.b,step) || !step) return false;
        }
        return builtin(counter,Builtin.addZ) && first(node(counter).a,depth) &&
            literal(node(counter).b,1) && write(row,depth,stored);
    }

    bool read(uint root) {
        auto app = node(root);
        if (app.op != BoundOp.apply) return false;
        auto loop = node(inside(inside(inside(app.a,BoundOp.distributionKernel),BoundOp.lambda),BoundOp.lambda));
        auto args = node(app.b), test = node(loop.a);
        if (loop.op != BoundOp.conditional || !builtin(loop.a,Builtin.ltZ) || !first(test.a,0) ||
            node(test.b).op != BoundOp.scalar || args.op != BoundOp.pair || !literal(args.a,0)) return false;
        uint index, row, len, fn;
        carried = !pair(app.b,index,row);
        if (carried) {
            uint start;
            if (!pair(args.b,start,row)) return false;
            rowLast = natural(start,seed);
            if (!rowLast) {
                if (!natural(row,seed)) return false;
                row = start;
            }
        }
        if (!pair(row,len,fn) || !naturalTerm(len)) return false;
        exitId = loop.c;
        count = a.at(node(len).data);
        auto end = a.at(node(test.b).data);
        if (a.castTo(count,Sort.integer) != end &&
            !(a.isNumber(count) && a.isNumber(end) && a.number(count) == a.number(end))) return false;
        auto check = node(inside(fn,BoundOp.lambda)), bound = node(check.a);
        if (check.op != BoundOp.guard || !variable(bound.a,0) || !naturalTerm(bound.b)) return false;
        auto limit = a.at(node(bound.b).data);
        // The initial lookup can use j ≤ m for a row of length m+1.
        // Compare in the natural-number domain, without subtracting one
        // from an arbitrary length (which would lose the empty case).
        if (!(builtin(check.a,Builtin.ltN) && limit == count) &&
            !(builtin(check.a,Builtin.leN) &&
              (a.call(Builtin.addN,[limit,a.natural_(1)]) == count ||
               a.isNumber(limit) && a.isNumber(count) &&
               a.number(limit).re + Rational(1) == a.number(count).re))) return false;
        initialValue = check.b;
        seedGuard = check.a;
        transition = loop.b;
        return true;
    }
}
