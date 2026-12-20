module qsym.rowfill;

import qsym.binding : BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionSyntax;
import qsym.ir : Builtin, Number, Op, Rational, Sort, Term;
import qsym.randomwalkchecked : Walk;
import qsym.report : Report;
import qsym.rowkernel : Coordinate, Fraction, Linear;
import qsym.rowproduct : lengthNames;
import std.conv : text;

@safe:

// A counted kernel overwrites a preallocated row. At prefix length i the
// state must contain i, the prefix followed by the seed, and optionally
// a natural register determined by i. No part of the sampled prefix may
// enter a factor or influence the next address or register.
private struct Fill {
    Walk w;
    alias w this;
    Term count;
    bool initial, carried, rowLast;
    uint seed, step, radix;
    bool geometric;
    Fraction probability;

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

    // Verify both arms of the lookup. A literal flip can distribute
    // through the continuation, leaving a different Boolean expression
    // for each branch. Otherwise the draw is a bound variable.
    enum Draw { zero, one, bound }
    bool write(uint i, uint depth, Draw draw) {
        uint len, fn;
        if (!pair(i,len,fn) || !size(len,depth)) return false;
        auto check = node(inside(fn,BoundOp.lambda)), test = node(check.a);
        ++depth;
        if (check.op != BoundOp.guard || !builtin(check.a,Builtin.ltN) ||
            !variable(test.a,0) || !size(test.b,depth)) return false;
        auto keep = check.b;
        uint hit = absent;
        if (draw != Draw.zero) {
            if (!primitive(keep,Op.or_)) return false;
            hit = node(keep).a;
            keep = node(keep).b;
            if (draw == Draw.bound) {
                if (!primitive(hit,Op.and_) || !variable(node(hit).b,1)) return false;
                hit = node(hit).a;
            }
        }
        auto other = node(keep), eq = node(other.a).a;
        if (!primitive(keep,Op.and_) || !primitive(other.a,Op.not_) ||
            hit != absent && eq != hit || !atIndex(eq,depth)) return false;
        auto old = node(other.b), read = node(old.a);
        return old.op == BoundOp.apply && old.b == test.a && read.op == BoundOp.get &&
            literal(read.b,0) && slot(inside(read.a,BoundOp.rest),depth,rowLast);
    }

    bool advance(uint id, Draw draw) {
        uint depth = draw == Draw.bound ? 2 : 0;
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
            literal(node(counter).b,1) && write(row,depth,draw);
    }

    bool branch(uint id, Draw draw, out Rational weight) {
        auto scale = node(id);
        Number value;
        if (scale.op != BoundOp.distributionScale || node(scale.a).op != BoundOp.scalar ||
            !b.literalNumber(a.at(node(scale.a).data),value) || value.re < Rational(0) ||
            !advance(scale.b,draw)) return false;
        weight = value.re;
        return true;
    }

    bool factors(uint id, uint root) {
        auto split = node(id);
        if (split.op == BoundOp.distributionAdd && !carried) {
            Rational q,p;
            if (!branch(split.a,Draw.zero,q) || !branch(split.b,Draw.one,p) || !(q+p).one)
                return false;
            probability = Fraction.of(Linear(p));
            return true;
        }
        uint draw, next, source, body;
        if (!checkedBind(id,draw,next) || !advance(next,Draw.bound)) return false;
        // A checked identity bind consumes no randomness of its own.
        if (checkedBind(draw,source,body) && variable(success(body),0)) draw = source;
        auto c = Coordinate(w,count);
        if (a.isNumber(count)) c.bound = a.number(count).re;
        auto fresh = b.freshScalarIndex(root);
        c.index = a.variable(Sort.natural,fresh);
        Term register;
        if (carried) {
            auto start = a.natural_(seed);
            if (geometric) {
                c.radix = step;
                c.power = a.variable(Sort.natural,fresh+1);
                register = a.call(Builtin.mulN,[start,c.power]);
            } else {
                auto delta = a.call(Builtin.mulN,[c.index,a.natural_(step)]);
                register = a.call(Builtin.addN,[start,delta]);
            }
        }
        // Resolve checked lets and all guards in their actual scopes.
        // The state is behind every local binder, including error markers.
        c.project = (uint x, uint depth) {
            if (position(x,depth)) return c.index;
            if (carried && slot(x,depth,!rowLast)) return register;
            return Term.init;
        };
        Term[] locals;
        if (!c.resolve(draw,locals) || !c.bit(draw,locals,probability)) return false;
        radix = c.radix;
        return true;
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
        if (!slot(success(loop.c),0,rowLast) || !pair(row,len,fn) || !naturalTerm(len)) return false;
        count = a.at(node(len).data);
        auto end = a.at(node(test.b).data);
        if (a.castTo(count,Sort.integer) != end &&
            !(a.isNumber(count) && a.isNumber(end) && a.number(count) == a.number(end))) return false;
        auto check = node(inside(fn,BoundOp.lambda)), bound = node(check.a);
        if (check.op != BoundOp.guard || !variable(bound.a,0) || !naturalTerm(bound.b)) return false;
        auto limit = a.at(node(bound.b).data);
        if (!(builtin(check.a,Builtin.ltN) && limit == count) &&
            !(builtin(check.a,Builtin.leN) && a.isNumber(limit) && a.isNumber(count) &&
              a.number(limit).re + Rational(1) == a.number(count).re)) return false;
        initial = boolean(check.b,true);
        return (initial || boolean(check.b,false)) && factors(loop.b,root);
    }
}

package Report fillReport(Walk w, uint root, ref FunctionSyntax syntax, string axis, bool normalize,
                          ref Term[] lengths) {
    auto fill = Fill(w);
    string n, N;
    if (!fill.read(root) || !lengthNames(w.a,fill.count,syntax,lengths,n,N)) return Report.init;
    auto i = "i";
    bool taken() {
        if (i == axis) return true;
        foreach (v; syntax.scalar.variables) if (v.name == i) return true;
        return false;
    }
    while (taken()) i = i == "i" ? "j" : i ~ "_";
    auto p = fill.probability, radix = fill.radix;
    auto size = w.a.view(fill.count).arity ? "(" ~ n ~ ")" : n;
    auto prob = p.render(i,size,false,radix);
    auto lean = p.render("(i : ℝ)","((" ~ N ~ " : ℕ) : ℝ)",true,radix);
    auto miss = "(1-" ~ prob ~ ")";
    if (p.top.constant && p.bottom.constant) {
        auto value = p.top.base/p.bottom.base;
        prob = value.toString;
        miss = (Rational(1)-value).toString;
    } else if (p.bottom.unit && !p.top.index.zero && (!p.top.base.zero || !p.top.length.zero)) {
        prob = "(" ~ prob ~ ")";
        miss = "(1-" ~ prob ~ ")";
    }
    auto factors = "∏(" ~ i ~ "<" ~ n ~ "). ";
    auto item = "[@axis@[" ~ i ~ "]]";
    auto display = factors ~ "(" ~ miss ~ "·δ(0)" ~ item ~ "+" ~ prob ~ "·δ(1)" ~ item ~ ")";
    auto x = axis ~ "[" ~ i ~ "]";
    enum ns = "Distribution.IndependentProduct.";
    auto probability = "(fun i : ℕ => " ~ lean ~ ")";
    auto literal = ns ~ "independent " ~ N ~ " (" ~ ns ~ "coins " ~ probability ~ ") " ~ ns ~ "row";
    auto law = Collected(display,ns ~ "Row",literal,"1",null,null,"0","1");
    auto mass = miss == prob ? "(" ~ prob ~ ")^" ~ size :
        factors ~ "(" ~ miss ~ "·[" ~ x ~ "=0]+" ~ prob ~ "·[" ~ x ~ "=1])";
    law.latticePMF = "[" ~ axis ~ ".length=" ~ n ~ "]·" ~ mass;
    auto tactic = (fill.carried ? "qsym_fill_register " : "qsym_fill_product ") ~ N ~ " " ~
        probability ~ text(" ",fill.initial);
    if (fill.carried) {
        auto update = fill.geometric ? text(" * ",fill.step,"^i") : text(" + i * ",fill.step);
        tactic ~= text(" (fun i : ℕ => ",fill.seed,update,") ",fill.rowLast);
    }
    auto result = Report(law,normalize ? "Normalized" : "TotalEq",tactic,null,true);
    result.symbolicLaw = !w.a.isNumber(fill.count);
    return result;
}
