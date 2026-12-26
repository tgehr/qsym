module qsym.rowproduct;

import qsym.binding : Bindings, BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Builtin, Op, Rational, Sort, Term;
import qsym.randomwalkchecked : Walk;
import qsym.report : Report;
import qsym.rowsearch : RowSearch;
import qsym.rowrun : RunScan;
import qsym.booleanevent : BooleanEvent;
import std.conv : text;

@safe:

// A row consists of a length and a partial lookup. An append must preserve
// each old lookup, define exactly the new position and leave the tail
// undefined. In particular, testing the row length alone would not rule
// out correlated entries or an overwrite of an earlier entry.
private struct Product {
    Walk w;
    alias w this;
    Rational q, p;
    Term count;
    RowSearch search;
    RunScan scan;
    uint closure = uint.max;
    Product* left;
    Product* right;
    bool materialized, projected, descending;

    bool literal(uint i, Term t) {
        auto n = node(i);
        return n.op == BoundOp.scalar && n.data == t.id;
    }
    bool getSecond(uint i, uint row) {
        auto n = node(i);
        return n.op == BoundOp.get && inside(n.a,BoundOp.rest) == row && literal(n.b,a.natural_(0));
    }
    bool empty(uint i) {
        uint size, fn;
        return pair(i,size,fn) && literal(size,a.natural_(0)) &&
            node(inside(fn,BoundOp.lambda)).op == BoundOp.bottom;
    }
    bool rowAt(uint i, uint depth) {
        return descending ? variable(i,depth) : parameter(i,depth);
    }
    bool nextLength(uint i, uint depth) {
        auto n = node(i);
        return builtin(i,Builtin.addN) && rowAt(inside(n.a,BoundOp.first),depth) && literal(n.b,a.natural_(1));
    }
    // A short-circuit conjunction already establishes its first test on
    // the second operand. Its explicit guard may have been discharged.
    uint selected(uint arm) {
        auto branch = node(arm), body = node(branch.b);
        return body.op == BoundOp.guard && body.a == branch.a ? body.b : branch.b;
    }
    bool append(uint i, bool bit) {
        uint size, lookup;
        if (!pair(i,size,lookup) || !nextLength(size,0)) return false;
        auto guard = node(inside(lookup,BoundOp.lambda)), bound = node(guard.a);
        if (guard.op != BoundOp.guard || !builtin(guard.a,Builtin.ltN) ||
            !variable(bound.a,0) || !nextLength(bound.b,1) || !primitive(guard.b,Op.or_)) return false;
        auto sum = node(guard.b), left = node(sum.a), right = node(sum.b);
        auto test = node(left.a), xs = inside(test.b,BoundOp.first);
        if (!primitive(sum.a,Op.and_) || !primitive(sum.b,Op.and_) || !builtin(left.a,Builtin.ltN) ||
            test.a != bound.a || !rowAt(xs,1) || !negation(right.a,left.a))
            return false;
        auto read = node(selected(sum.a));
        if (read.op != BoundOp.apply ||
            !getSecond(read.a,xs) || read.b != test.a) return false;
        auto fresh = node(right.b), nz = node(fresh.a).a, sub = node(nz).a;
        if (fresh.op != BoundOp.guard || !primitive(fresh.a,Op.not_) || !builtin(nz,Builtin.nonzeroN) ||
            !builtin(sub,Builtin.subN) || node(sub).a != test.a || node(sub).b != test.b) return false;
        auto last = node(fresh.b), one = node(last.a);
        return last.op == BoundOp.get && last.b == sub && one.op == BoundOp.vectorCons &&
            node(one.b).op == BoundOp.vectorNil && boolean(one.a,bit);
    }
    bool branch(uint term, bool bit, out Rational weight) {
        auto scale = node(term);
        if (scale.op != BoundOp.distributionScale ||
            !(scalar(scale.a,Op.numberLit,Sort.real_) || scalar(scale.a,Op.realLit,Sort.real_))) return false;
        weight = a.number(a.at(node(scale.a).data)).re;
        if (weight < Rational(0)) return false;
        if (descending) return append(success(scale.b),bit);
        auto call = node(scale.b);
        uint counter, row;
        return call.op == BoundOp.apply && variable(call.a,1) && pair(call.b,counter,row) &&
            builtin(counter,Builtin.addZ) && variable(inside(node(counter).a,BoundOp.first),0) &&
            literal(node(counter).b,a.integer(1)) && append(row,bit);
    }
    bool choices(uint i) {
        auto split = node(i);
        return split.op == BoundOp.distributionAdd && branch(split.a,false,q) &&
            branch(split.b,true,p) && (q+p).one;
    }
    bool output(uint value, uint xs) {
        if (value == xs) return true;
        // A native vector must read the sampled prefix in its original order.
        if (!a.isNumber(count)) return false;
        uint j;
        while (node(value).op == BoundOp.vectorCons) {
            auto field = node(node(value).a);
            if (field.op != BoundOp.apply || !getSecond(field.a,xs) ||
                !literal(field.b,a.natural_(j++))) return false;
            value = node(value).b;
        }
        materialized = true;
        return j > 0 && node(value).op == BoundOp.vectorNil && count == a.natural_(j);
    }
    uint difference(uint test) {
        auto nz = node(test).a;
        if (!primitive(test,Op.not_) || !builtin(nz,Builtin.nonzeroZ) ||
            !builtin(node(nz).a,Builtin.addZ)) return absent;
        return node(nz).a;
    }
    // A preallocated row is filled in increasing index order. The body
    // may ignore the input of an application, but evaluation of that
    // argument must still be total. Look through such an application
    // only when qsym itself proves its domain.
    bool independentBit(uint i, bool checked) {
        auto term = node(i);
        if (term.op == BoundOp.apply) {
            auto f = inside(term.a,BoundOp.lambda);
            if (f == absent) return false;
            auto domain = b.normalize(b.defined(b.at(term.b)),4096,true);
            if (domain.exhausted || !boolean(domain.output.id,true) &&
                !variable(inside(domain.output.id,BoundOp.defined),0)) return false;
            term = node(f);
        }
        bool point(uint id, bool value, out Rational weight) {
            auto s = node(id);
            if (s.op != BoundOp.distributionScale ||
                !(scalar(s.a,Op.numberLit,Sort.real_) || scalar(s.a,Op.realLit,Sort.real_)) ||
                !boolean(checked ? success(s.b) : inside(s.b,BoundOp.distributionDirac),value)) return false;
            weight = a.number(a.at(node(s.a).data)).re;
            return weight >= Rational(0);
        }
        return term.op == BoundOp.distributionAdd && point(term.a,false,q) &&
            point(term.b,true,p) && (q+p).one;
    }

    // The same conditional is represented directly, as a Boolean
    // disjunction or as the sum of two masked scalar values. In all
    // cases the tests must be complementary and both branches accounted for.
    bool selection(uint i, out uint test, out uint yes, out uint no) {
        auto c = node(i);
        if (c.op == BoundOp.conditional) {
            test = c.a; yes = c.b; no = c.c;
            return true;
        }
        auto left = node(c.a), right = node(c.b);
        if (primitive(i,Op.or_) && primitive(c.a,Op.and_) && primitive(c.b,Op.and_) ||
            primitive(i,Op.add) && primitive(c.a,Op.mask) && primitive(c.b,Op.mask)) {
            // A comparison may have an explicit negation, or a normalized
            // opposite. Complementarity alone does not determine which
            // operand holds the write. Prefer the in-bounds / equal arm.
            if (!negation(left.a,right.a) && !negation(right.a,left.a)) return false;
            if (builtin(right.a,Builtin.ltN) || builtin(left.a,Builtin.nonzeroZ)) {
                test = right.a; yes = right.b; no = left.b;
            } else {
                test = left.a; yes = left.b; no = right.b;
            }
            return true;
        }
        return false;
    }
    // Check the entire lookup, including out-of-range reads, the write
    // address, and the use of the old value at every other address.
    bool writeAt(uint i, uint depth) {
        uint size, fn, bounds, value, tail, equal, written, previous;
        if (!pair(i,size,fn) || !parameter(inside(size,BoundOp.first),depth) ||
            !selection(inside(fn,BoundOp.lambda),bounds,value,tail) ||
            !builtin(bounds,Builtin.ltN) || node(tail).op != BoundOp.bottom ||
            !selection(value,equal,written,previous) || !variable(written,1)) return false;
        auto range = node(bounds), row = inside(range.b,BoundOp.first), old = node(previous);
        if (!variable(range.a,0) || !parameter(row,depth+1) ||
            old.op != BoundOp.apply || !getSecond(old.a,row) || old.b != range.a) return false;
        auto diff = node(difference(equal)), neg = node(diff.b);
        return builtin(diff.a,Builtin.castNZ) && node(diff.a).a == range.a &&
            builtin(diff.b,Builtin.mulZ) && literal(neg.a,a.integer(-1)) &&
            builtin(neg.b,Builtin.castNZ) && variable(inside(node(neg.b).a,BoundOp.first),depth+1);
    }

    // Resolve a finite callback iterator at length+1 stages. The zero
    // stage returns a callback; the last visit returns the completed row.
    bool staged(uint root, bool checked, out uint source) {
        import qsym.simplify : simplify;
        if (!checked) {
            auto copy = node(root);
            if (copy.op != BoundOp.distributionBind ||
                !variable(inside(inside(copy.b,BoundOp.lambda),BoundOp.distributionDirac),0)) return false;
            root = copy.a;
        }
        uint initial, step;
        Term stages;
        if (!iterator(root,initial,step,stages)) return false;
        uint start, seed, len, lookup;
        if (!pair(initial,start,seed) || !literal(start,a.natural_(0)) || !pair(seed,len,lookup) ||
            node(len).op != BoundOp.scalar || node(inside(lookup,BoundOp.lambda)).op != BoundOp.bottom) return false;
        count = a.at(node(len).data);
        if (a.sort(count) != Sort.natural) return false;
        auto body = node(step);
        // In a checked bind the outcome marker occupies one extra slot
        // between the sampled coordinate and the previous state.
        uint continuation, position, updated;
        uint depth = checked ? 2 : 1;
        if (checked) {
            if (!checkedBind(body.b,source,continuation)) return false;
        } else {
            auto draw = node(body.b);
            if (draw.op != BoundOp.distributionBind) return false;
            source = draw.a;
            continuation = inside(draw.b,BoundOp.lambda);
        }
        auto stop = node(body.a), next = node(continuation);
        if (body.op != BoundOp.conditional || !builtin(body.a,Builtin.ltN) ||
            !variable(inside(stop.a,BoundOp.first),0) || node(stop.b).op != BoundOp.scalar ||
            !parameter(checked ? success(body.c) : inside(body.c,BoundOp.distributionDirac),0) ||
            next.op != BoundOp.apply || !variable(next.a,depth+1) ||
            !pair(next.b,position,updated) || !builtin(position,Builtin.addN) ||
            !variable(inside(node(position).a,BoundOp.first),depth) || !literal(node(position).b,a.natural_(1)) ||
            !writeAt(updated,depth)) return false;
        auto end = simplify(a,a.at(node(stop.b).data));
        auto fuel = simplify(a,a.call(Builtin.addN,[count,a.natural_(1)]));
        return !end.exhausted && end.output == count && !fuel.exhausted && fuel.output == stages;
    }

    bool forward(uint i, uint start) {
        uint index, row;
        if (!pair(start,index,row) || !literal(index,a.call(Builtin.castNZ,[a.natural_(0)])) || !empty(row))
            return false;
        auto body = node(i), guard = node(body.a), finish = node(body.c);
        if (body.op != BoundOp.conditional || !builtin(body.a,Builtin.ltZ) ||
            !variable(inside(guard.a,BoundOp.first),0) || !scalar(guard.b,Op.builtin,Sort.integer) ||
            !choices(body.b) || finish.op != BoundOp.conditional || !failure(finish.c)) return false;
        auto last = a.at(node(guard.b).data);
        if (a.view(last).value != Builtin.castNZ) return false;
        count = a.at(a.view(last).a);
        auto end = node(difference(finish.a));
        if (!builtin(end.a,Builtin.castNZ)) return false;
        auto xs = inside(node(end.a).a,BoundOp.first);
        auto minus = a.isNumber(count) ? a.number(-a.number(count),Sort.integer) :
            a.call(Builtin.mulZ,[a.integer(-1),last]);
        return parameter(xs,0) && literal(end.b,minus) && output(success(finish.b),xs);
    }
    bool identityBind(uint i, out uint source) {
        uint body;
        return checkedBind(i,source,body) && variable(success(body),0);
    }
    bool backward(uint i, uint n) {
        descending = true;
        if (node(n).op != BoundOp.scalar || a.sort(a.at(node(n).data)) != Sort.natural) return false;
        count = a.at(node(n).data);
        uint conditional, guard, recursive, sum;
        if (!identityBind(i,conditional)) return false;
        auto body = node(conditional), seed = node(body.b), test = node(difference(body.a));
        if (body.op != BoundOp.conditional || !builtin(test.a,Builtin.castNZ) || !variable(node(test.a).a,0) ||
            !literal(test.b,a.call(Builtin.castNZ,[a.natural_(0)])) || seed.op != BoundOp.conditional ||
            !failure(seed.c) || !empty(success(seed.b))) return false;
        auto length = node(difference(seed.a));
        if (length.a != test.b || !builtin(length.b,Builtin.mulZ) || !literal(node(length.b).a,a.integer(-1)) ||
            node(length.b).b != test.a || !identityBind(body.c,guard)) return false;
        auto valid = node(guard);
        if (valid.op != BoundOp.guard || !checkedBind(valid.b,recursive,sum)) return false;
        auto call = node(recursive);
        return call.op == BoundOp.apply && variable(call.a,1) && predecessor(call.b,node(test.a).a) &&
            inside(valid.a,BoundOp.defined) == call.b && choices(sum);
    }
    // A joined lookup is defined on [0,xs.length+ys.length). The second
    // arm must use the original left length as its offset. Checking the
    // domains as well as the indices rules out partial and shifted joins.
    bool joined(uint i) {
        uint len, fn;
        if (!pair(i,len,fn) || !builtin(len,Builtin.addN) ||
            !variable(inside(node(len).a,BoundOp.first),2) ||
            !variable(inside(node(len).b,BoundOp.first),0)) return false;
        auto check = node(inside(fn,BoundOp.lambda)), bound = node(check.a), total = node(bound.b);
        if (check.op != BoundOp.guard || !builtin(check.a,Builtin.ltN) ||
            !variable(bound.a,0) || !builtin(bound.b,Builtin.addN)) return false;
        auto xs = inside(total.a,BoundOp.first), ys = inside(total.b,BoundOp.first);
        if (!variable(xs,3) || !variable(ys,1) || !primitive(check.b,Op.or_)) return false;
        auto split = node(check.b), first = node(split.a), second = node(split.b);
        auto test = node(first.a), next = node(second.b);
        if (!primitive(split.a,Op.and_) || !primitive(split.b,Op.and_) ||
            !builtin(first.a,Builtin.ltN) || test.a != bound.a || test.b != total.a ||
            !negation(second.a,first.a) || next.op != BoundOp.guard) return false;
        auto l = node(selected(split.a)), r = node(next.b);
        if (l.op != BoundOp.apply || !getSecond(l.a,xs) || l.b != bound.a ||
            r.op != BoundOp.apply || !getSecond(r.a,ys) || !builtin(r.b,Builtin.subN) ||
            node(r.b).a != bound.a || node(r.b).b != total.a) return false;
        // On the complement of i < xs.length, i sub xs.length is defined.
        // Its own domain guard may have disappeared, but the upper bound
        // for the right lookup must still hold at that very offset.
        uint checkRight = next.a;
        if (primitive(checkRight,Op.and_) && inside(node(checkRight).a,BoundOp.defined) == r.b)
            checkRight = node(checkRight).b;
        return builtin(checkRight,Builtin.ltN) && node(checkRight).a == r.b &&
            node(checkRight).b == total.b;
    }

    bool source(uint call, uint depth = 0) {
        auto app = node(call);
        if (app.op == BoundOp.distributionBind) {
            uint draw;
            if (staged(call,true,draw)) return independentBit(draw,true);
            // A fresh bind is essential. The second draw must itself be
            // a closed product, independent of the first sampled row.
            uint x, y, body, result;
            if (depth >= 32 || !checkedBind(call,x,body) || !checkedBind(body,y,result) ||
                !joined(success(result))) return false;
            auto l = new Product(w), r = new Product(w);
            if (!l.source(x,depth+1) || !r.source(y,depth+1) ||
                l.materialized || r.materialized || l.p != r.p) return false;
            import qsym.simplify : simplify;
            auto n = simplify(a,a.call(Builtin.addN,[l.count,r.count]));
            if (n.exhausted) return false;
            left = l;
            right = r;
            count = n.output;
            p = l.p;
            q = l.q;
            return true;
        }
        if (app.op != BoundOp.apply) return false;
        auto step = inside(inside(inside(app.a,BoundOp.distributionKernel),BoundOp.lambda),BoundOp.lambda);
        return step != absent && (node(step).op == BoundOp.conditional ?
            forward(step,app.b) : backward(step,app.b));
    }

    // The numerical bound can simplify (e.g. n+n to 2·n). Keep its
    // association in the certificate to guide the proof of each join.
    bool names(ref FunctionSyntax syntax, ref Term[] lengths, out string n, out string N) {
        if (left is null) return lengthNames(a,count,syntax,lengths,n,N);
        string l, r, L, R;
        if (!left.names(syntax,lengths,l,L) || !right.names(syntax,lengths,r,R)) return false;
        n = syntax.scalar.format(a,count);
        N = "(" ~ L ~ " + " ~ R ~ ")";
        return true;
    }

    BooleanEvent event(string n, string N, bool mean = false) {
        bool symbolic = !a.isNumber(count);
        if (scan.available) return scan.event(n,N,symbolic,p,left !is null,mean);
        if (search.word.length) return search.event(n,N,symbolic,p,left !is null);
        return BooleanEvent.init;
    }

    bool read(uint root) {
        uint call = root, body;
        projected = node(root).op == BoundOp.distributionBind;
        if (projected && !checkedBind(root,call,body)) return false;
        if (!source(call)) return false;
        if (!projected) return !descending;
        auto result = success(body), head = node(result);
        if (!materialized && head.op == BoundOp.lambda) {
            closure = result;
            return true;
        }
        if (!materialized && result == absent) {
            search = RowSearch(w);
            if (search.read(body,count)) return true;
            search = RowSearch.init;
            scan = RunScan(w);
            if (descending) scan.source = RunScan.Draw.append;
            else if (left is null && node(call).op == BoundOp.distributionBind)
                scan.source = RunScan.Draw.staged;
            return scan.read(body,count);
        }
        auto xs = head.op == BoundOp.vectorCons ?
            inside(node(node(head.a).a).a,BoundOp.rest) : result;
        return !materialized && variable(xs,0) && output(result,xs) && (descending || materialized || left !is null);
    }
}

package bool lengthNames(Arena a, Term count, ref FunctionSyntax syntax, ref Term[] lengths, out string n, out string N) {
    if (a.sort(count) != Sort.natural) return false;
    // Keep short arithmetic bounds transparent in the displayed Lean
    // statement. Other expressions are evaluated by qsym itself, with
    // an independent proof that evaluation yields a natural number.
    bool hasDivision;
    uint remaining = 256;
    string length(Term t) {
        if (!remaining) return null;
        --remaining;
        auto v = a.view(t);
        if (v.op == Op.variable) {
            if (v.value < 0 || v.value >= syntax.scalar.variables.length) return null;
            return text("(ξ.natural ",v.value,")");
        }
        if (a.isNumber(t)) return a.number(t).re.toString;
        if (v.op != Op.builtin) return null;
        string op;
        switch (v.value) {
            case Builtin.addN: op = "+"; break;
            case Builtin.mulN: op = "*"; break;
            case Builtin.powNN: op = "^"; break;
            case Builtin.divN:
                hasDivision = true;
                op = "/";
                break;
            default: return null;
        }
        auto x = length(a.viewChild(t,0)), y = length(a.viewChild(t,1));
        if (!x.length || !y.length) return null;
        return text("(",x," ",op," ",y,op == "+" ? " : ℕ)" : ")");
    }
    N = length(count);
    if (!N.length || hasDivision) {
        import qsym.domain : simplifyDomain;
        auto domain = simplifyDomain(a,count);
        if (domain.exhausted || domain.output != a.boolean(true)) return false;
        if (!N.length) {
            import qsym.readable : readableScalar;
            import std.algorithm : canFind;
            foreach (id; a.viewPostorder(count)) {
                auto v = a.view(a.at(id));
                if (v.op == Op.variable && (v.value < 0 || v.value >= syntax.scalar.variables.length)) return false;
            }
            if (!lengths.canFind(count)) lengths ~= count;
            N = text("(Distribution.IndependentProduct.scalarLength ξ ", readableScalar(a,count.id), ")");
        }
    }
    n = syntax.scalar.format(a,count);
    return true;
}

// The same conditional law applies when a finite choice supplied the
// pattern, the haystack law, or both. Preserve which rows share a draw.
private BooleanEvent mixture(Walk w, uint root, ref FunctionSyntax syntax, ref Term[] lengths) {
    uint remaining = 128;
    BooleanEvent visit(uint i, uint depth) {
        if (!remaining || depth > 32) return BooleanEvent.init;
        --remaining;
        auto node = w.node(i);
        if (node.op == BoundOp.distributionAdd) {
            auto x = w.node(node.a), y = w.node(node.b);
            bool factor(uint j) {
                return w.scalar(j,Op.numberLit,Sort.real_) || w.scalar(j,Op.realLit,Sort.real_);
            }
            if (x.op != BoundOp.distributionScale || y.op != BoundOp.distributionScale ||
                !factor(x.a) || !factor(y.a)) return BooleanEvent.init;
            auto u = w.a.number(w.a.at(w.node(x.a).data)).re, v = w.a.number(w.a.at(w.node(y.a).data)).re;
            if (!(u+v).one) return BooleanEvent.init;
            auto left = visit(x.b,depth+1);
            if (!left.proof.length) return BooleanEvent.init;
            return BooleanEvent.mix(u,v,left,visit(y.b,depth+1));
        }
        auto row = Product(w);
        string n, N;
        if (!row.read(i) || !row.names(syntax,lengths,n,N)) return BooleanEvent.init;
        return row.event(n,N);
    }
    return visit(root,0);
}

private Report sampledSearch(Walk w, uint root, ref FunctionSyntax syntax, ref Term[] lengths,
                             string axis, bool normalize, bool mean) {
    uint xs, body, ys, loop;
    if (!w.checkedBind(root,xs,body) || !w.checkedBind(body,ys,loop)) return Report.init;
    auto needle = Product(w), haystack = Product(w);
    if (!needle.source(xs) || needle.materialized || !w.a.isNumber(needle.count) ||
        !haystack.source(ys) || haystack.materialized) return Report.init;
    auto size = w.a.number(needle.count).re;
    // The certificate branches only on the finite word, never on the
    // input stream. Bound its size even if both rows are very long.
    if (!size.small || size.integer < 1 || size.integer >= 128) return Report.init;
    auto width = cast(uint)size.integer;
    auto scan = RowSearch(w);
    string m, M, n, N;
    if (!needle.names(syntax,lengths,m,M) || !haystack.names(syntax,lengths,n,N)) return Report.init;
    if (w.node(loop).op == BoundOp.conditional && w.a.isNumber(haystack.count) &&
        w.a.number(haystack.count).re >= size) {
        import qsym.rowsearch : SingleWindow;
        string evidence(ref Product row, uint call, string length) {
            if (row.left !is null) return null;
            bool append = row.descending;
            if (!append && w.node(call).op != BoundOp.distributionBind) return null;
            return text("(Distribution.IndependentProduct.",append ? "drawAppend " : "StagedRow.draw ",
                length," (",row.q,") (",row.p,")",append ? "" : " (of_decide_eq_true rfl)",")");
        }
        auto window = SingleWindow(w,width);
        return window.observe(loop,M,N,needle.p,haystack.p,evidence(needle,xs,M),evidence(haystack,ys,N),
            axis,normalize,mean);
    }
    if (!scan.read(loop,haystack.count,width) || (!scan.single && width > 8)) return Report.init;
    auto event = scan.randomEvent(width,M,needle.p,n,N,!w.a.isNumber(haystack.count),haystack.p);
    return event.report(axis,normalize);
}

// A draw may disappear from a terminal observation only once the source
// is known to be a unit product and the continuation is independent of
// both the checked marker and its value. The remaining finite law may
// itself contain random choices, weights, or failures.
private Report discardedProducts(Walk w, FunctionResult r, bool normalize, ref FunctionSyntax syntax, ref Term[] lengths) {
    import qsym.binding : BoundTerm;
    import qsym.collected : checkedCollected;

    auto id = r.reduction.output.id;
    auto proof = "qsym_loop_evaluate\n  ";
    uint source, body, count;
    while (w.checkedBind(id,source,body)) {
        auto draw = Product(w);
        string n, N;
        if (count >= 64 || !draw.source(source) || draw.materialized ||
            !draw.names(syntax,lengths,n,N)) return Report.init;
        proof ~= text("qsym_discard_rows ",N," (",draw.q,") (",draw.p,")\n  ");
        count += 2;
        id = body;
    }
    if (!count) return Report.init;
    auto b = w.b, remaining = b.at(id), ctx = b.context(remaining);
    BoundTerm[] unused;
    foreach (i; 0..count) {
        if (b.depends(remaining,i)) return Report.init;
        unused ~= b.bottom(b.empty(),b.type(b.variable(ctx,i)));
    }
    r.reduction.output = b.substitute(remaining,b.empty(),unused);
    auto law = checkedCollected(w.a,r,normalize);
    if (!law.literal.length) return Report.init;
    if (!normalize || law.mass == "0") return Report(law,"TotalEq",proof ~ "qsym_collect");
    return Report(law,"Normalized",proof ~ "qsym_normalize (" ~ law.mass ~ ")");
}

package Report rowProduct(Arena a, FunctionResult r, string axis, bool normalize, ref FunctionSyntax syntax,
                          bool markers = true, bool mean = false) {
    Term[] lengths;
    auto result = productReport(a,r,axis,normalize,syntax,lengths,markers,mean);
    result.scalarParameters = lengths;
    return result;
}

private Report productReport(Arena a, FunctionResult r, string axis, bool normalize,
                             ref FunctionSyntax syntax, ref Term[] lengths, bool markers, bool mean) {
    if (r.bindings is null || r.exhausted || r.scalarOnly || r.lowered ||
        !r.bindings.integrateDiscrete()) return Report.init;
    auto w = Walk(a,r.bindings);
    auto product = Product(w);
    auto root = r.reduction.output.id;
    if (markers) {
        import qsym.multicell : slicedProduct;
        auto sliced = slicedProduct(w,r,axis,normalize,syntax,lengths);
        if (sliced.law.literal.length) return sliced;
    }
    if (markers && w.node(root).op == BoundOp.apply) {
        import qsym.rowexit : fillReport;
        auto filled = fillReport(w,r,syntax,axis,normalize,lengths);
        if (filled.law.literal.length) return filled;
    }
    // A first-class product may contain different marginal laws. Keep
    // the stronger IID requirement for consumers that depend on it.
    uint launch = root, continuation, draw;
    bool identity = !markers || w.checkedBind(root,launch,continuation) && w.variable(w.success(continuation),0);
    if (identity && product.staged(launch,markers,draw)) {
        if (markers || !product.independentBit(draw,false)) {
            import qsym.rowkernel : coordinateLaw;
            string n, N;
            if (!product.names(syntax,lengths,n,N)) return Report.init;
            return coordinateLaw(w,root,draw,product.count,syntax,axis,n,N,markers,normalize);
        }
    } else if (!markers) return Report.init;
    else if (w.node(root).op == BoundOp.distributionAdd)
        return mixture(w,root,syntax,lengths).report(axis,normalize);
    if (markers && !product.read(root)) {
        auto search = sampledSearch(w,root,syntax,lengths,axis,normalize,mean);
        return search.law.literal.length ? search : discardedProducts(w,r,normalize,syntax,lengths);
    }
    string n, N;
    if (!product.names(syntax,lengths,n,N)) return Report.init;
    bool symbolic = !a.isNumber(product.count);
    auto q = product.q.toString, p = product.p.toString;
    auto args = text(N," (",q,") (",p,")");
    if (product.scan.numeric) return product.scan.distribution(axis,n,N,product.p,normalize);
    auto observation = product.event(n,N,mean && normalize);
    if (observation.proof.length) {
        if (product.scan.available) return product.scan.observed(observation,axis,N,product.p,normalize,mean);
        return observation.report(axis,normalize);
    }
    if (product.scan.available || product.search.word.length) return Report.init;
    string fresh(string name) {
        bool taken() {
            if (axis == name) return true;
            foreach (v; syntax.scalar.variables) if (v.name == name) return true;
            return false;
        }
        while (taken()) name = name == "i" ? "j" : name ~ "_";
        return name;
    }
    auto index = fresh("i");
    auto factors = "∏(" ~ index ~ "<" ~ n ~ "). ";
    auto at = "[@axis@[" ~ index ~ "]]";
    enum ns = "Distribution.IndependentProduct.";
    auto exponent = a.view(product.count).op == Op.builtin ? "(" ~ n ~ ")" : n;
    if (product.closure != uint.max) {
        import qsym.readable : capturedFunction;
        string carrier;
        auto f = capturedFunction(a,r.bindings,product.closure,carrier);
        if (!f.length) return Report.init;
        auto xs = fresh("xs"), bits = fresh("bits");
        auto body = syntax.formatScoped(a,r,product.closure,[xs,"δ(" ~ xs ~ ")"]);
        auto atBit = bits ~ "[" ~ index ~ "]";
        auto mass = q == p ? "(" ~ p ~ ")^" ~ exponent :
            "(" ~ factors ~ "(" ~ q ~ "·[" ~ atBit ~ "=0]+" ~ p ~ "·[" ~ atBit ~ "=1]))";
        auto row = text("(",n,",λ(",index,":ℕ). guard(",index,"<",n,",",atBit,"))");
        auto display = text("∑(",bits,":𝔹^",exponent,"). ",mass,"·δ(let ",xs,"=",row," in ",body,")[@axis@]");
        auto literal = text(ns,"product ",args," false true ",f);
        auto law = Collected(display,carrier,literal,"1",null,null,"0","1");
        auto report = Report(law,normalize ? "Normalized" : "TotalEq","qsym_rows_image " ~ args,null,true);
        report.symbolicLaw = true;
        report.readableLaw = true;
        return report;
    }
    auto display = product.materialized ?
        "(" ~ factors ~ "(" ~ q ~ "·δ(0)+" ~ p ~ "·δ(1)))[@axis@]" :
        factors ~ "(" ~ q ~ "·δ(0)" ~ at ~ "+" ~ p ~ "·δ(1)" ~ at ~ ")";
    auto view = product.materialized ? "(" ~ ns ~ "fields " ~ N ~ ")" : ns ~ "row";
    auto carrier = product.materialized ? "(Fin " ~ N ~ " → Bool)" : ns ~ "Row";
    auto literal = text(ns,"product ",N," (",q,") (",p,") false true ",view);
    auto law = Collected(display,carrier,literal,"1",null,null,"0","1");
    auto prefix = product.materialized ? "" : "[" ~ axis ~ ".length=" ~ n ~ "]·";
    auto item = (product.materialized ? "(" ~ axis ~ ")" : axis) ~ "[" ~ index ~ "]";
    law.latticePMF = prefix ~ (q == p ? "(" ~ p ~ ")^" ~ exponent :
        factors ~ "(" ~ q ~ "·[" ~ item ~ "=0]+" ~ p ~ "·[" ~ item ~ "=1])");
    auto tactic = product.descending ? (product.materialized ? "qsym_recursive_fields" : "qsym_recursive_product") :
        product.projected ? "qsym_loop_bind" : product.materialized ? "qsym_loop_fields" : "qsym_loop_product";
    if (product.left !is null) tactic = product.materialized ? "qsym_rows_fields" : "qsym_rows_product";
    if (!markers) tactic = "qsym_staged_product";
    auto report = Report(law,normalize ? "Normalized" : "TotalEq",tactic ~ " " ~ args,null,true);
    report.symbolicLaw = symbolic;
    if (!markers && !product.materialized) {
        report.indexedMean(n,N,index,p,"(fun _ : ℕ => (" ~ p ~ " : ℝ))");
        import qsym.stageproof : stageProof;
        auto read = stageProof(w,product.count,N,false);
        if (!read.length) return Report.init;
        auto value = "(fun _ : ℕ => ((" ~ p ~ " : ℚ) : ℝ))";
        report.leanMean = value;
        report.law.literal = ns ~ "independent " ~ N ~ " (" ~ ns ~ "coins " ~ value ~ ") " ~ ns ~ "row";
        import qsym.stageproof : finishStage;
        finishStage(report,read,"bitFactors " ~ args ~ " (of_decide_eq_true rfl)",normalize,
            ns ~ "indicatorAt",ns ~ "coordinate " ~ N ~ " " ~ value ~ " i");
    }
    return report;
}

@system unittest {
    import qsym.ir : Session;
    import std.string : replace;
    auto session = Session.open(), a = session.arena;
    enum row = "(ℕ×(ℕ→𝔹))";
    enum state = "(ℤ×" ~ row ~ ")";
    enum size = "get(get(s,1),0)";
    enum load = "get(get(s,1),1)(i)";
    string draw(string bit) {
        auto lookup = "λ(i:ℕ).guard(i<" ~ size ~ "+1,if i<" ~ size ~ " then guard(i<" ~ size ~ "," ~ load ~ ")" ~
            " else guard(¬nonzeroN(i sub " ~ size ~ "),get(((" ~ bit ~ ",):𝔹^1),i sub " ~ size ~ ")))";
        return "k(((get(s,0)+1,(" ~ size ~ "+1," ~ lookup ~ ")):" ~ state ~ "))";
    }
    auto kernel = "(μ₀(k:" ~ state ~ "→Distribution(Distribution(" ~ row ~ "))).λ(s:" ~ state ~ ")." ~
        "if get(s,0)<n then addD(scaleD(2/3," ~ draw("false") ~ "),scaleD(1/3," ~ draw("true") ~ ")) " ~
        "else if " ~ size ~ "=n then δ(δ(get(s,1))) else δ(zeroD(" ~ row ~ ")))" ~
        "(((((0:ℕ):ℤ),(0,λ(i:ℕ).undefined(𝔹))):" ~ state ~ "))";
    bool matches(string source) {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        syntax.declare("n:ℕ");
        auto result = syntax.run(a,source);
        // Check both the general path rewrite and the stronger product
        // theorem on the certified transition used by queryReport.
        auto prefix = result;
        auto lifted = prefix.bindings.beforePaths(prefix.reduction);
        auto rows = rowProduct(a,prefix,"r",true,syntax);
        if (source == kernel) {
            import qsym.report : queryReport;
            assert(lifted && result.bindings.node(result.reduction.output).op == BoundOp.distributionPathUp);
            auto observed = queryReport(a,result,true,"r",false,false,true,&syntax);
            assert(observed.available && observed.law.display == rows.law.display);
            assert(result.reduction.output.id == prefix.reduction.output.id);
        }
        return rows.available;
    }
    string bound(string n) {
        return kernel.replace("<n","<" ~ n).replace("=n","=" ~ n);
    }
    assert(matches(kernel));
    assert(matches(bound("divN(n,2)")));
    assert(matches(bound("divN(n,n+1)")));
    assert(!matches(bound("divN(n,n)")));
    assert(matches(bound("floorN(log(n+1))")));
    assert(!matches(bound("floorN(log(n))")));
    assert(!matches(bound("n sub 1")));
    assert(!matches(kernel.replace(load,"false")));
    assert(!matches(kernel.replace("get(s,0)+1","get(s,0)+2")));
    assert(!matches(kernel.replace("2/3","1/3")));
    assert(!matches(kernel.replace("true,","false,")));
    assert(!matches(kernel.replace(size ~ "=n",size ~ "=n+1")));
}
