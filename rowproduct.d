module qsym.rowproduct;

import qsym.binding : Bindings, BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Builtin, Op, Rational, Sort, Term;
import qsym.randomwalkchecked : Walk;
import qsym.report : Report;
import qsym.rowsearch : RowSearch;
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
    bool append(uint i, bool bit) {
        uint size, lookup;
        if (!pair(i,size,lookup) || !nextLength(size,0)) return false;
        auto guard = node(inside(lookup,BoundOp.lambda)), bound = node(guard.a);
        if (guard.op != BoundOp.guard || !builtin(guard.a,Builtin.ltN) ||
            !variable(bound.a,0) || !nextLength(bound.b,1) || !primitive(guard.b,Op.or_)) return false;
        auto sum = node(guard.b), left = node(sum.a), right = node(sum.b);
        auto test = node(left.a), xs = inside(test.b,BoundOp.first);
        if (!primitive(sum.a,Op.and_) || !primitive(sum.b,Op.and_) || !builtin(left.a,Builtin.ltN) ||
            test.a != bound.a || !rowAt(xs,1) || !primitive(right.a,Op.not_) || node(right.a).a != left.a)
            return false;
        auto old = node(left.b), read = node(old.b);
        if (old.op != BoundOp.guard || old.a != left.a || read.op != BoundOp.apply ||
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
        if (!scalar(n,Op.numberLit,Sort.natural) && !scalar(n,Op.variable,Sort.natural)) return false;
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
    bool read(uint root) {
        uint call = root, body;
        projected = node(root).op == BoundOp.distributionBind;
        if (projected && !checkedBind(root,call,body)) return false;
        auto app = node(call);
        if (app.op != BoundOp.apply) return false;
        auto step = inside(inside(inside(app.a,BoundOp.distributionKernel),BoundOp.lambda),BoundOp.lambda);
        if (step == absent || !(node(step).op == BoundOp.conditional ?
                forward(step,app.b) : backward(step,app.b))) return false;
        if (!projected) return !descending;
        auto result = success(body), head = node(result);
        if (!materialized && result == absent) {
            search = RowSearch(w);
            return search.read(body,count);
        }
        auto xs = head.op == BoundOp.vectorCons ?
            inside(node(node(head.a).a).a,BoundOp.rest) : result;
        return !materialized && variable(xs,0) && output(result,xs) && (descending || materialized);
    }
}

package Report rowProduct(Arena a, FunctionResult r, string axis, bool normalize, ref FunctionSyntax syntax) {
    if (r.bindings is null || r.exhausted || r.scalarOnly || r.lowered ||
        !r.bindings.integrateDiscrete()) return Report.init;
    auto product = Product(Walk(a,r.bindings));
    if (!product.read(r.reduction.output.id)) return Report.init;
    auto size = a.view(product.count);
    string n, N;
    if (size.op == Op.variable) {
        if (size.value < 0 || size.value >= syntax.scalar.variables.length) return Report.init;
        n = syntax.scalar.variables[size.value].name;
        N = text("(ξ.natural ",size.value,")");
    } else if (a.isNumber(product.count)) n = N = a.number(product.count).re.toString;
    else return Report.init;
    if (product.search.word.length)
        return product.search.observe(n,N,size.op == Op.variable,product.p,normalize,axis);
    auto q = product.q.toString, p = product.p.toString;
    auto index = n == "i" || axis == "i" ? "j" : "i";
    auto factors = "∏(" ~ index ~ "<" ~ n ~ "). ";
    auto at = "[@axis@[" ~ index ~ "]]";
    auto display = product.materialized ?
        "(" ~ factors ~ "(" ~ q ~ "·δ(0)+" ~ p ~ "·δ(1)))[@axis@]" :
        factors ~ "(" ~ q ~ "·δ(0)" ~ at ~ "+" ~ p ~ "·δ(1)" ~ at ~ ")";
    enum ns = "Distribution.IndependentProduct.";
    auto view = product.materialized ? "(" ~ ns ~ "fields " ~ N ~ ")" : ns ~ "row";
    auto carrier = product.materialized ? "(Fin " ~ N ~ " → Bool)" : ns ~ "Row";
    auto literal = text(ns,"product ",N," (",q,") (",p,") false true ",view);
    auto law = Collected(display,carrier,literal,"1",null,null,"0","1");
    auto prefix = product.materialized ? "" : "[" ~ axis ~ ".length=" ~ n ~ "]·";
    auto item = (product.materialized ? "(" ~ axis ~ ")" : axis) ~ "[" ~ index ~ "]";
    law.latticePMF = prefix ~ (q == p ? "(" ~ p ~ ")^" ~ n :
        factors ~ "(" ~ q ~ "·[" ~ item ~ "=0]+" ~ p ~ "·[" ~ item ~ "=1])");
    auto tactic = product.descending ? (product.materialized ? "qsym_recursive_fields" : "qsym_recursive_product") :
        product.projected ? "qsym_loop_bind" : product.materialized ? "qsym_loop_fields" : "qsym_loop_product";
    auto report = Report(law,normalize ? "Normalized" : "TotalEq",
        text(tactic," ",N," (",q,") (",p,")"),null,true);
    report.symbolicLaw = size.op == Op.variable;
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
        syntax.declare("n:ℕ");
        auto result = syntax.run(a,source);
        return rowProduct(a,result,"r",true,syntax).available;
    }
    assert(matches(kernel));
    assert(!matches(kernel.replace(load,"false")));
    assert(!matches(kernel.replace("get(s,0)+1","get(s,0)+2")));
    assert(!matches(kernel.replace("2/3","1/3")));
    assert(!matches(kernel.replace("true,","false,")));
    assert(!matches(kernel.replace(size ~ "=n",size ~ "=n+1")));
}
