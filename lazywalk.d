module qsym.lazywalk;

import qsym.binding : BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Rational, Term;
import qsym.orbit : Reader, AffineRank;
import qsym.orderedpath : CountedPath;
import qsym.randomwalkchecked : Walk;
import qsym.realchoice : splitRealChoice;
import qsym.report : Report;
import qsym.rowproduct : lengthNames;
import qsym.splinereport : UniformTree, equalWidths, fresh;
import qsym.types : TypeKind;
import qsym.uniformreport : Interval;
import std.conv : text;

@safe:

/// A draw can be followed by a deterministic map before the register
/// is updated. Moving a sum in its input across this bind requires the
/// point at every input, including values outside the draw's support.
private bool split(Walk w, bool local, uint id, out uint left, out uint right, out Rational c) {
    auto b = w.b;
    if (splitRealChoice(w.a,b,id,left,right,c)) return true;
    auto v = w.node(id);
    if (v.op != BoundOp.distributionBind) return false;
    auto y = w.inside(w.inside(v.b,BoundOp.lambda),BoundOp.distributionDirac);
    if (y == Walk.absent || b.typePool.view(b.type(b.at(y))).kind != TypeKind.real_ ||
        b.typePool.view(b.typePool.view(b.type(b.at(v.b))).fields[0]).kind != TypeKind.real_) return false;
    uint coordinate(uint i) {
        return w.variable(i,0) ? 0 : (local ? w.variable(i,1) : w.parameter(i,1)) ? 1 : uint.max;
    }
    Reader.AffineForm!2 map;
    if (!Reader(w.a,b).affine(y,2,map,false,&coordinate) ||
        !split(w,local,v.a,left,right,c)) return false;
    uint lift(uint part) {
        return b.distribution(b.context(b.at(id)),v.op,[b.at(part),b.at(v.b)]).id;
    }
    left = lift(left);
    if (right != Walk.absent) right = lift(right);
    return true;
}

/// Read one increment, independently of the number of visits. The choice
/// may occur inside the draw or around the recursive calls. In the latter
/// case validate both advances before peeling off either continuation.
private struct Increment {
    Rational p, shift, delta;
    Interval box;
    string steps;
    bool firstMoving;

    string choice(Rational drift) {
        auto point = text("(.scale (",(Rational(1)-p).toString,") (.leaf 1 (",drift.toString,") []))");
        auto draw = text("(.scale (",p.toString,") (.leaf 1 (",(drift+delta).toString,") [(",
            (box.lo-delta).toString,",",(box.hi-delta).toString,")]))");
        return firstMoving ? "(.add " ~ draw ~ " " ~ point ~ ")" : "(.add " ~ point ~ " " ~ draw ~ ")";
    }

    bool read(Arena a, FunctionResult result, uint row, CountedPath path, bool local = false, bool initial = false) {
        auto b = result.bindings;
        auto w = Walk(a,b);
        bool bind(uint id, out uint value) {
            auto node = w.node(id);
            if (node.op != BoundOp.distributionBind || b.depends(b.at(node.a),1)) return false;
            auto call = w.inside(node.b,BoundOp.lambda);
            uint ignored,y;
            if (call == Walk.absent || !path.validCall(w,call,2) ||
                !w.pair(w.node(call).b,ignored,y) || !w.variable(y,0)) return false;
            value = node.a;
            steps ~= "\n  qsym_lazy_row_bind";
            return true;
        }
        bool fork = !local && w.node(row).op == BoundOp.distributionAdd;
        uint src = row;
        if (!local && !fork && !bind(row,src)) return false;
        uint l,r;
        Rational unused;
        if (!split(w,local,src,l,r,unused) || r == Walk.absent) return false;
        string action(uint id, string operation) {
            return (fork ? "\n  qsym_lazy_row_" : w.node(id).op == BoundOp.distributionBind ?
                "\n  qsym_lazy_bind_" : "\n  qsym_mix_") ~ operation;
        }
        steps ~= action(src,"add");
        Rational[2] weights;
        UniformTree[2] branches;
        foreach (i,id; [l,r]) {
            auto tree = &branches[i];
            uint leaf,other;
            if (!split(w,local,id,leaf,other,weights[i]) || other != Walk.absent ||
                weights[i] <= Rational(0)) return false;
            steps ~= action(id,"scale");
            if (fork) {
                uint value;
                if (bind(leaf,value)) leaf = value;
                else {
                    uint ignored,y;
                    if (!path.validCall(w,leaf,1) || !w.pair(w.node(leaf).b,ignored,y)) return false;
                    leaf = b.distribution(b.context(b.at(y)),BoundOp.distributionDirac,[b.at(y)]).id;
                    steps ~= "\n  qsym_lazy_row_point";
                }
            }
            if (!tree.read(a,result,leaf,true,local) || tree.boxes.length > 1 ||
                (initial ? !tree.coefficient.zero : !tree.coefficient.one)) return false;
            steps ~= "\n  qsym_mix_leaf" ~ tree.proof;
        }
        if (!(weights[0]+weights[1]).one || branches[0].boxes.length == branches[1].boxes.length) return false;
        firstMoving = branches[0].boxes.length != 0;
        auto moving = firstMoving ? 0 : 1;
        // Subtract the point branch's drift from both alternatives.
        // The remaining nontrivial branch is a translated interval.
        shift = branches[1-moving].offset;
        delta = branches[moving].offset-shift;
        auto draw = branches[moving].boxes[0];
        box = Interval(draw.lo+delta,draw.hi+delta);
        p = weights[moving];
        return true;
    }
}

/// Express the binomial mixing weights as q^n * choose(n,k) * (p/q)^k.
/// k=0 is a point, k=1 an interval. Reindex the other terms by k=j+2
/// so the truncated power and factorial have positive degree everywhere.
private string mixture(string axis, AffineRank length, Rational seed, Rational d,
                       Rational p, Interval w, out string mean) {
    string translated(Rational b, Rational offset = Rational(0)) {
        Rational value;
        auto t = length.orbit(seed,Rational(1),b,Rational(1),offset,value);
        return t.length ? t : value.toString;
    }
    auto n = length.atom();
    auto origin = translated(d), q = Rational(1)-p, odds = p/q;
    mean = translated(d+p*(w.lo+w.hi)/Rational(2));
    if (!length.symbolic && length.count.zero) return "δ(" ~ origin ~ ")[@axis@]";
    auto support = text("[",translated(d,w.lo),"≤@axis@∧@axis@≤",translated(d,w.hi),"]");
    string coefficient(Rational value) { return value.one ? "" : value.toString ~ "·"; }
    if (!length.symbolic && length.count.one)
        return text(q.toString,"·δ(",origin,")[@axis@]+",coefficient(p/w.width),support,"·λ[@axis@]");
    auto outside = text("(",q.toString,")^",n);
    auto j = fresh("j",axis ~ n);
    auto k = "(" ~ j ~ "+2)";
    string endpoint(Rational x) {
        if (x.zero) return origin;
        auto neg = x < Rational(0);
        return (origin == "0" ? "" : origin) ~ (neg ? "-" : origin == "0" ? "" : "+") ~
            coefficient(neg ? -x : x) ~ k;
    }
    auto single = text(coefficient(odds/w.width),n,"·",support);
    auto pdf = equalWidths(k,"(" ~ j ~ "+1)",endpoint(w.lo),endpoint(w.hi),w.width,axis ~ n ~ j);
    auto base = odds.integral ? odds.toString : "(" ~ odds.toString ~ ")";
    auto factor = odds.one ? "" : text(base,"^",k,"·");
    return text(outside,"·δ(",origin,")[@axis@]+",outside,"·(",single,
        "+(∑(",j,":ℕ). [",j,"<",n,"]·choose(",n,",",j,"+2)·",factor,pdf,"))·λ[@axis@]");
}

private Report finish(string axis, AffineRank length, Term[] lengths, string N, Rational seed,
                      Increment row, string tactic, string steps) {
    string mean;
    auto display = mixture(axis,length,seed,row.shift,row.p,row.box,mean);
    enum ns = "Distribution.Uniform.Spline.Lazy.";
    auto prefix = text(" (",N,") (",seed.toString,") (",row.shift.toString,") (",row.p.toString,")");
    auto args = prefix ~ text(" (",row.box.lo.toString,",",row.box.hi.toString,")");
    auto proof = tactic ~ prefix ~ row.box.arguments ~ steps;
    auto law = Collected(display,"ℝ",ns ~ "law" ~ args,"1","fun x => (x : ℝ)",mean,"0","1");
    auto report = Report(law,"BoundedEq",proof,proof,true,"qsym_lazy_mass");
    report.symbolicLaw = length.symbolic;
    report.scalarParameters = lengths;
    report.leanMean = ns ~ "mean" ~ args;
    return report;
}

package Report countedLazy(Arena a, FunctionResult result, string axis, FunctionSyntax* syntax) {
    auto b = result.bindings;
    if (b is null || result.lowered || result.exhausted || result.scalarOnly ||
        !b.integrateContinuous()) return Report.init;
    auto root = result.reduction.output;
    auto ty = b.typePool.view(b.type(root));
    if (ty.kind != TypeKind.distribution || b.typePool.view(ty.fields[0]).kind != TypeKind.real_)
        return Report.init;
    if (!b.containsFixed(root.id)) return flat(a,result,axis);
    CountedPath path;
    auto w = Walk(a,b);
    Rational seed;
    uint initial,ignored;
    if (!path.scalarHeader(w,root.id) || path.vector || !w.pair(w.node(root.id).b,ignored,initial) ||
        !Reader(a,b).constant(initial,seed) || !w.parameter(w.inside(path.stop,BoundOp.distributionDirac),0))
        return Report.init;
    Increment row;
    if (!row.read(a,result,path.row,path)) return Report.init;

    string N;
    AffineRank length;
    Term[] lengths;
    length.symbolic = !a.isNumber(path.count);
    if (length.symbolic) {
        if (syntax is null || !lengthNames(a,path.count,*syntax,lengths,length.n,N)) return Report.init;
    } else {
        length.count = a.number(path.count).re;
        length.n = N = length.count.toString;
    }
    enum ns = "Distribution.Uniform.Spline.";
    auto state = path.upward ? text("(",ns,"up (",N," : ℤ))") : ns ~ "down";
    auto steps = text(" ",state," ",row.choice(row.shift)," u0",row.steps);
    return finish(axis,length,lengths,N,seed,row,"qsym_lazy_core",steps);
}

/// A fully expanded computation has the same step theorem. Infer the
/// initial coordinate from the first translation and verify the law of
/// every subsequent step, without counting repeated subterms as draws.
private Report flat(Arena a, FunctionResult result, string axis) {
    auto b = result.bindings;
    auto w = Walk(a,b);
    auto id = result.reduction.output.id;
    Increment[] rows;
    bool single;
    while (true) {
        auto node = w.node(id);
        if (rows.length && node.op == BoundOp.distributionDirac && w.variable(node.a,0)) break;
        Increment row;
        if (node.op == BoundOp.distributionBind && w.node(node.b).op == BoundOp.lambda &&
                b.typePool.view(b.typePool.view(b.type(b.at(node.b))).fields[0]).kind == TypeKind.real_) {
            auto body = w.node(node.b).a;
            // A trailing map such as x+y is part of the last increment.
            // Preserve the affine map rather than treating y as the state.
            auto point = w.inside(body,BoundOp.distributionDirac);
            if ((point == Walk.absent || w.variable(point,0)) &&
                row.read(a,result,node.a,CountedPath.init,true,!rows.length)) id = body;
            else single = true;
        } else single = true;
        if (single) {
            row = Increment.init;
            if (!row.read(a,result,id,CountedPath.init,true,!rows.length)) return Report.init;
        }
        if (rows.length && (row.p != rows[0].p || row.box != rows[0].box ||
                rows.length > 1 && row.shift != rows[1].shift)) return Report.init;
        rows ~= row;
        if (single) break;
    }
    auto last = rows[$-1];
    auto seed = rows[0].shift - last.shift;
    string steps;
    foreach (i,row; rows) {
        bool terminal = single && i+1 == rows.length;
        steps ~= terminal ? "\n  qsym_lazy_single " : "\n  qsym_lazy_push ";
        steps ~= row.choice(last.shift) ~ (terminal ? "" : " u0") ~ row.steps;
    }
    if (!single) steps ~= "\n  qsym_lazy_done";
    auto length = AffineRank(text(rows.length),false,Rational(cast(long)rows.length));
    return finish(axis,length,null,length.n,seed,last,"qsym_lazy_flat",steps);
}

unittest {
    import qsym.ir : Session;
    import std.string : indexOf, replace;
    auto session = Session.open(), a = session.arena;
    Report check(string source) {
        auto syntax = new FunctionSyntax;
        syntax.preserveInputOrder = true;
        syntax.declare("n:ℕ");
        auto r = syntax.run(a,source);
        assert(!r.exhausted);
        r.bindings.beforePaths(r.reduction);
        return countedLazy(a,r,"j",syntax);
    }
    enum draw = "weightD(λ(u:ℝ).[0≤u∧u≤1]*(1:ℝ),lebesgueD())";
    enum choice = "bindD(" ~ draw ~ ",λ(u:ℝ).addD(scaleD(2/3,δ(0*u)),scaleD(1/3,δ(u))))";
    enum step = "bindD(" ~ choice ~ ",λ(t:ℝ).δ(get(s,1)+t))";
    enum loop = "(μ₀(k:(ℕ×ℝ)→Distribution(ℝ)).λ(s:ℕ×ℝ)." ~
        "if ¬nonzeroZ((get(s,0):ℤ)) then δ(get(s,1)) else " ~
        "bindD(" ~ step ~ ",λ(y:ℝ).k(get(s,0) sub 1,y)))(n,1:ℝ)";
    enum pair = "bindD(" ~ choice ~ ",λ(x:ℝ).bindD(" ~ choice ~ ",λ(y:ℝ).δ(x+y)))";
    assert(check(pair).law.mean == "1/3");
    assert(!check(pair.replace("x+y","x+x")).tactic.length);
    assert(!check(pair.replace("x+y","x*y")).tactic.length);
    auto r = check(loop);
    assert(r.tactic.length && r.law.mean == "1/6·n+1",r.law.display);
    assert(r.law.display.indexOf("∑(j':ℕ)") >= 0);
    assert(check(loop.replace("δ(0*u)","δ(0*u+2)")).law.mean == "3/2·n+1");
    assert(!check(loop.replace("2/3","1/3")).tactic.length);
    assert(!check(loop.replace("sub 1,y","sub 2,y")).tactic.length);
    assert(!check(loop.replace("get(s,1)+t","2*get(s,1)+t")).tactic.length);
    assert(!check(loop.replace("get(s,1)+t","get(s,1)*t")).tactic.length);
    assert(!check(loop.replace("u≤1","u≤2")).tactic.length);
    assert(!check(loop.replace("δ(0*u)","δ(2*u)")).tactic.length);
    assert(!check(loop.replace("then δ(get(s,1))","then δ(2*get(s,1))")).tactic.length);
}
