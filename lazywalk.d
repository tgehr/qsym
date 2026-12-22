module qsym.lazywalk;

import qsym.binding : BoundOp;
import qsym.collected : Collected;
import qsym.drawdata : Definitions, DrawData, splineNames;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Rational, Term;
import qsym.loopproof : RankedLoop;
import qsym.openvalue : OpenEvaluation;
import qsym.orbit : Reader, AffineRank;
import qsym.orderedpath : CountedPath;
import qsym.randomwalkchecked : Walk;
import qsym.realterm : RealTerms, rationalForm;
import qsym.report : ObservedTerms, Report;
import qsym.rowproduct : lengthNames;
import qsym.splinereport : equalWidths, fresh;
import qsym.types : TypeKind;
import qsym.uniformreport : Interval;
import std.conv : text;

@safe:

private enum ns = splineNames ~ "Lazy.";

/// A round that moves the state by `shift`, and with probability `p` by a draw
/// from `box` as well. The choice can stand before or after the draw.
package struct Increment {
    Rational p, shift;
    Interval box;

    /// Read what a program returns. The state is its first variable, or else a
    /// number at the `start`, which is then a part of `shift`.
    bool read(DrawData e, bool start = false) {
        if (!e.known || e.leaves.length != 2) return false;
        auto moving = e.leaves[0].boxes.length ? 0 : 1;
        auto rest = e.leaves[1-moving], move = e.leaves[moving];
        if (move.boxes.length != 1 || move.weight <= Rational(0)) return false;
        // Subtract the drift of the point from both alternatives. What is left
        // is a translated interval.
        p = move.weight;
        shift = rest.constant;
        auto delta = move.constant-shift, draw = move.boxes[0];
        box = Interval(draw.lo+delta,draw.hi+delta);
        return p < Rational(1) && e.rests(shift,p,box,start);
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

// The report on a program that `terms` describe, where the constructor `rounds`
// of `Lazy.Rounds` applies.
private Report finish(string axis, AffineRank length, Term[] lengths, string N, Rational seed, Increment row,
                      ObservedTerms* terms, string rounds, string checks) {
    if (terms is null) return Report.init;
    string mean;
    auto display = mixture(axis,length,seed,row.shift,row.p,row.box,mean);
    auto args = text(" (",N,") (",seed.toString,") (",row.shift.toString,") (",row.p.toString,") (",row.box.lo.toString,",",row.box.hi.toString,")");
    auto d = rationalForm(row.shift).term, q = rationalForm(row.p).term, w = row.box.range;
    auto proof = "(" ~ ns ~ "Rounds." ~ rounds ~ " (d := " ~ d ~ ") (q := " ~ q ~ ") (w := " ~ w ~ ") (evaluated γ ξ ρ) " ~ checks ~ ")";
    terms.law = proof ~ ".reported";
    terms.mean = proof ~ ".average";
    terms.unit = text("(",ns,"Rounds.unit (",N,") (",seed.toString,") ",d," ",q," ",w," rfl)");
    auto law = Collected(display,"ℝ",ns ~ "law" ~ args,"1","fun x => (x : ℝ)",mean,"0","1");
    auto report = Report(law,"BoundedEq",null,null,true);
    report.terms = terms;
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
    RankedLoop loop;
    Increment row;
    if (!loop.read(a,b,root.id,path.count,lengths) || !loop.plain || !loop.step.returns || !row.read(loop.step)) return Report.init;
    return finish(axis,length,lengths,N,seed,row,loop.report("(" ~ seed.toString ~ ")"),"loop","rfl");
}

/// The rounds of a fully expanded computation, or nothing. Verify the law of
/// every one of them, without counting repeated subterms as draws.
package Increment[] rounds(DrawData e) {
    Increment[] rows;
    bool read(DrawData x) {
        auto start = !rows.length;
        if (x.kind == DrawData.Kind.point) return !start && x.walks(0,Rational(0),Rational(0),Interval.init);
        bool add(DrawData x) {
            Increment row;
            if (!row.read(x,start) || !start && (row.p != rows[0].p || row.box != rows[0].box ||
                rows.length > 1 && row.shift != rows[1].shift)) return false;
            rows ~= row;
            return true;
        }
        if (x.kind == DrawData.Kind.bind && add(x.parts[0])) {
            auto length = rows.length;
            if (read(x.parts[1])) return true;
            rows.length = length-1;
        }
        // A trailing map such as x+y is part of the last increment.
        return add(x);
    }
    return e.choice && read(e) ? rows : null;
}

/// Such a computation has the same step theorem as a loop. Infer the initial
/// coordinate from the first translation.
private Report flat(Arena a, FunctionResult result, string axis) {
    auto e = OpenEvaluation(a,result.bindings,new RealTerms,null);
    e.places = ["0"];
    auto p = e.program(result.reduction.output.id);
    auto rows = e.constants.length ? null : rounds(p.data);
    if (!rows.length) return Report.init;
    auto last = rows[$-1];
    auto seed = rows[0].shift - last.shift;
    if (!p.data.walks(rows.length,last.shift,last.p,last.box,true,seed)) return Report.init;
    auto length = AffineRank(text(rows.length),false,Rational(cast(long)rows.length));
    Definitions definitions;
    auto terms = new ObservedTerms;
    terms.claim = "@answer@ = " ~ definitions.add(p.data) ~ ".run [0]";
    terms.definitions = definitions.code;
    terms.evaluation = "Known.same " ~ p.proof ~ " rfl";
    return finish(axis,length,null,length.n,seed,last,terms,"flat (t := " ~ rationalForm(seed).term ~ ")","rfl rfl");
}

unittest {
    import qsym.ir : Session;
    import std.string : indexOf, replace;
    auto session = Session.open(), a = session.arena;
    Report check(string source) {
        auto syntax = new FunctionSyntax;
        syntax.preserveInputOrder = syntax.unfinished = true;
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
    assert(check(pair.replace("x+y","x+x")).terms is null);
    assert(check(pair.replace("x+y","x*y")).terms is null);
    auto r = check(loop);
    assert(r.terms !is null && r.law.mean == "1/6·n+1",r.law.display);
    assert(r.law.display.indexOf("∑(j':ℕ)") >= 0);
    assert(check(loop.replace("δ(0*u)","δ(0*u+2)")).law.mean == "3/2·n+1");
    assert(check(loop.replace("2/3","1/3")).terms is null);
    assert(check(loop.replace("sub 1,y","sub 2,y")).terms is null);
    assert(check(loop.replace("get(s,1)+t","2*get(s,1)+t")).terms is null);
    assert(check(loop.replace("get(s,1)+t","get(s,1)*t")).terms is null);
    assert(check(loop.replace("u≤1","u≤2")).terms is null);
    assert(check(loop.replace("δ(0*u)","δ(2*u)")).terms is null);
    assert(check(loop.replace("then δ(get(s,1))","then δ(2*get(s,1))")).terms is null);
}
