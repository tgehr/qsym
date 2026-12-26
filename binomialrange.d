module qsym.binomialrange;

import qsym.binding : Bindings, BoundOp;
import qsym.functional : FunctionSyntax;
import qsym.report : Report;
import qsym.ir : Arena, Builtin, Op, Rational, Sort, Term;
import qsym.randomwalkchecked : Walk;

/// Check that both powers refer to the same row as the coefficient.
private bool powerPair(Walk w, uint weight, out uint n, out uint i,
                       out uint p, out uint q) @safe {
    auto product = w.node(weight), left = w.node(product.a);
    if (!w.primitive(weight,Op.mul) || !w.primitive(product.a,Op.mul) ||
        !w.builtin(left.b,Builtin.powRN) || !w.builtin(product.b,Builtin.powRN)) return false;
    auto choose = left.a;
    foreach (castOp; [Builtin.castQR,Builtin.castZQ,Builtin.castNZ]) {
        if (!w.builtin(choose,castOp)) return false;
        choose = w.node(choose).a;
    }
    auto coeff = w.node(choose), first = w.node(left.b), rest = w.node(product.b);
    i = coeff.b;
    if (coeff.op != BoundOp.chooseN || w.node(coeff.a).op != BoundOp.scalar ||
        first.b != i || !w.builtin(rest.b,Builtin.subN) ||
        w.node(rest.b).a != coeff.a || w.node(rest.b).b != i ||
        w.node(first.a).op != BoundOp.scalar || w.node(rest.a).op != BoundOp.scalar) return false;
    n = coeff.a;
    p = first.a;
    q = rest.a;
    return true;
}

/// The finite kernel and the sum of independent Bernoulli trials have
/// identical scalar observations. Check every factor, both endpoints of
/// the range, the reported atom, and the possible outer failure marker.
/// In particular a free parameter is not itself evidence of a precondition.
package bool binomialRange(Arena a, Bindings b, uint id, out Term length,
                            out Rational probability, out uint parameter) @safe {
    import qsym.simplify : simplify;
    auto w = Walk(a,b);
    auto outer = w.node(id);
    bool guarded = outer.op == BoundOp.conditional;
    if (guarded && (!w.failure(outer.c) || w.node(outer.a).op != BoundOp.scalar)) return false;
    auto rows = w.node(guarded ? outer.b : id);
    if (rows.op != BoundOp.distributionRange || w.node(rows.a).op != BoundOp.scalar) return false;
    auto row = w.node(w.inside(rows.b,BoundOp.lambda));
    auto i = w.success(row.b);
    if (row.op != BoundOp.distributionScale || !w.variable(i,0)) return false;

    uint n, index, yes, no;
    if (!powerPair(w,row.a,n,index,yes,no) || index != i) return false;
    length = a.at(w.node(n).data);
    auto bound = a.at(w.node(rows.a).data);
    if (bound != simplify(a,a.add(length,a.natural_(1))).output) return false;

    auto p = a.at(w.node(yes).data), q = a.at(w.node(no).data);
    if (guarded) {
        if (!w.scalar(yes,Op.variable,Sort.real_) || q != a.sub(a.real_(1),p) ||
            a.at(w.node(outer.a).data) != a.and_(a.le(a.real_(0),p),a.le(p,a.real_(1)))) return false;
        parameter = yes;
    } else {
        // Closed rationals retain exact casts to ℝ inside a binder.
        Term literal(Term t) {
            foreach (op; [Builtin.castQR,Builtin.castZQ,Builtin.castNZ]) {
                auto v = a.view(t);
                if (v.op == Op.builtin && v.value == op) t = a.viewChild(t,0);
            }
            return t;
        }
        p = literal(p);
        q = literal(q);
        if (!a.isNumber(p) || !a.isNumber(q)) return false;
        parameter = uint.max;
        probability = a.number(p).re;
        if (probability < Rational(0) || probability > Rational(1) ||
            !(probability+a.number(q).re).one) return false;
    }
    return true;
}

private enum rangeNS = "Distribution.BinaryWalk.RangeWeights.";

/// Index arithmetic is independent of the row weight. Preserve the order
/// of operations in the proof, but collect the offset and stride for display.
private struct AffineIndex {
    uint start, step;
    string proof;
}

private AffineIndex affineIndex(Walk w, uint i, ref uint remaining) @safe {
    import std.conv : text;
    if (!remaining) return AffineIndex.init;
    --remaining;
    if (w.variable(i,0)) return AffineIndex(0,1,rangeNS ~ "index");
    uint k;
    if (w.natural(i,k)) return AffineIndex(k,0,text("(",rangeNS,"constant ",k,")"));
    auto node = w.node(i);
    ulong s,b;
    string proof;
    if (w.builtin(i,Builtin.addN)) {
        auto l = affineIndex(w,node.a,remaining), r = affineIndex(w,node.b,remaining);
        if (!l.proof.length || !r.proof.length) return AffineIndex.init;
        s = cast(ulong)l.start + r.start;
        b = cast(ulong)l.step + r.step;
        proof = text("(",rangeNS,"add ",l.proof," ",r.proof,")");
    } else if (w.builtin(i,Builtin.mulN)) {
        bool left = w.natural(node.a,k);
        if (!left && !w.natural(node.b,k)) return AffineIndex.init;
        auto x = affineIndex(w,left ? node.b : node.a,remaining);
        if (!x.proof.length) return AffineIndex.init;
        s = cast(ulong)k*x.start;
        b = cast(ulong)k*x.step;
        proof = left ? text("(",rangeNS,"left ",k," ",x.proof,")") :
            text("(",rangeNS,"right ",x.proof," ",k,")");
    }
    if (s > uint.max || b > uint.max) return AffineIndex.init;
    return AffineIndex(cast(uint)s,cast(uint)b,proof);
}

/// Read finite rows after cancellation, including casts and the domain
/// guard of a partial subtraction. The returned proof still describes
/// exactly the kernel before observing it against a terminal test.
package Report reducedRange(Arena a, Bindings b, uint id, string axis, ref FunctionSyntax syntax) {
    import qsym.ir : Number, BigInt;
    import qsym.randomwalk : binaryLaw, WalkSource;
    import qsym.report : ObservedTerms;
    import qsym.rowproduct : lengthNames;
    import std.conv : text;
    auto w = Walk(a,b);
    auto rows = w.node(id);
    if (rows.op != BoundOp.distributionRange || !w.naturalTerm(rows.a)) return Report.init;
    auto row = w.node(w.inside(rows.b,BoundOp.lambda));
    bool guarded = row.op == BoundOp.guard;
    uint n = uint.max, i = uint.max;
    if (guarded) {
        if (!w.builtin(row.a,Builtin.leN)) return Report.init;
        auto test = w.node(row.a);
        n = test.b;
        i = test.a;
        row = w.node(row.b);
    }
    if (row.op != BoundOp.distributionScale) return Report.init;
    uint fuel = 96;
    auto value = affineIndex(w,w.success(row.b),fuel);
    if (!value.step) return Report.init;
    uint strip(uint x,Builtin op) { return w.builtin(x,op) ? w.node(x).a : uint.max; }
    uint casted(uint x) { return strip(strip(x,Builtin.castZQ),Builtin.castNZ); }
    bool choose(uint x) {
        auto coeff = w.node(x);
        if (coeff.op != BoundOp.chooseN || guarded && (n != coeff.a || i != coeff.b)) return false;
        n = coeff.a;
        i = coeff.b;
        return w.naturalTerm(n);
    }
    string sizeProof(Term term) {
        if (!fuel) return null;
        --fuel;
        auto view = a.view(term);
        if (view.op == Op.variable) return text("(",rangeNS,"nat (ξ.natural ",view.value,"))");
        if (a.isNumber(term)) return text("(",rangeNS,"nat ",a.number(term).re,")");
        if (view.op != Op.builtin) return null;
        if (view.value == Builtin.divN) {
            auto d = a.viewChild(term,1);
            if (!a.isNumber(d) || a.number(d).re < Rational(1)) return null;
            auto x = sizeProof(a.viewChild(term,0));
            if (!x.length) return null;
            return text("(",rangeNS,"quotient ",x," ",a.number(d).re-Rational(1),")");
        }
        auto op = view.value == Builtin.addN ? "plus" : view.value == Builtin.mulN ? "times" :
            view.value == Builtin.powNN ? "power" : null;
        if (!op.length) return null;
        auto x = sizeProof(a.viewChild(term,0)), y = sizeProof(a.viewChild(term,1));
        if (!x.length || !y.length) return null;
        return text("(",rangeNS,op," ",x," ",y,")");
    }
    auto weight = w.node(row.a);
    Rational p;
    string lemma, extra, bias;
    uint sizeId, indexId, first, rest;
    if (powerPair(w,row.a,sizeId,indexId,first,rest)) {
        if (guarded && (n != sizeId || i != indexId)) return Report.init;
        n = sizeId;
        i = indexId;
        bool rational(uint x, out Rational q) {
            auto raw = a.at(w.node(x).data), v = a.view(raw);
            if (v.op != Op.builtin || v.value != Builtin.castQR) return false;
            auto t = a.viewChild(raw,0);
            if (!a.isNumber(t)) return false;
            q = a.number(t).re;
            return q > Rational(0) && q < Rational(1);
        }
        Rational q;
        if (!rational(first,p) || !rational(rest,q) || !(p+q).one) return Report.init;
        if (p == q) lemma = "fairPair";
        else {
            lemma = "weighted";
            bias = text("((",p," : ℚ) : ℝ)");
            extra = text(" (",p,") (",q,") rfl");
        }
    } else if (w.primitive(row.a,Op.mul)) {
        if (!choose(casted(strip(weight.a,Builtin.castQR))) || !w.builtin(weight.b,Builtin.powRN)) return Report.init;
        auto power = w.node(weight.b), sub = w.node(power.b);
        if (!w.builtin(power.b,Builtin.subN) || sub.a != n || sub.b != i ||
            w.node(power.a).op != BoundOp.scalar) return Report.init;
        auto zero = a.at(w.node(power.a).data);
        foreach (op; [Builtin.castQR,Builtin.castZQ,Builtin.castNZ]) {
            auto v = a.view(zero);
            if (v.op != Op.builtin || v.value != op) return Report.init;
            zero = a.viewChild(zero,0);
        }
        if (zero != a.natural_(0)) return Report.init;
        p = Rational(1);
        lemma = "lastPoint";
    } else if (w.builtin(row.a,Builtin.castQR)) {
        if (w.builtin(weight.a,Builtin.mulQ)) {
            auto product = w.node(weight.a);
            bool swapped = w.node(product.a).op == BoundOp.scalar;
            auto factor = swapped ? product.a : product.b;
            if (!choose(casted(swapped ? product.b : product.a)) || w.node(factor).op != BoundOp.scalar)
                return Report.init;
            auto power = a.at(w.node(factor).data), size = a.at(w.node(n).data);
            auto v = a.view(power);
            p = Rational(1)/Rational(2);
            extra = text(" ",swapped," ");
            if (a.isNumber(size)) {
                auto k = a.number(size).re;
                if (v.op == Op.pow) {
                    auto base = a.viewChild(power,0);
                    if (Rational(v.value) != k || !a.isNumber(base) || a.number(base).re != p) return Report.init;
                } else {
                    if (!a.isNumber(power) || !k.small || k.integer > 1024) return Report.init;
                    auto q = a.number(power).re;
                    if (q.numerator != 1 || q.denominator != (BigInt(1) << cast(uint)k.integer)) return Report.init;
                }
                extra ~= text("(",rangeNS,"fixedHalf ",k,")");
            } else {
                if (v.op != Op.builtin || v.value != Builtin.powQN) return Report.init;
                auto base = a.viewChild(power,0), exponent = a.viewChild(power,1);
                if (!a.isNumber(base)) return Report.init;
                auto e = sizeProof(exponent);
                if (!e.length) return Report.init;
                if (size == exponent && a.number(base).re == p) {
                    extra ~= text("(",rangeNS,"half ",e,")");
                } else {
                    // Multiplication in the exponent can be pushed into the base.
                    auto len = a.view(size);
                    if (len.op != Op.builtin || len.value != Builtin.mulN || a.viewChild(size,1) != exponent)
                        return Report.init;
                    auto d = a.viewChild(size,0);
                    if (!a.isNumber(d) || !a.number(d).re.small) return Report.init;
                    auto count = a.number(d).re.integer;
                    if (count <= 0 || count > 64) return Report.init;
                    auto block = Rational(1);
                    foreach (_; 0 .. count) block = block * p;
                    if (a.number(base).re != block) return Report.init;
                    extra ~= text("(",rangeNS,"grouped ",count," ",e,")");
                }
            }
            lemma = "equal";
        } else {
            auto mask = casted(weight.a), test = w.node(mask);
            uint k;
            if (!guarded || !w.primitive(mask,Op.mask) || !w.natural(test.b,k) || k != 1 ||
                !w.primitive(test.a,Op.not_) || strip(w.node(test.a).a,Builtin.nonzeroN) != i) return Report.init;
            p = Rational(0);
            lemma = "firstPoint";
        }
    } else return Report.init;
    if (!w.naturalTerm(n) || !w.variable(i,0)) return Report.init;
    auto length = a.at(w.node(n).data), bound = a.at(w.node(rows.a).data);
    auto successor = a.add(length,a.natural_(1));
    string boundProof;
    if (a.isNumber(length) && a.isNumber(bound) && a.number(length).re+Rational(1) == a.number(bound).re) {
        boundProof = sizeProof(bound);
    } else if (bound == successor) {
        boundProof = sizeProof(bound);
    } else {
        // (m + d) + 1 is definitionally m + (d+1) for a literal d.
        auto len = a.view(length);
        if (len.op != Op.builtin || len.value != Builtin.addN || !a.isNumber(a.viewChild(length,1)))
            return Report.init;
        auto d = a.number(a.viewChild(length,1)).re + Rational(1);
        if (bound != a.add(a.viewChild(length,0),a.number(Number(d),Sort.natural))) return Report.init;
        auto x = sizeProof(a.viewChild(length,0));
        if (!x.length) return Report.init;
        boundProof = text("(",rangeNS,"offset ",x," ",a.number(a.viewChild(length,1)).re,")");
    }
    string size, N;
    Term[] parameters;
    if (!lengthNames(a,length,syntax,parameters,size,N) || parameters.length) return Report.init;
    auto aProof = sizeProof(length);
    if (!aProof.length || !boundProof.length) return Report.init;
    auto result = binaryLaw(axis,size,N,p,1,value.start,value.step,WalkSource.markedRange,null,bias);
    if (!result.available) return Report.init;
    auto marked = text("(",rangeNS,lemma," ",aProof," ",boundProof," ",guarded," ",value.proof,extra,")");
    auto terms = new ObservedTerms;
    terms.program = true;
    terms.law = marked ~ ".1";
    terms.failure = marked ~ ".2.2";
    terms.mean = p.zero || p.one ?
        text("(fun h => Distribution.BinaryWalk.projectedMean ",marked," h rfl)") :
        text("(fun _ => ",rangeNS,bias.length ? "weightedMean " : "equalMean ",value.start," ",value.step," ",N,
            bias.length ? text(" (",p,")") : "", " ",marked,")");
    if (!p.zero && !p.one)
        result.leanMean = text("((",value.start," : ℕ) : ℝ) + ((",value.step," : ℕ) : ℝ)*",bias.length ? bias : "(1/2)","*((",N," : ℕ) : ℝ)");
    result.relation = "Normalized";
    result.tactic = result.meanTactic = null;
    result.terms = terms;
    return result;
}

unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    bool recognized(string bound = "n+1", string atom = "i", string power = "n sub i",
                    string complement = "1-p", string condition = "0≤p∧p≤1") {
        FunctionSyntax syntax;
        syntax.declare("n:ℕ");
        syntax.declare("p:ℝ");
        auto term = "if " ~ condition ~ " then rangeD(" ~ bound ~ ",λ(i:ℕ)." ~
            "scaleD((choose(n,i):ℝ)*p^i*(" ~ complement ~ ")^(" ~ power ~ "),δ(δ(" ~ atom ~ "))))" ~
            " else δ(zeroD(ℕ))";
        auto result = syntax.run(a,term);
        uint parameter;
        Term length;
        Rational q;
        return binomialRange(a,result.bindings,result.reduction.output.id,length,q,parameter);
    }
    assert(recognized());
    assert(!recognized("n"));
    assert(!recognized("n+1","i+1"));
    assert(!recognized("n+1","i","i sub n"));
    assert(!recognized("n+1","i","n sub i","p"));
    assert(!recognized("n+1","i","n sub i","1-p","p≤1"));
}

unittest {
    import qsym.ir : Session;
    import qsym.simplify : DensityMode, Options;
    auto session = Session.open(), a = session.arena;
    Report read(string weight, string output = "i", string bound = "n+1") {
        FunctionSyntax syntax;
        syntax.preserveInputOrder = true;
        syntax.declare("n:ℕ");
        auto term = "rangeD(" ~ bound ~ ",λ(i:ℕ).scaleD(" ~ weight ~ ",δ(δ(" ~ output ~ "))))";
        auto result = syntax.run(a,term,[],Options(DensityMode.preserve,true));
        return reducedRange(a,result.bindings,result.reduction.output.id,"r",syntax);
    }
    enum w = "(choose(n,i):ℝ)*((1/3:ℚ):ℝ)^i*((2/3:ℚ):ℝ)^(n sub i)";
    auto law = read(w,"3*i+2");
    assert(law.available && law.terms !is null && law.law.mean == "2+n",law.law.display);
    assert(!read(w,"i","n").available);
    assert(!read(w,"i*i").available);
    import std.string : replace;
    assert(!read(w.replace("2/3","1/3")).available);
    assert(!read(w.replace("n sub i","i sub n")).available);
    assert(!read(w.replace("choose(n,i)","choose(n,i+1)")).available);
}
