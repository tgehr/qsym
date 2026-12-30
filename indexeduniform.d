/// Observe a checked finite uniform draw followed by an affine map.
/// Track the empty case independently of the returned integer.
module qsym.indexeduniform;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Builtin, Op, Sort, Term;
import qsym.report : ObservedTerms, Report;
import qsym.spec : leanSort;
import std.conv : text;

@safe:
private enum ns = "Distribution.IndexedUniform.";

// Keep casts and arithmetic in exactly the order in which the proof
// constructs the value. Simplify neutral elements in the display.
private struct Value {
    string shown, lean;
    bool sum;
    Value[] children;
    bool product;
    string factor() const { return sum ? "(" ~ shown ~ ")" : shown; }
    Value plus(Value y) {
        auto s = shown == "0" ? y.shown : y.shown == "0" ? shown :
            shown ~ (y.shown[0] == '-' ? "" : "+") ~ y.shown;
        return Value(s,"(" ~ lean ~ " + " ~ y.lean ~ ")",
            shown == "0" ? y.sum : y.shown == "0" ? sum : true, [this,y]);
    }
    Value times(Value y) {
        auto s = shown == "0" || y.shown == "0" ? "0" :
            shown == "1" ? y.shown : y.shown == "1" ? shown :
            shown == "-1" && y.shown[0] != '-' ? "-" ~ y.factor :
            factor ~ "·" ~ y.factor;
        return Value(s,"(" ~ lean ~ " * " ~ y.lean ~ ")",
            shown == "1" ? y.sum : y.shown == "1" && sum, [this,y],true);
    }
}
private enum zero = Value("0","0");
private enum one = Value("1","1");

private struct Scalar { Value value; string proof; }
private struct Line { Value bias, slope; string proof; }

private struct Read {
    Arena a;
    Bindings b;
    FunctionSyntax syntax;
    uint budget = 192;

    BoundNode node(uint i) { return b.node(b.at(i)); }
    bool local(uint i) { auto q = node(i); return q.op == BoundOp.variable && !q.data; }
    bool call(Term t, Builtin f) {
        auto n = a.view(t);
        return n.op == Op.builtin && n.value == f;
    }
    bool primitive(BoundNode q, Builtin f) {
        return q.op == BoundOp.primitive && call(a.at(q.data), f);
    }

    // Evaluate the affine midpoint in the same polynomial normal form
    // as the certificate. Decline this presentation for larger products.
    void compact(ref Report report, bool nat, bool full, Value size, Value lo, Line map) {
        import qsym.ir : Rational;
        import qsym.realterm : RealForm, RealTerms, rationalForm;
        import std.ascii : isDigit;
        import std.algorithm : all;
        alias Q = Rational;
        RealTerms r;
        Value[] names;
        RealForm atom(Value x, string z) {
            auto n = r.atoms.length;
            auto y = r.atom(z,z,null);
            if (r.atoms.length > n) names ~= x;
            return y;
        }
        RealForm castReal(Value x, out string proof) {
            if (x.children.length) {
                string h, k;
                auto u = castReal(x.children[0],h), v = castReal(x.children[1],k);
                proof = "(" ~ ns ~ (x.product ? "times " : "plus ") ~ h ~ " " ~ k ~ ")";
                return x.product ? r.multiplied(u,v) : r.added(u,v);
            }
            proof = "(" ~ ns ~ "asReal " ~ x.lean ~ ")";
            auto t = x.shown;
            if (t.length && t[t[0]=='-' .. $].all!isDigit) {
                auto y = rationalForm(Q(t));
                y.term = "(.int (" ~ t ~ "))";
                return y;
            }
            return atom(x,"(" ~ x.lean ~ " : ℝ)");
        }
        string hw, ha, hb, hd;
        RealForm w;
        if (nat && size.children.length && !size.product) {
            RealForm natural(Value v) {
                if (!v.shown.all!isDigit) return atom(v,"((" ~ v.lean ~ " : ℤ) : ℝ)");
                auto y = rationalForm(Q(v.shown));
                y.term = "(.int (" ~ v.shown ~ "))";
                return y;
            }
            w = r.added(natural(size.children[0]),natural(size.children[1]));
            hw = "(" ~ ns ~ "activeSum " ~ size.children[0].lean ~ " " ~ size.children[1].lean ~ ")";
        } else {
            w = nat ? atom(size,"(" ~ size.lean ~ " : ℝ)") : castReal(size,hw);
            hw = "(" ~ ns ~ (nat ? "activeNat " ~ size.lean : "activeInt " ~ hw) ~ ")";
        }
        auto a0 = castReal(lo,ha), b0 = castReal(map.bias,hb), d = castReal(map.slope,hd);
        auto two = rationalForm(Q(2));
        auto half = r.divided(r.subtracted(w,rationalForm(Q(1))),two);
        auto raw = r.added(b0,r.multiplied(d,r.added(a0,half)));
        auto normalized = r.summed(raw);
        if (!normalized.term.length) return;
        bool fraction;
        foreach (p; normalized.poly.parts) if (!p.factor.integral) fraction = true;
        auto top = fraction ? r.summed(normalized.poly.scaled(Q(2))) : normalized;
        Value sum = zero;
        foreach (p; top.poly.parts) {
            auto v = Value(p.factor.toString);
            if (p.monomial.length) v = v.times(names[p.monomial[0].variable/2]);
            sum = sum.plus(v);
        }
        auto mean = fraction ? sum.factor ~ "/2" : sum.shown;
        auto out_ = fraction ? r.divided(top,two) : top;
        report.leanMean = out_.expression;
        report.law.mean = full ? mean : "if 0<" ~ size.shown ~ " then " ~ mean ~ " else ⊥";
        report.terms.mean = "(" ~ ns ~ "compact " ~ hw ~ " " ~ ha ~ " " ~ hb ~ " " ~ hd ~
            "\n        " ~ r.equal(raw,out_) ~ ")";
    }

    /// Read total endpoint expressions. Every operation has an
    /// explicit evaluation proof, even a conversion between exact sorts.
    Scalar scalar(Term t) {
        if (!budget) return Scalar.init;
        --budget;
        auto n = a.view(t);
        if (n.sort != Sort.integer && n.sort != Sort.natural &&
            n.sort != Sort.real_ && n.sort != Sort.rational) return Scalar.init;
        Value v;
        if (n.op == Op.variable) {
            if (n.value >= syntax.scalar.variables.length || !syntax.scalar.variables[n.value].name.length) return Scalar.init;
            v = Value(syntax.scalar.variables[n.value].name,text("(ξ.",leanSort(n.sort)," ",n.value,")"));
        } else if (a.isNumber(t)) {
            auto r = a.number(t).re.toString;
            auto type = n.sort == Sort.integer ? "ℤ" : n.sort == Sort.natural ? "ℕ" :
                n.sort == Sort.real_ ? "ℝ" : "ℚ";
            auto literal = n.sort == Sort.real_ ? "(" ~ r ~ (n.op == Op.realLit ? " : ℤ)" : " : ℚ)") : r;
            v = Value(r,"(" ~ literal ~ " : " ~ type ~ ")");
        } else if (n.op == Op.builtin && n.arity) {
            auto f = cast(Builtin)n.value;
            auto x = scalar(a.viewChild(t,0));
            if (!x.proof.length) return Scalar.init;
            auto name = "Functions." ~ text(f);
            if (n.arity == 2) {
                bool plus = f == Builtin.addZ || f == Builtin.addN || f == Builtin.addQ;
                if (!plus && f != Builtin.mulZ && f != Builtin.mulN && f != Builtin.mulQ) return Scalar.init;
                auto y = scalar(a.viewChild(t,1));
                if (!y.proof.length) return Scalar.init;
                return Scalar(plus ? x.value.plus(y.value) : x.value.times(y.value),
                    "(Known.apply₂ " ~ name ~ " " ~ x.proof ~ " " ~ y.proof ~ " trivial)");
            }
            v = x.value;
            switch (f) {
                case Builtin.castNZ, Builtin.castZQ, Builtin.castQR:
                    v.children = null;
                    v.lean = "(" ~ v.lean ~ " : " ~ (f == Builtin.castNZ ? "ℤ" : f == Builtin.castZQ ? "ℚ" : "ℝ") ~ ")";
                    break;
                case Builtin.floorR, Builtin.ceilR:
                    auto floor = f == Builtin.floorR;
                    v = Value((floor ? "floor(" : "ceil(") ~ v.shown ~ ")",
                        (floor ? "⌊" : "⌈") ~ v.lean ~ (floor ? "⌋" : "⌉"));
                    break;
                default: return Scalar.init;
            }
            return Scalar(v,"(Known.apply " ~ name ~ " " ~ x.proof ~ " trivial)");
        } else return Scalar.init;
        return Scalar(v,"(Eq.refl (some " ~ v.lean ~ "))");
    }

    // An affine map may have moved beneath the range. Recover its
    // coefficients in the ordinary scalar evaluator and check the map
    // at a fresh index instead of prescribing a syntax for the terms.
    Line inside(uint id) {
        import qsym.ir : Rational;
        import qsym.openvalue : OpenEvaluation, OpenValue;
        import qsym.realterm : RealTerms;
        auto r = new RealTerms;
        auto e = OpenEvaluation(a,b,r,null);
        e.variables = [e.exactVariable("i",Sort.natural)];
        auto x = e.term(id);
        Rational m, c;
        if (x.kind != OpenValue.Kind.exact || !x.plain || !x.form.poly.affine(0,m,c) ||
            !m.integral || !c.integral || m.zero) return Line.init;
        auto i = e.embedding(r.index("i"),"i","rfl",Sort.natural,Sort.integer);
        auto product = e.combined(false,e.numeral(m,Sort.integer),i,Sort.integer);
        auto formula = e.combined(true,e.numeral(c,Sort.integer),product,Sort.integer);
        auto h = e.evaluates(id,formula);
        if (!h.length) return Line.init;
        Value number(Rational q) { return Value(q.toString,"(" ~ q.toString ~ " : ℤ)"); }
        return Line(number(c),number(m),"(fun i => " ~ h ~ ")");
    }

    Scalar start(uint id) {
        if (!budget) return Scalar.init;
        --budget;
        auto t = node(id);
        if (primitive(t,Builtin.castNZ)) {
            if (local(t.a)) return Scalar(zero,ns ~ "Start.index");
            auto add = node(t.a);
            if (!primitive(add,Builtin.addN)) return Scalar.init;
            auto left = local(add.b);
            auto shift = node(left ? add.a : add.b);
            if ((!left && !local(add.a)) || shift.op != BoundOp.scalar) return Scalar.init;
            auto x = scalar(a.at(shift.data));
            if (!x.proof.length) return Scalar.init;
            x.value.children = null;
            x.value.lean = "(" ~ x.value.lean ~ " : ℤ)";
            x.proof = "(" ~ ns ~ (left ? "Start.natLeft " : "Start.natRight ") ~ x.proof ~ ")";
            return x;
        }
        if (!primitive(t,Builtin.addZ)) return Scalar.init;
        auto left = node(t.a).op == BoundOp.scalar;
        auto term = node(left ? t.a : t.b);
        if (term.op != BoundOp.scalar) return Scalar.init;
        auto x = scalar(a.at(term.data)), y = start(left ? t.b : t.a);
        if (!x.proof.length || !y.proof.length) return Scalar.init;
        if (!left) { auto z = x; x = y; y = z; }
        return Scalar(x.value.plus(y.value),"(" ~ ns ~ (left ? "Start.left " : "Start.right ") ~ x.proof ~ " " ~ y.proof ~ ")");
    }

    Line image(uint id) {
        if (!budget) return Line.init;
        --budget;
        auto t = node(id);
        if (local(id)) return Line(zero,one,ns ~ "Line.identity");
        if (t.op == BoundOp.scalar) {
            auto s = scalar(a.at(t.data));
            return !s.proof.length ? Line.init : Line(s.value,zero,"(" ~ ns ~ "Line.constant " ~ s.proof ~ ")");
        }
        if (primitive(t,Builtin.addZ)) {
            auto x = image(t.a), y = image(t.b);
            if (!x.proof.length || !y.proof.length) return Line.init;
            return Line(x.bias.plus(y.bias),x.slope.plus(y.slope),"(" ~ ns ~ "Line.add " ~ x.proof ~ " " ~ y.proof ~ ")");
        }
        if (!primitive(t,Builtin.mulZ)) return Line.init;
        auto left = node(t.a).op == BoundOp.scalar;
        auto m = node(left ? t.a : t.b);
        if (m.op != BoundOp.scalar) return Line.init;
        auto c = scalar(a.at(m.data)), x = image(left ? t.b : t.a);
        if (!c.proof.length || !x.proof.length) return Line.init;
        return left ? Line(c.value.times(x.bias),c.value.times(x.slope),"(" ~ ns ~ "Line.left " ~ c.proof ~ " " ~ x.proof ~ ")") :
            Line(x.bias.times(c.value),x.slope.times(c.value),"(" ~ ns ~ "Line.right " ~ x.proof ~ " " ~ c.proof ~ ")");
    }

    // Reify the verified affine fragment under the two continuation binders.
    string expression(uint id) {
        import qsym.readable : readableScalar;
        auto q = node(id);
        if (local(id)) return "(.var .here)";
        if (q.op == BoundOp.scalar) return "(.scalar " ~ readableScalar(a,q.data) ~ ")";
        auto op = primitive(q,Builtin.mulZ) ? "mulZ" : "addZ";
        return "(.binary (a := .scalar .integer) (b := .scalar .integer) Functions." ~ op ~
            ".apply " ~ expression(q.a) ~ " " ~ expression(q.b) ~ ")";
    }

    bool failure(uint id) {
        auto t = node(id);
        return t.op == BoundOp.distributionDirac && node(t.a).op == BoundOp.distributionZero;
    }
    uint tagged(uint id) {
        auto t = node(id);
        if (t.op != BoundOp.distributionDirac || node(t.a).op != BoundOp.distributionDirac) return uint.max;
        return node(t.a).a;
    }
    /// The failure marker must be preserved. Neither the zero test nor
    /// an arbitrary continuation may be discarded by this observer.
    uint continuation(uint id) {
        auto f = node(id);
        if (f.op != BoundOp.lambda) return uint.max;
        auto choice = node(f.a);
        if (choice.op != BoundOp.conditional || !failure(choice.b)) return uint.max;
        auto test = node(choice.a);
        if (test.op != BoundOp.primitive || a.view(a.at(test.data)).op != Op.not_) return uint.max;
        auto nz = node(test.a);
        if (nz.op != BoundOp.primitive || a.view(a.at(nz.data)).op != Op.nonzero) return uint.max;
        auto mass = node(nz.a), bind = node(choice.c);
        if (mass.op != BoundOp.distributionMass || !local(mass.a) ||
            bind.op != BoundOp.distributionBind || !local(bind.a) || node(bind.b).op != BoundOp.lambda) return uint.max;
        return tagged(node(bind.b).a);
    }

    // A positive summand suffices for a natural count. Do not infer
    // positivity merely from the absence of a guard.
    string positive(Term t) {
        if (a.isNumber(t))
            return a.number(t).re.zero ? null : "(of_decide_eq_true rfl)";
        if (!call(t,Builtin.addN)) return null;
        auto p = positive(a.viewChild(t,0));
        if (p.length) return "(" ~ ns ~ "posLeft " ~ p ~ ")";
        p = positive(a.viewChild(t,1));
        return p.length ? "(" ~ ns ~ "posRight " ~ p ~ ")" : null;
    }

    /// Require the same size in the guard, the range and the scaling.
    Scalar count(Term guard, Term length, Term weight, bool full, out bool nat) {
        if (full || call(guard,Builtin.nonzeroN)) {
            nat = true;
            foreach (op; [Builtin.castQR,Builtin.invQ,Builtin.castZQ,Builtin.castNZ]) {
                if (!call(weight,op)) return Scalar.init;
                weight = a.viewChild(weight,0);
            }
            if (weight != length || !full && a.viewChild(guard,0) != length) return Scalar.init;
            return scalar(length);
        }
        if (a.view(guard).op != Op.nonzero || !call(length,Builtin.floorN) ||
            a.view(weight).op != Op.inv) return Scalar.init;
        auto size = a.viewChild(guard,0);
        if (a.viewChild(length,0) != size || a.viewChild(weight,0) != size ||
            !call(size,Builtin.maxR) || a.viewChild(size,0) != a.real_(0)) return Scalar.init;
        auto width = a.viewChild(size,1);
        foreach (op; [Builtin.castQR,Builtin.castZQ]) {
            if (!call(width,op)) return Scalar.init;
            width = a.viewChild(width,0);
        }
        return scalar(width);
    }
}

package Report indexedUniform(Arena a, FunctionResult result, string axis, ref FunctionSyntax syntax) {
    auto b = result.bindings;
    if (b is null || result.exhausted || result.scalarOnly || result.lowered ||
        outcomeType(result,true) != b.scalarType(Sort.integer)) return Report.init;
    auto read = Read(a,b,syntax);
    auto root = b.node(result.reduction.output);
    bool mapped = root.op == BoundOp.distributionBind;
    auto choice = mapped ? read.node(root.a) : root;
    bool full = !mapped && choice.op == BoundOp.distributionRange;
    if (!full && (choice.op != BoundOp.conditional || !read.failure(choice.c))) return Report.init;
    auto range = full ? choice : read.node(choice.b);
    if (range.op != BoundOp.distributionRange || read.node(range.b).op != BoundOp.lambda) return Report.init;
    Term guard;
    if (!full) {
        auto g = read.node(choice.a);
        if (g.op != BoundOp.scalar) return Report.init;
        guard = a.at(g.data);
    }
    auto scale = read.node(read.node(range.b).a), n = read.node(range.a);
    if (scale.op != BoundOp.distributionScale || n.op != BoundOp.scalar ||
        read.node(scale.a).op != BoundOp.scalar) return Report.init;
    auto before = read.tagged(scale.b), after = mapped ? read.continuation(root.b) : 0;
    if (before == uint.max || after == uint.max) return Report.init;
    bool nat;
    auto width = read.count(guard,a.at(n.data),a.at(read.node(scale.a).data),full,nat);
    if (!width.proof.length) return Report.init;
    auto lo = read.start(before), map = mapped ? read.image(after) : Line(zero,one,ns ~ "Line.identity");
    bool pushed = full && !lo.proof.length;
    if (pushed) {
        lo.value = zero;
        map = read.inside(before);
    }
    if ((!pushed && !lo.proof.length) || !map.proof.length || map.slope.shown == "0") return Report.init;

    auto live = full ? read.positive(a.at(n.data)) : null;
    if (full && !live.length) return Report.init;
    auto i = "i";
    bool taken() { foreach (p; syntax.scalar.variables) if (p.name == i) return true; return i == axis; }
    while (taken()) i ~= "₁";
    auto size = width.value, valid = "0<" ~ size.shown;
    auto point = map.bias.plus(map.slope.times(lo.value.plus(Value(i)))).shown;
    auto factor = (full ? "" : "[" ~ valid ~ "]·") ~ "∑(" ~ i ~ ":ℕ). [" ~ i ~ "<" ~ size.shown ~ "]·" ~ size.factor ~ "⁻¹·";
    auto mean = map.bias.plus(map.slope.times(lo.value.plus(Value("(" ~ size.shown ~ "-1)/2")))).shown;
    auto N = nat ? size.lean : "(Int.toNat " ~ size.lean ~ ")";
    auto args = lo.value.lean ~ " " ~ map.bias.lean ~ " " ~ map.slope.lean;
    auto points = N ~ " (" ~ ns ~ "point " ~ args ~ ")";
    auto law = Collected(factor ~ "δ(" ~ point ~ ")[@axis@]","ℤ",ns ~ "rows " ~ points,
        "1","fun z => (z : ℝ)",full ? mean : "if " ~ valid ~ " then " ~ mean ~ " else ⊥",
        full ? "0" : "[" ~ size.shown ~ "≤0]",full ? "1" : "[" ~ valid ~ "]");
    law.latticePMF = factor ~ "[@axis@=" ~ point ~ "]";
    auto terms = new ObservedTerms;
    terms.value = "(" ~ ns ~ "marked " ~ points ~ ")";
    if (mapped) {
        import qsym.readable : readableLeaf;
        auto input = readableLeaf(a,b,root.a,"rangeInput");
        if (!input.length) return Report.init;
        terms.definitions = "\n" ~ input;
        auto proof = ns ~ (nat ? "naturalLine " : "clippedLine ") ~ width.proof ~ " " ~ lo.proof ~ " " ~ map.proof;
        terms.evaluation = ns ~ "evaluate ξ ρ (rangeInput γ) " ~ read.expression(after) ~
            "\n    (" ~ proof ~ ") (fun _ _ => rfl) rfl";
    } else if (pushed) {
        terms.evaluation = ns ~ "expanded " ~ map.bias.lean ~ " " ~ map.slope.lean ~ " " ~
            width.proof ~ " " ~ live ~ "\n    " ~ map.proof;
    } else {
        auto lemma = full ? "plain" : nat ? "selectNat" : "selectInt";
        terms.evaluation = ns ~ lemma ~ " " ~ width.proof ~ " " ~ lo.proof ~ (full ? " " ~ live : "");
    }
    terms.law = "(" ~ ns ~ (full ? "certain " ~ points ~ " " ~ live : "report " ~ points) ~ ")";
    terms.failure = "(" ~ ns ~ "share " ~ points ~ ")";
    terms.mean = "(" ~ ns ~ "mean " ~ N ~ " " ~ args ~ ")";
    auto report = Report(law,"Normalized",null,null,true);
    report.symbolicLaw = true;
    report.leanMean = ns ~ "average " ~ N ~ " " ~ args;
    if (!full) report.leanError = ns ~ "failure " ~ N;
    report.terms = terms;
    read.compact(report,nat,full,size,lo.value,map);
    if (full) terms.mean = "(" ~ terms.mean ~ " (" ~ ns ~ "live " ~ N ~ " " ~ live ~ "))";
    return report;
}
