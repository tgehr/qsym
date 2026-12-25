module qsym.evaluation;

import qsym.binding : Bindings, BoundOp;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort, Term, builtinInfo;
import qsym.readable : readableScalar;
import qsym.realterm : RealForm, RealTerms, grouped, rationalForm;
import std.conv : text;

@safe:

/// The value of a closed term as Lean writes it, and a proof that the term
/// evaluates to it. Without a proof the term is outside of what is read here.
struct Evaluated {
    string value, proof;
    bool isReal;
    RealForm real_; // of a real value, with `value` as its expression

    this(string value, string proof) { this.value = value; this.proof = proof; }
    this(RealForm x, string proof) { value = x.expression; this.proof = proof; isReal = true; real_ = x; }
    bool known() const { return proof.length != 0; }
}

/// Evaluate closed terms, operation by operation. The lemmas are those of
/// QSym.Known. Every operation is defined on the values that it meets.
struct Evaluation {
    Arena a;
    Bindings b;
    RealTerms* reals;
    /// The value of the variable of a probe at a point, given by its node.
    Evaluated delegate(uint) @safe test;
    /// The value of a bound variable, given by its index.
    Evaluated delegate(uint) @safe variable;
    uint budget = 4096;

    Evaluated scalar(Term t) {
        if (!budget) return Evaluated.init;
        --budget;
        auto n = a.node(t), v = a.view(t);
        string code() { return readableScalar(a,t.id); }
        string evaluates(string value) { return "(rfl : Expr.eval ξ " ~ code ~ " = some " ~ value ~ ")"; }
        Number q;
        if (b.literalNumber(t,q)) {
            if (!q.im.zero || a.sort(t) == Sort.complex) return Evaluated.init;
            if (a.sort(t) == Sort.real_) {
                auto x = rationalForm(q.re);
                return Evaluated(x,"(Known.literal ξ " ~ code ~ " " ~ x.term ~ " rfl)");
            }
            auto value = "(" ~ q.re.toString ~ ")";
            return Evaluated(value,"(Numeric.calculate_sound ξ " ~ code ~ " " ~ value ~ " rfl)");
        }
        switch (v.op) {
            case Op.boolLit:
                auto bit = v.value ? "true" : "false";
                return Evaluated(bit,evaluates(bit));
            case Op.variable:
                string field;
                switch (v.sort) {
                    case Sort.natural: field = "natural"; break;
                    case Sort.integer: field = "integer"; break;
                    case Sort.rational: field = "rational"; break;
                    case Sort.real_: field = "real"; break;
                    case Sort.boolean: field = "bool"; break;
                    default: return Evaluated.init;
                }
                auto name = text("(ξ.",field," ",v.value,")");
                if (v.sort != Sort.real_) return Evaluated(name,evaluates(name));
                return Evaluated(reals.read(name),evaluates(name));
            case Op.builtin:
                if (v.arity) break;
                if (v.value == Builtin.pi) return Evaluated(reals.read("Real.pi"),evaluates("Real.pi"));
                return Evaluated.init;
            default: break;
        }
        if (n.region) return region(t);
        Evaluated[] operands;
        foreach (i; 0 .. v.arity) {
            operands ~= scalar(a.viewChild(t,i));
            if (!operands[$-1].known) return Evaluated.init;
        }
        return apply(v.op,cast(uint)v.value,v.sort,operands);
    }

    // The region is folded from its leaves, in the order of the tree.
    private Evaluated region(Term t) {
        auto n = a.node(t);
        if (!budget) return Evaluated.init;
        --budget;
        if (n.arity == 1) {
            auto e = a.operands(t)[0];
            auto x = scalar(e.term);
            Evaluated repeated(uint count) {
                if (count == 1 || !x.known) return x;
                auto half = repeated(count/2), y = apply(n.op,0,n.sort,[half,half]);
                return count & 1 && y.known ? apply(n.op,0,n.sort,[y,x]) : y;
            }
            return repeated(e.count);
        }
        Evaluated child(uint id) {
            auto v = a.node(a.at(id));
            return v.region && v.op == n.op ? region(a.at(id)) : scalar(a.at(id));
        }
        auto x = child(n.a);
        if (!x.known) return x;
        auto y = child(n.b);
        return y.known ? apply(n.op,0,n.sort,[x,y]) : y;
    }

    /// An operation of the scalar language at known values.
    Evaluated apply(Op op, uint value, Sort sort, Evaluated[] x) {
        auto r = reals;
        if (op == Op.builtin) {
            auto f = "Functions." ~ builtinInfo(cast(Builtin)value).code;
            switch (cast(Builtin)value) {
                case Builtin.expR, Builtin.sqrtR, Builtin.logR:
                    // An atom keeps the argument that it was met with first.
                    auto atom = r.apply_(value == Builtin.expR ? "Real.exp" : value == Builtin.sqrtR ? "Real.sqrt" : "Real.log",x[0].real_);
                    auto shown = r.argument(atom);
                    if (value != Builtin.expR && !shown.positive) return Evaluated.init;
                    auto domain = value == Builtin.expR ? "True.intro" : r.positive(shown) ~ (value == Builtin.sqrtR ? ".le" : "");
                    return Evaluated(atom,"(Known.apply " ~ f ~ " " ~ convert(x[0],shown) ~ " " ~ domain ~ ")");
                case Builtin.sinR, Builtin.cosR, Builtin.sinhR, Builtin.coshR, Builtin.tanhR, Builtin.atanR, Builtin.erfR, Builtin.erfcR, Builtin.erfiR:
                    // Functions that are defined everywhere.
                    auto atom = r.apply_(nameOf(cast(Builtin)value),x[0].real_);
                    return Evaluated(atom,"(Known.apply " ~ f ~ " " ~ convert(x[0],r.argument(atom)) ~ " True.intro)");
                case Builtin.powerR:
                    // A power of a positive number with a rational exponent.
                    if (!x[0].real_.number || !x[0].real_.positive || !x[1].real_.number) return Evaluated.init;
                    auto root = r.root(x[0].real_.value,x[1].real_.value);
                    return Evaluated(root,"(Known.apply₂ " ~ f ~ " " ~ convert(x[0],rationalForm(x[0].real_.value)) ~ " " ~
                        convert(x[1],rationalForm(x[1].real_.value)) ~ " (Or.inl " ~ r.positive(rationalForm(x[0].real_.value)) ~ "))");
                case Builtin.addN, Builtin.addZ, Builtin.addQ, Builtin.mulN, Builtin.mulZ, Builtin.mulQ:
                    bool sum = value == Builtin.addN || value == Builtin.addZ || value == Builtin.addQ;
                    return Evaluated("(" ~ grouped(x[0].value) ~ (sum ? " + " : " * ") ~ grouped(x[1].value) ~ ")",
                                     "(Known.apply₂ " ~ f ~ " " ~ x[0].proof ~ " " ~ x[1].proof ~ " True.intro)");
                default: return Evaluated.init;
            }
        }
        if (sort != Sort.real_) return Evaluated.init;
        switch (op) {
            case Op.add: return Evaluated(r.added(x[0].real_,x[1].real_),"(Known.add " ~ x[0].proof ~ " " ~ x[1].proof ~ ")");
            case Op.mul: return Evaluated(r.multiplied(x[0].real_,x[1].real_),"(Known.mul " ~ x[0].proof ~ " " ~ x[1].proof ~ ")");
            case Op.pow: return Evaluated(r.raised(x[0].real_,value),text("(Known.pow ",x[0].proof," ",value,")"));
            case Op.inv:
                auto y = x[0].real_;
                if (y.number && y.value.zero || !y.number && !r.above(y).length) return Evaluated.init;
                auto z = r.inverted(y);
                // The inverse of a sum is an atom, for the sum as it was met with first.
                if (!y.monomial) y = r.argument(z);
                auto away = y.number && !y.positive ? "(RealTerm.differ [] " ~ y.term ~ " .zero rfl)" : r.above(y) ~ ".ne'";
                return Evaluated(z,"(Known.inv " ~ convert(x[0],y) ~ " " ~ away ~ ")");
            default: return Evaluated.init;
        }
    }

    private static string nameOf(Builtin f) {
        switch (f) {
            case Builtin.sinR: return "Real.sin";
            case Builtin.cosR: return "Real.cos";
            case Builtin.sinhR: return "Real.sinh";
            case Builtin.coshR: return "Real.cosh";
            case Builtin.tanhR: return "Real.tanh";
            case Builtin.atanR: return "Real.arctan";
            default: return "Functions." ~ builtinInfo(f).code ~ ".value";
        }
    }

    /// The proof for another form of the same real value.
    string convert(Evaluated x, RealForm shown) {
        if (x.real_.term == shown.term) return x.proof;
        return "(Known.shown " ~ reals.list ~ " " ~ x.real_.term ~ " " ~ shown.term ~ " " ~ x.proof ~ " rfl)";
    }

    /// A closed term of the binding language: scalars, tuples, rows and
    /// points at such values.
    Evaluated term(uint id) {
        if (!budget) return Evaluated.init;
        --budget;
        auto n = b.node(b.at(id));
        switch (n.op) {
            case BoundOp.scalar: return scalar(a.at(n.data));
            case BoundOp.variable: return variable !is null ? variable(n.data) : Evaluated.init;
            case BoundOp.unit: return Evaluated("()","(rfl : (some () : Option Unit) = some ())");
            case BoundOp.vectorNil: return Evaluated("![]","Known.nil");
            case BoundOp.pair, BoundOp.vectorCons:
                auto x = term(n.a), y = x.known ? term(n.b) : x;
                if (!y.known) return y;
                if (n.op == BoundOp.pair) return Evaluated("(" ~ x.value ~ ", " ~ y.value ~ ")","(Known.pair " ~ x.proof ~ " " ~ y.proof ~ ")");
                return Evaluated("![" ~ x.value ~ (y.value == "![]" ? "" : ", ") ~ y.value["![".length .. $],"(Known.cons " ~ x.proof ~ " " ~ y.proof ~ ")");
            case BoundOp.distributionDirac:
                auto x = term(n.a);
                return x.known ? Evaluated("(δᵐ " ~ grouped(x.value) ~ ")","(Known.dirac " ~ x.proof ~ ")") : x;
            case BoundOp.apply:
                auto f = b.node(b.at(n.a));
                return test !is null && f.op == BoundOp.variable && f.data == 0 ? test(n.b) : Evaluated.init;
            case BoundOp.primitive:
                Evaluated[] operands;
                foreach (i; [n.a,n.b]) if (i != uint.max) {
                    operands ~= term(i);
                    if (!operands[$-1].known) return Evaluated.init;
                }
                auto op = a.view(a.at(n.data));
                return apply(op.op,cast(uint)op.value,op.sort,operands);
            default: return Evaluated.init;
        }
    }
}
