module qsym.openvalue;

import qsym.binding : Bindings, BoundOp;
import qsym.drawdata : DrawData;
import qsym.evaluation : Evaluated, Evaluation;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort, Term, builtinInfo;
import qsym.readable : readableScalar;
import qsym.realdata : Bound, Data, Fact, facts, isParameter, spelled, sure;
import qsym.realterm : Polynomial, RealForm, RealTerms, rationalForm;
import qsym.types : TypeKind;
import std.algorithm.searching : canFind;
import std.algorithm.sorting : sort;
import std.array : join;
import std.conv : text;

@safe:

/// The value of a term over bound variables, and a proof that the term
/// evaluates to it. A condition is data of `RealTerm.Cond`, unless it is known
/// to hold or to fail. A real number is a form, or data of `RealTerm.Piece`
/// where conditions select its parts. A number of an exact sort is read as the
/// real number that it embeds into (`Known.Reads`). A term with a missing
/// value has none, which is what the proof says.
struct OpenValue {
    /// A row that is written out is listed, or it has one value at all places up to an end.
    enum Kind { none, real_, exact, truth, pair, row, function_, law, missing, other, list, spread }
    Kind kind;
    bool plain;    // a number without conditions
    RealForm form; // of such a number
    string data;   // of any other
    string proof;

    // What an environment binds: the value as Lean writes it, that an exact
    // number embeds into its form, and the parts of a tuple or a row.
    string value, reading;
    OpenValue[] parts;
    /// The value of a function at a number, and the proof that its argument is
    /// the number which the proof of this value is about.
    OpenValue delegate(ref OpenEvaluation, OpenValue, out string) @safe at_;

    static OpenValue number(Kind kind, RealForm x, string proof) { return OpenValue(kind,true,x,null,proof); }
    static OpenValue pieces(Kind kind, string data, string proof) { return OpenValue(kind,false,RealForm.init,data,proof); }
    static OpenValue condition(string data, string proof) { return OpenValue(Kind.truth,false,RealForm.init,data,proof); }
    static OpenValue decided(bool holds, string proof) {
        auto x = condition(holds ? "(.truth true)" : "(.truth false)",proof);
        x.value = holds ? "true" : "false";
        return x;
    }
    /// A value that is only passed on.
    static OpenValue passed(string value, string proof) {
        auto x = OpenValue(Kind.other,false,RealForm.init,null,proof);
        x.value = value;
        return x;
    }
    static OpenValue missing(string proof) { return OpenValue(Kind.missing,false,RealForm.init,null,proof); }
    static OpenValue tuple(OpenValue x, OpenValue y) {
        OpenValue z;
        z.kind = Kind.pair;
        z.value = "(" ~ x.value ~ ", " ~ y.value ~ ")";
        z.parts = [x,y];
        return z;
    }
    static OpenValue list(OpenValue[] xs) {
        OpenValue z;
        z.kind = Kind.row;
        string[] e;
        foreach (ref x; xs) e ~= x.value;
        z.value = "![" ~ e.join(", ") ~ "]";
        z.parts = xs;
        return z;
    }
    bool known() const { return kind != Kind.none; }
    bool absent() const { return kind == Kind.missing; }
    bool numeric() const { return kind == Kind.real_ || kind == Kind.exact; }
    bool holds() const { return kind == Kind.truth && value == "true"; }
    bool fails() const { return kind == Kind.truth && value == "false"; }
    string piece() const { return plain ? "(.term " ~ form.term ~ ")" : data; }

    // The same with the proof for an expression that has this value.
    private OpenValue at(string proof) {
        auto x = this;
        x.proof = kind == Kind.exact ? "(Known.reads_value " ~ proof ~ " " ~ reading ~ ")" : proof;
        return x;
    }
}

/// A program of draws, and a proof that a term evaluates to it. It is `run` of
/// its data over the values of the variables, the innermost first, with the
/// constants behind them, by definition.
struct Program {
    DrawData data;
    string proof;
    bool known() const { return data.known; }
}

/// Evaluate terms over bound variables, operation by operation. The lemmas
/// are those of `Known`.
struct OpenEvaluation {
    Arena a;
    Bindings b;
    RealTerms* reals;
    OpenValue[] variables; // the innermost last
    /// The program that a call of a bound function stands for.
    Program delegate(uint) @safe call;
    /// What a comparison is in the case at hand, with the proof.
    bool delegate(string, out bool, out string) @safe assumed;
    /// A value with conditions that an operation needs without them.
    string blocked;
    /// Read absolute values by the signs of the numbers, not as atoms, and the
    /// lesser or the greater of two numbers by their order.
    bool signs;
    /// Read what has no value, too. Then a condition can be needed to know
    /// this, or something has no value only where one holds.
    bool partially;
    string needed, where;
    /// Read functions of variables. Conditions in whose scope a term stands
    /// say that it is defined, and they decide others.
    bool functions;
    /// These conditions, whether they hold, and the proofs.
    Given[] given;
    static struct Given { string condition; bool holds; string proof; }
    /// Pairs with a function that are read in another way. The data without a value are a condition for it.
    OpenValue delegate(uint) @safe rows;
    /// The value of a loop at a state.
    OpenValue delegate(uint) @safe loops;
    /// Only whether a function has a value there is asked for.
    bool presence;
    private OpenValue there(scope OpenValue delegate() @safe f) {
        presence = true;
        scope(exit) presence = false;
        return f();
    }
    /// The place of a point that has a certificate of its own.
    OpenValue delegate(uint) @safe place;
    /// The real variables of a program that is data, the outermost first, and
    /// the constants that it reads.
    string[] places, constants;
    /// Natural numbers with a certified domain, in the order of the report.
    Term[] lengths;
    /// Exponents and the numbers of binomials can be any numbers that can be
    /// written. A number is the greatest one for an index, so that differences
    /// are natural numbers, too. The proof is about them as they are written.
    void most(OpenValue index, OpenValue bound, string proof) { mosts ~= Most(index,bound,proof); }
    private static struct Most { OpenValue index, bound; string proof; }
    private Most[] mosts;
    private OpenValue[string] differences; // by their polynomials
    uint budget = 4096;
    private struct Cut { size_t atom; Rational at; }
    private Cut[] cuts; // the numbers where a condition on an atom changes

    private alias Kind = OpenValue.Kind;

    /// With real variables only, given by their names.
    this(Arena a, Bindings b, RealTerms* reals, string[] names) {
        this.a = a; this.b = b; this.reals = reals;
        foreach (x; names) variables ~= realVariable(x);
    }

    OpenValue realVariable(string name) {
        auto x = OpenValue.number(Kind.real_,reals.atom(name,name,null),"(rfl : some " ~ name ~ " = some " ~ name ~ ")");
        x.value = name;
        return x;
    }
    /// A number of an exact sort. A natural number is not negative.
    OpenValue exactVariable(string name, Sort s) {
        auto type = typeOf(s), e = "((" ~ name ~ " : " ~ type ~ ") : ℝ)";
        auto x = OpenValue.number(Kind.exact,s == Sort.natural ? reals.index(name) : reals.atom(e,e,null),"⟨" ~ name ~ ", rfl, rfl⟩");
        x.value = name;
        x.reading = "rfl";
        exacts[x.form.expression] = Exact(name,x.reading,s);
        return x;
    }
    /// Terms for the atoms that are values of these.
    Term[string] closedTerms;
    // Atoms that are numbers of an exact sort, with their values.
    private static struct Exact { string value, reading; Sort sort; }
    private Exact[string] exacts;
    /// A variable that has a given value.
    static OpenValue bound(OpenValue x) {
        auto v = argument(x.value);
        return x.at("(rfl : some " ~ v ~ " = some " ~ v ~ ")");
    }
    /// The same in brackets, if there are spaces outside of brackets.
    static string argument(string x) {
        uint open;
        foreach (c; x) {
            if (c == '(' || c == '[') ++open;
            else if (c == ')' || c == ']') --open;
            else if (c == ' ' && !open) return "(" ~ x ~ ")";
        }
        return x;
    }
    static OpenValue functionVariable(string name) {
        OpenValue x;
        x.kind = Kind.function_;
        x.value = name;
        return bound(x);
    }
    private static string typeOf(Sort s) {
        return s == Sort.natural ? "ℕ" : s == Sort.integer ? "ℤ" : "ℚ";
    }
    static string castOf(Sort s) {
        return s == Sort.natural ? "Nat.cast" : s == Sort.integer ? "Int.cast" : "Rat.cast";
    }
    private static bool exact(Sort s) { return s == Sort.natural || s == Sort.integer || s == Sort.rational; }

    /// The numbers where conditions on an atom change, in ascending order.
    string changes(string atom) {
        auto x = reals.read(atom).poly;
        Rational[] at;
        next: foreach (c; cuts) {
            if (x.parts.length != 1 || x.parts[0].monomial[0].variable != 2*c.atom) continue;
            foreach (q; at) if (q == c.at) continue next;
            at ~= c.at;
        }
        at.sort!((p,q) => p < q);
        string[] shown;
        foreach (q; at) shown ~= "(" ~ q.toString ~ ")";
        return "[" ~ shown.join(", ") ~ "]";
    }

    OpenValue scalar(Term t) {
        if (!budget) return OpenValue.init;
        --budget;
        auto n = a.node(t), v = a.view(t);
        auto closed = Evaluation(a,b,reals);
        Number q;
        if (exact(a.sort(t))) {
            auto x = exactly(t);
            if (x.known) return x;
        }
        if (a.sort(t) == Sort.real_ && (b.literalNumber(t,q) || !v.arity)) {
            auto x = closed.scalar(t);
            return x.known ? OpenValue.number(Kind.real_,x.real_,x.proof) : OpenValue.init;
        }
        if (v.op == Op.boolLit)
            return OpenValue.decided(v.value != 0,"(rfl : Expr.eval ξ " ~ readableScalar(a,t.id) ~ " = some " ~ (v.value ? "true" : "false") ~ ")");
        if (n.region) return region(t);
        return v.arity ? apply(v.op,cast(uint)v.value,v.sort,v.arity,(uint i) => scalar(a.viewChild(t,i))) : OpenValue.init;
    }

    /// An exact number with its value as Lean writes it, over the variables
    /// of the environment `ξ`. A quotient or a power is an atom.
    OpenValue exactly(Term t) {
        Number q;
        auto s = a.sort(t);
        auto closed = Evaluation(a,b,reals);
        OpenValue known(string value, RealForm form, string proof, string reading) {
            auto x = OpenValue.number(Kind.exact,form,"(Known.reads_value " ~ proof ~ " " ~ reading ~ ")");
            x.value = value;
            x.reading = reading;
            x.data = proof; // of the value itself
            return x;
        }
        OpenValue atom(string value, string proof, string sign = null) {
            auto e = "((" ~ value ~ " : " ~ typeOf(s) ~ ") : ℝ)";
            exacts[e] = Exact(value,"rfl",s);
            closedTerms[e] = t;
            return known(value,reals.atom(e,e,sign,s == Sort.natural ? "(Nat.cast_nonneg _)" : null),proof,"rfl");
        }
        if (b.literalNumber(t,q)) {
            if (!q.im.zero) return OpenValue.init;
            auto x = closed.scalar(t);
            return known(x.value,RealForm.numeral("((" ~ x.value ~ " : " ~ typeOf(s) ~ ") : ℝ)",
                "(." ~ (s == Sort.natural ? "nat " : s == Sort.integer ? "int " : "rat ") ~ x.value ~ ")",q.re),x.proof,"rfl");
        }
        auto v = a.view(t);
        if (v.op == Op.variable) {
            auto x = closed.scalar(t);
            return x.known ? atom(x.value,x.proof) : OpenValue.init;
        }
        if (v.op != Op.builtin) return OpenValue.init;
        auto f = cast(Builtin)v.value;
        auto lemma = "Functions." ~ builtinInfo(f).code;
        switch (f) {
            case Builtin.castNZ, Builtin.castZQ:
                auto x = exactly(a.viewChild(t,0));
                if (!x.known) return x;
                return known("((" ~ x.value ~ " : " ~ typeOf(a.sort(a.viewChild(t,0))) ~ ") : " ~ typeOf(s) ~ ")",x.form,
                    "(Known.apply " ~ lemma ~ " " ~ x.data ~ " True.intro)","((" ~ (f == Builtin.castNZ ? "Int.cast_natCast" : "Rat.cast_intCast") ~ " _).trans " ~ x.reading ~ ")");
            case Builtin.addN, Builtin.addZ, Builtin.addQ, Builtin.mulN, Builtin.mulZ, Builtin.mulQ:
                auto x = exactly(a.viewChild(t,0)), y = x.known ? exactly(a.viewChild(t,1)) : x;
                if (!y.known) return y;
                auto sum = f == Builtin.addN || f == Builtin.addZ || f == Builtin.addQ;
                return known("(" ~ x.value ~ (sum ? " + " : " * ") ~ y.value ~ " : " ~ typeOf(s) ~ ")",
                    sum ? reals.added(x.form,y.form) : reals.multiplied(x.form,y.form),
                    "(Known.apply₂ " ~ lemma ~ " " ~ x.data ~ " " ~ y.data ~ " True.intro)",
                    "((" ~ castOf(s) ~ (sum ? "_add" : "_mul") ~ " _ _).trans (congrArg₂ (fun p q : ℝ => p " ~ (sum ? "+" : "*") ~ " q) " ~ x.reading ~ " " ~ y.reading ~ "))");
            case Builtin.powNN:
                auto x = exactly(a.viewChild(t,0)), y = x.known ? exactly(a.viewChild(t,1)) : x;
                if (!y.known) return y;
                return atom("(" ~ x.value ~ " ^ " ~ y.value ~ " : ℕ)","(Known.apply₂ " ~ lemma ~ " " ~ x.data ~ " " ~ y.data ~ " True.intro)",
                    x.form.number && x.form.value > Rational(0) ? "(Nat.cast_pos.2 (pow_pos (of_decide_eq_true rfl : 0 < " ~ x.value ~ ") _))" : null);
            case Builtin.divN:
                auto x = exactly(a.viewChild(t,0)), y = x.known ? exactly(a.viewChild(t,1)) : x;
                if (!y.known) break;
                auto above = y.form.number ? null : reals.ordered(RealForm.numeral("0",".zero",Rational(0)),y.form,true);
                if (y.form.number ? y.form.value.zero : !above.length) break;
                return atom("(" ~ x.value ~ " / " ~ y.value ~ " : ℕ)","(Known.apply₂ " ~ lemma ~ " " ~ x.data ~ " " ~ y.data ~ " " ~
                    (y.form.number ? "(of_decide_eq_true rfl : ¬(" ~ y.value ~ " : ℕ) = 0)" : "(Known.not_zero " ~ y.reading ~ " " ~ above ~ ")") ~ ")");
            default: break;
        }
        // An expression whose domain has a certificate of its own.
        foreach (i, u; lengths) if (u == t)
            return atom("(Distribution.IndependentProduct.scalarLength ξ " ~ readableScalar(a,t.id) ~ ")",
                text("(Distribution.IndependentProduct.eval_scalarLength ξ ",readableScalar(a,t.id)," ((Length",i,".DomainCertificate.domain_iff ξ).mpr rfl))"));
        return OpenValue.init;
    }

    // The region is folded from its leaves, in the order of the tree.
    private OpenValue region(Term t) {
        auto n = a.node(t);
        if (!budget) return OpenValue.init;
        --budget;
        if (n.arity == 1) {
            auto e = a.operands(t)[0];
            auto x = scalar(e.term);
            OpenValue repeated(uint count) {
                if (count == 1 || !x.known) return x;
                auto half = repeated(count/2), y = operation(n.op,0,n.sort,[half,half]);
                return count & 1 && y.known ? operation(n.op,0,n.sort,[y,x]) : y;
            }
            return repeated(e.count);
        }
        OpenValue child(uint id) {
            auto v = a.node(a.at(id));
            return v.region && v.op == n.op ? region(a.at(id)) : scalar(a.at(id));
        }
        auto x = child(n.a);
        if (!x.known) return x;
        auto y = child(n.b);
        return y.known ? operation(n.op,0,n.sort,[x,y]) : y;
    }

    // An operation of the scalar language. The second operand of a mask, a
    // conjunction or a disjunction is not read where the first one decides.
    private OpenValue apply(Op op, uint value, Sort sort, uint arity, scope OpenValue delegate(uint) @safe operand) {
        OpenValue[] x;
        auto outer = given;
        scope (exit) given = outer;
        foreach (i; 0 .. arity) {
            x ~= operand(i);
            given = outer;
            if (!x[i].known) return OpenValue.init;
            auto p = x[0];
            bool lazily = op == Op.mask || op == Op.and_ || op == Op.or_;
            if (i && lazily && x[1].absent) {
                if (!p.value.length) return behind(p.data,op != Op.or_);
                return OpenValue.missing("(Known.missing_" ~ (op == Op.mask ? "mask " : op == Op.and_ ? "second " : "other ") ~ p.proof ~ " " ~ x[1].proof ~ ")");
            }
            if (i) break;
            if (p.absent && lazily) break;
            if (functions && p.kind == Kind.truth && !p.value.length) given = outer ~ Given(p.data,op != Op.or_,scoped);
            if (op == Op.and_ && p.fails) return OpenValue.decided(false,"(Known.and_false _ " ~ p.proof ~ ")");
            if (op == Op.or_ && p.holds) return OpenValue.decided(true,"(Known.or_true _ " ~ p.proof ~ ")");
            if (op == Op.mask && p.fails) {
                auto off = "(Known.mask_false _ " ~ p.proof ~ ")";
                if (sort == Sort.real_) return OpenValue.number(Kind.real_,RealForm.numeral("0",".zero",Rational(0)),off);
                return exact(sort) ? OpenValue.number(Kind.exact,RealForm.numeral("0",".zero",Rational(0)),
                    "(Known.reads_value " ~ off ~ " " ~ castOf(sort) ~ "_zero)") : OpenValue.init;
            }
        }
        return operation(op,value,sort,x);
    }

    // It has no value only where this holds, or where it does not.
    private OpenValue behind(string condition, bool holds) {
        if (!where.length) where = holds ? condition : "(.not " ~ condition ~ ")";
        return OpenValue.init;
    }
    // A value is there if a number has a sign that is not known. That of a
    // product is the one of its only factor with an unknown sign.
    private void need(Bound g, RealForm x) {
        if (!partially || needed.length) return;
        auto t = x;
        bool negative;
        void factor() {
            if (!x.monomial || !x.poly.known) return;
            auto part = x.poly.parts[0];
            RealForm[] open;
            bool even = true;
            foreach (p; part.monomial) {
                auto y = reals.atomForm(p.variable/2);
                if (surely(Bound.above,y).length || g == Bound.apart && surely(Bound.apart,y).length) continue;
                // The root of a number that is not negative.
                if (reals.atoms[p.variable/2].name == "Real.sqrt") y = reals.argument(y);
                open ~= y;
                if (p.exponent & 1) even = false;
            }
            if (open.length != 1 || even && g != Bound.apart) return;
            t = open[0];
            negative = g != Bound.apart && part.factor < Rational(0);
        }
        factor;
        if (g == Bound.above && surely(Bound.least,negative ? reals.negated(t) : t).length) g = Bound.apart;
        auto s = t.term;
        final switch (g) {
            case Bound.apart: needed = "(.not (.and (.le " ~ s ~ " .zero) (.le .zero " ~ s ~ ")))"; break;
            case Bound.above: needed = negative ? "(.lt " ~ s ~ " .zero)" : "(.lt .zero " ~ s ~ ")"; break;
            case Bound.least: needed = negative ? "(.le " ~ s ~ " .zero)" : "(.le .zero " ~ s ~ ")"; break;
        }
    }
    // A proof that a number is not positive, or negative.
    private string below(Bound g, RealForm x) {
        auto p = surely(g,reals.negated(x));
        return p.length ? (g == Bound.least ? "(neg_nonneg.1 " : "(neg_pos.1 ") ~ p ~ ")" : null;
    }

    // A proof that a number is zero, by its sign or by that of a factor.
    private string nothing(RealForm x) {
        string both(RealForm y) {
            auto least = surely(Bound.least,y), most = least.length ? below(Bound.least,y) : null;
            return most.length ? "(le_antisymm " ~ most ~ " " ~ least ~ ")" : null;
        }
        auto p = both(x);
        if (p.length || !x.monomial) return p;
        foreach (y; x.poly.parts[0].monomial) if (!(y.variable & 1)) {
            p = both(reals.atomForm(y.variable/2));
            if (p.length) return text("(RealTerm.vanishes ",reals.list," ",y.variable/2," ",p," ",x.term," rfl)");
        }
        return null;
    }

    // The name of the proof that a condition holds in its scope.
    private string scoped() { return functions ? text("g",given.length) : "_"; }

    /// A proof from the conditions in scope that a number is not negative, is
    /// positive, or is not zero.
    package string surely(Bound g, RealForm x) {
        if (!functions) return null;
        // With the functions that the atoms are, or for any numbers in their place.
        auto proof = surely(g,x,false);
        return proof.length || !given.length ? proof : surely(g,x,true);
    }
    private string surely(Bound g, RealForm x, bool any) {
        Data place(size_t i) @safe {
            auto y = any ? Data.init : spelled(reals.atoms[i]);
            return y.known ? y.put(&place) : Data.atom(i);
        }
        Data written(string s) { return Data.read(s).put(&place); }
        auto t = written(x.term);
        string shown(Given[] all) {
            Fact[] hs;
            string cs, ps;
            foreach (ref c; all) {
                auto p = written(c.condition);
                hs ~= facts(p,c.holds);
                cs ~= (cs.length ? ", " : "") ~ "(" ~ (c.holds ? "true" : "false") ~ ", " ~ p.toString ~ ")";
                ps ~= c.proof ~ ", ";
            }
            if (!sure(hs,t,g)) return null;
            return "(RealTerm.surely " ~ reals.list ~ " [" ~ cs ~ "] " ~ (all.length ? "⟨" ~ ps ~ "trivial⟩" : "trivial") ~ " " ~ t.toString ~ " ." ~ text(g) ~ " rfl)";
        }
        auto proof = shown(null);
        foreach_reverse (i; 0 .. given.length) if (!proof.length) proof = shown(given[i .. i+1]);
        if (!proof.length && given.length > 1) proof = shown(given);
        return proof.length || any ? proof : noted(g,t);
    }
    // The same for a number without atoms, by notes on the numbers in it.
    package string noted(Bound g, Data t) {
        import qsym.evidence : Reasons;
        import qsym.formalsum : Sums;
        if (!t.closed || t.mentions((f) => isParameter(f))) return null;
        auto key = text(g," ",t);
        if (key !in numbers) {
            auto r = new Reasons(new Sums,null,null);
            numbers[key] = r.need(g,t) ? r.shown : null;
        }
        auto notes = numbers[key];
        return notes.length ? text("(RealTerm.surely_noted ",reals.list," ",notes," ",t," .",g," rfl)") : null;
    }
    private string[string] numbers; // the notes

    private OpenValue operation(Op op, uint value, Sort sort, OpenValue[] x) {
        auto r = reals;
        string call(string lemma) {
            string s = "(Known." ~ lemma;
            foreach (ref y; x) s ~= " " ~ y.proof;
            return s ~ ")";
        }
        foreach (i, ref y; x) if (y.absent) {
            if (op == Op.pow) return OpenValue.missing(text("(Known.missing_power ",value," ",y.proof,")"));
            string f;
            switch (op) {
                case Op.add: f = "Value.add"; break;
                case Op.mul: f = "Value.mul"; break;
                case Op.lt: f = "Value.lt"; break;
                case Op.le: f = "Value.le"; break;
                case Op.and_: f = "Value.and"; break;
                case Op.or_: f = "Value.or"; break;
                case Op.mask: f = "Value.mask"; break;
                case Op.inv: f = "Value.inv"; break;
                case Op.abs: f = "Value.abs"; break;
                case Op.not_: f = "Value.not"; break;
                case Op.nonzero: f = "Value.nonzero"; break;
                case Op.builtin: f = "Functions." ~ builtinInfo(cast(Builtin)value).code ~ ".apply"; break;
                default: return OpenValue.init;
            }
            return OpenValue.missing("(Known.missing" ~ (x.length == 1 ? "" : i ? "_right" : "_left") ~ " " ~ f ~ " " ~ y.proof ~ ")");
        }
        bool plain() {
            foreach (ref y; x) if (!y.plain) {
                if (y.numeric && !blocked.length) blocked = y.data;
                return false;
            }
            return true;
        }
        OpenValue compared(bool strict, string lemma) {
            if (!plain) return OpenValue.init;
            auto s = x[0].form, t = x[1].form;
            // A comparison that the signs of the atoms decide.
            auto yes = r.ordered(s,t,strict);
            if (!yes.length && !strict) foreach (ref m; mosts) if (s.term == m.index.form.term && t.term == m.bound.form.term) {
                yes = "(" ~ m.index.reading ~ ".symm.trans_le (((Nat.cast_le (α := ℝ)).2 " ~ m.proof ~ ").trans_eq " ~ m.bound.reading ~ "))";
                break;
            }
            if (yes.length) return OpenValue.decided(true,"(Known.holds " ~ call(lemma) ~ " " ~ yes ~ ")");
            auto no = r.ordered(t,s,!strict);
            if (no.length) return OpenValue.decided(false,"(Known.refuted " ~ call(lemma) ~ " (" ~ (strict ? "not_lt" : "not_le") ~ ".2 " ~ no ~ "))");
            auto data = (strict ? "(.lt " : "(.le ") ~ s.term ~ " " ~ t.term ~ ")";
            bool holds;
            string known;
            if (assumed !is null && assumed(data,holds,known))
                return OpenValue.decided(holds,"(" ~ call(lemma) ~ ".trans (congrArg some " ~ known ~ "))");
            string less(RealForm x, RealForm y, bool strict) {
                auto bound = strict ? Bound.above : Bound.least;
                if (x.poly.zero) return surely(bound,y);
                auto p = surely(bound,r.subtracted(y,x));
                return p.length ? (strict ? "(sub_pos.1 " : "(sub_nonneg.1 ") ~ p ~ ")" : null;
            }
            known = less(s,t,strict);
            if (known.length) return OpenValue.decided(true,"(Known.holds " ~ call(lemma) ~ " " ~ known ~ ")");
            known = less(t,s,!strict);
            if (known.length) return OpenValue.decided(false,"(Known.refuted " ~ call(lemma) ~ " (" ~ (strict ? "not_lt.2 " : "not_le.2 ") ~ known ~ "))");
            cut(s,t);
            return OpenValue.condition(data,call(lemma));
        }
        // Whether a number is not zero, by its sign or by its form, or as a condition.
        OpenValue vanishes(string yes, string no, string open) {
            if (!plain) return OpenValue.init;
            auto s = x[0].form, zero = RealForm.numeral("0",".zero",Rational(0));
            if (s.poly.zero) return OpenValue.decided(false,"(Known." ~ no ~ " " ~ x[0].proof ~ " " ~ r.equal(s,zero) ~ ")");
            auto above = r.ordered(zero,s,true), below = above.length ? null : r.ordered(s,zero,true);
            if (above.length || below.length)
                return OpenValue.decided(true,"(Known." ~ yes ~ " " ~ x[0].proof ~ " " ~ (above.length ? above ~ ".ne'" : below ~ ".ne") ~ ")");
            auto apart = surely(Bound.apart,s);
            if (apart.length) return OpenValue.decided(true,"(Known." ~ yes ~ " " ~ x[0].proof ~ " " ~ apart ~ ")");
            auto none = partially ? nothing(s) : null;
            if (none.length) return OpenValue.decided(false,"(Known." ~ no ~ " " ~ x[0].proof ~ " " ~ none ~ ")");
            cut(s,zero);
            return OpenValue.condition("(.not (.and (.le " ~ s.term ~ " .zero) (.le .zero " ~ s.term ~ ")))",call(open));
        }
        switch (op) {
            case Op.le: return compared(false,"le");
            case Op.lt: return compared(true,"lt");
            case Op.and_, Op.or_:
                auto both = op == Op.and_;
                if (x[1].kind == Kind.other) return x[0].value.length ? OpenValue.passed(x[1].value,call(both ? "both_hold" : "one_holds")) : OpenValue.init;
                if (x[0].kind == Kind.other) {
                    if (x[1].kind != Kind.truth || !x[1].value.length) return OpenValue.init;
                    auto proof = "(" ~ call(both ? "both_hold" : "one_holds") ~ ".trans (congrArg some (Bool." ~ (both ? "and_" : "or_") ~ x[1].value ~ " _)))";
                    return x[1].holds == both ? OpenValue.passed(x[0].value,proof) : OpenValue.decided(!both,proof);
                }
                if (x[0].kind != Kind.truth || x[1].kind != Kind.truth) return OpenValue.init;
                auto proof = functions && !x[0].value.length ? "(Known." ~ (both ? "both" : "one") ~ "_lazily " ~ x[0].proof ~ " (fun " ~ scoped ~ " => " ~ x[1].proof ~ "))" :
                    call(both ? "both_hold" : "one_holds");
                if (x[0].value.length && x[1].value.length)
                    return OpenValue.decided(both ? x[0].holds && x[1].holds : x[0].holds || x[1].holds,proof);
                if (functions && x[1].value.length && x[1].holds != both)
                    return OpenValue.decided(!both,"(" ~ proof ~ ".trans (congrArg some (Bool." ~ (both ? "and_false" : "or_true") ~ " _)))");
                // A part that is known does not matter.
                if (functions && x[0].value.length) return OpenValue.condition(x[1].data,call(both ? "second_and" : "second_or"));
                if (functions && x[1].value.length) return OpenValue.condition(x[0].data,"(Known.first_" ~ (both ? "and " : "or ") ~ x[0].proof ~ " (fun " ~ scoped ~ " => " ~ x[1].proof ~ "))");
                return OpenValue.condition((both ? "(.and " : "(.or ") ~ x[0].data ~ " " ~ x[1].data ~ ")",proof);
            case Op.not_:
                if (x[0].kind != Kind.truth) return OpenValue.init;
                if (x[0].value.length) return OpenValue.decided(x[0].fails,call("fails"));
                return OpenValue.condition("(.not " ~ x[0].data ~ ")",call("fails"));
            case Op.nonzero:
                return x[0].kind == Kind.real_ ? vanishes("nonzero_true","nonzero_false","nonzero") : OpenValue.init;
            case Op.mask: return masked(x[0],x[1],sort);
            case Op.add, Op.mul:
                if (sort != Sort.real_) return OpenValue.init;
                auto sum = op == Op.add;
                if (x[0].plain && x[1].plain) return OpenValue.number(Kind.real_,sum ? r.added(x[0].form,x[1].form) :
                    r.multiplied(x[0].form,x[1].form),call(sum ? "add" : "mul"));
                return OpenValue.pieces(Kind.real_,text("(.",sum ? "add " : "mul ",x[0].piece," ",x[1].piece,")"),call(sum ? "add" : "mul"));
            case Op.pow:
                if (sort == Sort.natural || sort == Sort.integer || sort == Sort.rational) {
                    if (!x[0].plain) return OpenValue.init;
                    auto letter = sort == Sort.natural ? "N" : sort == Sort.integer ? "Z" : "Q";
                    return OpenValue.number(Kind.exact,raised(x[0].form,value),text("(Known.reads_pow",letter," ",value," ",x[0].proof,")"));
                }
                if (sort != Sort.real_) return OpenValue.init;
                auto proof = text("(Known.pow ",x[0].proof," ",value,")");
                if (x[0].plain) return OpenValue.number(Kind.real_,raised(x[0].form,value),proof);
                return OpenValue.pieces(Kind.real_,text("(.pow ",x[0].data," ",value,")"),proof);
            case Op.inv, Op.abs:
                if (sort != Sort.real_ || !plain) return OpenValue.init;
                if (op == Op.abs && signs && !x[0].form.number) {
                    auto t = x[0].form.term;
                    bool holds;
                    string known;
                    if (assumed !is null && assumed("(.le .zero " ~ t ~ ")",holds,known)) {
                        auto y = holds ? x[0].form : r.negated(x[0].form);
                        return OpenValue.number(Kind.real_,y,"(Known.abs_" ~ (holds ? "above " : "below ") ~ x[0].proof ~ " " ~ known ~ ")");
                    }
                    return OpenValue.pieces(Kind.real_,"(.add (.mask (.le .zero " ~ t ~ ") (.term " ~ t ~ ")) (.mask (.not (.le .zero " ~ t ~ ")) (.term (.neg " ~ t ~ "))))",
                        "(Known.abs_pieces " ~ x[0].proof ~ ")");
                }
                auto z = closed(op,value,sort,x);
                if (z.known || !functions || op == Op.abs) return z;
                auto form = r.inverted(x[0].form), y = x[0].form.monomial ? x[0].form : r.argument(form), away = surely(Bound.apart,y);
                if (away.length) return OpenValue.number(Kind.real_,form,"(Known.inv " ~ shown(x[0],y) ~ " " ~ away ~ ")");
                auto none = partially ? nothing(x[0].form) : null;
                if (none.length) return OpenValue.missing("(Known.missing_inverse " ~ x[0].proof ~ " " ~ none ~ ")");
                need(Bound.apart,x[0].form);
                return z;
            case Op.builtin: break;
            default: return OpenValue.init;
        }
        auto f = cast(Builtin)value;
        switch (f) {
            case Builtin.castNZ, Builtin.castZQ: return embedded_(x,call(f == Builtin.castNZ ? "reads_nat" : "reads_int"));
            case Builtin.castQR:
                auto y = embedded_(x,call("reads_rat"));
                y.kind = Kind.real_;
                return y;
            case Builtin.addN, Builtin.addZ, Builtin.addQ, Builtin.mulN, Builtin.mulZ, Builtin.mulQ:
                auto sum = f == Builtin.addN || f == Builtin.addZ || f == Builtin.addQ;
                auto proof = call("reads_" ~ builtinInfo(f).code);
                if (x[0].plain && x[1].plain) return OpenValue.number(Kind.exact,sum ? r.added(x[0].form,x[1].form) :
                    r.multiplied(x[0].form,x[1].form),proof);
                return OpenValue.pieces(Kind.exact,text("(.",sum ? "add " : "mul ",x[0].piece," ",x[1].piece,")"),proof);
            case Builtin.subN:
                if (!x[0].plain || !x[1].plain) return OpenValue.init;
                auto least = r.ordered(x[1].form,x[0].form,false);
                auto difference = r.subtracted(x[0].form,x[1].form);
                if (!least.length && given.length) {
                    least = surely(Bound.least,difference);
                    if (least.length) least = "(sub_nonneg.1 " ~ least ~ ")";
                }
                if (!least.length) foreach (ref m; mosts) if (x[0].form.term == m.bound.form.term && x[1].form.term == m.index.form.term) {
                    least = "(((Nat.cast_le (α := ℝ)).2 " ~ m.proof ~ ").trans_eq " ~ m.bound.reading ~ ")";
                    auto y = OpenValue.number(Kind.exact,difference,"-");
                    y.value = argument(m.bound.value) ~ " - " ~ m.index.value;
                    y.reading = "((Nat.cast_sub " ~ m.proof ~ ").trans (congrArg₂ (fun p q : ℝ => p - q) " ~ m.bound.reading ~ " " ~ m.index.reading ~ "))";
                    differences[difference.poly.key] = y;
                }
                if (!least.length) return OpenValue.init;
                return OpenValue.number(Kind.exact,difference,"(Known.reads_subN " ~ x[0].proof ~ " " ~ x[1].proof ~ " " ~ least ~ ")");
            case Builtin.divN:
                if (!x[0].plain || !x[1].plain || !x[1].form.number || x[1].form.value.zero) return OpenValue.init;
                auto top = written(x[0].form,Sort.natural), below = numeral(x[1].form.value,Sort.natural);
                if (!top.known) return OpenValue.init;
                string exactly(OpenValue y, OpenValue z) { return "(Known.exactly Nat.cast_injective " ~ y.proof ~ " " ~ z.reading ~ " " ~ r.equal(y.form,z.form) ~ ")"; }
                auto quotient = quotient(x[0].form,x[1].form.value);
                quotient.proof = "(Known.reads_value (Known.apply₂ Functions.divN " ~ exactly(x[0],top) ~ " " ~ exactly(x[1],below) ~ " (of_decide_eq_true rfl : ¬(" ~ below.value ~ " : ℕ) = 0)) rfl)";
                return quotient;
            case Builtin.floorN:
                if (!x[0].plain) return OpenValue.init;
                auto whole = written(x[0].form,Sort.natural);
                if (whole.known) whole.proof = "(Known.reads_value (Known.floor_natural " ~ x[0].proof ~ " " ~ as(x[0],whole) ~ ") " ~ whole.reading ~ ")";
                return whole;
            case Builtin.eqB:
                if (x[0].kind == Kind.other && x[1].kind == Kind.other && x[0].value.length && x[1].value.length) {
                    // They have the same name, or that of the other value.
                    static bool turned(OpenValue x, OpenValue y) { return x.value == "(!" ~ y.value ~ ")"; }
                    auto rule = x[0].value == x[1].value ? "same " : turned(x[0],x[1]) ? "not_left " : turned(x[1],x[0]) ? "not_right " : null;
                    return rule.length ? OpenValue.decided(rule == "same ","(Known.equal_" ~ rule ~ x[0].proof ~ " " ~ x[1].proof ~ ")") : OpenValue.init;
                }
                // One of them is known.
                auto i = x[1].value.length ? 1 : 0;
                if (x[0].kind != Kind.truth || x[1].kind != Kind.truth || !x[i].value.length) return OpenValue.init;
                auto same = text("(Known.equal_",i ? "right " : "left ",x[0].proof," ",x[1].proof,")");
                if (x[1-i].value.length) return OpenValue.decided(x[0].holds == x[1].holds,same);
                return OpenValue.condition(x[i].holds ? x[1-i].data : "(.not " ~ x[1-i].data ~ ")",same);
            case Builtin.leN, Builtin.leZ, Builtin.leQ: return compared(false,builtinInfo(f).code);
            case Builtin.ltN, Builtin.ltZ, Builtin.ltQ: return compared(true,builtinInfo(f).code);
            case Builtin.nonzeroN: return vanishes("nonzeroN","zeroN","apartN");
            case Builtin.nonzeroZ: return vanishes("nonzeroZ","zeroZ","apartZ");
            case Builtin.nonzeroQ: return vanishes("nonzeroQ","zeroQ","apartQ");
            case Builtin.powerR, Builtin.cbrtR, Builtin.signR, Builtin.exp2R, Builtin.log2R, Builtin.log10R, Builtin.hypotR:
                if (!plain) return OpenValue.init;
                auto power = f == Builtin.powerR ? closed(op,value,sort,x) : OpenValue.init;
                return power.known || !functions ? power : composed(f,x);
            case Builtin.expR, Builtin.sqrtR, Builtin.logR:
                if (!plain) return OpenValue.init;
                auto z = closed(op,value,sort,x);
                if (z.known || !functions) return z;
                auto atom = r.apply_(f == Builtin.logR ? "Real.log" : "Real.sqrt",x[0].form), y = r.argument(atom), domain = surely(f == Builtin.logR ? Bound.above : Bound.least,y);
                auto name = " Functions." ~ builtinInfo(f).code ~ " ";
                if (domain.length) return OpenValue.number(Kind.real_,atom,"(Known.apply" ~ name ~ shown(x[0],y) ~ " " ~ domain ~ ")");
                auto outside = partially ? below(f == Builtin.logR ? Bound.least : Bound.above,x[0].form) : null;
                if (outside.length) return OpenValue.missing("(Known.outside" ~ name ~ x[0].proof ~ " (" ~ (f == Builtin.logR ? "not_lt.2 " : "not_le.2 ") ~ outside ~ "))");
                need(f == Builtin.logR ? Bound.above : Bound.least,x[0].form);
                return z;
            case Builtin.sinR, Builtin.cosR, Builtin.sinhR, Builtin.coshR, Builtin.tanhR, Builtin.atanR, Builtin.erfR, Builtin.erfcR, Builtin.erfiR:
                return functions && plain ? closed(op,value,sort,x) : OpenValue.init;
            case Builtin.minR, Builtin.maxR:
                if (!signs || !plain) return OpenValue.init;
                auto s = x[0].form, t = x[1].form, name = f == Builtin.minR ? "(Known.min_" : "(Known.max_", data = text("(.le ",s.term," ",t.term,")");
                auto yes = r.ordered(s,t,false), no = yes.length ? null : r.ordered(t,s,true);
                bool holds = yes.length != 0;
                string known = yes.length ? "(decide_eq_true " ~ yes ~ ")" : no.length ? "(decide_eq_false (not_le.2 " ~ no ~ "))" : null;
                if (!known.length && (assumed is null || !assumed(data,holds,known))) {
                    auto least = f == Builtin.minR ? s.term : t.term, most = f == Builtin.minR ? t.term : s.term;
                    return OpenValue.pieces(Kind.real_,text("(.add (.mask ",data," (.term ",least,")) (.mask (.not ",data,") (.term ",most,")))"),
                        text(name,"pieces ",x[0].proof," ",x[1].proof,")"));
                }
                auto first = holds == (f == Builtin.minR);
                return OpenValue.number(Kind.real_,first ? s : t,text(name,first ? "first " : "second ",x[0].proof," ",x[1].proof," ",known,")"));
            case Builtin.powRN: return raised(x[0],x[1]);
            case Builtin.powNN, Builtin.powZN, Builtin.powQN:
                auto y = raised(x[0],x[1],"reads_" ~ builtinInfo(f).code);
                y.kind = Kind.exact;
                return y.plain ? y : OpenValue.init;
            case Builtin.invQ:
                if (!x[0].plain) return OpenValue.init;
                auto z = inverted(x[0].form);
                if (!z.away.length) return OpenValue.init;
                return OpenValue.number(Kind.exact,z.form,"(Known.reads_invQ " ~ reads(x[0],z.operand) ~ " " ~ z.away ~ ")");
            case Builtin.gammaR: return gamma(x[0]);
            default: return OpenValue.init;
        }
    }

    // Functions that exponential functions, logarithms and roots give (`KnownPower.lean`).
    private OpenValue composed(Builtin f, OpenValue[] x) {
        OpenValue of(Builtin g, OpenValue y) { return y.known ? operation(Op.builtin,g,Sort.real_,[y]) : y; }
        OpenValue both(Op op, OpenValue y, OpenValue z) { return y.known && z.known ? operation(op,0,Sort.real_,[y,z]) : OpenValue.init; }
        static OpenValue number(Rational q) { return OpenValue.number(Kind.real_,rationalForm(q),"rfl"); }
        OpenValue by(string lemma, OpenValue y) {
            y.proof = "(" ~ lemma ~ ".trans " ~ y.proof ~ ")";
            return y;
        }
        auto t = x[0].form;
        // That a number has a sign, or that this is assumed.
        string known(Bound g, RealForm s) {
            auto p = surely(g,s);
            bool holds;
            string h;
            if (!p.length && g == Bound.above && assumed !is null && assumed("(.lt .zero " ~ s.term ~ ")",holds,h) && holds) p = "(of_decide_eq_true " ~ h ~ ")";
            return p;
        }
        switch (f) {
            case Builtin.powerR:
                auto positive = known(Bound.above,t), q = x[1].form;
                if (!positive.length && q.number && q.positive) {
                    auto none = nothing(t), least = none.length ? null : surely(Bound.least,t);
                    if (none.length) return OpenValue.number(Kind.real_,rationalForm(Rational(0)),
                        "(Known.power_zero " ~ x[0].proof ~ " " ~ none ~ " " ~ x[1].proof ~ " " ~ reals.above(q) ~ ")");
                    if (signs && least.length) return OpenValue.pieces(Kind.real_,"(.mask (.lt .zero " ~ t.term ~ ") (.term (.fn .exp (.mul " ~ q.term ~ " (.fn .log " ~ t.term ~ ")))))",
                        "(Known.power_least " ~ x[0].proof ~ " " ~ least ~ " " ~ x[1].proof ~ " " ~ reals.above(q) ~ ")");
                }
                if (!positive.length) { need(Bound.above,t); return OpenValue.init; }
                return by("(Known.power_above " ~ x[0].proof ~ " " ~ positive ~ ")",of(Builtin.expR,both(Op.mul,x[1],of(Builtin.logR,x[0]))));
            case Builtin.exp2R: return by("Known.exp2",of(Builtin.expR,both(Op.mul,x[0],of(Builtin.logR,number(Rational(2))))));
            case Builtin.log2R, Builtin.log10R:
                auto base = of(Builtin.logR,number(Rational(f == Builtin.log2R ? 2 : 10)));
                return by(f == Builtin.log2R ? "Known.log2" : "Known.log10",both(Op.mul,of(Builtin.logR,x[0]),base.known ? operation(Op.inv,0,Sort.real_,[base]) : base));
            case Builtin.hypotR: return by("Known.hypot",of(Builtin.sqrtR,both(Op.add,both(Op.mul,x[0],x[0]),both(Op.mul,x[1],x[1]))));
            default: break;
        }
        // The cube root, and the sign.
        auto root_ = f == Builtin.cbrtR, third = number(Rational(1)/Rational(3)), minus = number(Rational(-1)), s = t.term;
        auto above = "(.lt .zero " ~ s ~ ")", under = "(.lt " ~ s ~ " .zero)";
        string no(string c) {
            bool holds;
            string h;
            return assumed !is null && assumed(c,holds,h) && !holds ? h : null;
        }
        auto positive = known(Bound.above,t), negative = positive.length ? null : surely(Bound.above,reals.negated(t));
        if (negative.length) negative = "(neg_pos.1 " ~ negative ~ ")";
        else if (!positive.length && assumed !is null) {
            bool holds;
            string h;
            if (assumed(under,holds,h) && holds) negative = "(of_decide_eq_true " ~ h ~ ")";
        }
        OpenValue whole(int k, string rule, string because) { return OpenValue.number(Kind.exact,rationalForm(Rational(k)),"(Known.sign_" ~ rule ~ " " ~ x[0].proof ~ " " ~ because ~ ")"); }
        if (positive.length) return !root_ ? whole(1,"above",positive) : by("(Known.cbrt_above " ~ x[0].proof ~ " " ~ positive ~ ")",of(Builtin.expR,both(Op.mul,of(Builtin.logR,x[0]),third)));
        if (negative.length) return !root_ ? whole(-1,"below",negative) : by("(Known.cbrt_below " ~ x[0].proof ~ " " ~ negative ~ ")",
            both(Op.mul,minus,of(Builtin.expR,both(Op.mul,of(Builtin.logR,both(Op.mul,minus,x[0])),third))));
        auto none = nothing(t), h = no(above), h_ = no(under);
        if (none.length) return !root_ ? whole(0,"zero",none) : OpenValue.number(Kind.real_,rationalForm(Rational(0)),"(Known.cbrt_zero " ~ x[0].proof ~ " " ~ none ~ ")");
        if (h.length && h_.length) return !root_ ? whole(0,"none",h ~ " " ~ h_) : OpenValue.number(Kind.real_,rationalForm(Rational(0)),"(Known.cbrt_none " ~ x[0].proof ~ " " ~ h ~ " " ~ h_ ~ ")");
        if (!signs) { need(Bound.apart,t); return OpenValue.init; }
        string part(string s) { return root_ ? "(.fn .exp (.div (.fn .log " ~ s ~ ") (.nat 3)))" : ".one"; }
        auto below_ = "(.mask " ~ under ~ " (.term (.neg " ~ part("(.neg " ~ s ~ ")") ~ ")))", kind = root_ ? Kind.real_ : Kind.exact;
        auto rule = root_ ? "(Known.cbrt_" : "(Known.sign_";
        return h.length ? OpenValue.pieces(kind,below_,rule ~ "least " ~ x[0].proof ~ " " ~ h ~ ")") :
            OpenValue.pieces(kind,"(.add (.mask " ~ above ~ " (.term " ~ part(s) ~ ")) " ~ below_ ~ ")",rule ~ "pieces " ~ x[0].proof ~ ")");
    }

    /// A quotient of natural numbers is another number.
    OpenValue quotient(RealForm top, Rational below) {
        auto x = written(top,Sort.natural);
        x.value = "((" ~ x.value ~ ") / " ~ below.toString ~ ")";
        auto e = "((" ~ x.value ~ " : ℕ) : ℝ)";
        x.form = reals.atom(e,e,null,"(Nat.cast_nonneg _)");
        auto atom = &reals.at(x.form);
        atom.name = "quotient";
        atom.argument = top;
        atom.exponent = below;
        x.reading = "rfl";
        named(x.form,x.value,x.reading,Sort.natural);
        return x;
    }

    // A natural variable, times a natural number, plus another one.
    private static struct Line { string index; RealForm atom; uint from, step; bool closed() const { return !step; } }
    private bool line(OpenValue x, out Line l, uint most) {
        if (!x.plain || !x.form.poly.known) return false;
        foreach (p; x.form.poly.parts) {
            if (!p.factor.integral || p.factor < Rational(0) || p.factor > Rational(most)) return false;
            auto n = cast(uint)p.factor.integer;
            if (!p.monomial.length) { l.from = n; continue; }
            if (p.monomial.length > 1 || p.monomial[0].exponent != 1 || p.monomial[0].variable & 1 || l.step) return false;
            l.atom = reals.atomForm(p.monomial[0].variable/2);
            l.index = reals.at(l.atom).name == "index" ? reals.at(l.atom).index : null;
            l.step = n;
            if (!l.index.length) return false;
        }
        return true;
    }
    private static RealForm natural(uint n) { return RealForm.numeral(text("((",n," : ℕ) : ℝ)"),text("(.nat ",n,")"),Rational(n)); }

    // A power over the complete range plays the same role for a fixed
    // bound as for a symbolic one. Keep it as an atom, avoiding expansion
    // of e.g. a rational's thousandth power in the generated equality.
    private RealForm raised(RealForm x, uint n) {
        foreach (ref m; mosts) if (x.number && m.bound.form.number && m.bound.form.value == Rational(n))
            return reals.power(x,text(n));
        return reals.raised(x,n);
    }

    // A power whose exponent is affine in a natural variable. That of the
    // variable is an atom, for the base as it was met with first.
    private OpenValue raised(OpenValue x, OpenValue n, string lemma = "power") {
        Line l;
        if (!x.plain) return OpenValue.init;
        if (!line(n,l,4096)) {
            auto i = mosts.length && n.kind == Kind.exact && n.plain ? written(n.form,Sort.natural) : OpenValue.init;
            if (!i.known) return i;
            auto power = reals.power(x.form,argument(i.value)), base = reals.argument(power);
            return OpenValue.number(Kind.real_,power,text("(Known.",lemma,"_index ",argument(i.value)," ",x.kind == Kind.real_ ? shown(x,base) : reads(x,base)," ",n.proof," ",as(n,i),")"));
        }
        if (l.closed) return OpenValue.number(Kind.real_,raised(x.form,l.from),
            text("(Known.",lemma,"_number ",l.from," ",x.proof," ",n.proof," ",reals.equal(n.form,natural(l.from)),")"));
        auto power = reals.power(x.form,l.index), base = reals.argument(power);
        auto hx = x.kind == Kind.real_ ? shown(x,base) : reads(x,base);
        if (!l.from && l.step == 1) return OpenValue.number(Kind.real_,power,
            text("(Known.",lemma,"_index ",l.index," ",hx," ",n.proof," ",reals.equal(n.form,l.atom),")"));
        auto exponent = reals.added(natural(l.from),reals.multiplied(natural(l.step),l.atom));
        return OpenValue.number(Kind.real_,reals.multiplied(reals.raised(base,l.from),reals.raised(power,l.step)),
            text("(Known.",lemma,"_affine ",l.from," ",l.step," ",l.index," ",hx," ",n.proof," ",reals.equal(n.form,exponent),")"));
    }
    // That an exact number is this one, as it is written.
    private string as(OpenValue x, OpenValue y) {
        auto same = reals.equal(x.form,y.form);
        return y.reading == "rfl" ? same : "(" ~ same ~ ".trans " ~ y.reading ~ ".symm)";
    }
    // The inverse of a number that is not zero, for the operand as it stands
    // in the form.
    private static struct Inverse { RealForm form, operand; string away; }
    private Inverse inverted(RealForm x) {
        auto z = Inverse(x,x);
        if (x.number && x.value.zero) return z;
        auto above = x.number || reals.above(x).length, known = above ? null : surely(Bound.apart,x);
        if (!above && !known.length) return z;
        z.form = reals.inverted(x);
        if (!x.monomial) z.operand = reals.argument(z.form);
        z.away = !above ? surely(Bound.apart,z.operand) : x.number && !x.positive ? "(RealTerm.differ [] " ~ x.term ~ " .zero rfl)" : reals.above(z.operand) ~ ".ne'";
        return z;
    }
    // An exact number in another form.
    private string reads(OpenValue x, RealForm form) {
        return x.form.term == form.term ? x.proof : "(Known.reads_shown " ~ reals.list ~ " " ~ x.form.term ~ " " ~ form.term ~ " " ~ x.proof ~ " rfl)";
    }

    // Γ(i+1) is a factorial, and Γ(i+k+1) one times a binomial.
    private OpenValue gamma(OpenValue x) {
        Line l;
        if (!line(x,l,64) || l.step != 1 || !l.from) return OpenValue.init;
        auto one = rationalForm(Rational(1)), factorial = reals.factorial(l.index);
        if (l.from == 1) return OpenValue.number(Kind.real_,factorial,
            text("(Known.gamma_index ",l.index," ",x.proof," ",reals.equal(x.form,reals.added(l.atom,one)),")"));
        auto k = l.from-1, constant = Rational(1);
        foreach (j; 2 .. k+1) constant = constant*Rational(j);
        auto c = RealForm.numeral("((" ~ constant.toString ~ " : ℕ) : ℝ)","(.nat " ~ constant.toString ~ ")",constant);
        return OpenValue.number(Kind.real_,reals.multiplied(reals.multiplied(reals.choose(l.index,k),factorial),c),
            text("(Known.gamma_behind ",l.index," ",k," ",constant," ",x.proof," rfl ",reals.equal(x.form,reals.added(l.atom,reals.added(natural(k),one))),")"));
    }

    // A binomial in the column k, by either of its lower indices.
    private OpenValue choose(OpenValue x, OpenValue y) {
        Line top, low;
        if (x.kind != Kind.exact || y.kind != Kind.exact) return OpenValue.init;
        if (mosts.length) {
            auto n = x.plain ? written(x.form,Sort.natural) : OpenValue.init, k = n.known && y.plain ? written(y.form,Sort.natural) : OpenValue.init;
            if (!k.known) return k;
            auto N = argument(n.value), K = argument(k.value);
            return OpenValue.number(Kind.exact,reals.binomial(N,K),text("(Known.choose_value ",N," ",K," ",x.proof," ",y.proof," ",as(x,n)," ",as(y,k),")"));
        }
        if (!line(x,top,4096) || !line(y,low,4096) || top.step != 1) return OpenValue.init;
        bool column = low.closed && low.from == top.from;
        if (!column && (low.from || low.step != 1 || low.index != top.index)) return OpenValue.init;
        auto k = natural(top.from);
        return OpenValue.number(Kind.exact,reals.choose(top.index,top.from),
            text("(Known.choose_index ",top.index," ",top.from," ",x.proof," ",y.proof," ",reals.equal(x.form,reals.added(top.atom,k)),
                column ? " (Or.inl " ~ reals.equal(y.form,k) : " (Or.inr " ~ reals.equal(y.form,top.atom),"))"));
    }

    // The products over all numbers below a natural variable that spell out a
    // factorial, or a rising factorial over a factorial.
    private OpenValue product(uint id) {
        import qsym.binding : BoundTerm;
        import qsym.functional : FunctionSyntax;
        BoundTerm count, family;
        if (!FunctionSyntax.numericFactors(a,b,b.at(id),count,family)) return OpenValue.init;
        auto f = b.node(family);
        auto n = term(count.id);
        Line l;
        if (f.op != BoundOp.lambda || n.kind != Kind.exact || !line(n,l,1) || l.from || l.step != 1) return OpenValue.init;
        auto at = "(Known.exactly Nat.cast_injective " ~ n.proof ~ " rfl " ~ reals.equal(n.form,l.atom) ~ ")";
        bool whole = b.type(b.at(id)) == b.scalarType(Sort.natural);
        Rational r;
        auto each = eachFactor(f.a,whole,r);
        if (!each.length) return OpenValue.init;
        if (whole) return OpenValue.number(Kind.exact,reals.factorial(l.index),"(Known.reads_value (Known.call (Known.factorial_product " ~ each ~ ") " ~ at ~ " rfl) rfl)");
        // The value of the empty product.
        auto fixed = b.node(b.at(b.node(b.at(id)).a)), function_ = b.node(b.at(fixed.a));
        auto empty = term(b.node(b.at(function_.a)).c);
        if (empty.kind != Kind.real_ || !empty.plain || !empty.form.number || !empty.form.value.one) return OpenValue.init;
        auto rest = shown(empty,rationalForm(Rational(1))) ~ " " ~ each ~ ") " ~ at ~ " rfl)";
        if (r.integral && r <= Rational(4096)) {
            auto k = cast(uint)r.integer-1;
            auto order = "(RealTerm.equal [] " ~ rationalForm(r).term ~ " " ~ reals.added(natural(k),rationalForm(Rational(1))).term ~ " rfl)";
            return OpenValue.number(Kind.real_,reals.choose(l.index,k),text("(Known.call (Known.rising_column (",r.toString,") ",k," ",order," ",rest));
        }
        return OpenValue.number(Kind.real_,reals.rising(l.index,r),"(Known.call (Known.rising_product (" ~ r.toString ~ ") " ~ rest);
    }
    // That every factor is j+1, or (r+j)/(j+1).
    private string eachFactor(uint id, bool whole, out Rational r) {
        auto j = text("j",variables.length), scoped = reals.atoms.length;
        variables ~= exactVariable(j,Sort.natural);
        scope (exit) {
            variables.length--;
            reals.forget(scoped);
        }
        auto atom = reals.index(j), next = reals.added(atom,rationalForm(Rational(1)));
        auto inverse = reals.inverted(next); // in this form
        auto x = term(id);
        if (x.kind != (whole ? Kind.exact : Kind.real_) || !x.plain || !x.form.poly.known) return null;
        string proof;
        if (whole) {
            if (x.form.poly.key != next.poly.key) return null;
            proof = reads(x,next);
        } else {
            foreach (p; x.form.poly.parts) if (p.monomial == inverse.poly.parts[0].monomial) r = p.factor;
            auto form = reals.multiplied(reals.added(rationalForm(r),atom),inverse);
            if (r <= Rational(0) || x.form.poly.key != form.poly.key) return null;
            proof = shown(x,form);
        }
        return "(fun " ~ j ~ " => " ~ proof ~ ")";
    }

    private OpenValue embedded_(OpenValue[] x, string proof) {
        return x[0].plain ? OpenValue.number(Kind.exact,x[0].form,proof) : OpenValue.pieces(Kind.exact,x[0].data,proof);
    }

    // An operation that the evaluation of closed terms has.
    private OpenValue closed(Op op, uint value, Sort sort, OpenValue[] x) {
        Evaluated[] operands;
        foreach (ref z; x) operands ~= Evaluated(z.form,z.proof);
        auto y = Evaluation(a,b,reals).apply(op,value,sort,operands);
        return y.known ? OpenValue.number(Kind.real_,y.real_,y.proof) : OpenValue.init;
    }

    private OpenValue masked(OpenValue p, OpenValue x, Sort sort) {
        if (p.kind != Kind.truth || !x.numeric) return OpenValue.init;
        if (p.holds) {
            x.proof = "(Known." ~ (x.kind == Kind.real_ ? "mask_true " : "reads_on ") ~ p.proof ~ " " ~ x.proof ~ ")";
            x.value = x.reading = null;
            return x;
        }
        auto lemma = x.kind == Kind.real_ ? "masked" : "reads_masked " ~ castOf(sort) ~ "_zero";
        return OpenValue.pieces(x.kind,"(.mask " ~ p.data ~ " " ~ x.piece ~ ")","(Known." ~ lemma ~ " " ~ p.proof ~ " (fun " ~ scoped ~ " => " ~ x.proof ~ "))");
    }

    private void cut(RealForm x, RealForm y) {
        auto d = y.poly.plus(x.poly,Rational(-1));
        if (!d.known) return;
        foreach (p; d.parts) if (p.monomial.length) {
            auto atom = p.monomial[0].variable/2;
            Rational s, t;
            if (d.affine(atom,s,t) && !s.zero) cuts ~= Cut(atom,-t/s);
            return;
        }
    }

    /// A term of the binding language, other than a law.
    /// A term without variables that are bound here.
    package bool closedTerm(uint id, out Term t) {
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.scalar) { t = a.at(n.data); return true; }
        Term x, y;
        bool two = n.b != uint.max;
        if (n.op != BoundOp.primitive || !closedTerm(n.a,x) || two && !closedTerm(n.b,y)) return false;
        t = a.viewRebuild(a.at(n.data),two ? [x,y] : [x],true);
        return true;
    }
    // The value of a term in a tuple.
    private OpenValue part(uint id) {
        auto x = term(id);
        with (Kind) switch (x.kind) {
            case real_:
                if (!x.plain) return OpenValue.init;
                x.value = "(" ~ x.form.expression ~ " : ℝ)";
                return x;
            case exact:
                Sort s;
                auto y = x.plain && b.typePool.scalarSort(b.type(b.at(id)),s) ? written(x.form,s) : OpenValue.init;
                if (y.known) y.proof = "(Known.exactly " ~ castOf(s) ~ "_injective " ~ x.proof ~ " " ~ y.reading ~ " " ~ reals.equal(x.form,y.form) ~ ")";
                return y;
            case truth: return x.value.length ? x : OpenValue.init;
            case missing: return OpenValue.init;
            default: return x;
        }
    }
    OpenValue term(uint id) {
        if (!budget) return OpenValue.init;
        --budget;
        auto n = b.node(b.at(id));
        switch (n.op) {
            case BoundOp.scalar: return scalar(a.at(n.data));
            case BoundOp.variable: return n.data < variables.length ? variables[$-1-n.data] : OpenValue.init;
            case BoundOp.chooseN:
                auto x = term(n.a);
                return x.known ? choose(x,term(n.b)) : x;
            case BoundOp.apply:
                if (loops !is null && b.node(b.at(n.a)).op == BoundOp.fixed) return loops(id);
                auto f = b.node(b.at(n.a)).op == BoundOp.fixed ? OpenValue.init : term(n.a);
                if (f.kind != Kind.function_ || f.at_ is null) return product(id);
                auto ask = presence;
                presence = false;
                auto x = term(n.b);
                if (x.kind != Kind.exact || !x.plain) return OpenValue.init;
                string same;
                presence = ask;
                auto y = f.at_(this,x,same);
                if (!y.known) return y;
                y.proof = "((Known.called (g := " ~ f.value ~ ") " ~ f.proof ~ " " ~ same ~ ").trans " ~ y.proof ~ ")";
                if (y.kind == Kind.exact) y.proof = "(Known.reads_value " ~ y.proof ~ " " ~ y.reading ~ ")";
                return y;
            case BoundOp.member:
                // Whether a function has a value there.
                auto d = b.node(b.at(n.a));
                auto f = d.op == BoundOp.domain ? term(d.a) : OpenValue.init;
                if (f.kind != Kind.function_ || f.at_ is null) return OpenValue.init;
                auto x = term(n.b);
                if (x.kind != Kind.exact || !x.plain) return OpenValue.init;
                string same;
                auto y = there(() => f.at_(this,x,same));
                return y.known ? OpenValue.decided(!y.absent,"(Known." ~ (y.absent ? "not_in_domain " : "in_domain ") ~ f.proof ~ " " ~ same ~ " " ~ y.proof ~ ")") : y;
            case BoundOp.bottom: return OpenValue.missing("rfl");
            case BoundOp.primitive:
                auto op = a.view(a.at(n.data));
                if (op.sort == Sort.natural && functions) {
                    // A quotient, or a term with a certificate for its domain.
                    Term t;
                    if ((lengths.length || op.op == Op.builtin && op.value == Builtin.divN) && closedTerm(id,t) && (!lengths.length || lengths.canFind(t))) {
                        auto x = exactly(t);
                        if (x.known) return x;
                    }
                }
                return apply(op.op,cast(uint)op.value,op.sort,n.b == uint.max ? 1 : 2,(uint i) => term(i ? n.b : n.a));
            case BoundOp.conditional:
                auto p = term(n.a);
                if (p.absent) return OpenValue.missing("(Known.missing_condition _ _ " ~ p.proof ~ ")");
                if (p.kind != Kind.truth) return OpenValue.init;
                if (p.value.length) {
                    auto z = term(p.holds ? n.b : n.c);
                    if (!z.known) return z;
                    z.proof = "(Known.chosen_" ~ (z.kind == Kind.exact ? "number_" : "") ~ p.value ~ " _ " ~ p.proof ~ " " ~ z.proof ~ ")";
                    return z;
                }
                auto outer = given;
                scope (exit) given = outer;
                auto h = scoped, other = "(.not " ~ p.data ~ ")";
                if (functions) given = outer ~ Given(p.data,true,h);
                auto x = term(n.b);
                if (functions) given = outer ~ Given(other,true,h);
                auto y = x.known ? term(n.c) : x;
                if (x.absent || y.absent) return behind(p.data,x.absent);
                if (x.kind != Kind.real_ || y.kind != Kind.real_) return OpenValue.init;
                return OpenValue.pieces(Kind.real_,"(.add (.mask " ~ p.data ~ " " ~ x.piece ~ ") (.mask " ~ other ~ " " ~ y.piece ~ "))",
                    "(Known.chosen " ~ p.proof ~ " (fun " ~ h ~ " => " ~ x.proof ~ ") (fun " ~ h ~ " => " ~ y.proof ~ "))");
            case BoundOp.pair:
                if (rows !is null) {
                    auto x = rows(id);
                    if (x.known) return x;
                }
                auto x = part(n.a), y = x.known ? part(n.b) : x;
                if (!y.known) return y;
                auto z = OpenValue.tuple(x,y);
                z.proof = "(Known.pair " ~ x.proof ~ " " ~ y.proof ~ ")";
                return z;
            case BoundOp.vectorNil:
                auto x = OpenValue.list(null);
                x.proof = "Known.nil";
                return x;
            case BoundOp.vectorCons:
                auto x = part(n.a), y = x.known ? term(n.b) : x;
                if (!y.known) return y;
                auto z = OpenValue.list(x ~ y.parts);
                z.proof = "(Known.cons " ~ x.proof ~ " " ~ y.proof ~ ")";
                return z;
            case BoundOp.first, BoundOp.rest:
                auto x = term(n.a);
                if (x.kind != Kind.pair) return OpenValue.init;
                return x.parts[n.op == BoundOp.rest].at("(Known." ~ (n.op == BoundOp.rest ? "rest " : "first ") ~ x.proof ~ ")");
            case BoundOp.get:
                auto x = term(n.a);
                Number q;
                auto at = b.node(b.at(n.b));
                if (x.kind != Kind.row) return OpenValue.init;
                if (at.op != BoundOp.scalar || !b.literalNumber(a.at(at.data),q)) {
                    // An index that turns out to be a number.
                    auto k = term(n.b);
                    Rational place;
                    if (k.kind != Kind.exact || !k.plain || !k.form.becomes(place) || !(place < Rational(cast(long)x.parts.length))) return OpenValue.init;
                    auto j = numeral(place,Sort.natural);
                    return x.parts[cast(size_t)place.integer].at("(Known.entry " ~ x.proof ~ " (Known.exactly Nat.cast_injective " ~ k.proof ~ " " ~ j.reading ~ " " ~ reals.equal(k.form,j.form) ~ ") (of_decide_eq_true rfl) rfl)");
                }
                if (!(q.re < Rational(cast(long)x.parts.length))) return OpenValue.init;
                auto i = Evaluation(a,b,reals).scalar(a.at(at.data));
                return x.parts[cast(size_t)q.re.integer].at("(Known.entry " ~ x.proof ~ " " ~ i.proof ~ " (of_decide_eq_true rfl) rfl)");
            case BoundOp.distributionDensityAt: return density(n.a,term(n.b));
            case BoundOp.defined:
                auto x = b.node(b.at(n.a)).op == BoundOp.apply ? there(() => term(n.a)) : term(n.a);
                if (!x.known && functions && b.typePool.view(b.type(b.at(n.a))).kind == TypeKind.distribution) {
                    // A law with one draw, or a point.
                    auto r = text("r",variables.length), scoped = reals.atoms.length;
                    Draw d;
                    bool found = drawn(n.a,r,d);
                    leave(scoped);
                    if (found) return OpenValue.decided(true,"(Known.rows_present " ~ d.proof ~ ")");
                    if (!blocked.length) x = point(n.a);
                }
                if (x.absent) return OpenValue.decided(false,"(Known.absent " ~ x.proof ~ ")");
                if (!x.known) return x;
                // How a literal number is a real one does not follow from its proof.
                Sort sort;
                auto number = x.kind == Kind.exact && b.typePool.scalarSort(b.type(b.at(n.a)),sort);
                return OpenValue.decided(true,"(Known." ~ (number ? "present_number (c := " ~ castOf(sort) ~ ") " : "present ") ~ x.proof ~ ")");
            case BoundOp.guard:
                auto p = term(n.a), x = p.holds ? term(n.b) : OpenValue.init;
                if (p.absent) return OpenValue.missing("(Known.missing_left Binding.guardValue " ~ p.proof ~ ")");
                if (partially && p.fails) return OpenValue.missing("(Known.missing_guard _ " ~ p.proof ~ ")");
                if (partially && p.kind == Kind.truth && !p.value.length) {
                    if (!needed.length) needed = p.data;
                    return behind(p.data,false);
                }
                if (x.known) x.proof = "(Known." ~ (x.kind == Kind.exact ? "guard_number " : x.absent ? "guarded " : "guard ") ~ p.proof ~ " " ~ x.proof ~ ")";
                return x;
            case BoundOp.distributionMass:
                auto x = term(n.a);
                if (x.kind != Kind.law) return OpenValue.init;
                return OpenValue.number(Kind.real_,rationalForm(Rational(x.parts.length != 0)),"(Known." ~ (x.parts.length ? "mass_point " : "mass_empty ") ~ x.proof ~ ")");
            default: return OpenValue.init;
        }
    }

    /* Laws, as far as weights read their densities (`KnownDensity.lean`). */

    // The atoms of a variable and the conditions on it do not outlive its scope.
    private void leave(size_t scoped) {
        reals.forget(scoped);
        foreach (s; [&blocked,&needed,&where]) if (s.length && !Data.read(*s).reads((i) => i < scoped)) *s = null;
    }
    // In the scope of one more variable.
    private OpenValue under(OpenValue[] outside, OpenValue x, scope OpenValue delegate() @safe f) {
        auto before = variables;
        variables = outside ~ x;
        scope (exit) variables = before;
        return f();
    }
    // The choice that a condition makes. One that is not decided is asked for.
    private bool chosen(OpenValue p) {
        if (p.kind == Kind.truth && !p.value.length && !blocked.length) blocked = p.data;
        return p.kind == Kind.truth && p.value.length;
    }
    // A point, or nothing.
    package OpenValue point(uint id) {
        auto n = b.node(b.at(id));
        OpenValue made(string value, string proof, OpenValue[] parts) {
            OpenValue x;
            x.kind = Kind.law;
            x.value = value;
            x.proof = proof;
            x.parts = parts;
            return x;
        }
        switch (n.op) {
            case BoundOp.variable: return term(id);
            case BoundOp.distributionZero: return made("(Distribution.Presentation.zero : (" ~ b.leanType(b.type(b.at(id))) ~ " : Binding.Ty).denote)","rfl",null);
            case BoundOp.distributionDirac:
                auto inner = b.typePool.view(b.type(b.at(n.a))).kind == TypeKind.distribution;
                auto y = inner ? point(n.a) : term(n.a);
                if (y.kind == Kind.real_ && y.plain) y.value = "(" ~ y.form.expression ~ " : ℝ)";
                if (y.absent || !y.value.length || inner && y.kind != Kind.law || y.kind == Kind.exact) return OpenValue.init;
                return made("(Distribution.Presentation.dirac " ~ argument(y.value) ~ ")","(Known.dirac " ~ y.proof ~ ")",[y]);
            case BoundOp.conditional:
                auto p = term(n.a);
                if (!chosen(p)) return OpenValue.init;
                auto x = point(p.holds ? n.b : n.c);
                x.proof = "(Known.chosen_" ~ p.value ~ " _ " ~ p.proof ~ " " ~ x.proof ~ ")";
                return x;
            case BoundOp.distributionBind:
                if (b.node(b.at(n.b)).op != BoundOp.lambda || b.typePool.view(b.type(b.at(id))).fields[0] == b.scalarType(Sort.real_)) return OpenValue.init;
                auto x = point(n.a);
                if (x.kind != Kind.law) return x;
                if (!x.parts.length) return made("(Distribution.Presentation.zero : (" ~ b.leanType(b.type(b.at(id))) ~ " : Binding.Ty).denote)","(Known.bind_empty " ~ x.proof ~ ")",null);
                auto y = under(variables,bound(x.parts[0]),() => point(b.node(b.at(n.b)).a));
                y.proof = "(Known.bind_point " ~ x.proof ~ " " ~ y.proof ~ ")";
                return y;
            default: return OpenValue.init;
        }
    }
    // `Known.Rows`: one draw with this weight, the number `r`, and what follows returns a value for it.
    private static struct Draw {
        string proof;
        uint weight;
        OpenValue[] outside; // the variables there
        OpenValue result;
    }
    private bool drawn(uint id, string r, out Draw d) {
        auto n = b.node(b.at(id));
        switch (n.op) {
            case BoundOp.distributionWeight:
                auto f = b.node(b.at(n.a));
                if (f.op != BoundOp.lambda || b.node(b.at(n.b)).op != BoundOp.distributionLebesgue) return false;
                d.weight = f.a;
                d.outside = variables;
                d.result = realVariable(r);
                auto w = under(variables,d.result,() => term(f.a));
                if (w.kind != Kind.real_) return false;
                d.proof = "(Known.rows_draw (fun " ~ r ~ " => ⟨_, " ~ w.proof ~ "⟩))";
                return true;
            case BoundOp.conditional:
                auto p = term(n.a);
                if (!chosen(p) || !drawn(p.holds ? n.b : n.c,r,d)) return false;
                d.proof = "(Known.rows_" ~ p.value ~ " " ~ p.proof ~ " " ~ d.proof ~ ")";
                return true;
            case BoundOp.distributionBind:
                auto k = b.node(b.at(n.b));
                if (k.op != BoundOp.lambda || b.typePool.view(b.type(b.at(id))).fields[0] == b.scalarType(Sort.real_) || !drawn(n.a,r,d)) return false;
                auto y = under(variables,bound(d.result),() => point(k.a));
                if (y.kind != Kind.law || !y.parts.length) return false;
                d.result = y.parts[0];
                d.proof = "(Known.rows_bind " ~ d.proof ~ " (fun " ~ r ~ " => " ~ y.proof ~ "))";
                return true;
            default: return false;
        }
    }
    // The density of a law at a point.
    private OpenValue density(uint id, OpenValue x) {
        if (!functions || x.kind != Kind.real_ || !x.plain) return OpenValue.init;
        auto n = b.node(b.at(id));
        OpenValue by(string proof, OpenValue y) {
            y.proof = "(" ~ proof ~ ".trans " ~ y.proof ~ ")";
            return y;
        }
        auto nothing_ = OpenValue.number(Kind.real_,rationalForm(Rational(0)),null);
        switch (n.op) {
            case BoundOp.distributionZero, BoundOp.distributionDirac, BoundOp.variable:
                auto s = point(id);
                if (s.kind != Kind.law || s.parts.length && s.parts[0].kind != Kind.real_) return OpenValue.init;
                if (!s.parts.length) {
                    nothing_.proof = "(Known.density_void " ~ s.proof ~ " " ~ x.proof ~ ")";
                    return nothing_;
                }
                auto y = bound(s.parts[0]), away = y.plain ? surely(Bound.apart,reals.subtracted(x.form,y.form)) : null;
                if (!away.length) return OpenValue.init;
                nothing_.proof = "(Known.density_away (Known.point_at " ~ s.proof ~ " " ~ shown(y,y.form) ~ ") " ~ x.proof ~ " " ~ away ~ ")";
                return nothing_;
            case BoundOp.conditional:
                auto p = term(n.a);
                if (!chosen(p)) return OpenValue.init;
                auto y = density(p.holds ? n.b : n.c,x);
                y.proof = "(Known.density_" ~ p.value ~ " " ~ p.proof ~ " " ~ y.proof ~ ")";
                return y;
            case BoundOp.distributionScale:
                auto w = term(n.a), y = w.kind == Kind.real_ ? density(n.b,x) : OpenValue.init;
                if (y.kind != Kind.real_) return OpenValue.init;
                return by("(Known.density_scale " ~ y.proof ~ ")",operation(Op.mul,0,Sort.real_,[w,y]));
            case BoundOp.distributionWeight:
                auto f = b.node(b.at(n.a));
                if (f.op != BoundOp.lambda || b.node(b.at(n.b)).op != BoundOp.distributionLebesgue) return OpenValue.init;
                auto y = under(variables,at(x.form),() => term(f.a));
                return y.kind == Kind.real_ ? by("(Known.density_function " ~ x.proof ~ ")",y) : OpenValue.init;
            case BoundOp.distributionBind:
                auto k = b.node(b.at(n.b));
                if (k.op != BoundOp.lambda) return OpenValue.init;
                auto r = text("r",variables.length), scoped = reals.atoms.length;
                Draw d;
                string line;
                Rational slope;
                RealForm offset;
                if (drawn(n.a,r,d)) {
                    auto y = under(variables,bound(d.result),() => point(k.a)), z = y.parts.length ? y.parts[0] : OpenValue.init;
                    if (z.kind == Kind.real_ && z.plain && affine(z.form,scoped,slope,offset))
                        line = "(fun " ~ r ~ " => (Known.point_at " ~ y.proof ~ " " ~ shown(bound(z),reals.added(reals.multiplied(rationalForm(slope),reals.atomForm(scoped)),offset)) ~ "))";
                }
                leave(scoped);
                if (line.length) {
                    auto u = reals.divided(reals.subtracted(x.form,offset),rationalForm(slope));
                    auto w = under(d.outside,at(u),() => term(d.weight));
                    if (w.kind != Kind.real_) return OpenValue.init;
                    auto size = rationalForm(slope < Rational(0) ? -slope.inverse : slope.inverse), a_ = rationalForm(slope);
                    auto square = "(.mul (.mul " ~ size.term ~ " " ~ a_.term ~ ") (.mul " ~ size.term ~ " " ~ a_.term ~ "))";
                    auto y = operation(Op.mul,0,Sort.real_,[w,OpenValue.number(Kind.real_,size,"rfl")]);
                    return by("(Known.density_rows " ~ a_.expression ~ " " ~ offset.expression ~ " " ~ x.form.expression ~ " " ~ size.expression ~ " " ~ d.proof ~ " " ~ line ~ " " ~ x.proof ~ " " ~
                        reals.positive(size) ~ " (RealTerm.equal [] " ~ square ~ " .one rfl))",y);
                }
                if (blocked.length) return OpenValue.init;
                auto s = point(n.a);
                if (s.kind != Kind.law) return OpenValue.init;
                if (!s.parts.length) {
                    nothing_.proof = "(Known.density_empty " ~ s.proof ~ " " ~ x.proof ~ ")";
                    return nothing_;
                }
                auto y = under(variables,bound(s.parts[0]),() => density(k.a,x));
                y.proof = "(Known.density_point " ~ s.proof ~ " " ~ y.proof ~ ")";
                return y;
            default: return OpenValue.init;
        }
    }
    // A number as the value of a variable.
    private static OpenValue at(RealForm u) {
        auto v = OpenValue.number(Kind.real_,u,null);
        v.value = "(" ~ u.expression ~ " : ℝ)";
        return bound(v);
    }
    // A number as a line in one of the atoms.
    private bool affine(RealForm x, size_t atom, out Rational slope, out RealForm offset) {
        if (!x.poly.known) return false;
        Polynomial rest = {known: true};
        foreach (p; x.poly.parts) {
            bool here;
            foreach (m; p.monomial) if (m.variable/2 == atom) { if (m.variable & 1 || p.monomial.length > 1 || m.exponent != 1) return false; here = true; }
            if (here) slope = p.factor; else rest.parts ~= p;
        }
        offset = reals.summed(rest);
        return !slope.zero;
    }

    /// A numeral of an exact sort, as a value.
    static OpenValue literal(Rational q, Sort s) {
        auto x = OpenValue.number(Kind.exact,RealForm.numeral("((" ~ q.toString ~ " : " ~ typeOf(s) ~ ") : ℝ)",
            (s == Sort.natural ? "(.nat " ~ q.toString : (s == Sort.integer ? "(.int (" : "(.rat (") ~ q.toString ~ ")") ~ ")",q),"-");
        x.value = "(" ~ q.toString ~ " : " ~ typeOf(s) ~ ")";
        x.reading = "rfl";
        return x;
    }

    /// The number `origin + stride·i` as it is shown, for a natural variable.
    OpenValue line(Rational origin, Rational stride, string i, Sort s) {
        auto index = reals.index(i);
        OpenValue x;
        if (s == Sort.real_) {
            auto y = stride.one ? index : reals.multiplied(rationalForm(stride),index);
            if (!origin.zero) y = reals.added(rationalForm(origin),y);
            x = OpenValue.number(Kind.real_,y,"-");
            x.value = y.expression;
            return x;
        }
        if (!exact(s) || s != Sort.rational && !(origin.integral && stride.integral)) return x;
        if (s == Sort.natural && (origin < Rational(0) || stride < Rational(0))) return x;
        x = embedding(index,i,"rfl",Sort.natural,s);
        if (!stride.one) x = combined(false,numeral(stride,s),x,s);
        return origin.zero ? x : combined(true,numeral(origin,s),x,s);
    }
    package OpenValue numeral(Rational q, Sort s) {
        auto y = literal(q,s);
        y.value = q < Rational(0) || !q.integral ? "(" ~ q.toString ~ ")" : q.toString;
        return y;
    }
    /// The sum of two numbers as it is written.
    package OpenValue sum(OpenValue y, OpenValue z, Sort s) {
        auto w = combined(true,y,z,s);
        w.value = "(" ~ w.value ~ ")";
        return w;
    }
    // A sum or a product of values as they are written.
    package OpenValue combined(bool sum, OpenValue y, OpenValue z, Sort s) {
        auto w = OpenValue.number(Kind.exact,sum ? reals.added(y.form,z.form) : reals.multiplied(y.form,z.form),"-");
        w.value = y.value ~ (sum ? " + " : " * ") ~ z.value;
        w.reading = "((" ~ castOf(s) ~ (sum ? "_add" : "_mul") ~ " _ _).trans (congrArg₂ (fun p q : ℝ => p " ~ (sum ? "+" : "*") ~ " q) " ~ y.reading ~ " " ~ z.reading ~ "))";
        return w;
    }
    // A number of one exact sort as one of another.
    package OpenValue embedding(RealForm form, string value, string reading, Sort from, Sort to) {
        import std.algorithm.searching : canFind;
        auto x = OpenValue.number(Kind.exact,form,"-");
        x.value = value;
        x.reading = reading;
        if (from == to) return x;
        auto name = !value.canFind!(c => c == ' ' || c == '(');
        x.value = "(" ~ (name ? value : "(" ~ value ~ " : " ~ typeOf(from) ~ ")") ~ " : " ~ typeOf(to) ~ ")";
        x.reading = (to == Sort.integer ? "(Int" : "(Rat") ~ (from == Sort.natural ? ".cast_natCast " : ".cast_intCast ") ~ (name ? value : "_") ~ ")";
        if (reading != "rfl") x.reading = "(" ~ x.reading ~ ".trans " ~ reading ~ ")";
        return x;
    }
    /// A name for a number of an exact sort, with the proof that it embeds
    /// into the form.
    void named(RealForm form, string value, string reading, Sort s) { exacts[form.expression] = Exact(value,reading,s); }
    /// A number of an exact sort with this form, as it is written: a sum of
    /// multiples of such numbers, or of products of them. The constant is last.
    OpenValue written(RealForm form, Sort s) {
        OpenValue sum, none;
        if (!exact(s) || !form.poly.known) return none;
        if (auto y = form.poly.key in differences) return embedding(y.form,y.value,y.reading,Sort.natural,s);
        OpenValue constant = numeral(Rational(0),s);
        foreach (p; form.poly.parts) {
            if (s != Sort.rational && !p.factor.integral) return none;
            if (s == Sort.natural && p.factor < Rational(0)) return difference(form);
            auto t = p.factor.one && p.monomial.length ? none : numeral(p.factor,s);
            foreach (x; p.monomial) {
                Exact y;
                if (!embedded(x.variable/2,s,y) || y.sort > s) return none;
                auto z = embedding(reals.atomForm(x.variable/2),y.value,y.reading,y.sort,s);
                if (x.variable & 1) {
                    if (s != Sort.rational) return none;
                    z = inverse(z);
                }
                foreach (_; 0 .. x.exponent) t = t.known ? combined(false,t,z,s) : z;
            }
            if (!p.monomial.length) constant = t;
            else sum = sum.known ? combined(true,sum,t,s) : t;
        }
        if (!sum.known) return constant;
        return constant.form.value.zero ? sum : combined(true,sum,constant,s);
    }

    // A difference of natural numbers which is not negative, as is known.
    private OpenValue difference(RealForm form) {
        OpenValue none;
        auto least = given.length ? surely(Bound.least,form) : null;
        if (!least.length) return none;
        Polynomial up = Polynomial.number(Rational(0)), down = up;
        foreach (p; form.poly.parts) {
            if (p.factor < Rational(0)) down.parts ~= Polynomial.Part(p.monomial,-p.factor);
            else up.parts ~= p;
        }
        auto x = written(reals.summed(up),Sort.natural), y = written(reals.summed(down),Sort.natural);
        if (!x.known || !y.known) return none;
        auto z = OpenValue.number(Kind.exact,form,"-");
        z.value = argument(x.value) ~ " - " ~ argument(y.value);
        z.reading = "(Known.difference " ~ x.reading ~ " " ~ y.reading ~ " " ~ least ~ " " ~ reals.equal(form,reals.subtracted(x.form,y.form)) ~ ")";
        return z;
    }
    private OpenValue inverse(OpenValue x) {
        auto y = OpenValue.number(Kind.exact,reals.inverted(x.form),"-");
        y.value = "(" ~ argument(x.value) ~ ")⁻¹";
        y.reading = "((Rat.cast_inv _).trans (congrArg (fun t : ℝ => t⁻¹) " ~ x.reading ~ "))";
        return y;
    }
    // An atom as a number of an exact sort. A power of a number is one, and so
    // is an inverse, if fractions are allowed.
    private bool embedded(size_t i, Sort s, out Exact y) {
        auto x = &reals.atoms[i];
        if (auto z = x.expression in exacts) { y = *z; return true; }
        if (x.name == "power" && x.argument.number) {
            auto q = x.argument.value;
            if (q.integral && q >= Rational(0)) y = Exact("(" ~ q.toString ~ " ^ " ~ x.index ~ ")","(Nat.cast_pow " ~ q.toString ~ " " ~ x.index ~ ")",Sort.natural);
            else {
                auto base = literal(q,q.integral ? Sort.integer : Sort.rational);
                y = Exact("(" ~ base.value ~ " ^ " ~ x.index ~ ")","(Distribution.Rounds.power_" ~ (q.integral ? "int " : "rat ") ~ base.value ~ " " ~ reals.equal(base.form,x.argument) ~ " " ~ x.index ~ ")",q.integral ? Sort.integer : Sort.rational);
            }
            return true;
        }
        if (x.name != "inverse" || s != Sort.rational) return false;
        auto z = written(x.argument,s);
        if (!z.known) return false;
        z.reading = "(" ~ z.reading ~ ".trans " ~ reals.equal(z.form,x.argument) ~ ")";
        z = inverse(z);
        y = Exact(z.value,z.reading,s);
        return true;
    }

    /// The proof for another form of a number without conditions.
    string shown(OpenValue x, RealForm form) {
        if (x.form.term == form.term) return x.proof;
        return "(Known.shown " ~ reals.list ~ " " ~ x.form.term ~ " " ~ form.term ~ " " ~ x.proof ~ " rfl)";
    }

    /// The proof that a term has a value that is written out: a number, or a
    /// tuple or a row of such.
    string evaluates(uint id, OpenValue target) {
        auto n = b.node(b.at(id));
        if (target.kind == Kind.pair) {
            if (n.op != BoundOp.pair) return copy(id,target);
            auto x = evaluates(n.a,target.parts[0]), y = x.length ? evaluates(n.b,target.parts[1]) : null;
            return y.length ? "(Known.pair " ~ x ~ " " ~ y ~ ")" : null;
        }
        if (target.kind == Kind.row) {
            if (!target.parts.length) return n.op == BoundOp.vectorNil ? "Known.nil" : null;
            if (n.op != BoundOp.vectorCons) return copy(id,target);
            auto x = evaluates(n.a,target.parts[0]), y = x.length ? evaluates(n.b,OpenValue.list(target.parts[1 .. $])) : null;
            return y.length ? "(Known.cons " ~ x ~ " " ~ y ~ ")" : null;
        }
        auto x = term(id);
        if (x.kind == Kind.truth) return x.kind == target.kind && x.value.length && x.value == target.value ? x.proof : null;
        if (x.kind != target.kind || !x.plain || !x.form.poly.known || x.form.poly.key != target.form.poly.key) return null;
        if (x.kind == Kind.real_) return shown(x,target.form);
        if (x.kind != Kind.exact) return null;
        Sort s;
        if (!b.typePool.scalarSort(b.type(b.at(id)),s)) return null;
        return "(Known.exactly " ~ castOf(s) ~ "_injective " ~ x.proof ~ " " ~ target.reading ~ " " ~ reals.equal(x.form,target.form) ~ ")";
    }
    private string copy(uint id, OpenValue target) {
        auto x = term(id);
        return x.kind == target.kind && x.value == target.value ? x.proof : null;
    }

    // Proofs without variables, which stand before that of a program.
    private string[] lemmas;
    private string share(string proof) {
        foreach (i, p; lemmas) if (p == proof) return text("h",i);
        lemmas ~= proof;
        return text("h",lemmas.length-1);
    }

    /// A program of draws and points, with binds, sums and factors, calls, and
    /// the branch that a condition selects where it is known. With `marked` all
    /// results stand under a second Dirac measure.
    Program program(uint id, bool marked = false) {
        auto p = law(id,marked);
        string before;
        foreach (i, h; lemmas) before ~= text("have h",i," := ",h,";\n    ");
        p.proof = "(" ~ before ~ p.proof ~ ")";
        lemmas = null;
        return p;
    }
    private Program law(uint id, bool marked = false) {
        import qsym.uniformreport : Interval, interval;
        if (!budget) return Program.init;
        --budget;
        auto n = b.node(b.at(id));
        Interval box;
        switch (n.op) {
            case BoundOp.distributionWeight:
                if (marked || !interval(a,b,id,box)) return Program.init;
                auto weight = uniform(b.node(b.at(n.a)).a,box.lo,box.hi);
                return weight.length ? Program(DrawData.draw(box),"(Known.density " ~ share(weight) ~ ")") : Program.init;
            case BoundOp.distributionDirac:
                if (marked) {
                    n = b.node(b.at(n.a));
                    if (n.op != BoundOp.distributionDirac) return Program.init;
                }
                auto x = place !is null ? place(n.a) : OpenValue.init;
                if (!x.known) x = term(n.a);
                if (x.kind != Kind.real_ || !x.plain) return Program.init;
                // Products of variables can cancel.
                auto form = x.form.affine ? x.form : reals.summed(x.form);
                if (!form.affine) return Program.init;
                auto proof = "(Known.dirac " ~ shown(x,form) ~ ")";
                return Program(DrawData.point(form.expression,places,constants),marked ? "(Known.dirac " ~ proof ~ ")" : proof);
            case BoundOp.distributionBind:
                auto k = b.node(b.at(n.b));
                if (k.op != BoundOp.lambda) return Program.init;
                auto d = law(n.a);
                if (!d.known) return d;
                // The atoms of the variable do not outlive its scope.
                auto y = fresh, scoped = reals.atoms.length;
                variables ~= realVariable(y);
                places ~= y;
                auto e = law(k.a,marked);
                places.length--;
                variables.length--;
                reals.forget(scoped);
                return Program(d.data.bind(e.data),"(Known.bind" ~ (marked ? "Law " : "Real ") ~ d.proof ~ " (fun " ~ y ~ " => " ~ e.proof ~ "))");
            case BoundOp.distributionAdd:
                auto x = law(n.a,marked), y = x.known ? law(n.b,marked) : x;
                return Program(x.data.plus(y.data),"(congrArg₂ Distribution.addValue " ~ x.proof ~ " " ~ y.proof ~ ")");
            case BoundOp.distributionScale:
                auto r = term(n.a);
                auto x = r.kind == Kind.real_ && r.form.number ? law(n.b,marked) : Program.init;
                if (!x.known) return x;
                r.proof = shown(r,rationalForm(r.form.value));
                if (b.node(b.at(n.a)).op == BoundOp.scalar) r.proof = share(r.proof);
                return Program(x.data.scaled(r.form.value),"(congrArg₂ Distribution.scaleValue " ~ r.proof ~ " " ~ x.proof ~ ")");
            case BoundOp.apply: return call is null ? Program.init : call(id);
            case BoundOp.conditional:
                auto p = term(n.a);
                if (p.kind != Kind.truth || !p.value.length) return Program.init;
                auto x = law(p.holds ? n.b : n.c,marked);
                x.proof = "(Known.chosen_" ~ p.value ~ " _ " ~ p.proof ~ " " ~ x.proof ~ ")";
                return x;
            default: return Program.init;
        }
    }

    /// A name for the next variable.
    string fresh() {
        uint n;
        foreach (ref x; variables) if (x.kind == Kind.real_) ++n;
        return text("u",n);
    }

    /// `∀ x, w x = some (Uniform.pdf lo hi x)` for the body of a weight.
    string uniform(uint id, Rational lo, Rational hi, string x = "x") {
        auto own = OpenEvaluation(a,b,new RealTerms,null);
        own.reals.atom(x,x,null);
        // The weight reads no other variable.
        own.variables = new OpenValue[variables.length] ~ own.realVariable(x);
        auto w = own.term(id);
        if (w.kind != Kind.real_) return null;
        return text("(fun ",x," => Distribution.Uniform.weighted ",own.reals.list," 0 ",own.changes(x)," ",w.piece," ",
            rationalForm(lo).term," ",rationalForm(hi).term," ",w.proof," rfl)");
    }
}

/// `∀ x, w x = some (Gaussian.pdf m v x)` for the body of a weight that reads
/// no other variable.
string gaussianWeight(Arena a, Bindings b, uint id, uint depth, Rational mean, Rational variance) {
    auto reals = new RealTerms;
    auto e = OpenEvaluation(a,b,reals,null);
    e.variables = new OpenValue[depth] ~ e.realVariable("x");
    auto w = e.term(id);
    return w.kind != OpenValue.Kind.real_ || !w.plain ? null : gaussianWeight(reals,w.form,(whole) => e.shown(w,whole),mean,variance);
}
/// The same for a weight as an expression in the first atom, `x`. It is said to have another form by `shown`.
package string gaussianWeight(RealTerms* reals, RealForm w, scope string delegate(RealForm) @safe shown, Rational mean, Rational variance, string shift = null) {
    import qsym.radicals : Radicals;
    if (!w.monomial) return null;
    // One exponential, and a factor of closed numbers.
    auto part = w.poly.parts[0];
    auto factor = rationalForm(part.factor);
    RealForm exponential;
    foreach (p; part.monomial) {
        auto x = reals.atomForm(p.variable/2);
        if (reals.atoms[p.variable/2].name == "Real.exp" && reals.atoms[p.variable/2].argument.poly.reads(0)) {
            if (exponential.term.length || p.variable & 1 || p.exponent != 1) return null;
            exponential = x;
            continue;
        }
        if (p.variable/2 == 0) return null;
        if (p.variable & 1) x = reals.inverted(x);
        factor = reals.multiplied(factor,p.exponent == 1 ? x : reals.raised(x,p.exponent));
    }
    if (!exponential.term.length) return null;
    auto whole = reals.multiplied(factor,exponential);
    auto argument = reals.argument(exponential);
    RealTerms closed, open;
    closed.verbatim = true;
    auto l = closed.read(factor.expression), r = closed.read("(Real.sqrt (2 * Real.pi * (" ~ variance.toString ~ ")))⁻¹");
    open.read("x");
    auto center = "(" ~ mean.toString ~ ")";
    if (shift.length) center = "(" ~ center ~ " + " ~ shift ~ ")";
    auto x = open.read(argument.expression), y = open.read("-(2 * (" ~ variance.toString ~ "))⁻¹ * (x - " ~ center ~ ") ^ 2");
    if (x.poly.key != y.poly.key) return null;
    return "(fun x => Distribution.Gaussian.weighted (k := " ~ factor.expression ~ ") (e := " ~ argument.expression ~ ") " ~ shown(whole) ~ "\n      (RealTerm.equal_radical " ~
        Radicals.of(closed).arguments ~ " " ~ l.term ~ " " ~ r.term ~ " rfl) " ~ open.equal(x,y) ~ ")";
}

/// `K x y = some (.dirac E)` for a point under real variables, with the
/// expression as it is shown.
string pointProof(Arena a, Bindings b, uint id, string[] names, string shown) {
    auto reals = new RealTerms;
    auto target = reals.read(shown);
    auto e = OpenEvaluation(a,b,reals,names);
    auto n = b.node(b.at(id));
    if (n.op != BoundOp.distributionDirac) return null;
    auto x = e.term(n.a);
    if (x.kind != OpenValue.Kind.real_ || !x.plain || target.poly.key != x.form.poly.key) return null;
    return "(Known.dirac " ~ e.shown(x,target) ~ ")";
}
