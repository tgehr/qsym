/// Loops that go a counted number of rounds and keep a number, which changes in
/// one of finitely many ways in each of them, or the loop fails. What a round
/// draws does not matter otherwise. With one or two of these ways there is a law:
/// a sum over the number of rounds with the second one, or over binary digits.
/// `Rounds.lean` and `RoundLaws.lean` have the theorems.
module qsym.roundreport;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.cellproof : Certificate, NumberProgram, Shares, quotient;
import qsym.collected : Collected, outcomeType;
import qsym.drawdata : Definitions;
import qsym.cylinder : Leaf, Next, Node, Reading;
import qsym.evidence : one, zero;
import qsym.formalsum : Sum, Sums;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Builtin, Op, Rational, Sort, Term;
import qsym.loopbody : keeps;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.parameters : Cases;
import qsym.randomwalkchecked : Walk;
import qsym.realdata : Bound, Data;
import qsym.realterm : RealForm, RealTerms, rationalForm;
import qsym.report : ObservedTerms, Report;
import qsym.rowproduct : lengthNames;
import qsym.scanreport : LongRow;
import qsym.sharedproof : withNames;
import qsym.shownterm : Shown;
import qsym.types : TypeId, TypeKind;
import std.algorithm : canFind, every = all, isSorted, sort;
import std.ascii : isDigit;
import std.array : join, replace;
import std.conv : text, to;
import std.string : indexOf;

@safe:

private alias Q = Rational;
private alias Kind = OpenValue.Kind;
private alias argument = OpenEvaluation.argument;
private enum ns = "Distribution.Rounds.";

/// Which rank a loop calls. It ends below `cutoff`. A rank `j + cutoff` calls
/// the one that is smaller by `stride`, or the quotient of it and `shift` by `radix`.
private struct Plan {
    uint cutoff = 1, stride, radix, shift;
    bool known() const { return stride || radix; }
    bool unit() const { return cutoff == 1 && stride == 1; }
    /// `DivideConquer.Descent`
    string term() const {
        enum ns = "(DivideConquer.", small = " (of_decide_eq_true rfl)";
        if (unit) return "Distribution.Rounds.each";
        if (stride) return text(ns,"stridePlan ",stride," ",cutoff,small,small,")");
        return shift ? text(ns,"shiftPlan ",radix," ",cutoff," ",shift,small,small,")") : text(ns,"floorPlan ",radix," ",cutoff,small,small,")");
    }
    /// The number of rounds from a rank, as it is shown and for Lean.
    void rounds(ref string n, ref string N) const {
        auto k = cutoff, d = stride, b = radix, r = shift;
        if (unit) return;
        if (d) {
            if (d == k) { n = text("divN(",n,",",d,")"); N = text("(Countdown.height ",d," ",d," ",N,")"); return; }
            n = text("[",k,"≤",n,"]·(",d == 1 ? text(n," sub ",k-1) : text("divN(",n," sub ",k,",",d,")+1"),")");
            N = text("(Countdown.height ",d," ",k," ",N,")");
        } else if (!r) {
            n = b == k ? text("logN(",b,",",n,")") : text("logN(",b,",",k == 1 ? n : text("divN(",n,",",k,")"),")+[",k,"≤",n,"]");
            N = text("(DivideConquer.depth ",b," ",k," ",N,")");
        } else {
            ulong den = cast(ulong)(b-1)*k-r;
            auto x = (b == 2 ? n : text(b-1,"·",factor(n))) ~ text(" sub ",r);
            if (den != 1) x = text("divN(",x,",",den,")");
            n = text("[",k,"≤",n,"]·(logN(",b,",",x,")+1)");
            N = text("(DivideConquer.shiftedDepth ",b," ",k," ",r," ",N,")");
        }
    }
}

/// Something that is shown beside a multiplication sign or below an exponent.
private string factor(string x) {
    foreach (c; ["+","-","·","^","/"," "]) if (x.canFind(c)) return "(" ~ x ~ ")";
    return x;
}
private string leanType(Sort s) { return s == Sort.natural ? "ℕ" : s == Sort.integer ? "ℤ" : s == Sort.rational ? "ℚ" : "ℝ"; }
/// `OrbitView`: how these numbers are real ones.
private string view(Sort s) { return "Distribution.OrbitView." ~ (s == Sort.natural ? "nat" : s == Sort.integer ? "int" : s == Sort.rational ? "rat" : "real"); }

/// Such a loop as it is read.
private struct Loop {
    Arena a;
    Bindings b;
    bool markers, normalize;
    FunctionSyntax* syntax;
    Term count;
    Term[] lengths;
    string n, N;            // the rank at the start, as it is shown and for Lean
    bool kernel, upward;
    Plan plan;
    uint inside, input;     // the body of the loop below its function and the state, and the first state
    TypeId type;            // of the state
    uint[] parts;           // of the first state behind the rank
    Sort[] sorts;
    bool[] fixed;           // They stay the same.
    size_t moving;          // the one that changes if the loop calls itself last
    bool tail;              // This is so. Otherwise the results of the calls change.
    Sort number, result;    // the sorts of the number that changes, and of the results
    OpenValue start, last;  // the first number, and what is returned for `y`
    OpenValue[] steps;      // the numbers that can follow `y`
    string[] parameters;    // the real numbers that the weights depend on
    string starts, ends, kept;  // proofs
    string rows;                // for a sum over a range
    Node round;
    private uint test = uint.max; // on the parameters, in front of the loop
    private bool opposite;      // The loop is reached without it.
    private bool empty;         // Nothing is there otherwise. If not, everything fails.
    private Data gate;          // the condition under which it is reached
    private string gated;       // the proof
    private size_t met;
    private bool exploring;
    private OpenValue[][] seen;

    private BoundNode node(uint i) { return i == uint.max ? BoundNode.init : b.node(b.at(i)); }
    private Walk walk() { return Walk(a,b); }

    /* The parts of the loop. */

    bool open(uint root) {
        auto app = node(root), f = app.op == BoundOp.apply ? node(app.a) : BoundNode.init;
        kernel = f.op == BoundOp.distributionKernel;
        if (!kernel && f.op != BoundOp.fixed) return false;
        auto g = node(f.a), s = !kernel ? g : g.op == BoundOp.lambda ? node(g.a) : BoundNode.init;
        if (s.op != BoundOp.lambda || node(s.a).op != BoundOp.conditional) return false;
        inside = s.a;
        input = app.b;
        type = b.type(b.at(input));
        auto all = components(input), t = b.typePool.view(type);
        Sort sort;
        if (t.kind == TypeKind.vector) foreach (_; 0 .. t.length) sorts ~= b.typePool.scalarSort(t.fields[0],sort) ? sort : Sort.complex;
        else if (t.kind == TypeKind.tuple) foreach (x; t.fields) sorts ~= b.typePool.scalarSort(x,sort) ? sort : Sort.complex;
        else if (b.typePool.scalarSort(type,sort)) sorts = [sort];
        if (!all.length || all.length != sorts.length) return false;
        foreach (x; sorts[1 .. $]) if (x != Sort.real_ && !exact(x)) return false;
        if (!ranked(node(inside).a) || sorts[0] != (upward ? Sort.integer : Sort.natural)) return false;
        auto e = evaluation(new RealTerms);
        if (upward) {
            auto x = e.term(all[0]);
            if (x.kind != Kind.exact || !x.plain || !x.form.poly.zero) return false;
        } else {
            if (!closedTerm(all[0],count)) return false;
        }
        parts = all[1 .. $];
        sorts = sorts[1 .. $];
        return counted;
    }
    // The number of rounds, as it is shown and for Lean.
    private bool counted() {
        string unused;
        if (!lengthNames(a,count,*syntax,lengths,n,unused)) return false;
        auto steps = evaluation(new RealTerms).exactly(count);
        N = steps.value;
        return steps.known;
    }
    // A term without variables that are bound here.
    private bool closedTerm(uint id, out Term t) {
        auto n = node(id);
        if (n.op == BoundOp.scalar) { t = a.at(n.data); return true; }
        Term x, y;
        bool two = n.b != uint.max;
        if (n.op != BoundOp.primitive || !closedTerm(n.a,x) || two && !closedTerm(n.b,y)) return false;
        t = a.viewRebuild(a.at(n.data),two ? [x,y] : [x],true);
        return true;
    }
    private static bool exact(Sort s) { return s == Sort.natural || s == Sort.integer || s == Sort.rational; }
    // The parts of a tuple that is written out.
    private uint[] components(uint id) {
        uint[] xs;
        auto n = node(id);
        for (; n.op == BoundOp.pair; n = node(id)) { xs ~= n.a; id = n.b; }
        if (n.op != BoundOp.vectorCons) return xs.length ? null : [id];
        for (; n.op == BoundOp.vectorCons; n = node(n.b)) xs ~= n.a;
        return n.op == BoundOp.vectorNil ? xs : null;
    }
    // The condition for the last rank: a comparison of the rank with a number.
    private bool ranked(uint test) {
        auto w = walk;
        while (w.primitive(test,Op.not_)) test = node(test).a;
        auto n = node(test);
        bool rank(uint id) {
            auto x = node(id);
            uint i;
            return w.variable(id,0) || x.op == BoundOp.first && w.variable(x.a,0) || x.op == BoundOp.get && w.variable(x.a,0) && w.natural(x.b,i) && i == 0;
        }
        if (w.builtin(test,Builtin.nonzeroN)) return rank(n.a);
        if (w.builtin(test,Builtin.nonzeroZ)) return w.builtin(n.a,Builtin.castNZ) && rank(node(n.a).a);
        if (w.builtin(test,Builtin.ltZ)) {
            upward = true;
            if (!rank(n.a)) return false;
            if (w.builtin(n.b,Builtin.castNZ)) return closedTerm(node(n.b).a,count);
            if (node(n.b).op != BoundOp.scalar) return false;
            auto end = a.at(node(n.b).data), v = a.view(end);
            if (v.op != Op.builtin || v.value != Builtin.castNZ) return false;
            count = a.viewChild(end,0);
            return true;
        }
        bool strict = w.builtin(test,Builtin.ltN);
        if (!strict && !w.builtin(test,Builtin.leN)) return false;
        bool above = rank(n.a);
        if (!w.natural(above ? n.b : n.a,plan.cutoff) || !above && !rank(n.b)) return false;
        if (above != strict) ++plan.cutoff;
        return plan.cutoff > 0;
    }

    /* States. */

    private OpenEvaluation evaluation(RealTerms* reals) {
        auto e = OpenEvaluation(a,b,reals,null);
        e.lengths = lengths;
        return e;
    }
    private Reading* reading() {
        auto r = new Reading(a,b);
        r.withFunctions;
        r.withNumbers = true;
        r.parameters = parameters;
        r.e.lengths = lengths;
        return r;
    }

    private enum At { last, next, previous, first }
    private static OpenValue numeral(uint n) { return OpenEvaluation.literal(Q(n),Sort.natural); }
    // `j`, or a number behind it.
    private static OpenValue behind(ref OpenEvaluation e, uint c) {
        auto x = e.exactVariable("j",Sort.natural);
        if (!c) return x;
        x.form = e.reals.added(x.form,c == 1 ? rationalForm(Q(1)) : numeral(c).form);
        x.value = text("(j + ",c,")");
        x.reading = c == 1 ? "(Nat.cast_succ j)" : text("(Nat.cast_add j ",c,")");
        return x;
    }
    private OpenValue rank(ref OpenEvaluation e, At at) {
        OpenValue x;
        final switch (at) {
            case At.last:
                if (plan.cutoff > 1) x = behind(e,0);
                else {
                    x = OpenValue.number(Kind.exact,RealForm.numeral("0",".zero",Q(0)),null);
                    x.value = "0";
                    x.reading = "Nat.cast_zero";
                }
                break;
            case At.next: x = behind(e,plan.cutoff); break;
            case At.previous:
                if (plan.stride) { x = behind(e,plan.cutoff-plan.stride); break; }
                x = behind(e,plan.cutoff);
                x = e.quotient(e.reals.added(x.form,numeral(plan.shift).form),Q(plan.radix));
                x.value = text("((j + ",plan.cutoff,plan.shift ? text(" + ",plan.shift) : "",") / ",plan.radix,")");
                x.reading = "rfl";
                break;
            case At.first: x = e.exactly(count); break;
        }
        if (upward) {
            auto n = e.exactly(count);
            x.reading = "((Int.cast_sub _ _).trans (congrArg₂ (fun p q : ℝ => p - q) ((Int.cast_natCast _).trans " ~ n.reading ~ ") ((Int.cast_natCast _).trans " ~ x.reading ~ ")))";
            x.value = "(((" ~ N ~ " : ℕ) : ℤ) - ((" ~ x.value ~ " : ℕ) : ℤ))";
            x.form = e.reals.subtracted(n.form,x.form);
        }
        return x;
    }
    private OpenValue state(OpenValue rank, OpenValue[] xs) {
        auto kind = b.typePool.view(type).kind;
        if (kind == TypeKind.vector) return OpenValue.list(rank ~ xs);
        if (kind != TypeKind.tuple) return rank;
        // The last part is a vector.
        auto all = rank ~ xs, x = OpenValue.list(all[$-1 .. $]);
        foreach_reverse (y; all[0 .. $-1]) x = OpenValue.tuple(y,x);
        return x;
    }
    // The states of a rank as a function.
    private string sigma() {
        auto r = reading;
        auto xs = values(r);
        auto s = state(upward ? rankOf(r.e) : r.e.exactVariable("j",Sort.natural),xs).value;
        return "(fun (j : ℕ)" ~ (tail ? " (y : " ~ leanType(number) ~ ")" : "") ~ " => " ~ s ~ ")";
    }
    private OpenValue rankOf(ref OpenEvaluation e) {
        auto old = plan;
        plan.cutoff = 0;
        auto x = rank(e,At.next);
        plan = old;
        return x;
    }
    // The other parts of a state: the first ones, or a variable.
    private OpenValue[] values(Reading* r) {
        OpenValue[] xs;
        foreach (i, id; parts) xs ~= fixed.length > i && !fixed[i] ? variable(r.e,number) : first(r.e,i);
        return xs;
    }
    private static OpenValue variable(ref OpenEvaluation e, Sort s) { return s == Sort.real_ ? e.realVariable("y") : e.exactVariable("y",s); }
    private OpenValue first(ref OpenEvaluation e, size_t i) { return closed(e,parts[i],sorts[i]); }
    private OpenValue first(ref OpenEvaluation e) {
        if (moving != absent) return first(e,moving);
        auto x = OpenEvaluation.literal(Q(0),number);
        x.value = "0";
        return x;
    }
    private static OpenValue closed(ref OpenEvaluation e, uint id, Sort s) {
        auto x = e.term(id);
        if (!x.plain) return OpenValue.init;
        if (x.kind == Kind.real_) x.value = x.form.expression;
        else if (!x.value.length || !x.reading.length) {
            auto y = e.written(x.form,s);
            if (!y.known) return y;
            y.proof = "(Known.exactly " ~ OpenEvaluation.castOf(s) ~ "_injective " ~ x.proof ~ " " ~ y.reading ~ " " ~ e.reals.equal(x.form,y.form) ~ ")";
            x = y;
        }
        return x;
    }
    private void enter(Reading* r, At at, OpenValue[] xs) {
        r.e.variables = [OpenEvaluation.functionVariable("g"),OpenEvaluation.bound(state(rank(r.e,at),xs))];
    }

    /* Calls. */

    // The state of a call, and the proof that it is one of the rank before. It
    // can depend on a condition.
    private bool calls(Reading* r, uint id, OpenValue[] now, out OpenValue[] next, out string proof, out Data c) {
        auto ids = components(id);
        bool written = ids.length == parts.length+1;
        OpenValue index;
        if (written) {
            index = r.e.term(ids[0]);
            foreach (x; ids[1 .. $]) {
                OpenValue y;
                if (!r.value(x,y,c) || c.known) return false;
                next ~= y;
            }
        } else {
            auto x = r.e.term(id);
            if (!x.value.length) return false;
            for (; x.kind == Kind.pair; x = x.parts[1]) next ~= x.parts[0];
            if (x.kind == Kind.row) next ~= x.parts; else next ~= x;
            if (next.length != parts.length+1) return false;
            index = next[0];
            next = next[1 .. $];
        }
        if (index.kind != Kind.exact || !index.plain || !index.form.poly.known) return false;
        foreach (x; next) if (!x.plain || x.kind != Kind.real_ && x.kind != Kind.exact) return false;
        if (!plan.known && !planned(r,index)) return false;
        if (exploring) return true;
        auto before = rank(r.e,At.previous);
        if (index.form.poly.key != before.form.poly.key) return false;
        auto target = now.dup;
        foreach (i, x; next) {
            if (tail && i == moving) target[i] = x;
            else if (x.form.poly.key != now[i].form.poly.key) return false;
        }
        proof = written ? r.e.evaluates(id,state(before,target)) : r.e.term(id).proof;
        return proof.length != 0;
    }
    // Find out which rank is called.
    private bool planned(Reading* r, OpenValue index) {
        if (upward) {
            plan.stride = 1;
            if (index.form.poly.key == rank(r.e,At.previous).form.poly.key) return true;
            plan.stride = 0;
            return false;
        }
        // The rank is `j`, times one, plus a number.
        bool line(RealForm x, out uint c) {
            bool found;
            foreach (p; x.poly.parts) {
                if (!p.factor.integral || p.factor < Q(0)) return false;
                if (!p.monomial.length) { c = cast(uint)p.factor.integer; continue; }
                if (found || !p.factor.one || p.monomial.length > 1 || p.monomial[0].exponent != 1 || p.monomial[0].variable & 1 || r.e.reals.atoms[p.monomial[0].variable/2].index != "j") return false;
                found = true;
            }
            return found;
        }
        uint c;
        if (line(index.form,c)) {
            if (c >= plan.cutoff) return false;
            plan.stride = plan.cutoff-c;
            return true;
        }
        auto x = &index.form;
        if (x.poly.parts.length != 1 || x.poly.parts[0].monomial.length != 1 || !x.poly.parts[0].factor.one) return false;
        auto t = &r.e.reals.at(*x);
        if (t.name != "quotient" || !line(t.argument,c) || c < plan.cutoff) return false;
        auto radix = cast(uint)t.exponent.integer, shift = c-plan.cutoff;
        if (radix < 2 || shift >= cast(ulong)(radix-1)*plan.cutoff) return false;
        plan.radix = radix;
        plan.shift = shift;
        return true;
    }
    private Leaf labelled(size_t i) {
        Leaf l;
        l.label = [text("(true, ",i,")")];
        return l;
    }
    // One of the numbers that can be next. It does not depend on what is drawn.
    private Node outcome(Reading* r, OpenValue x, string proof) {
        size_t i;
        while (i < steps.length && steps[i].value != x.value) ++i;
        if (i == steps.length) {
            Line l;
            if (!line(r,x,l)) return Node.init;
            steps ~= x;
            moves ~= l;
        }
        return Node(text("(.point [(true, ",i,")] [])"),proof,[labelled(i)]);
    }
    private static OpenValue mark(OpenValue x) {
        return Reading.law("(Distribution.Presentation.dirac " ~ argument(x.value) ~ ")",null,[x]);
    }
    private OpenValue failure() { return Reading.law("(Distribution.Presentation.zero : Distribution.D " ~ leanType(result) ~ ")",null,null); }

    // What a call stands for in a round.
    private Node called(Reading* r, OpenValue[] now, uint id, Next next) {
        auto n = node(id), f = r.e.term(n.a);
        if (f.kind != Kind.function_ || f.value != "g") return Node.init;
        OpenValue[] xs;
        string proof;
        Data c;
        if (!calls(r,n.b,now,xs,proof,c)) return c.known ? r.either(c,() => called(r,now,id,next)) : Node.init;
        ++met;
        if (exploring) {
            seen ~= xs;
            if (met == 1) tail = next.last;
            return tail == next.last ? Node(".void","-") : Node.init;
        }
        if (tail != next.last) return Node.init;
        if (tail) {
            auto x = next_(r.e,xs);
            return outcome(r,x,"(" ~ ns ~ "called " ~ proof ~ " (h " ~ argument(x.value) ~ "))");
        }
        // The rest of the round for every result, and for a failure.
        auto atoms = r.e.reals.atoms.length;
        r.tame = "(hF y)";
        auto y = variable(r.e,result), x = next.run(OpenEvaluation.bound(markers ? mark(y) : y));
        r.tame = "hF";
        r.e.reals.forget(atoms);
        if (!x.known) return x;
        string failed = ns ~ "unfailing";
        if (markers) {
            auto z = next.run(OpenEvaluation.bound(failure));
            if (z.term != "(.point [] [])") return Node.init;
            failed = "(" ~ ns ~ "failing " ~ z.proof ~ ")";
        }
        inner = x.term;
        return Node(x.term,"(" ~ ns ~ "called " ~ proof ~ " (h _ _ (fun y => " ~ ns ~ "ahead_value total " ~ x.proof ~ ") " ~ failed ~ "))",x.leaves);
    }
    // What a result stands for at the end of a round.
    private Next finish(Reading* r) {
        return Next((OpenValue x) {
            if (exploring) return Node(".void","-");
            if (markers) {
                if (x.kind != Kind.law) return Node.init;
                if (!x.parts.length) return Node("(.point [] [])","(hu _ rfl)",[Leaf.init]);
                x = x.parts[0];
            }
            if (tail || !x.plain || x.kind != Kind.real_ && x.kind != Kind.exact) return Node.init;
            if (r.valued) return Node(".void","⟨_, ht " ~ argument(x.value) ~ "⟩");
            return outcome(r,x,"(ht " ~ argument(x.value) ~ ")");
        },() => markers ? null : tail ? "(hT rfl)" : "(fun y => ⟨_, ht y⟩)",true);
    }

    /* The proofs. */

    // Which parts of the state change, and where the calls are.
    private bool explore() {
        exploring = true;
        scope(exit) exploring = false;
        auto r = reading;
        auto xs = values(r);
        foreach (x; xs) if (!x.known) return false;
        enter(r,At.next,xs);
        r.call = (uint id, Next next) => called(r,xs,id,next);
        auto x = r.run(inside,finish(r));
        if (!x.known || !met || !plan.known) return false;
        fixed = new bool[parts.length];
        size_t open;
        foreach (i, ref f; fixed) {
            f = true;
            foreach (y; seen) if (y[i].form.poly.key != xs[i].form.poly.key) f = false;
            if (!f) { ++open; moving = i; }
        }
        if (open > tail) return false;
        if (open) number = sorts[moving];
        return true;
    }
    // Which number changes. If there is none, it can be any of them, or one
    // that is not a part of the state.
    private bool chosen() {
        if (!tail || moving < parts.length && !fixed[moving]) return all;
        foreach (i, s; sorts) {
            moving = i;
            number = s;
            fixed[i] = false;
            if (all) return true;
            fixed[i] = true;
        }
        moving = absent;
        number = Sort.natural;
        return all;
    }
    private enum absent = size_t.max;
    private OpenValue next_(ref OpenEvaluation e, OpenValue[] xs) { return moving == absent ? variable(e,number) : xs[moving]; }
    // The body at the last rank, and the first state.
    private bool finds() {
        auto r = reading;
        auto xs = values(r);
        enter(r,At.last,xs);
        OpenValue x;
        Data c;
        Node read() { return r.value(inside,x,c) && !c.known && x.kind == Kind.law && x.parts.length ? Node("-") : Node.init; }
        if (plan.cutoff == 1) {
            if (!read.known) return false;
            ends = "(" ~ ns ~ "lowest (fun g" ~ (tail ? " y" : "") ~ " => " ~ x.proof ~ "))";
        } else {
            // What is known of the rank.
            size_t i;
            while (r.e.reals.atoms[i].index != "j") ++i;
            auto j = Data.atom(i);
            auto k = plan.cutoff;
            if (!r.under(Data.of(".lt",j,Data.of(".nat",Data(text(k)))),true,"(decide_eq_true (Nat.cast_lt.2 hj))",
                () => r.under(Data.of(".le",j,Data.of(".nat",Data(text(k-1)))),true,"(decide_eq_true (Nat.cast_le.2 (Nat.le_of_lt_succ hj)))",
                () => r.under(Data.of(".le",zero,j),true,"(decide_eq_true (Nat.cast_nonneg j))",&read))).known) return false;
            ends = "(fun j hj g" ~ (tail ? " y" : "") ~ " => " ~ x.proof ~ ")";
        }
        if (markers) {
            x = x.parts[0];
            if (x.kind != Kind.law || !x.parts.length) return false;
        }
        x = x.parts[0];
        if (!x.plain || x.kind != Kind.real_ && x.kind != Kind.exact) return false;
        last = x;
        if (!tail) returned = Line(one,zero,Data.atom(0),"rfl");
        else if (!line(r,x,returned)) return false;
        parameters = r.parameters;
        auto e = evaluation(new RealTerms);
        OpenValue[] ys;
        foreach (i; 0 .. parts.length) ys ~= first(e,i);
        starts = e.evaluates(input,state(rank(e,At.first),ys));
        start = tail ? first(e) : last;
        return starts.length != 0;
    }
    private bool rounds() {
        auto r = reading;
        auto xs = values(r);
        enter(r,At.next,xs);
        steps = null;
        moves = null;
        met = 0;
        r.call = (uint id, Next next) => called(r,xs,id,next);
        r.valuedRules = ns ~ "Valued.";
        auto x = r.run(inside,finish(r));
        // Nothing stands before the only call, if there is something behind it.
        if (!x.known || !tail && (met != 1 || x.term != inner)) return false;
        parameters = r.parameters;
        round = x;
        return true;
    }
    // Both, with the parameters in the order in which they were declared.
    private bool all() {
        static bool before(string x, string y) { return x.length != y.length ? x.length < y.length : x < y; }
        parameters = null;
        foreach (_; 0 .. 2) {
            if (!guarded || !(kernels ? counts : finds && rounds)) return false;
            if (parameters.isSorted!before) return true;
            parameters.sort!before;
        }
        return true;
    }
    private string inner; // the program behind the only call

    /* Sums over a range with binomial weights are loops that count. */

    private bool kernels;
    private uint row;
    private uint[] rowTests;
    // The number of rounds is that of the binomials.
    private bool openRange(uint root) {
        auto range = node(root), f = node(range.b);
        if (range.op != BoundOp.distributionRange || f.op != BoundOp.lambda) return false;
        row = f.a;
        while (node(row).op == BoundOp.guard) {
            rowTests ~= node(row).a;
            row = node(row).b;
        }
        if (node(row).op != BoundOp.distributionScale) return false;
        input = range.a;
        uint find(uint id) {
            if (id == uint.max || node(id).op == BoundOp.chooseN) return id;
            auto n = node(id);
            if (n.op != BoundOp.primitive) return uint.max;
            auto x = find(n.a);
            return x != uint.max ? x : find(n.b);
        }
        auto choose = find(node(row).a);
        if (choose == uint.max || !closedTerm(node(choose).a,count) || !counted) return false;
        kernels = tail = true;
        moving = absent;
        number = Sort.natural;
        return true;
    }
    // Without brackets and types.
    private static string plainly(string x) { return x.replace(" : ℕ","").replace("(","").replace(")",""); }
    // A folded factor can be the product of a constant weight per round.
    // Require exact integral roots of both parts, including for block weights.
    private static bool root(Q q, uint j, out Data d) {
        import std.bigint : BigInt;
        if (!j || j > 4096 || q <= Q(0) || q.words > 256) return false;
        BigInt exact(BigInt x) {
            if (x == 1 || j == 1) return x;
            auto low = BigInt(1), high = BigInt(1) << ((x.uintLength*32+j-1)/j);
            while (high-low > 1) {
                auto mid = (high+low) >> 1;
                auto power = mid ^^ j;
                if (power == x) return mid;
                if (power < x) low = mid;
                else high = mid;
            }
            return BigInt(0);
        }
        auto a = exact(q.numerator), b = exact(q.denominator);
        if (a == 0 || b == 0) return false;
        d = Data.number(Q(a,b));
        return true;
    }
    // A number whose power is this one, if the number of rounds is a multiple of the exponent.
    private static bool rooted(OpenValue all, string exponent, RealForm q, out Data d, out string proof) {
        auto ps = all.form.poly.parts;
        if (ps.length != 1 || !ps[0].factor.small || ps[0].monomial.length != 1 || !q.number) return false;
        auto j = ps[0].factor.integer;
        if (j < 2 || j > 4096 || plainly(all.value) != text(j," * ",plainly(exponent)) || !root(q.value,cast(uint)j,d)) return false;
        proof = text("(",ns,"root ",j," ",exponent," (RealTerm.equal [] ",Data.of(".pow",d,Data(text(j)))," ",q.term," rfl))");
        return true;
    }
    // A row is a point with the weight `choose(n,y)·c^n·a^y·b^(n-y)`.
    private bool counts() {
        // The bound of the range is the next number.
        auto e = evaluation(new RealTerms);
        auto bound = e.exactly(count);
        auto next = OpenValue.number(Kind.exact,e.reals.added(bound.form,rationalForm(Q(1))),"-");
        next.value = bound.value ~ " + 1";
        next.reading = "((Nat.cast_succ _).trans (congrArg (fun p : ℝ => p + 1) " ~ bound.reading ~ "))";
        starts = e.evaluates(input,next);
        if (!starts.length) return false;
        auto r = reading;
        auto y = variable(r.e,number), end = r.e.exactly(count);
        r.e.most(y,end,"hy");
        r.e.variables = [y];
        string onRange;
        foreach (test; rowTests) {
            auto g = r.e.term(test);
            if (!g.holds) return false;
            onRange ~= ns ~ "Weighs.guard " ~ g.proof ~ " (";
        }
        auto w = r.e.term(node(row).a);
        OpenValue x;
        Data unused;
        if (w.kind != Kind.real_ || !w.plain || w.form.poly.parts.length != 1) return false;
        if (!r.value(node(row).b,x,unused) || unused.known || x.kind != Kind.law || !x.parts.length) return false;
        auto point = x.proof;
        if (markers) {
            x = x.parts[0];
            if (x.kind != Kind.law || !x.parts.length) return false;
        }
        last = x.parts[0];
        if (!last.plain || last.kind != Kind.real_ && last.kind != Kind.exact || !line(r,last,returned)) return false;
        // The powers in the weight, as numbers of the list and with their bases.
        string binomial, whole_; // the proof for the last one
        auto whole = one;
        string[3] powers = [".one",".one",".one"], given = ["none","none","none"];
        Data[3] bases = [one,one,one];
        auto all = e.written(bound.form,Sort.natural); // the number of rounds
        if (!all.known) return false;
        auto coefficient = w.form.poly.parts[0].factor;
        if (!coefficient.one) {
            auto count = all.form.value;
            if (!all.form.number || !count.small || count.integer < 1 || count.integer > 4096 ||
                    !root(coefficient,cast(uint)count.integer,whole)) return false;
            bases[2] = whole;
            powers[2] = text("(.pow ",whole," ",count,")");
            whole_ = "rfl";
        }
        auto places = ["y",argument(argument(end.value) ~ " - y"),argument(all.value)];
        foreach (p; w.form.poly.parts[0].monomial) {
            if (p.variable & 1 || p.exponent != 1) return false;
            auto atom = r.e.reals.atomForm(p.variable/2), t = &r.e.reals.at(atom);
            if (t.name == "binomial" && t.index == "y" && !binomial.length) { binomial = atom.term; continue; }
            size_t i;
            while (i < places.length && (t.name != "power" || t.index != places[i])) ++i;
            if (i == places.length && t.name == "power" && whole == one) {
                // `(d^j)^m`, where the number of rounds is `j·m`.
                i = 2;
                if (!rooted(all,t.index,t.argument,bases[i],whole_)) return false;
            } else {
                if (i == places.length || given[i] != "none") return false;
                bases[i] = r.overDraws(t.argument.term);
            }
            powers[i] = atom.term;
            if (!bases[i].known || i == 2 && whole != one) return false;
            given[i] = "(some " ~ bases[i].toString ~ ")";
            if (i == 2) {
                whole = bases[i];
                if (!whole_.length) whole_ = "rfl";
            }
        }
        if (!whole_.length) whole_ = "(one_pow _).symm";
        if (!binomial.length) return false;
        auto target = text("(.mul ",binomial," (.mul ",powers[2]," (.mul ",powers[0]," ",powers[1],")))");
        auto weight = "(" ~ w.proof ~ ".trans (congrArg some (RealTerm.equal " ~ r.e.reals.list ~ " " ~ w.form.term ~ " " ~ target ~ " rfl)))";
        // The binomials can have another spelling of it.
        auto same = plainly(all.value) == plainly(bound.value) ? "rfl" : "(Nat.cast_injective (R := ℝ) (" ~ all.reading ~ ".trans (" ~ e.reals.equal(all.form,bound.form) ~ ".trans " ~ bound.reading ~ ".symm)))";
        auto weighed = onRange ~ ns ~ "Weighs.scale " ~ weight ~ "\n        " ~ point;
        foreach (_; rowTests) weighed ~= ")";
        rows = "(" ~ ns ~ "Repeats.binomial " ~ given[0] ~ " " ~ given[1] ~ " " ~ whole.toString ~ " " ~ same ~ " " ~ whole_ ~ " " ~ starts ~ "\n      (fun y hy => " ~ weighed ~ "))";
        start = first(r.e);
        // The number of successes stays the same, or there is one more.
        auto more = OpenValue.number(Kind.exact,r.e.reals.added(y.form,rationalForm(Q(1))),"-");
        more.value = "y + 1";
        more.reading = "(Nat.cast_succ y)";
        steps = [y,more];
        moves = new Line[2];
        Node[2] ways;
        foreach (i, z; steps) {
            if (!line(r,z,moves[i])) return false;
            ways[i] = r.scaled(bases[2].times(bases[1-i]),Node(text("(.point [(true, ",i,")] [])"),"-",[labelled(i)]));
            if (!ways[i].known) return false;
        }
        parameters = r.parameters;
        round = Node("(.add " ~ ways[0].term ~ " " ~ ways[1].term ~ ")","-",ways[0].leaves ~ ways[1].leaves);
        return true;
    }

    /* Loops that read the entries of a row, which was drawn before. */

    Definitions definitions; // for the entries
    private bool scans;
    private bool openScan(LongRow* all) {
        auto entry = all.entry(definitions), scan = all.p.scan;
        if (entry is null) return false;
        scans = tail = true;
        n = all.n;
        N = all.N;
        lengths = all.p.lengths;
        parts = [scan.begins];
        sorts = [scan.number];
        moving = 0;
        number = scan.number;
        start = scan.start;
        last = scan.last;
        parameters = entry.program.parameters;
        auto r = reading;
        r.e.variables = [variable(r.e,number)];
        OpenValue here(OpenValue x) { x.form = r.e.reals.read(x.form.expression); return x; }
        if (!line(r,here(last),returned)) return false;
        // The labels are the numbers of these values.
        string[] values;
        foreach (l; entry.program.leaves) {
            if (l.label.length != 1) return false;
            values ~= l.label[0];
        }
        foreach (i; 0 .. entry.outcomes.length) {
            steps ~= here(scan.changes[entry.outcomes[i].holds]);
            moves ~= Line.init;
            if (!line(r,steps[$-1],moves[$-1])) return false;
        }
        if (r.parameters.length != parameters.length) return false; // later
        next = "(Distribution.Rows.entered " ~ entry.making ~ " " ~ scan.step ~ ")";
        auto same = "(fun _ _ => rfl)";
        foreach (_; 1 .. all.p.parts.length) same = "(Distribution.Rows.spliced_same (fun _ _ => rfl) " ~ same ~ ")";
        rows = "(Distribution.Rows.Draws.rounds (values := [" ~ parameters.join(", ") ~ "]) " ~ all.list ~ " (show " ~ all.claim.replace("@answer@","_") ~ " from\n      " ~ all.proof ~ ")\n      " ~ all.like ~ " " ~ same ~ " rfl)";
        round = Node(entry.program.term,"-",entry.program.leaves);
        return true;
    }

    /* A condition on the parameters in front of a loop. */

    // Without a loop everything fails, or there is nothing.
    private uint behindTest(uint root) {
        auto n = node(root);
        if (n.op != BoundOp.conditional) return root;
        bool other(uint id) {
            empty = node(id).op == BoundOp.distributionZero;
            return empty || markers && walk.failure(id);
        }
        opposite = other(n.b);
        if (!opposite && !other(n.c)) return root;
        test = n.a;
        return opposite ? n.c : n.b;
    }
    private bool guarded() {
        if (test == uint.max) return true;
        auto r = reading;
        Data unused;
        auto x = r.term(test,unused);
        if (x.kind != Kind.truth || x.value.length) return false;
        auto holds = r.overDraws(x.data);
        if (!holds.known || !holds.closed) return false;
        gate = opposite ? Data.of(".not",holds) : holds;
        gated = "(" ~ ns ~ "Gated." ~ (opposite ? "other" : "choose") ~ " (c := " ~ holds.toString ~ ") rfl " ~ x.proof;
        parameters = r.parameters;
        return true;
    }

    /// The program of a round, with what the certificate says of the loop. It can read these rows.
    bool read(uint root, LongRow* drawn, out NumberProgram p) {
        if (drawn !is null) { if (!openScan(drawn)) return false; }
        else if (openRange(root = behindTest(root))) { if (!all) return false; }
        else {
            if (!open(root) || !explore || !chosen) return false;
            kept = keeps(b,inside,1);
            if (!kept.length) return false;
            plan.rounds(n,N);
        }
        auto R = leanType(tail ? number : result), A = leanType(result);
        string[] zs;
        foreach (x; steps) zs ~= "fun y : " ~ R ~ " => " ~ x.value;
        if (!next.length) next = "(" ~ ns ~ "steps [" ~ zs.join(", ") ~ "])";
        auto y = "(" ~ (tail ? last.value : "y") ~ " : " ~ A ~ ")", claim = ns ~ "Repeats @answer@ (fun y : " ~ R ~ " => " ~ (markers ? "Distribution.Presentation.dirac " : "") ~ y ~ ") " ~
            (markers ? "(some Distribution.Presentation.zero)" : "none") ~ " " ~ N ~ " (" ~ start.value ~ " : " ~ R ~ ") " ~ next ~ " @program@";
        auto proof = rows;
        if (!kernels && !scans) proof = "(" ~ ns ~ "Repeats." ~ (tail ? "tail " : "head ") ~ (kernel ? "(.inl rfl) rfl " : "(.inr rfl) rfl ") ~ plan.term ~ " " ~ sigma ~ " " ~ starts ~ " rfl\n      " ~ ends ~
            "\n      " ~ kept ~ "\n      (fun j g " ~ (tail ? "y T f u hF hT h hu" : "T f u I hF total ht hu h") ~ " =>\n        " ~ withNames(round.proof) ~ "))";
        if (gate.known) {
            claim = ns ~ "Gated " ~ gate.toString ~ " (" ~ claim ~ ") (@answer@ = " ~ (empty ? "Distribution.zeroValue" : "Distribution.diracValue Distribution.zeroValue") ~ ")";
            proof = gated ~ " (fun _ => " ~ proof ~ ") rfl)";
        }
        if (!NumberProgram.part(round,markers,parameters,claim,proof,p)) return false;
        p.gate = gate;
        p.shutFails = !empty;
        return true;
    }
    string next; // the steps as a function

    /* The numbers as lines `m·y + a`. */

    static struct Line {
        Data m, a, whole; // the last one as it is read
        string reading;   // that the number embeds into this
    }
    Line[] moves;
    Line returned;
    private bool line(Reading* r, OpenValue x, out Line l) {
        auto s = tail ? number : result, draws = r.draws;
        scope(exit) r.draws = draws;
        r.draws = [s == Sort.real_ ? "y" : "((y : " ~ leanType(s) ~ ") : ℝ)"];
        l.whole = r.overDraws(x.form.term);
        l.reading = x.kind == Kind.real_ ? "rfl" : x.reading;
        if (!l.whole.known || !l.whole.line(l.m,l.a)) return false;
        if (!l.m.known) l.m = zero;
        return l.m.closed && l.a.closed;
    }

    /// A closed number that is returned at the end of a loop of the second kind.
    private uint returnedAt() {
        auto n = node(inside);
        foreach (x; [n.b,n.c]) {
            auto y = node(x);
            if (y.op == BoundOp.distributionDirac && markers) y = node(y.a);
            if (y.op == BoundOp.distributionDirac) return y.a;
        }
        return uint.max;
    }
    /// The first number as a term over the parameters, if it is one.
    Data starting(string[] parameters, OpenValue x) {
        auto r = reading;
        r.parameters = parameters.dup;
        r.e.reals = new RealTerms;
        auto t = r.overDraws(r.e.reals.read(x.form.expression).term);
        return r.parameters.length == parameters.length ? t : Data.init;
    }
    /// How it is shown.
    string shownStart() {
        auto id = tail ? moving == absent ? uint.max : parts[moving] : returnedAt;
        Term t;
        return id == uint.max || !closedTerm(id,t) ? null : syntax.scalar.format(a,t);
    }
    /// A name that is not used in what is shown.
    string fresh(string k) {
        while (n.canFind(k) || syntax.scalar.variables.canFind!(x => x.name == k)) k ~= "₁";
        return k;
    }
    /// The first number, for expressions of its own.
    OpenValue begins(ref OpenEvaluation e) {
        if (tail) return first(e);
        auto id = returnedAt;
        return id == uint.max ? OpenValue.init : closed(e,id,result);
    }
}

private string[2] place(string c, string x = null) { return [c,x]; }
/// `a·x + b·y + …`, as it is shown.
private string sum(string[2][] parts) {
    string s;
    foreach (p; parts) {
        auto c = p[0], x = p[1];
        if (c == "0") continue;
        if (x.length) {
            // A product in brackets needs none on its own.
            if (c != "1") x = several(x) ? "(" ~ x ~ ")" : x;
            else if (x[0] == '(' && x[$-1] == ')') x = x[1 .. $-1];
            c = c == "1" ? x : c == "-1" ? "-" ~ x : (several(c) ? "(" ~ c ~ ")" : c) ~ "·" ~ x;
        }
        s ~= (s.length && c[0] != '-' ? "+" : "") ~ c;
    }
    return s.length ? s : "0";
}
// Whether it is a sum.
private bool several(string s) {
    uint open;
    foreach (i, c; s) {
        if (c == '(' || c == '[') ++open;
        else if (c == ')' || c == ']') --open;
        else if (i && !open && (c == '+' || c == '-')) return true;
    }
    return false;
}

/// The law of a loop for one case of the parameters, and the mean.
private struct RoundLaw {
    Loop* l;
    NumberProgram p;
    Shown formula;

    // The ways to go on, with their share of a round, and the one to fail.
    private static struct Choice {
        size_t i;         // The number of the step.
        size_t[] leaves;
        Sum mass;
        Data weight;      // the share
        string term;
        Data m, a;        // The number goes on as `m·x + a`.
    }
    private Choice[] all; // Those without a weight are the last ones.
    private bool nothing() const { return !all.length || all[0].weight == zero; }
    private Choice lost;
    private bool failing;
    private string before;  // names for facts that the terms use
    private string reads;
    private string shares;  // of the ways to go on
    private OpenEvaluation w; // for the numbers behind all rounds
    private string S;       // the first number, for Lean
    private string shownS;
    private Data startData;
    private RealForm start, N;
    private Data c, d;      // The loop returns `c·x + d`.
    private string returns; // the proof
    private string R, A;    // the types of the numbers and of the results

    private string written(Data x) { return "(" ~ x.written(null,p.parameters) ~ ")"; }
    private RealForm form(Data x) { return w.reals.read(x.written(null,p.parameters)); }
    // A power as it is shown.
    private string power(Sums s, Data x, string exponent) {
        Q q;
        auto t = formula.number(x);
        if (!s.read(x,0).number(q)) t = factor(t);
        else if (q.one) return "1";
        else if (!q.integral || q < Q(0)) t = "(" ~ t ~ ")";
        return t ~ "^" ~ factor(exponent);
    }
    // The same in front of something, where a factor of one is left out.
    private string times(Sums s, Data x, string exponent) {
        auto t = power(s,x,exponent);
        return t == "1" ? "" : t ~ "·";
    }
    // `(fun y => …)` with the proof that the embedding of such a number is `m·y + a`
    private string line(Loop.Line x, Data m, Data a) {
        auto y = R == "ℝ" ? "y" : "((y : " ~ R ~ ") : ℝ)";
        auto r = new RealTerms;
        RealForm form(Data t) { return r.read(t.written([y],p.parameters)); }
        // Everything but sums and products is a number of its own.
        Data terms(Data t) {
            if (t.head == ".atom" || t.head == ".fn") return Data.read(form(t).term);
            if (t.head == ".nat" || !t.args.length) return t;
            Data[] xs;
            foreach (u; t.args) xs ~= terms(u);
            return Data.of(t.head,xs);
        }
        auto at = form(Data.atom(0)), f = terms(x.whole);
        auto g = r.added(r.multiplied(form(m),at),form(a));
        return "(fun y => (" ~ x.reading ~ ").trans (RealTerm.equal " ~ r.list ~ " " ~ f.toString ~ " " ~ g.term ~ " rfl))";
    }
    private RealForm times(RealForm x, RealForm y) { return w.reals.multiplied(x,y); }
    private RealForm plus(RealForm x, RealForm y) { return w.reals.added(x,y); }

    /* What is said of a round. */

    private bool open(ref Certificate e, ref Shares found) {
        auto s = e.a;
        foreach (x; p.leaves) failing = failing || p.fails(x);
        // What fails is known from the rest if every round has the mass one.
        auto unit = l.normalize || failing;
        e.source = "(" ~ ns ~ "labels_meet _)";
        if (!Shares.of(e,p,unit,found) || failing && found.M != one) return false;
        foreach (n, x; p.leaves) {
            if (p.fails(x)) { lost.leaves ~= n; continue; }
            size_t i = x.label[0][x.label[0].indexOf(' ')+1 .. $-1].to!size_t, j;
            while (j < all.length && all[j].i != i) ++j;
            if (j == all.length) all ~= Choice(i,null,Sum.init,Data.init,null,clean(s,l.moves[i].m),clean(s,l.moves[i].a));
            all[j].leaves ~= n;
        }
        bool weigh(ref Choice x, string label) {
            Certificate.Total t;
            string same;
            if (!found.part(e,x.leaves,t)) return false;
            x.mass = t.value;
            x.weight = found.share(e,t,same);
            x.term = "⟨" ~ x.weight.toString ~ ", [" ~ label ~ "], [" ~ t.trees.join(", ") ~ "], " ~ same ~ "⟩";
            return true;
        }
        foreach (ref x; all) if (!weigh(x,text("(true, ",x.i,")"))) return false;
        if (failing && !weigh(lost,null) || e.closed.failure.length) return false;
        // The larger number is the second one, but one that has no weight comes last.
        real at(Choice x) { return x.weight == zero ? real.infinity : s.value(s.read(x.a,0)); }
        all.sort!((x,y) => at(x) < at(y));

        return true;
    }
    // The facts about a round as the terms use them.
    private void write(ref Certificate e, ref Shares found) {
        auto unit = l.normalize || failing;
        auto names = unit ? found.unit(e) : null;
        string[] terms;
        string define(string term) { return e.definitions.add("share","Distribution.Cells.Share",term); }
        foreach (ref x; all) terms ~= x.term = define(x.term);
        if (failing) lost.term = define(lost.term);
        auto program = e.definitions.add("program","Distribution.Cylinder.Program",p.term);
        shares = e.definitions.add("shares","List Distribution.Cells.Share","[" ~ terms.join(", ") ~ "]");
        auto whole = failing ? "(" ~ shares ~ " ++ [" ~ lost.term ~ "])" : shares;
        auto claim = e.definitions.claim("found","Distribution.Cells.shared (" ~ found.facts(e) ~ ") " ~ found.c.toString ~ " " ~ program ~ ".leaves " ~ whole ~ " = true");
        auto choice = "(Distribution.Cells.choice" ~ (unit ? "" : "_raw") ~ " (make := fun v => v)" ~ (unit ? " (c := " ~ found.c.toString ~ ")" : "") ~ " (M := " ~ found.M.toString ~ ") (ss := " ~ whole ~ ")" ~
            (unit ? " (N := " ~ names ~ ")" : "") ~ " mass " ~ e.reads ~ " " ~ claim ~ (unit ? " rfl rfl)" : ")");
        before = "(have mass := " ~ found.massive(e) ~ ";\n      have shares := " ~ ns ~ (unit ? "Normal.of mass " : "Shared.raw ") ~ choice ~ ";\n      ";
        reads = e.program.length ? "reads" : "(evaluated γ ξ ρ)";
        total = unit ? "shares.2.1" : "shares";
    }
    private string total; // `Shared`
    // That two closed numbers are the same one.
    private static string equality(ref Certificate e, Data x, Data y) {
        return "(RealTerm.Term.agrees_value mass.2 (N := " ~ e.same(x,y) ~ ") (s := " ~ x.toString ~ ") (t := " ~ y.toString ~ ") rfl)";
    }
    private static Data clean(Sums s, Data x) { return s.data(s.read(x,0),0); }

    /* The numbers behind all rounds. */

    private bool numbers(Sums s) {
        R = leanType(l.tail ? l.number : l.result);
        A = leanType(l.result);
        w = OpenEvaluation(l.a,l.b,new RealTerms,null);
        w.lengths = l.lengths;
        auto x = l.begins(w);
        if (!x.known) return false;
        S = "(" ~ x.value ~ " : " ~ R ~ ")";
        start = x.form;
        if (x.kind == Kind.exact && x.reading != "rfl") {
            // The number is one of its own, not a sum of real ones.
            auto y = "(" ~ S ~ " : ℝ)";
            start = w.reals.atom(y,y,null);
            w.named(start,argument(x.value),"rfl",l.tail ? l.number : l.result);
        }
        startData = l.starting(p.parameters,x);
        if (startData.known) startData = clean(s,startData);
        else shownS = l.shownStart;
        if (!startData.known && !shownS.length) return false;
        N = w.reals.atom("((" ~ l.N ~ " : ℕ) : ℝ)","((" ~ l.N ~ " : ℕ) : ℝ)",null);
        w.named(N,l.N,"rfl",Sort.natural);
        c = clean(s,l.returned.m);
        d = clean(s,l.returned.a);
        returns = line(l.returned,c,d);
        return true;
    }
    // `c·x`
    private string scaled(Sums s, Data x) { return formula.number(s.data(s.mul(s.read(c,0),s.read(x,0)),0)); }
    // An integer or a fraction, with the proof that it is `m`
    private bool based(Data m, Q q, out string[2] x) {
        if (l.result == Sort.real_ || l.result == Sort.natural || l.result == Sort.integer && !q.integral) return false;
        auto y = OpenEvaluation.literal(q,q.integral ? Sort.integer : Sort.rational);
        x = [y.value,"(RealTerm.equal [] " ~ y.form.term ~ " " ~ m.toString ~ " rfl)"];
        return true;
    }
    // `m^n` and `1 + m + … + m^(n-1)`
    private static struct Power { RealForm power, level; string shown, shownLevel; }
    private Power powers(Data m, Q q) {
        Power x;
        auto M = written(m), N = l.N, t = q.toString, shown = q.integral && q > Q(0) ? t : "(" ~ t ~ ")";
        x.power = w.reals.atom("power","(" ~ M ~ " ^ " ~ N ~ ")",null);
        x.level = w.reals.atom("level","((" ~ M ~ " ^ " ~ N ~ " - 1) / (" ~ M ~ " - 1))",null);
        x.shown = shown ~ "^" ~ factor(l.n);
        x.shownLevel = q == Q(2) ? "(" ~ x.shown ~ "-1)" : q > Q(1) ? "(" ~ x.shown ~ "-1)/" ~ factor((q-Q(1)).toString) : "(1-" ~ x.shown ~ ")/" ~ factor((Q(1)-q).toString);
        if (q.integral && q > Q(1)) {
            w.named(x.power,"(" ~ t ~ " ^ " ~ N ~ ")","(Nat.cast_pow " ~ t ~ " " ~ N ~ ")",Sort.natural);
            if (t == "2") w.named(x.level,"(2 ^ " ~ N ~ " - 1)","(" ~ ns ~ "level_two " ~ N ~ ")",Sort.natural);
            else w.named(x.level,"((" ~ t ~ " ^ " ~ N ~ " - 1) / " ~ (q-Q(1)).toString ~ ")","(" ~ ns ~ "level_nat " ~ t ~ " " ~ N ~ " (of_decide_eq_true rfl))",Sort.natural);
        } else {
            string[2] base;
            if (!based(m,q,base)) return x;
            auto M_ = base[0], sort = q.integral ? Sort.integer : Sort.rational;
            w.named(x.power,"(" ~ M_ ~ " ^ " ~ N ~ ")","(" ~ ns ~ (q.integral ? "power_int " : "power_rat ") ~ M_ ~ " " ~ base[1] ~ " " ~ N ~ ")",sort);
            w.named(x.level,"((" ~ M_ ~ " ^ " ~ N ~ " - 1) / (" ~ M_ ~ " - 1))","(" ~ ns ~ (q.integral ? "level_int " : "level_rat ") ~ M_ ~ " " ~ base[1] ~ (q.integral ? " (of_decide_eq_true rfl) " : " ") ~ N ~ ")",sort);
        }
        return x;
    }
    // `c·S·x + d`, as it is shown
    private string[2][] first(Sums s, string x) {
        string[2][] parts;
        if (startData.known) {
            if (!x.length) return [place(formula.number(s.data(s.add(s.mul(s.read(c,0),s.read(startData,0)),s.read(d,0)),0)))];
            parts = [place(scaled(s,startData),x)];
        } else {
            Q q;
            auto one_ = s.read(c,0).number(q) && q.one;
            parts = [c == zero ? place("0") : place(one_ ? shownS : sum([place(formula.number(c),factor(shownS))]),x)];
        }
        return parts ~ place(formula.number(d));
    }

    /* The law. */

    private bool law(ref Certificate e, ref Report r, out string two, out string formed, out string rest) {
        auto s = e.a;
        auto alone = all.length == 1 || all.length == 2 && all[1].weight == zero, none = nothing;
        if (all.length > 2 || none && !failing) return false;
        Q q = Q(1);
        auto m = one, a = zero, b = zero;
        if (all.length) {
            m = all[0].m;
            a = all[0].a;
            if (!s.read(m,0).number(q) || q.zero || all.length > 1 && all[1].m != m) return false;
            if (all.length > 1) b = s.data(s.minus(s.read(all[1].a,0),s.read(a,0)),0);
        }
        auto embeds = view(l.tail ? l.number : l.result), given = total;
        enum yes = " (fun _ _ _ => rfl)";
        string step(Choice x) { return "(fun y : " ~ R ~ " => " ~ l.steps[x.i].value ~ ")"; }
        if (!all.length) two = ns ~ "Two.none (f := " ~ lost.term ~ ") (next := " ~ l.next ~ ") " ~ given ~ " rfl " ~ embeds;
        else {
            two = ns ~ "Two." ~ (all.length > 1 ? failing ? "failing" : "both" : failing ? "single_failing" : "single") ~ " (s₀ := " ~ all[0].term ~ ")" ~ (all.length > 1 ? " (s₁ := " ~ all[1].term ~ ")" : "") ~ (failing ? " (f := " ~ lost.term ~ ")" : "") ~ " (next := " ~ l.next ~ ") (v := " ~ embeds ~ ") (z₀ := " ~ step(all[0]) ~ ")" ~ (all.length > 1 ? " (z₁ := " ~ step(all[1]) ~ ")" : "") ~
                " (m := " ~ written(m) ~ ") (a := " ~ written(a) ~ ")" ~ (all.length > 1 ? " (b := " ~ written(b) ~ ")" : "") ~ " " ~ given ~ yes ~ (all.length > 1 ? yes : "") ~ (failing ? " rfl" : "") ~
                "\n        " ~ line(l.moves[all[0].i],m,a);
            if (all.length > 1) two ~= "\n        " ~ line(l.moves[all[1].i],m,Data.of(".add",a,b));
        }
        auto N = l.N, n = l.n, exponent = factor(n), start_ = S ~ " " ~ N, even = q.one, differ = "(RealTerm.differ [] " ~ m.toString ~ " .one rfl)";
        auto index = w.exactVariable("k",Sort.natural);
        auto kn = l.fresh("k");
        // The numbers.
        RealForm X;
        string[2][] places;
        Power power;
        if (even) {
            X = plus(start,times(this.N,form(a)));
            places = first(s,null);
            places = places[0 .. 1] ~ place(scaled(s,a),n) ~ places[1 .. $];
        } else {
            power = powers(m,q);
            X = plus(times(start,power.power),times(form(a),power.level));
            places = first(s,power.shown);
            places = places[0 .. 1] ~ place(scaled(s,a),power.shownLevel) ~ places[1 .. $];
        }
        // The weights.
        string weights, size = "1", shown, rows;
        auto u = none ? null : written(all[0].weight), v = all.length > 1 ? written(all[1].weight) : null;
        bool pointwise, natural = l.result == Sort.natural; // without a sum
        string at; // the weight of a number
        if (none) {
            formed = "(two.never " ~ start_ ~ ")";
            X = start;
            places = first(s,null);
            weights = "(if " ~ N ~ " = 0 then 1 else 0)";
            rows = ns ~ "Rows.one (fun _ => " ~ weights ~ ")";
            shown = "[" ~ n ~ "=0]·";
        } else if (alone) {
            formed = "((two.alone " ~ start_ ~ ").places (" ~ ns ~ (even ? "alone_even _ _ " : "alone_uneven _ _ " ~ differ ~ " ") ~ N ~ "))";
            auto sure = all[0].weight == one;
            weights = sure ? null : u ~ " ^ " ~ N;
            rows = ns ~ (sure ? "Rows.sure " ~ N : "Rows.one (fun _ => " ~ weights ~ ")");
            shown = times(s,all[0].weight,n);
        } else if (c == zero) {
            // The number does not matter.
            formed = even ? "(two.count " ~ start_ ~ ")" : "(two.digits " ~ differ ~ " " ~ start_ ~ ")";
            X = plus(X,times(form(b),even ? index.form : w.reals.atom("radix","(" ~ ns ~ "radix " ~ written(m) ~ " " ~ N ~ " k)",null)));
            auto x = Data.of(".add",all[0].weight,all[1].weight), W = clean(s,x);
            auto sure = W == one;
            weights = sure ? null : written(W) ~ " ^ " ~ N;
            rows = ns ~ "Rows.constant" ~ (sure ? "_sure " : " ") ~ formed ~ " (" ~ (sure ? "(" : "") ~ "congrArg (fun w : ℝ => w ^ " ~ N ~ ") " ~ equality(e,x,W) ~ (sure ? ").trans (one_pow " ~ N ~ ")" : "") ~ ")";
            shown = times(s,W,n);
        } else {
            auto fair = all[0].weight == all[1].weight;
            auto k = even ? "k" : "Distribution.BinaryWalk.ones k";
            string biased(string i) {
                auto successes = even ? i : "popcount(" ~ i ~ ")";
                return (even ? "choose(" ~ n ~ "," ~ i ~ ")·" : "") ~ (fair ? times(s,all[0].weight,n) : times(s,all[1].weight,successes) ~ times(s,all[0].weight,n ~ "-" ~ successes));
            }
            weights = (even ? "(Nat.choose " ~ N ~ " k : ℝ) * " : "") ~ (fair ? u ~ " ^ " ~ N : v ~ " ^ " ~ k ~ " * " ~ u ~ " ^ (" ~ N ~ " - " ~ k ~ ")");
            size = even ? "(" ~ N ~ " + 1)" : "(2 ^ " ~ N ~ ")";
            formed = even ? "(two.count " ~ start_ ~ ")" : "(two.digits " ~ differ ~ " " ~ start_ ~ ")";
            if (fair) formed = "(" ~ formed ~ ".weights (" ~ ns ~ (even ? "fair_count " : "fair_digits ") ~ u ~ " " ~ N ~ "))";
            auto position = index.form;
            auto digits = kn;
            if (!even && q == Q(2)) formed = "(" ~ formed ~ ".places (" ~ ns ~ "bits _ _ " ~ N ~ "))";
            else if (!even) {
                string[2] base;
                position = w.reals.atom("radix","(" ~ ns ~ "radix " ~ written(m) ~ " " ~ N ~ " k)",null);
                if (q.integral && q > Q(1)) w.named(position,"(" ~ ns ~ "radix " ~ q.toString ~ " " ~ N ~ " k)","(" ~ ns ~ "radix_nat " ~ q.toString ~ " " ~ N ~ " k)",Sort.natural);
                else if (based(m,q,base)) w.named(position,"(" ~ ns ~ "radix " ~ base[0] ~ " " ~ N ~ " k)","(" ~ ns ~ (q.integral ? "radix_int " : "radix_rat ") ~ base[0] ~ " " ~ base[1] ~ " " ~ N ~ " k)",q.integral ? Sort.integer : Sort.rational);
                digits = "radix(" ~ q.toString ~ "," ~ n ~ "," ~ kn ~ ")";
            }
            X = plus(X,times(form(b),position));
            places ~= place(scaled(s,b),digits);
            if (places.length > 3) places = places[0 .. 2] ~ places[3 .. $] ~ places[2 .. 3];
            rows = ns ~ "Rows.range _ _ _";
            // `choose(n,k)` is zero for the others. A power of `n-k` needs a condition.
            auto everywhere = even && (fair || all[0].weight == one);
            string bound(string i) { return i ~ (even ? "≤" ~ n : "<2^" ~ exponent); }
            shown = "∑(" ~ kn ~ ":ℕ). " ~ (everywhere ? "" : "[" ~ bound(kn) ~ "]·") ~ biased(kn);
            if (natural && sum(places) == kn) {
                enum x = "@axis@";
                r.law.latticePMF = "[" ~ x ~ "∈ℕ" ~ (everywhere ? "" : "∧" ~ bound(x)) ~ "]·" ~ biased(x);
                r.law.latticePMF = r.law.latticePMF[0 .. $-"·".length];
            }
        }
        // The results.
        auto target = plus(times(form(c),X),form(d)), reals = w.reals;
        string value, evident;
        if (l.result == Sort.real_) {
            auto x = reals.summed(target);
            if (!x.term.length) x = target;
            value = x.expression;
            evident = "(fun k => RealTerm.equal " ~ reals.list ~ " " ~ x.term ~ " " ~ target.term ~ " rfl)";
        } else {
            auto x = w.written(target,l.result);
            if (!x.known) return false; // later
            value = x.value;
            evident = "(fun k => (" ~ x.reading ~ ").trans " ~ reals.equal(x.form,target) ~ ")";
        }
        auto values = "(" ~ ns ~ "Form.values (v := " ~ embeds ~ ") (c := " ~ written(c) ~ ") (k₀ := " ~ written(d) ~ ") " ~ view(l.result) ~ "\n        " ~ returns ~ "\n        " ~ evident ~ ")";
        auto point = "δᵐ (" ~ value ~ ")";
        if (weights.length) point = "((" ~ weights ~ " : ℝ) •ᵐ " ~ point ~ ")";
        r.law.literal = size == "1" ? "some " ~ (weights.length ? point : "(" ~ point ~ ")") : "Distribution.rangeRows (fun k : ℕ => some " ~ point ~ ") " ~ size;
        auto x = sum(places);
        r.law.display = shown ~ "δ(" ~ x ~ ")[@axis@]";
        if (!r.law.latticePMF.length) r.law.latticePMF = shown ~ "[@axis@=" ~ x ~ "]";
        rest = "\n      " ~ values ~ " (" ~ rows ~ (size != "1" ? "" : c == zero && !alone && !none ? " (" ~ value ~ ")" : " (fun _ => " ~ value ~ ")") ~ ")";
        return true;
    }

    /* The mean. */

    // What the ways to go on add up to, and their means of `m` and `a`.
    private static struct Drift { Data share, rate, gain; string names; }
    private bool drift(ref Certificate e, ref Shares found, out Drift x) {
        auto s = e.a;
        auto W = zero, P = zero, Q_ = zero;
        Sum whole, slopes, offsets;
        foreach_reverse (y; all) {
            W = y.weight.plus(W);
            P = y.weight.times(y.m).plus(P);
            Q_ = y.weight.times(y.a).plus(Q_);
            whole = s.add(whole,y.mass);
            slopes = s.add(slopes,s.mul(y.mass,s.read(y.m,0)));
            offsets = s.add(offsets,s.mul(y.mass,s.read(y.a,0)));
        }
        if (whole.zero) return false;
        x.share = l.normalize || failing ? quotient(s,whole,found.all.value) : s.data(whole,0);
        if (!e.closed.tries(Bound.above,x.share)) return false;
        x.rate = quotient(s,slopes,whole);
        x.gain = quotient(s,offsets,whole);
        x.names = " (W := " ~ x.share.toString ~ ") (P := " ~ x.rate.toString ~ ") (Q := " ~ x.gain.toString ~ ") (N₁ := " ~ e.same(W,x.share) ~ ") (N₂ := " ~ e.same(P,x.share.times(x.rate)) ~ ") (N₃ := " ~ e.same(Q_,x.share.times(x.gain)) ~ ")";
        return true;
    }
    private bool average(Sums s, Drift x, ref Report r) {
        Q q;
        if (!s.read(x.rate,0).number(q)) return false;
        string pairs, moves;
        foreach_reverse (y; all) {
            pairs = "(" ~ y.m.toString ~ ", " ~ y.a.toString ~ ")" ~ (pairs.length ? ", " : "") ~ pairs;
            moves = "⟨⟨fun _ _ _ => rfl, " ~ line(l.moves[y.i],y.m,y.a) ~ "⟩, " ~ (moves.length ? moves : "trivial") ~ "⟩";
        }
        auto N = l.N, even = q.one;
        auto H = RealForm.numeral("1",".one",Q(1)), G = this.N;
        if (l.n.every!isDigit) G = RealForm.numeral("((" ~ N ~ " : ℕ) : ℝ)","(.nat " ~ l.n ~ ")",Q(l.n));
        auto parts = first(s,null);
        auto proofs = "(one_pow " ~ N ~ ") (" ~ ns ~ "level_one " ~ N ~ ")";
        if (even) parts = parts[0 .. 1] ~ place(scaled(s,x.gain),l.n) ~ parts[1 .. $];
        else {
            auto y = powers(x.rate,q);
            H = y.power;
            G = y.level;
            parts = first(s,y.shown);
            parts = parts[0 .. 1] ~ place(scaled(s,x.gain),y.shownLevel) ~ parts[1 .. $];
            proofs = "rfl (" ~ ns ~ "level_eq (RealTerm.differ [] " ~ x.rate.toString ~ " .one rfl) " ~ N ~ ")";
        }
        auto reals = w.reals;
        auto target = plus(times(form(c),plus(times(start,H),times(form(x.gain),G))),form(d));
        r.law.mean = sum(parts);
        if (!l.normalize) {
            target = times(reals.atom("share","(" ~ written(x.share) ~ " ^ " ~ N ~ ")",null),target);
            if (x.share != one) r.law.mean = times(s,x.share,l.n) ~ (several(r.law.mean) ? "(" ~ r.law.mean ~ ")" : r.law.mean);
        }
        auto value = reals.summed(target);
        if (!value.term.length) value = target;
        if (value.number) r.law.mean = value.value.toString;
        r.leanMean = value.expression;
        r.terms.mean = before ~ "have drift := " ~ ns ~ "Drift." ~ (failing ? "failing" : "of") ~ " (next := " ~ l.next ~ ") (v := " ~ view(l.tail ? l.number : l.result) ~ ") (ts := [" ~ pairs ~ "])" ~ x.names ~ " mass.2 " ~ total ~ (failing ? " rfl" : "") ~
            "\n        " ~ moves ~ " rfl rfl rfl;\n      " ~ ns ~ "Repeats." ~ (l.markers ? "marked_" : "") ~ (l.normalize ? "mean " : "moment ") ~ reads ~ " " ~ total ~ ".total " ~
            (l.normalize ? "shares.1 (" ~ ns ~ "above mass.2 (W := " ~ x.share.toString ~ ") rfl) " : "") ~ "drift (c := " ~ written(c) ~ ") (k := " ~ written(d) ~ ")\n      " ~ returns ~ " " ~ proofs ~ " " ~ reals.equal(target,value) ~ ")";
        return true;
    }
    // Where all rounds fail.
    private void never(Sums s, ref Report r, string two) {
        auto reals = w.reals;
        auto target = plus(times(form(c),start),form(d)), value = reals.summed(target);
        if (!value.term.length) value = target;
        auto x = sum(first(s,null));
        r.law.mean = x == "0" ? x : "[" ~ l.n ~ "=0]" ~ (x == "1" ? "" : "·" ~ (several(x) ? "(" ~ x ~ ")" : x));
        r.leanMean = "if " ~ l.N ~ " = 0 then " ~ value.expression ~ " else 0";
        r.terms.mean = two ~ "never_" ~ (l.normalize ? "mean " : "moment ") ~ reads ~ " " ~ total ~ ".total two (.inr rfl)\n      ((" ~ returns ~ " " ~ S ~ ").trans " ~ reals.equal(target,value) ~ "))";
        r.terms.conditioned = l.normalize;
    }

    // There can be no successes behind all rounds. So the mean is not only stated for those without failures.
    private void expected(ref Report r) {
        if (l.markers && l.normalize && r.law.mean.length)
            r.terms.meanClaim = "Distribution." ~ (r.terms.conditioned ? "ConditionedMean" : "ConditionalMean") ~ " (Distribution.bindValue @d@ (some some)) (" ~ r.law.score ~ ") @mean@";
    }

    Report report(ref Certificate e, bool mean) {
        auto s = e.a;
        Shares found;
        Drift changes;
        if (!open(e,found) || !numbers(s)) return Report.init;
        auto averages = drift(e,found,changes);
        // Where the share of the successes can be zero, that is another case.
        if (e.closed.failure.length || mean && !averages && !nothing) return Report.init;
        write(e,found);
        auto markers = l.markers, normalize = l.normalize;
        Report r;
        auto terms = r.terms = new ObservedTerms;
        r.symbolicLaw = r.indexed = true;
        r.law.leanType = A;
        r.law.mass = r.law.successMass = "1";
        r.law.error = "0";
        r.relation = normalize ? "Normalized" : "TotalEq";
        r.law.score = "fun x : " ~ A ~ " => (x : ℝ)";
        p.evaluated(terms,e.definitions.add("program","Distribution.Cylinder.Program",p.term));
        scope(exit) terms.definitions = e.definitions.code;
        string two, formed, rest;
        auto atoms = w.reals.atoms.length;
        if (!law(e,r,two,formed,rest)) {
            // The mean needs no law.
            if (!mean || p.parameters.length || !averages || !average(s,changes,r)) return Report.init;
            r.relation = "Mean";
            r.law.latticePMF = null;
            expected(r);
            return r;
        }
        w.reals.forget(atoms);
        auto both = before ~ "have two := " ~ two ~ ";\n      " ~ ns ~ "Repeats.", raw = normalize ? " " : "_raw ";
        if (averages) average(s,changes,r);
        else if (nothing) never(s,r,both);
        expected(r);
        if (!markers) {
            terms.law = both ~ (normalize ? "normalized " : "raw ") ~ reads ~ " shares two " ~ formed ~ rest ~ ")";
            return r;
        }
        auto N = l.N, positive = e.positive;
        if (!failing) {
            terms.law = both ~ "sure" ~ raw ~ reads ~ " shares two " ~ formed ~ rest ~ ")";
            terms.failure = both ~ "no_failures" ~ raw ~ reads ~ " shares " ~ (normalize ? "" : positive ~ " ") ~ "two)";
            r.leanError = "0";
        } else {
            // What is left behind all rounds.
            auto kept = zero;
            foreach_reverse (x; all) kept = kept.known && kept != zero ? Data.of(".add",x.weight,kept) : x.weight;
            string share;
            if (nothing) {
                r.leanError = "if " ~ N ~ " = 0 then 0 else 1";
                r.law.error = "[0<" ~ l.n ~ "]";
                share = "(" ~ ns ~ "all_failed " ~ N ~ ")";
            } else {
                auto u = all[0].weight, v = all.length > 1 ? all[1].weight : zero, W = clean(s,Data.of(".add",u,v));
                r.leanError = "1 - " ~ written(W) ~ " ^ " ~ N;
                r.law.error = "1-" ~ power(s,W,l.n);
                share = "(congrArg (fun w : ℝ => 1 - w ^ " ~ N ~ ") " ~ equality(e,Data.of(".add",u,v),W) ~ ")";
            }
            terms.law = both ~ "marked" ~ raw ~ reads ~ " shares " ~ share ~ " two " ~ formed ~ rest ~ ")";
            terms.failure = both ~ "failures " ~ reads ~ " shares " ~ positive ~ " " ~ share ~ " two)." ~ (normalize ? "1" : "2");
        }
        r.law.leanError = r.leanError;
        if (r.leanError == "0") r.leanError = r.law.leanError = null;
        return r;
    }
}

/// The report on such a loop, or on one that reads these rows, or none.
package Report roundReport(Arena a, FunctionResult result, bool markers, bool normalize, FunctionSyntax* syntax, bool mean = false, LongRow* rows = null) {
    auto b = result.bindings;
    if (syntax is null || b is null || result.exhausted || result.lowered || result.scalarOnly) return Report.init;
    auto type = outcomeType(result,markers);
    Sort sort;
    if (type == TypeId.init || !b.typePool.scalarSort(type,sort) || !Loop.exact(sort) && sort != Sort.real_) return Report.init;
    auto loop = new Loop(a,b,markers,normalize,syntax);
    loop.result = sort;
    NumberProgram p;
    if (!loop.read(result.reduction.output.id,rows,p)) return Report.init;
    auto r = Cases.of(a,b,p,syntax.scalar.variables,normalize,(q,ref e,ref formula) => RoundLaw(loop,q,formula).report(e,mean),leanType(sort),loop.definitions,mean);
    r.scalarParameters = loop.lengths;
    return r;
}

@system unittest {
    import core.exception : AssertError;
    import qsym.ir : Session;
    import std.string : replace;
    auto session = Session.open(), a = session.arena;
    Report law(string term, bool markers = false, bool normalize = true, bool mean = false) {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        syntax.declare("n:ℕ,m:ℕ,p:ℝ");
        auto r = syntax.run(a,term);
        // As in `queryReport`
        if (r.bindings !is null) r.bindings.beforePaths(r.reduction);
        return roundReport(a,r,markers,normalize,&syntax,mean);
    }
    void check(string term, string shown, string mean, bool markers = false, bool normalize = true, string error = "0", size_t line = __LINE__) {
        auto r = law(term,markers,normalize);
        auto x = r.measure("x");
        if (x != shown || r.law.mean != mean || r.law.error != error)
            throw new AssertError(x ~ " with mean " ~ r.law.mean ~ " and error " ~ r.law.error,__FILE__,line);
    }
    // One that calls itself with the next number, where the count goes down or up.
    enum down = "(μ(k:ℕ^2→Distribution(ℕ)).λ(s:ℕ^2).if ¬nonzeroZ((get(s,0):ℤ)) then δ(get(s,1)) else addD(scaleD(3/5,k(get(s,0) sub 1,3*get(s,1))),scaleD(2/5,k(get(s,0) sub 1,3*get(s,1)+4))))(n,5)";
    enum up = "(μ(k:ℤ×ℕ→Distribution(ℕ)).λ(s:ℤ×ℕ).if get(s,0)<n then addD(scaleD(3/5,k(get(s,0)+1,3*get(s,1))),scaleD(2/5,k(get(s,0)+1,3*get(s,1)+4))) else δ(get(s,1)))(0:ℤ,5)";
    enum digits = "∑(k:ℕ). [k<2^n]·(2/5)^popcount(k)·(3/5)^(n-popcount(k))·δ(5·3^n+4·radix(3,n,k))[x]", average = "5·3^n+8/5·(3^n-1)/2";
    check(down,digits,average);
    check(up,digits,average);
    check(up.replace("3*get(s,1)+4","4+3*get(s,1)"),digits,average);
    check(up.replace("3*get(s,1))),","3*get(s,1)+7)),"),"∑(k:ℕ). [k<2^n]·(3/5)^popcount(k)·(2/5)^(n-popcount(k))·δ(5·3^n+4·(3^n-1)/2+3·radix(3,n,k))[x]","5·3^n+29/5·(3^n-1)/2");
    check(up.replace("δ(get(s,1))","δ(0)"),"δ(0)[x]","0");
    check(up.replace("δ(get(s,1))","δ(2*get(s,1)+1)").replace("3*get","get"),"∑(k:ℕ). [k≤n]·choose(n,k)·(2/5)^k·(3/5)^(n-k)·δ(11+8·k)[x]","11+16/5·n");
    // The mass of a round is not one.
    check(up.replace("2/5","1/5"),"∑(k:ℕ). [k<2^n]·(1/4)^popcount(k)·(3/4)^(n-popcount(k))·δ(5·3^n+4·radix(3,n,k))[x]","5·3^n+(3^n-1)/2");
    check(up.replace("2/5","1/5"),"∑(k:ℕ). [k<2^n]·(1/5)^popcount(k)·(3/5)^(n-popcount(k))·δ(5·3^n+4·radix(3,n,k))[x]","(4/5)^n·(5·3^n+(3^n-1)/2)",false,false);
    // The number is not a line in the one before, there are two factors, or the count is not one.
    assert(!law(up.replace("3*get(s,1)+4","get(s,1)*get(s,1)+4")).available);
    assert(!law(up.replace("3*get(s,1)+4","2*get(s,1)+4")).available);
    assert(!law(up.replace("get(s,0)+1","get(s,0)+2")).available);
    assert(!law(up.replace("0:ℤ","1:ℤ")).available);
    assert(!law(down.replace("sub 1","sub 2")).available);
    assert(!law(down.replace("δ(get(s,1))","δ(get(s,0))").replace("3*get(s,1)+4","3*get(s,0)+4")).available);
    // Other numbers: integers, fractions, real ones, and what is given.
    enum walk = "(μ(k:ℕ×ℤ→Distribution(ℤ)).λ(s:ℕ×ℤ).if get(s,0)=0 then δ(get(s,1)) else addD(scaleD(1/2,k(get(s,0) sub 1,get(s,1)-1)),scaleD(1/2,k(get(s,0) sub 1,get(s,1)+1))))(n,0)";
    check(walk,"∑(k:ℕ). choose(n,k)·(1/2)^n·δ(-n+2·k)[x]","0");
    check(walk.replace("(n,0)","(2*n+1,m)"),"∑(k:ℕ). choose(2·n+1,k)·(1/2)^(2·n+1)·δ(m-(2·n+1)+2·k)[x]","m");
    check(walk.replace("get(s,1)-1","-get(s,1)").replace("get(s,1)+1","1-get(s,1)").replace("(n,0)","(n,2)"),"∑(k:ℕ). [k<2^n]·(1/2)^n·δ(2·(-1)^n+radix(-1,n,k))[x]","2·(-1)^n+1/2·(1-(-1)^n)/2");
    enum halves = "(μ(k:ℕ×ℝ→Distribution(ℝ)).λ(s:ℕ×ℝ).if get(s,0)=0 then δ(get(s,1)) else addD(scaleD(1/3,k(get(s,0) sub 1,get(s,1)/2)),scaleD(2/3,k(get(s,0) sub 1,get(s,1)/2+1))))(n,1)";
    check(halves,"∑(k:ℕ). [k<2^n]·(2/3)^popcount(k)·(1/3)^(n-popcount(k))·δ((1/2)^n+radix(1/2,n,k))[x]","(1/2)^n+2/3·(1-(1/2)^n)/(1/2)");
    check(halves.replace("ℝ","ℚ").replace("/2)","*(1/2))").replace("/2+1","*(1/2)+1"),"∑(k:ℕ). [k<2^n]·(2/3)^popcount(k)·(1/3)^(n-popcount(k))·δ((1/2)^n+radix(1/2,n,k))[x]","(1/2)^n+2/3·(1-(1/2)^n)/(1/2)");
    check(halves.replace("/2)",")").replace("/2+1","+p").replace("(n,1)","(n,p)"),"∑(k:ℕ). [k≤n]·choose(n,k)·(2/3)^k·(1/3)^(n-k)·δ(p+p·k)[x]","p+p·(2/3)·n");
    // One that calls itself first, for other ranks.
    enum first = "(μ₀(k:ℕ→Distribution(ℕ)).λ(t:ℕ).if ¬nonzeroN(t) then δ(5) else bindD(bindD(k(t sub 1),λ(x:ℕ).δ(3*x)),λ(y:ℕ).addD(scaleD(3/5,δ(y+0)),scaleD(2/5,δ(y+4)))))(n)";
    check(first,digits,average);
    enum three = first.replace("¬nonzeroN(t)","t<5").replace("sub 1","sub 3"), halved = first.replace("¬nonzeroN(t)","t<5").replace("t sub 1","divN(t+1,2)");
    check(three,digits.replace("n","[5≤n]·(divN(n sub 5,3)+1)").replace("popcou[5≤n]·(divN(n sub 5,3)+1)t","popcount").replace("^[5≤n]·(divN(n sub 5,3)+1)","^([5≤n]·(divN(n sub 5,3)+1))"),
        average.replace("n","([5≤n]·(divN(n sub 5,3)+1))"));
    check(halved,digits.replace("n","[5≤n]·(logN(2,divN(n sub 1,4))+1)").replace("popcou[5≤n]·(logN(2,divN(n sub 1,4))+1)t","popcount").replace("^[5≤n]·(logN(2,divN(n sub 1,4))+1)","^([5≤n]·(logN(2,divN(n sub 1,4))+1))"),
        average.replace("n","([5≤n]·(logN(2,divN(n sub 1,4))+1))"));
    assert(!law(three.replace("t<5","t<2")).available);
    assert(!law(halved.replace("t+1","t+5")).available);
    assert(!law(first.replace("y+0","y*y+1")).available);
    // Events of continuous draws.
    enum unit = "weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD())";
    enum count = "(μ(k:ℕ×ℕ→Distribution(ℕ)).λ(s:ℕ×ℕ).if get(s,0)=0 then δ(get(s,1)) else bindD(" ~ unit ~ ",λ(u:ℝ).bindD(" ~ unit ~ ",λ(v:ℝ).k(get(s,0) sub 1,get(s,1)+[u*u+v*v<1]))))(n,0)";
    check(count,"∑(k:ℕ). [k≤n]·choose(n,k)·(1/4·π)^k·(-1/4·π+1)^(n-k)·δ(k)[x]","1/4·π·n");
    check(count.replace("u*u+v*v<1","u<p"),"[0<p∧p<1]·(∑(k:ℕ). [k≤n]·choose(n,k)·p^k·(-p+1)^(n-k)·δ(k)[x])+[1≤p]·δ(n)[x]+[p≤0]·δ(0)[x]","[0<p∧p<1]·p·n+[1≤p]·n");
    // With three steps, or different factors, there is only the mean.
    void expected(string term, string mean, bool markers = false, bool normalize = true, size_t line = __LINE__) {
        auto r = law(term,markers,normalize,true);
        if (r.relation != "Mean" || r.law.mean != mean) throw new AssertError(r.relation ~ ": " ~ r.law.mean,__FILE__,line);
        assert(!law(term,markers,normalize).available);
    }
    enum normal = "weightD(λ(t:ℝ).exp(-t^2/2)/sqrt(2*π),lebesgueD())";
    enum lazy_ = "(μ(k:ℕ×ℤ→Distribution(ℤ)).λ(s:ℕ×ℤ).if get(s,0)=0 then δ(get(s,1)) else bindD(" ~ normal ~ ",λ(u:ℝ).if u<-1 then k(get(s,0) sub 1,get(s,1)-1) else if u<1 then k(get(s,0) sub 1,get(s,1)) else k(get(s,0) sub 1,get(s,1)+3)))(n,0)";
    expected(lazy_,"(-erf(sqrt(2)⁻¹)+1)·n");
    expected(halves.replace("get(s,1)/2+1","2*get(s,1)").replace("(n,1)","(n,3)"),"3·(3/2)^n",false,false);
    // Rounds that can fail.
    enum marked = "(μ(k:ℕ×ℕ→Distribution(Distribution(ℕ))).λ(s:ℕ×ℕ).if get(s,0)=0 then δ(δ(get(s,1))) else addD(addD(scaleD(1/2,k(get(s,0) sub 1,get(s,1))),scaleD(1/3,k(get(s,0) sub 1,get(s,1)+1))),scaleD(1/6,δ(zeroD(ℕ)))))(n,0)";
    check(marked,"∑(k:ℕ). [k≤n]·choose(n,k)·(1/3)^k·(1/2)^(n-k)·δ(k)[x]","2/5·n",true,true,"1-(5/6)^n");
    check(marked,"∑(k:ℕ). [k≤n]·choose(n,k)·(1/3)^k·(1/2)^(n-k)·δ(k)[x]","(5/6)^n·2/5·n",true,false,"1-(5/6)^n");
    check(marked.replace("get(s,1)+1","get(s,1)").replace("(n,0)","(n,7)"),"(5/6)^n·δ(7)[x]","7",true,true,"1-(5/6)^n");
    assert(!law(marked).available && !law(down,true).available);
    enum coin = "(μ(k:ℕ×ℕ→Distribution(Distribution(ℕ))).λ(s:ℕ×ℕ).if get(s,0)=0 then δ(δ(get(s,1))) else bindD(if 0≤p∧p≤1 then addD(scaleD(1-p,δ(δ(false))),scaleD(p,δ(δ(true)))) else δ(zeroD(𝔹))," ~
        "λ(v:Distribution(𝔹)).if massD(v)=0 then δ(zeroD(ℕ)) else bindD(v,λ(h:𝔹).k(get(s,0) sub 1,get(s,1)+([h]:ℕ)))))(n,3)";
    check(coin,"[0≤p∧p≤1]·(∑(k:ℕ). [k≤n]·choose(n,k)·p^k·(-p+1)^(n-k)·δ(3+k)[x])+[p<0∨1<p]·[n=0]·δ(3)[x]","[0≤p∧p≤1]·(3+p·n)+[p<0∨1<p]·[n=0]·3",true,true,"[p<0∨1<p]·[0<n]");
    // Sums over a range with binomial weights.
    string range(string weight, string result = "i", string end = "n+1") { return "rangeD(" ~ end ~ ",λ(i:ℕ).scaleD((choose(n,i):ℝ)*" ~ weight ~ ",δ(" ~ result ~ ")))"; }
    enum biased = "p^i*(1-p)^(n sub i)", binomial = "∑(k:ℕ). [k≤n]·choose(n,k)·p^k·(-p+1)^(n-k)·δ(k)[x]";
    check(range(biased),binomial,"p·n");
    check(range("(1/2)^n","2*i+1"),"∑(k:ℕ). choose(n,k)·(1/2)^n·δ(1+2·k)[x]","1+n");
    string restricted(string guard_) { return range("(1/2)^n").replace("scaleD(","guard(" ~ guard_ ~ ",scaleD(") ~ ")"; }
    check(restricted("i≤n"),"∑(k:ℕ). choose(n,k)·(1/2)^n·δ(k)[x]","1/2·n");
    assert(!law(restricted("i<n")).available && !law(restricted("n≤i")).available);
    enum denominator = "3433683820292512484657849089281"; // 3^64
    enum constant = "rangeD(65,λ(i:ℕ).scaleD((choose(64,i):ℝ)*(1/" ~ denominator ~ "),δ(i)))";
    check(constant,"∑(k:ℕ). choose(64,k)·(1/2)^64·δ(k)[x]","32");
    assert(!law(constant.replace(denominator,"26")).available);
    check(range("2^i","(i:ℤ)-3"),"∑(k:ℕ). choose(n,k)·2^k·δ(-3+k)[x]","3^n·(-3+2/3·n)",false,false);
    check(range("2^(n sub i)","(i:ℝ)/2"),"∑(k:ℕ). [k≤n]·choose(n,k)·(1/3)^k·(2/3)^(n-k)·δ(1/2·k)[x]","1/6·n");
    string twice(string x) { return x.replace("n+1","2*n+1").replace("choose(n,","choose(2*n,"); }
    check(twice(range("(1/2)^(2*n)")),"∑(k:ℕ). choose(2·n,k)·(1/2)^(2·n)·δ(k)[x]","1/2·2·n");
    check(twice(range("(1/9)^n*2^i")),"∑(k:ℕ). [k≤2·n]·choose(2·n,k)·(2/3)^k·(1/3)^(2·n-k)·δ(k)[x]","2/3·2·n",false,false);
    assert(!law(twice(range("(1/3)^n"))).available); // This is no power of a fraction.
    assert(!law(range(biased,"i","n")).available && !law(range(biased,"i","n+2")).available);
    assert(!law(range(biased,"i*i")).available && !law(range("p^i*(1-p)^i")).available && !law(range("p^(i+1)")).available);
    // Conditions in front of a loop, without which everything fails or there is nothing.
    enum valid = "if 0≤p∧p≤1 then ";
    check(valid ~ range(biased,"δ(i)") ~ " else δ(zeroD(ℕ))","[0≤p∧p≤1]·" ~ binomial,"[0≤p∧p≤1]·p·n",true,true,"[p<0∨1<p]");
    check("if p<0∨1<p then δ(zeroD(ℕ)) else " ~ range(biased,"δ(i)"),"[0≤p∧p≤1]·" ~ binomial,"[0≤p∧p≤1]·p·n",true,false,"[p<0∨1<p]");
    check(valid ~ range(biased) ~ " else zeroD(ℕ)","[0≤p∧p≤1]·" ~ binomial,"[0≤p∧p≤1]·p·n",false,true,"[p<0∨1<p]");
    check("if 0<p then " ~ walk ~ " else zeroD(ℤ)","[0<p]·∑(k:ℕ). choose(n,k)·(1/2)^n·δ(-n+2·k)[x]","0",false,false);
    // Where all rounds can fail, the mean depends on this.
    enum risky = "(μ(k:ℕ×ℕ→Distribution(Distribution(ℕ))).λ(s:ℕ×ℕ).if get(s,0)=0 then δ(δ(get(s,1))) else addD(scaleD(p,k(get(s,0) sub 1,get(s,1)+1)),scaleD(1-p,δ(zeroD(ℕ)))))(n,3)";
    check(risky,"p^n·δ(3+n)[x]","",true,true,"1-p^n");
    assert(law(risky,true,true,true).law.mean == "[0<p]·(3+n)+[p=0]·[n=0]·3");
    assert(law(valid ~ risky ~ " else δ(zeroD(ℕ))",true,false,true).law.mean == "[0<p∧p≤1]·p^n·(3+n)+[p=0]·[n=0]·3");
}
