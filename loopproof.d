module qsym.loopproof;

import qsym.binding : Bindings, BoundOp;
import qsym.drawdata : Definitions, DrawData, splineNames;
import qsym.ir : Arena, Builtin, Rational, Term;
import qsym.openvalue : OpenEvaluation, OpenValue, Program;
import qsym.realterm : RealForm, RealTerms;
import qsym.report : ObservedTerms;

@safe:

/// A counted loop with one real number as its state. Its body at the last rank
/// and at the ranks before it are two programs of draws, the second with a call
/// at each of its results. The states of a rank `i` are `σ i x`, with `down` or
/// `up` of QSym.Distribution.Uniform.Spline for `σ`. Inside of the loop its
/// function is `g`, its state at rank `i` or `i + 1` is `x`, and the draws are
/// `u0`, `u1` and so on.
struct RankedLoop {
    Arena a;
    Bindings b;
    Term count;     // the number of steps
    Term[] lengths; // natural numbers with certified domains
    bool upward;
    DrawData stop, step;
    private uint input, body; // nodes of the initial state and of the loop
    private string N, bound;  // the number of steps, and the end of an upward loop
    private string last, next;

    /// Read the application of a loop that `CountedPath` has recognized.
    bool read(Arena a, Bindings b, uint application, Term count, Term[] lengths) {
        this.a = a; this.b = b; this.count = count; this.lengths = lengths;
        auto app = b.node(b.at(application));
        uint inside(uint id, BoundOp op) {
            auto n = id == uint.max ? typeof(app).init : b.node(b.at(id));
            return id != uint.max && n.op == op ? n.a : uint.max;
        }
        if (app.op != BoundOp.apply) return false;
        input = app.b;
        body = inside(inside(inside(app.a,BoundOp.distributionKernel),BoundOp.lambda),BoundOp.lambda);
        if (body == uint.max || b.node(b.at(body)).op != BoundOp.conditional) return false;
        auto test = b.node(b.at(b.node(b.at(body)).a));
        upward = test.op == BoundOp.primitive && a.view(a.at(test.data)).value == Builtin.ltZ;
        auto e = evaluation(new RealTerms);
        auto steps = e.exactly(count);
        if (!steps.known) return false;
        N = steps.value;
        bound = "((" ~ N ~ " : ℕ) : ℤ)";
        auto x = evaluate(Rank.last), y = evaluate(Rank.next);
        stop = x.data;
        step = y.data;
        last = "(fun g x => Known.same " ~ x.proof ~ " rfl)";
        next = "(fun i g x => Known.same " ~ y.proof ~ " rfl)";
        return stop.known && step.known;
    }

    /// The states of a rank, as a function of the rank.
    private string sigma() const { return upward ? "(" ~ splineNames ~ "up " ~ bound ~ ")" : splineNames ~ "down"; }

    private OpenEvaluation evaluation(RealTerms* reals) {
        auto e = OpenEvaluation(a,b,reals,null);
        e.lengths = lengths;
        return e;
    }

    private enum Rank { last, next, previous, first }

    // The state at a rank, with its real part.
    private OpenValue state(ref OpenEvaluation e, Rank rank, OpenValue x) {
        OpenValue index;
        final switch (rank) {
            case Rank.last:
                index = OpenValue.number(OpenValue.Kind.exact,RealForm.numeral("0",".zero",Rational(0)),null);
                index.value = "0";
                index.reading = "Nat.cast_zero";
                break;
            case Rank.previous:
                index = e.exactVariable("i",a.sort(count));
                break;
            case Rank.next:
                index = e.exactVariable("i",a.sort(count));
                index.form = e.reals.added(index.form,RealForm.numeral("1",".one",Rational(1)));
                index.value = "(i + 1)";
                index.reading = "(Nat.cast_succ i)";
                break;
            case Rank.first:
                index = e.exactly(count);
                break;
        }
        if (upward) {
            auto n = e.exactly(count);
            index.reading = "((Int.cast_sub _ _).trans (congrArg₂ (fun p q : ℝ => p - q) ((Int.cast_natCast _).trans " ~ n.reading ~
                ") ((Int.cast_natCast _).trans " ~ index.reading ~ ")))";
            index.value = "(" ~ bound ~ " - ((" ~ index.value ~ " : ℕ) : ℤ))";
            index.form = e.reals.subtracted(n.form,index.form);
        }
        return OpenValue.tuple(index,OpenValue.list([x]));
    }

    /// What `Counts` says of the loop, from the state `s` as it is written, and
    /// the proof, or nothing. The loop can stand below binders of real variables.
    string counts(string s, ref Definitions definitions, out string claim, string[] outer = null) {
        auto reals = new RealTerms;
        auto e = evaluation(reals);
        foreach (y; outer) e.variables ~= e.realVariable(y);
        auto x = OpenValue.number(OpenValue.Kind.real_,reals.read(s),null);
        x.value = s;
        auto start = e.evaluates(input,state(e,Rank.first,x));
        if (!start.length) return null;
        // A loop that returns its state has the same program at the end as all others.
        auto end = plain ? splineNames ~ "Draws.state" : definitions.add(stop);
        claim = "(" ~ N ~ ") " ~ s ~ " " ~ end ~ " " ~ definitions.add(step);
        return "(" ~ splineNames ~ "Counts.of " ~ sigma ~ " rfl " ~ start ~ "\n      " ~ last ~ "\n      " ~ next ~ ")";
    }

    /// The loop returns its state.
    bool plain() const { return stop.term == "(.point (.atom 0))"; }

    /// Terms on a program that is this loop, from the state `s`. They refer to
    /// what `Counts` says of it as `evaluated`.
    ObservedTerms* report(string s, string law = null, string mean = null) {
        Definitions definitions;
        string claim;
        auto proof = counts(s,definitions,claim);
        if (!proof.length) return null;
        auto terms = new ObservedTerms(law,mean);
        terms.definitions = definitions.code;
        terms.claim = splineNames ~ "Counts @answer@ " ~ claim;
        terms.evaluation = proof;
        return terms;
    }

    // The loop body at a rank.
    private Program evaluate(Rank rank) {
        auto reals = new RealTerms;
        auto e = new OpenEvaluation;
        *e = evaluation(reals);
        auto x = e.realVariable("x");
        e.places = ["x"];
        e.variables = [OpenEvaluation.functionVariable("g"),OpenEvaluation.bound(state(*e,rank,x))];
        e.call = (uint id) {
            auto n = b.node(b.at(id)), f = e.term(n.a), next = b.node(b.at(n.b));
            if (rank != Rank.next || f.kind != OpenValue.Kind.function_ || next.op != BoundOp.pair) return Program.init;
            auto row = b.node(b.at(next.b));
            if (row.op != BoundOp.vectorCons) return Program.init;
            auto y = e.term(row.a);
            if (y.kind != OpenValue.Kind.real_ || !y.plain) return Program.init;
            y.value = y.form.expression;
            auto proof = e.evaluates(n.b,state(*e,Rank.previous,y));
            return !proof.length ? Program.init :
                Program(DrawData.point(y.value,e.places,e.constants),"(Known.called (g := g) " ~ f.proof ~ " " ~ proof ~ ")");
        };
        auto p = e.program(body);
        return e.constants.length ? Program.init : p;
    }
}
