/// Recursions on natural numbers whose values are the functions of a loop: the
/// body of the loop for every number above zero, which calls the value for the
/// number below it. A loop that is asked for a number of rounds has this form.
/// The values can also be points at such functions. The theorems are in
/// `RowLoop.lean` (`Counts`) and `RowScan.lean` (`Points`).
module qsym.countdown;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.ir : Rational, Sort;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.realterm : RealForm, rationalForm;

@safe:

private alias Kind = OpenValue.Kind;
private enum ns = "Distribution.Rows.";

package struct Countdown {
    Bindings b;
    uint inside; // the body of the loop, behind the function, the number and the state
    bool points; // Its values are points. The body gets what is in them behind the number.
    string started, steps; // proofs: for which number it is asked, and that it is such a recursion
    /// The function of the loop in a value of this name.
    enum staged = "(Distribution.Rows.stage _ _ _)";

    private uint recursion, fuel;
    private size_t outside; // the variables around it
    private BoundNode node(uint i) { return i == uint.max ? BoundNode.init : b.node(b.at(i)); }

    /// Whether a function is one of these for some number.
    bool open(uint id) {
        auto f = node(id);
        if (f.op != BoundOp.apply) return false;
        auto m = node(f.a).op == BoundOp.fixed ? node(node(f.a).a) : BoundNode.init, c = m.op == BoundOp.lambda ? node(m.a) : BoundNode.init;
        if (c.op != BoundOp.conditional) return false;
        auto s = node(c.c), l = s.op == BoundOp.sequence ? node(s.b) : BoundNode.init, zero = node(c.b);
        points = s.op == BoundOp.distributionBind && node(s.b).op == BoundOp.lambda;
        if (points) {
            auto point = node(node(s.b).a);
            if (point.op != BoundOp.distributionDirac || zero.op != BoundOp.distributionDirac) return false;
            l = node(point.a);
            zero = node(zero.a);
        }
        if (l.op != BoundOp.lambda || zero.op != BoundOp.lambda || node(zero.a).op != BoundOp.distributionZero) return false;
        recursion = m.a;
        fuel = f.b;
        inside = l.a;
        return true;
    }
    /// What the body of the loop has in front of its state.
    OpenValue[] variables(ref OpenEvaluation e, OpenValue g) { return points ? [OpenEvaluation.functionVariable("k"),below(e),g] : [g,below(e)]; }
    /// The number `m + 1`.
    static OpenValue below(ref OpenEvaluation e) {
        auto m = e.exactVariable("m",Sort.natural);
        m.form = e.reals.added(m.form,rationalForm(Rational(1)));
        m.value = "(m + 1)";
        m.reading = "(Nat.cast_succ m)";
        return OpenEvaluation.bound(m);
    }
    /// That a term, such as `(m + 1) sub 1`, is this number.
    static string lower(ref OpenEvaluation e, uint id, string name = "m") {
        auto m = e.exactVariable(name,Sort.natural), x = e.term(id);
        if (x.kind != Kind.exact || !x.plain || x.form.poly.key != m.form.poly.key) return null;
        return "(Known.exactly Nat.cast_injective " ~ x.proof ~ " rfl " ~ e.reals.equal(x.form,m.form) ~ ")";
    }

    /// The proofs.
    bool read(scope OpenEvaluation delegate() @safe evaluation) {
        // The number at the start.
        auto e = evaluation();
        outside = e.variables.length;
        auto x = e.term(fuel);
        if (x.kind != Kind.exact || !x.plain) return false;
        auto y = number(e,x);
        if (!y.known) return false;
        started = "(Known.exactly Nat.cast_injective " ~ x.proof ~ " " ~ y.reading ~ " " ~ e.reals.equal(x.form,y.form) ~ ")";
        // What the function is for zero, and for other numbers.
        auto c = node(recursion);
        auto z = evaluation(), zero = OpenValue.number(Kind.exact,RealForm.numeral("0",".zero",Rational(0)),null);
        zero.value = "0";
        zero.reading = "Nat.cast_zero";
        z.variables ~= [OpenValue.init] ~ OpenEvaluation.bound(zero);
        auto none = z.term(c.a);
        auto f = evaluation();
        f.variables ~= [OpenEvaluation.functionVariable("k"),below(f)];
        auto some = f.term(c.a);
        auto s = node(c.c);
        auto g = evaluation();
        g.variables ~= [OpenEvaluation.functionVariable(points ? "(fun _ : ℕ => some (Distribution.Presentation.dirac g))" : "(fun _ : ℕ => some g)"),below(g)];
        auto call = node(s.a);
        auto index = call.op == BoundOp.apply && node(call.a).op == BoundOp.variable && node(call.a).data == 1 ? lower(g,call.b) : null;
        if (!none.holds || !some.fails || !index.length) return false;
        auto same = congruent(c.c,f);
        if (!same.length) return false;
        auto next = ns ~ (points ? "at_point" : "at_value") ~ " rfl (Known.called rfl " ~ index ~ ")";
        steps = "⟨fun k => Known.chosen_true _ " ~ none.proof ~ " rfl,\n      fun k m => " ~ rule("same_cases","rfl " ~ same) ~ ",\n      fun g m => " ~ ns ~ "goes_no rfl " ~ some.proof ~ " (" ~ next ~ ")⟩";
        return true;
    }
    /// That it is defined for this number, or that this is in its domain.
    string present(bool domain) const { return "(" ~ ns ~ "Counts." ~ (domain ? "asked" : "defined") ~ " rfl " ~ started ~ "\n      " ~ steps ~ ")"; }
    private static OpenValue number(ref OpenEvaluation e, OpenValue x) { return x.value.length && x.reading.length ? x : e.written(x.form,Sort.natural); }
    /// That there are more than `count` rounds.
    string enough(scope OpenEvaluation delegate() @safe evaluation, scope OpenValue delegate(ref OpenEvaluation) @safe count) {
        auto e = evaluation();
        auto x = e.term(fuel), y = number(e,x), n = count(e), d = e.reals.subtracted(e.reals.subtracted(x.form,n.form),rationalForm(Rational(1)));
        auto least = e.reals.ordered(RealForm.numeral("0",".zero",Rational(0)),d,false);
        return least.length ? "(" ~ ns ~ "enough " ~ n.reading ~ " " ~ y.reading ~ " " ~ e.reals.equal(x.form,y.form) ~ " " ~ least ~ ")" : null;
    }
    private static string rule(string name, string x) { return "(" ~ ns ~ name ~ " " ~ x ~ ")"; }
    // The same value for a function that has the value at `m` everywhere, if it is only asked for this one.
    private string congruent(uint id, ref OpenEvaluation e) {
        auto place = cast(uint)(e.variables.length-1-outside);
        bool depends(uint x) { return b.depends(b.at(x),place); }
        if (!depends(id)) return "rfl";
        auto n = node(id);
        string under(uint x) {
            e.variables ~= OpenValue.init;
            scope(exit) e.variables.length--;
            return congruent(x,e);
        }
        string two(string name, uint x, uint y) {
            auto p = congruent(x,e), q = p.length ? congruent(y,e) : null;
            return q.length ? rule(name,p ~ " " ~ q) : null;
        }
        string wrapped(string name, string p) { return p.length ? "(" ~ name ~ " " ~ p ~ ")" : null; }
        switch (n.op) {
            case BoundOp.apply:
                auto f = node(n.a);
                if (f.op == BoundOp.variable && f.data == place) {
                    auto index = depends(n.b) ? null : lower(e,n.b);
                    return index.length ? rule("same_index",index) : null;
                }
                return depends(n.b) ? null : wrapped(ns ~ "same_function",congruent(n.a,e));
            case BoundOp.sequence: return two("same_seq",n.a,n.b);
            case BoundOp.lambda:
                auto p = under(n.a);
                return p.length ? rule("same_function_of","(fun _ => " ~ p ~ ")") : null;
            case BoundOp.conditional: return depends(n.a) ? null : two("same_cases",n.b,n.c);
            case BoundOp.distributionBind:
                auto k = node(n.b);
                if (depends(n.a)) return depends(n.b) ? null : wrapped(ns ~ "same_first",congruent(n.a,e));
                if (k.op != BoundOp.lambda) return null;
                auto real_ = b.typePool.view(b.type(b.at(id))).fields[0] == b.scalarType(Sort.real_) ? "_real" : "";
                auto p = under(k.a);
                return p.length ? rule("same_next" ~ real_,"(fun _ => " ~ p ~ ")") : null;
            case BoundOp.distributionAdd:
                auto p = congruent(n.a,e), q = p.length ? congruent(n.b,e) : null;
                return q.length ? "(congrArg₂ Distribution.addValue " ~ p ~ " " ~ q ~ ")" : null;
            case BoundOp.distributionScale: return depends(n.a) ? null : wrapped(ns ~ "same_scale",congruent(n.b,e));
            case BoundOp.distributionWeight: return depends(n.a) ? null : wrapped(ns ~ "same_weight",congruent(n.b,e));
            case BoundOp.guard: return depends(n.a) ? null : wrapped(ns ~ "same_guard",congruent(n.b,e));
            default: return null;
        }
    }
}
