/// The largest or the smallest one of several numbers that are drawn. A loop
/// finds it, which goes a counted number of rounds, or the rounds are written
/// out one after the other. In every round a number is drawn, and it takes the
/// place of the one that is kept, or not. The numbers have the same law, but the
/// first one can have another, or be a constant.
/// `Folds.lean` has the loops, and `Extremes.lean` the laws and the means.
module qsym.extremes;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.cellproof : NumberProgram;
import qsym.collected : Collected, outcomeType;
import qsym.countdown : Countdown;
import qsym.cylinder : Next, Node, Reading;
import qsym.drawn : Drawn, Several;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.gaussianreport : density;
import qsym.ir : Arena, Number, Rational, Sort, Term;
import qsym.loopbody : bounds, keeps;
import qsym.normalreport : bell;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.realdata : Data;
import qsym.realterm : Polynomial, RealForm, RealTerms, rationalForm;
import qsym.report : ObservedTerms, Report;
import qsym.rowproduct : lengthNames;
import qsym.types : TypeId, TypeKind;
import std.algorithm : any;
import std.array : replace;
import std.conv : text;

@safe:

private alias Q = Rational;
private alias Kind = OpenValue.Kind;
private alias argument = OpenEvaluation.argument;
private enum ns = "Distribution.Rows.", source = ns ~ "Source.", rounds = "Distribution.Rounds.";

private bool fail(string why) {
    debug(cells) { import std.stdio : stderr; () @trusted { stderr.writeln("extremes: ",why); }(); }
    return false;
}

/// The density of a number that is drawn: one number everywhere between two
/// others, or that of a normal law.
private struct Profile {
    bool box;
    Q lo, hi;
    Q mean, variance;
    string proof; // that a weight is this density

    static bool of(ref const NumberProgram p, out Profile x) {
        if (p.leaves.length != 1) return false;
        auto l = &p.leaves[0];
        // The program returns the number that it draws.
        if (l.k != 1 || l.ws.length != 1 || l.label.length || l.results.length != 1 || l.results[0].toString != "(.atom 0)") return false;
        auto w = Data.read(l.ws[0].data.toString);
        if (w.head == ".term") {
            x.proof = bell(w.args[0].written(["x"]),x.mean,x.variance);
            return x.proof.length != 0;
        }
        if (w.head != ".mask" || w.args[1].head != ".term") return false;
        bool below, above;
        bool within(Data c) {
            if (c.head == ".and") return within(c.args[0]) && within(c.args[1]);
            if (c.head != ".le") return false;
            auto gap = c.args[1].polynomial.plus(c.args[0].polynomial,Q(-1));
            Q slope, rest;
            if (!gap.affine(0,slope,rest) || slope.zero) return false;
            auto q = -rest/slope;
            if (slope > Q(0)) { if (!below || q > x.lo) x.lo = q; below = true; }
            else { if (!above || q < x.hi) x.hi = q; above = true; }
            return true;
        }
        Q height, zero;
        if (!within(w.args[0]) || !below || !above || x.lo >= x.hi || !w.args[1].args[0].polynomial.affine(0,zero,height) || !zero.zero || !(height*(x.hi-x.lo)).one) return false;
        x.box = true;
        x.proof = text("(fun x => Distribution.Uniform.weighted [x] 0 [(",x.lo,"), (",x.hi,")] ",w," ",rationalForm(x.lo).term," ",rationalForm(x.hi).term," rfl rfl)");
        return true;
    }
    bool same(Profile x) const { return box == x.box && lo == x.lo && hi == x.hi && mean == x.mean && variance == x.variance; }
    string lean() const { return box ? text("(Distribution.Selector.box (",lo,") (",hi,"))") : text("(Distribution.Selector.bell (",mean,") (",variance,"))"); }
    /// That the ends of the interval are different, or that the variance is positive.
    string proper() const { return box ? RealTerms.init.ordered(rationalForm(lo),rationalForm(hi),true) : RealTerms.init.positive(rationalForm(variance)); }
    string ranked(string top) const { return "(" ~ ns ~ (box ? "box" : "bell") ~ "_ranked (top := " ~ top ~ ") " ~ proper ~ ")"; }

    /* How it is shown, where the number has the name `x`. */

    private enum x = "@axis@";
    string support() const { return text("[",lo,"≤",x,"∧",x,"≤",hi,"]"); }
    // The probability of the numbers up to `x`, or from it on, as a line between the ends.
    private string line(bool upper) const {
        auto slope = (hi-lo).inverse, offset = (upper ? -lo : hi)*slope;
        string term = (upper ? "" : "-") ~ x;
        if (!slope.one) term ~= "·(" ~ slope.toString ~ ")";
        if (!offset.zero) term ~= (offset < Q(0) ? "" : "+") ~ offset.toString;
        return slope.one && offset.zero ? term : "(" ~ term ~ ")";
    }
    private string bellChance(bool upper) const {
        auto w = Q(2)*variance;
        string z = x;
        if (!mean.zero) z = text("(",z,mean < Q(0) ? "+" : "",-mean,")");
        if (!w.one) z = text(z,"·(",w.inverse,")·sqrt(",w,")");
        return "(" ~ (upper ? "" : "-") ~ "1/2·erf(" ~ z ~ ")+1/2)";
    }
}

/// A number of rounds, or a few more or less, as it is shown and in Lean.
private struct Count {
    private string shown, lean;
    private int more;
    Q value;      // if it is a number
    bool number;

    static Count of(Q q) { return Count(null,null,0,q,true); }
    static Count of(string n, string N) { return Count(n,N,0,Q(0),false); }
    bool zero() const { return number && value.zero; }
    bool one() const { return number && value.one; }
    string n() const { return number ? value.toString : more ? "(" ~ shown ~ (more < 0 ? "-" : "+") ~ text(more < 0 ? -more : more) ~ ")" : shown; }
    string N() const { return number ? value.toString : more ? "(" ~ lean ~ (more < 0 ? " - " : " + ") ~ text(more < 0 ? -more : more) ~ ")" : lean; }
    /// As a factor or an exponent.
    string factor() const {
        auto x = n;
        foreach (c; x) if (c == '+' || c == '-' || c == '/' || c == '^' || c >= 0x80) return Drawn.closes(x) && x[0] == '(' ? x : "(" ~ x ~ ")";
        return x;
    }
    /// `x` to this power.
    string power(string x) const { return one ? x : x ~ "^" ~ factor; }
    /// `k` more of them.
    Count plus(int k) const { return number ? of(value+Q(k)) : Count(shown,lean,more+k,Q(0),false); }
}

private struct Extremes {
    Arena a;
    Bindings b;
    FunctionSyntax* syntax;
    bool markers;

    string proof;
    bool top;                    // It is the largest one.
    Drawn* first, entry;         // the programs of the first number and of the others
    OpenValue start;             // the first number without a program
    Count count;                 // of the rounds
    Term[] lengths;

    private bool decided;        // `top` is known
    private uint written;        // rounds that are written out

    private BoundNode node(uint i) { return i == uint.max ? BoundNode.init : b.node(b.at(i)); }
    private bool real_(uint id) { return b.typePool.view(b.type(b.at(id))).fields[0] == b.scalarType(Sort.real_); }
    private string upper() const { return top ? "true" : "false"; }
    string rank() const { return "(Distribution.Gaussian.Order.rank " ~ upper ~ ")"; }
    string failure() const { return markers ? "(some Distribution.Presentation.zero)" : "none"; }
    string returned() const { return markers ? "(fun y : ℝ => Distribution.Presentation.dirac y)" : "(fun y : ℝ => y)"; }

    /* What is read: the numbers that have names at a place of the program, and
       the one that is kept there. This can be the one that is left of two
       others, until the program chooses it. */

    private static struct Kept {
        string[] names;
        string number;       // one of these, or a constant
        string drawn;        // It is the one that is left of `number` and this one.
        string value() const { return drawn.length ? "(@rank@ " ~ number ~ " " ~ drawn ~ ")" : number; }
        /// The same with one more name.
        Kept named(string x, bool draw) { return draw ? Kept(names ~ x,number,x) : Kept(names ~ x,x); }
        string fresh(string x) const {
            foreach (c; text(names.length+1)) { auto i = 3*(c-'0'); x ~= "₀₁₂₃₄₅₆₇₈₉"[i .. i+3]; }
            return x;
        }
    }
    private static OpenValue[] numbers(ref OpenEvaluation e, Kept k) {
        OpenValue[] xs;
        foreach (x; k.names) xs ~= e.realVariable(x);
        return xs;
    }
    private static OpenValue number(ref OpenEvaluation e, string x) {
        auto y = OpenValue.number(Kind.real_,e.reals.read(x),"rfl");
        y.value = x;
        return y;
    }
    private OpenEvaluation evaluation(Kept k) {
        auto e = OpenEvaluation(a,b,new RealTerms,null);
        e.lengths = lengths;
        e.functions = true;
        e.variables = numbers(e,k);
        return e;
    }
    private Reading* reading(Kept k) {
        auto r = new Reading(a,b);
        r.withFunctions;
        r.withNumbers = true;
        r.valuedRules = rounds ~ "Valued.";
        r.beside = true;
        r.e.lengths = lengths;
        r.e.variables = numbers(r.e,k);
        return r;
    }

    /// There can be factors in front, and nothing beside the program.
    bool read(uint root) {
        if (!markers) for (;;) {
            auto n = node(root);
            string x;
            if (n.op == BoundOp.distributionScale) {
                Q q;
                x = weight(n.a,q);
                if (!x.length || q <= Q(0)) break;
                factors ~= q;
                fronts ~= "(" ~ ns ~ "Returns.scaled rfl " ~ x;
                root = n.b;
                continue;
            }
            if (n.op != BoundOp.distributionAdd) break;
            auto first = nothing(n.a);
            x = first.length ? first : nothing(n.b);
            if (!x.length) break;
            fronts ~= "(" ~ ns ~ "Returns." ~ (first.length ? "behind" : "before") ~ "_nothing rfl (fun T => " ~ x ~ ")";
            root = first.length ? n.b : n.a;
        }
        if (!parts(root)) return false;
        foreach_reverse (x; fronts) proof = x ~ "\n      " ~ proof ~ ")";
        return true;
    }
    Q[] factors;
    private string[] fronts;
    // A number that stands as a factor, and the proof for its value.
    private string weight(uint id, out Q q) {
        auto e = evaluation(Kept.init);
        auto x = e.term(id);
        if (x.kind != Kind.real_ || !x.plain || !x.form.number) return null;
        q = x.form.value;
        return e.shown(x,rationalForm(q));
    }
    private string nothing(uint id) {
        auto n = node(id);
        if (n.op == BoundOp.distributionZero) return ns ~ "nothing";
        if (n.op != BoundOp.distributionScale) return null;
        Q q;
        auto x = weight(n.a,q), y = x.length ? nothing(n.b) : null;
        return y.length ? "(" ~ ns ~ "nothing_scaled " ~ x ~ " " ~ y ~ ")" : null;
    }
    private bool parts(uint root) {
        auto n = node(root);
        if (n.op == BoundOp.apply) return readable(loop(root,Kept.init));
        if (!binds(n)) return false;
        // The first number is drawn, or it is a constant.
        Several d;
        if (draws(n.a,Kept.init,d)) {
            first = new Drawn;
            *first = d.parts[0];
            auto k = Kept.init.named("v₁",false);
            auto rest = follows(node(n.b).a,k);
            if (rest.length) return readable("(" ~ ns ~ "Returns.first" ~ way ~ " rfl " ~ drawing(d,"@first@") ~ "\n      fun v₁ => " ~ rest ~ ")");
        }
        foreach (x; constants(root)) {
            first = entry = null;
            decided = false;
            written = 0;
            start = x;
            if (readable(follows(root,Kept(null,x.value)))) return true;
        }
        return false;
    }
    private bool readable(string x) {
        proof = x.replace("@rank@","Distribution.Gaussian.Order.rank " ~ upper);
        return x.length != 0;
    }
    private string way() const { return markers ? "" : "_real"; }
    private bool binds(BoundNode n) { return n.op == BoundOp.distributionBind && node(n.b).op == BoundOp.lambda && real_(n.a); }
    // Numbers that the program returns somewhere.
    private OpenValue[] constants(uint root) {
        OpenValue[] all;
        bool[uint] seen;
        uint[] pending = [root];
        for (size_t i; i < pending.length && i < 256; ++i) {
            auto n = node(pending[i]);
            if (n.op == BoundOp.distributionDirac && node(n.a).op == BoundOp.scalar && b.type(b.at(n.a)) == b.scalarType(Sort.real_)) {
                auto x = evaluation(Kept.init).term(n.a);
                if (x.kind == Kind.real_ && x.plain && x.form.number && all.length < 2 && !all.any!(y => y.form.value == x.form.value)) { x.value = x.form.expression; all ~= x; }
            }
            if (n.op != BoundOp.scalar) foreach (c; [n.a,n.b,n.c]) if (c != uint.max && c !in seen) { seen[c] = true; pending ~= c; }
        }
        return all;
    }
    // The program behind a number.
    private string follows(uint id, Kept k) {
        auto n = node(id);
        if (n.op == BoundOp.apply) return k.drawn.length ? null : loop(id,k);
        if (!binds(n)) {
            // The end.
            auto x = written ? becomes(id,k,true) : null;
            if (!x.length) return null;
            count = Count.of(Q(written));
            return "(" ~ ns ~ "Returns.point (fun T total => " ~ x ~ "))";
        }
        if (k.names.length > 64) return null;
        auto y = k.fresh("v");
        if (k.drawn.length) {
            // The number that is kept from here on is chosen.
            auto x = becomes(n.a,k,false), rest = x.length ? follows(node(n.b).a,k.named(y,false)) : null;
            return rest.length ? "(" ~ ns ~ "Returns.passes" ~ way ~ " rfl (fun T total => " ~ x ~ ")\n      fun " ~ y ~ " => " ~ rest ~ ")" : null;
        }
        Several d;
        if (draws(n.a,k,d)) {
            if (!accept(d.parts[0])) return null;
            ++written;
            auto rest = follows(node(n.b).a,k.named(y,true));
            return rest.length ? "(" ~ ns ~ "Returns.draws" ~ way ~ " rfl " ~ drawing(d,"@entry@") ~ "\n      fun " ~ y ~ " => " ~ rest ~ ")" : null;
        }
        auto x = round(n.a,k);
        if (!x.length) return null;
        ++written;
        auto rest = follows(node(n.b).a,k.named(y,false));
        return rest.length ? "(" ~ ns ~ "Returns.next" ~ way ~ " rfl " ~ x ~ "\n      fun " ~ y ~ " => " ~ rest ~ ")" : null;
    }

    // The program draws a number and returns it.
    private bool draws(uint id, Kept k, out Several d) {
        d = Several(a,b,syntax);
        return d.read([b.scalarType(Sort.real_)],() => reading(k),(Reading* r, Several.End end) => r.run(id,Next((OpenValue z) {
            if (z.kind != Kind.real_ || !z.value.length) return Node.init;
            if (r.valued) return Node(".void","⟨_, next " ~ argument(z.value) ~ "⟩");
            return end(r,[z],(string v) => "(next " ~ v ~ ")");
        },() => "(fun y => ⟨_, next y⟩)",true))) && !d.parts[0].finite && !d.parts[0].program.parameters.length;
    }
    private static string drawing(ref Several d, string entry) {
        return "(show " ~ ns ~ "Draws _ (fun v : ℝ => some (.dirac v)) none " ~ entry ~ " from fun T f u tame next failed =>\n        " ~ d.proof ~ ")";
    }
    private enum kept = "(kept)"; // stands for a program that returns this number
    // A program without a draw that returns the number that is kept, for a test `T`.
    private string becomes(uint id, Kept k, bool last) {
        auto r = reading(k);
        auto marked = last && markers;
        auto x = r.run(id,Next((OpenValue z) {
            if (marked) {
                if (z.kind != Kind.law || !z.parts.length) return Node.init;
                z = z.parts[0];
            }
            if (z.kind != Kind.real_ || !z.plain) return Node.init;
            if (r.valued) return Node(".void","(total " ~ (last ? "rfl " : "") ~ argument(z.value) ~ ")");
            auto s = number(r.e,k.number), same = !k.drawn.length ? z.form.poly.key == s.form.poly.key ? r.e.reals.equal(z.form,s.form) : null : leaves(r,s,number(r.e,k.drawn),z);
            return same.length ? Node(kept,"(congrArg " ~ (marked ? "(fun y => T (Distribution.Presentation.dirac y))" : "T") ~ " " ~ same ~ ")") : Node.init;
        },() => marked ? null : last ? "(total rfl)" : "total",true));
        // It is returned in all cases, and nothing is lost.
        return x.term == kept ? x.proof : null;
    }

    /* A round: a number is drawn, and it or the one before is left. */

    private bool accept(ref Drawn d) {
        if (d.finite || d.program.parameters.length) return fail("the program of a round");
        if (entry !is null) return d.program.term == entry.program.term || fail("another program");
        entry = new Drawn;
        *entry = d;
        return true;
    }
    private string round(uint id, Kept k) {
        auto d = Several(a,b,syntax);
        if (!d.read([b.scalarType(Sort.real_)],() => reading(k),(Reading* r, Several.End end) => r.run(id,Next((OpenValue z) {
            if (z.kind != Kind.real_ || !z.value.length) return Node.init;
            if (r.valued) return Node(".void","(total rfl " ~ argument(z.value) ~ ")");
            OpenValue v;
            string same;
            if (!left(r,number(r.e,k.number),z,v,same)) return Node.init;
            return end(r,[v],(string x) => "(" ~ ns ~ "arrives " ~ same ~ " (next " ~ x ~ "))");
        },() => "(total rfl)",true))) || !accept(d.parts[0])) { fail("a round"); return null; }
        return "(show " ~ ns ~ "Returns _ (@rank@ " ~ k.number ~ ") none @entry@ from fun T f u tame total next failed =>\n        " ~ d.proof ~ ")";
    }
    // The number that is drawn, if `z` is the one that is left of it and `s`, with the proof for this.
    private bool left(Reading* r, OpenValue s, OpenValue z, out OpenValue v, out string proof) {
        v = z;
        if (z.form.poly.key == s.form.poly.key) {
            RealForm x;
            if (!compared(r,s,x)) return false;
            v = OpenValue.number(Kind.real_,x,"rfl");
            v.value = "(" ~ x.expression ~ " : ℝ)";
        }
        proof = leaves(r,s,v,z);
        return proof.length != 0;
    }
    // The proof that `z` is the one that is left of `s` and `v`.
    private string leaves(Reading* r, OpenValue s, OpenValue v, OpenValue z) {
        auto stays = z.form.poly.key == s.form.poly.key;
        if (!stays && z.form.poly.key != v.form.poly.key) return null;
        // Whether the one that is left is the largest one.
        foreach (above; [true,false]) {
            if (decided && above != top) continue;
            auto p = above == stays ? atMost(r,v.form,s.form) : atMost(r,s.form,v.form);
            if (!p.length) continue;
            decided = true;
            top = above;
            return "(" ~ ns ~ (stays ? "stays_" : "taken_") ~ (above ? "above " : "below ") ~ p ~ ")";
        }
        return null;
    }
    // What the number `s` was compared with.
    private static bool compared(Reading* r, OpenValue s, out RealForm x) {
        auto parts = s.form.poly.parts;
        foreach_reverse (g; r.e.given) {
            auto c = Data.read(g.condition);
            if (c.head != ".le" && c.head != ".lt") continue;
            Polynomial[2] side = [c.args[0].polynomial,c.args[1].polynomial];
            if (!side[0].known || !side[1].known) continue;
            foreach (i; 0 .. 2) if (side[i].key == s.form.poly.key && side[1-i].key != s.form.poly.key) {
                x = r.e.reals.summed(side[1-i]);
                return true;
            }
            if (s.form.number) continue;
            auto gap = side[1].plus(side[0],Q(-1)), place = parts[0].monomial[0].variable;
            Q slope;
            Polynomial rest;
            rest.known = true;
            foreach (p; gap.parts) {
                if (p.monomial.length == 1 && p.monomial[0].variable == place && p.monomial[0].exponent == 1) slope = p.factor;
                else rest.parts ~= p;
            }
            if (slope.zero || rest.reads(place/2) || !rest.parts.length) continue;
            x = r.e.reals.summed(rest.scaled(-slope.inverse));
            return true;
        }
        return false;
    }
    private static string atMost(Reading* r, RealForm x, RealForm y) {
        foreach (op; [".le",".lt"]) {
            bool holds;
            string proof;
            if (r.e.assumed("(" ~ op ~ " " ~ x.term ~ " " ~ y.term ~ ")",holds,proof) && holds) return "(" ~ ns ~ (op == ".le" ? "at_most " : "below ") ~ proof ~ ")";
        }
        return null;
    }

    /* A loop, whose state is the number of a round and the number that is kept. */

    private static struct Loop {
        uint input, inside;
        bool kernel, counted;
        Countdown down;       // if it is asked for a number of rounds
        TypeId type;          // of the state
        bool whole;           // The number of the round is an integer.
        bool rising;          // It goes up from zero, or down to it.
        uint[2] parts;        // of the first state
        Term count;
        string N;
    }
    private uint[2] components(uint id) {
        auto p = node(id), q = node(p.b);
        if (p.op != BoundOp.pair || q.op != BoundOp.vectorCons || node(q.b).op != BoundOp.vectorNil) return [uint.max,uint.max];
        return [p.a,q.a];
    }
    private string loop(uint id, Kept k) {
        Loop l;
        auto app = node(id), f = app.op == BoundOp.apply ? node(app.a) : BoundNode.init;
        l.input = app.b;
        if (f.op == BoundOp.apply) {
            l.down = Countdown(b);
            if (!l.down.open(app.a) || l.down.points) return null;
            l.counted = true;
            l.inside = l.down.inside;
        } else {
            l.kernel = f.op == BoundOp.distributionKernel;
            if (!l.kernel && f.op != BoundOp.fixed) return null;
            auto g = node(f.a), s = !l.kernel ? g : g.op == BoundOp.lambda ? node(g.a) : BoundNode.init;
            if (s.op != BoundOp.lambda) return null;
            l.inside = s.a;
        }
        l.type = b.type(b.at(l.input));
        auto t = b.typePool.view(l.type);
        if (t.kind != TypeKind.tuple || t.fields.length != 2 || t.fields[1] != b.scalarType(Sort.real_)) return null;
        l.whole = t.fields[0] == b.scalarType(Sort.integer);
        if (!l.whole && t.fields[0] != b.scalarType(Sort.natural)) return null;
        l.parts = components(l.input);
        if (l.parts[0] == uint.max) return null;
        // The number that is kept at first.
        auto e = evaluation(k);
        auto s = e.term(l.parts[1]);
        if (s.kind != Kind.real_ || !s.plain) return null;
        if (k.number.length ? s.form.poly.key != number(e,k.number).form.poly.key : !s.form.number) { fail("the first number of a loop"); return null; }
        if (!k.number.length) {
            start = s;
            start.value = k.number = s.form.expression;
        }
        // The number of rounds.
        Term size;
        Number number;
        if (!e.closedTerm(l.parts[0],size)) return null;
        l.rising = b.literalNumber(size,number) && number.re.zero;
        foreach (x; l.rising ? bounds(a,b,l.inside) : [size]) {
            l.count = x;
            auto p = repeated(l,k);
            if (p.length) return p;
        }
        return null;
    }

    private enum At { first, next, previous, last }
    private static OpenValue number(ref OpenEvaluation e, ref Loop l, At at) {
        // The rounds that are left.
        OpenValue x;
        final switch (at) {
            case At.last:
                x = OpenValue.number(Kind.exact,RealForm.numeral("0",".zero",Q(0)),null);
                x.value = "0";
                x.reading = "Nat.cast_zero";
                break;
            case At.previous, At.next:
                x = e.exactVariable("j",Sort.natural);
                if (at == At.previous) break;
                x.form = e.reals.added(x.form,rationalForm(Q(1)));
                x.value = "(j + 1)";
                x.reading = "(Nat.cast_succ j)";
                break;
            case At.first: x = e.exactly(l.count); break;
        }
        if (l.rising) {
            auto n = e.exactly(l.count);
            auto form = e.reals.subtracted(n.form,x.form);
            if (l.whole) {
                x.reading = "((Int.cast_sub _ _).trans (congrArg₂ (fun p q : ℝ => p - q) ((Int.cast_natCast _).trans " ~ n.reading ~ ") ((Int.cast_natCast _).trans " ~ x.reading ~ ")))";
                x.value = "(((" ~ l.N ~ " : ℕ) : ℤ) - ((" ~ x.value ~ " : ℕ) : ℤ))";
            } else {
                auto least = at == At.first ? "le_rfl" : at == At.next ? "hj" : at == At.previous ? "(Nat.le_of_lt hj)" : "(Nat.zero_le _)";
                x.reading = "((Nat.cast_sub " ~ least ~ ").trans (congrArg₂ (fun p q : ℝ => p - q) " ~ n.reading ~ " " ~ x.reading ~ "))";
                x.value = "(" ~ argument(l.N) ~ " - " ~ argument(x.value) ~ ")";
            }
            x.form = form;
        } else if (l.whole) {
            x.value = "((" ~ x.value ~ " : ℕ) : ℤ)";
            x.reading = "((Int.cast_natCast _).trans " ~ x.reading ~ ")";
        }
        return x;
    }
    private static OpenValue state(OpenValue rank, OpenValue y) { return OpenValue.tuple(rank,OpenValue.list([y])); }
    private void enter(ref OpenEvaluation e, ref Loop l, At at, out OpenValue y) {
        y = e.realVariable("y");
        e.variables ~= [OpenEvaluation.functionVariable("g")] ~ (l.counted ? [Countdown.below(e)] : null) ~ OpenEvaluation.bound(state(number(e,l,at),y));
    }
    // The function that is called, or the number for which it is asked.
    private bool itself(Reading* r, ref Loop l, uint f, out string index) {
        if (l.counted) {
            auto k = node(f);
            if (k.op != BoundOp.apply) return false;
            index = Countdown.lower(r.e,k.b);
            f = k.a;
            if (!index.length) return false;
        }
        auto g = r.e.term(f);
        return g.kind == Kind.function_ && g.value == "g";
    }
    private Node called(Reading* r, ref Loop l, OpenValue y, uint id, Next next, Several.End end) {
        auto n = node(id);
        string index;
        if (!next.last || !itself(r,l,n.a,index)) return Node.init;
        auto parts = components(n.b);
        if (parts[0] == uint.max) return Node.init;
        auto rank = r.e.evaluates(parts[0],number(r.e,l,At.previous));
        if (!rank.length) { fail("the number of the next round"); return Node.init; }
        OpenValue z, v;
        Data c;
        if (!r.value(parts[1],z,c)) return Node.init;
        if (c.known) return r.either(c,() => called(r,l,y,id,next,end));
        if (z.kind != Kind.real_ || !z.value.length) return Node.init;
        string state(string number) { return "(Known.pair " ~ rank ~ " (Known.cons " ~ number ~ " Known.nil))"; }
        if (r.valued) return Node(".void","(" ~ ns ~ (l.counted ? "valued_recall " ~ index : "valued_call") ~ " " ~ state(z.proof) ~ " (next " ~ argument(z.value) ~ "))");
        string same;
        if (!left(r,y,z,v,same)) { fail("the next number"); return Node.init; }
        auto way = l.counted ? ns ~ "recalls " ~ index : rounds ~ "called";
        return end(r,[v],(string x) => "(" ~ way ~ " " ~ state("(" ~ z.proof ~ ".trans (congrArg some " ~ same ~ "))") ~ " (next _))");
    }
    private string repeated(ref Loop l, Kept k) {
        string shown;
        if (!lengthNames(a,l.count,*syntax,lengths,shown,l.N)) return null;
        auto size = evaluation(k).exactly(l.count);
        if (!size.known) return null;
        l.N = size.value;
        // The first state.
        auto e = evaluation(k);
        auto starts = e.evaluates(l.input,state(number(e,l,At.first),number(e,k.number)));
        if (!starts.length) { fail("the first state"); return null; }
        // The end.
        auto r = reading(k);
        OpenValue y, x;
        Data c;
        enter(r.e,l,At.last,y);
        if (!r.value(l.inside,x,c) || c.known || x.kind != Kind.law || !x.parts.length) { fail("the end of a loop"); return null; }
        auto z = x.parts[0];
        if (markers) {
            if (z.kind != Kind.law || !z.parts.length) return null;
            z = z.parts[0];
        }
        if (z.kind != Kind.real_ || z.form.expression != "y") { fail("another result of a loop"); return null; }
        // A round.
        auto d = Several(a,b,syntax);
        Several.End ended;
        OpenValue now;
        if (!d.read([b.scalarType(Sort.real_)],() {
            auto r = reading(k);
            enter(r.e,l,At.next,now);
            r.call = (uint id, Next next) => called(r,l,now,id,next,ended);
            return r;
        },(Reading* r, Several.End end) {
            ended = end;
            return r.run(l.inside,Next((OpenValue x) => markers && x.kind == Kind.law && !x.parts.length ? Node(Drawn.failed,"(failed _ rfl)",[Drawn.lost]) : Node.init,() => markers ? null : "(total rfl)",true));
        }) || !accept(d.parts[0])) { fail("a round of a loop"); return null; }
        auto calls = l.counted ? "-" : keeps(b,l.inside,1);
        if (!calls.length) return null;
        count = b.literalNumber(l.count,size_) ? Count.of(size_.re) : Count.of(shown,l.N);
        if (count.zero) return null;
        count = written ? count.plus(written) : count;
        auto q = evaluation(k);
        q.variables = null;
        auto sigma = "(fun (j : ℕ) (y : ℝ) => " ~ state(number(q,l,At.previous),q.realVariable("y")).value ~ ")", states = "(A := " ~ b.leanType(l.type) ~ ") (σ := " ~ sigma ~ ")";
        auto folds = "⟨fun m g y => " ~ x.proof ~ ",\n      fun j hj m g y T f u tame total next failed =>\n        " ~ d.proof ~ "⟩";
        if (!l.counted) return "(" ~ ns ~ "Folds.loop " ~ states ~ " " ~ (l.kernel ? "(.inl rfl)" : "(.inr rfl)") ~ " rfl " ~ starts ~ "\n      " ~ folds ~ "\n      " ~ calls ~ ")";
        auto enough = l.down.read(() => evaluation(k)) ? l.down.enough(() => evaluation(k),(ref OpenEvaluation e) => e.exactly(l.count)) : null;
        if (!enough.length) { fail("the recursion"); return null; }
        return "(" ~ ns ~ "Folds.counted " ~ states ~ " rfl rfl " ~ l.down.started ~ " " ~ enough ~ "\n      " ~ l.down.steps ~ "\n      " ~ starts ~ "\n      " ~ folds ~ ")";
    }
    private Number size_;
}

/// The report on such a program.
package Report extremeReport(Arena a, FunctionResult result, bool markers, bool normalize, FunctionSyntax* syntax, bool mean = false) {
    auto b = result.bindings;
    if (syntax is null || b is null || result.exhausted || result.lowered || result.scalarOnly || !b.integrateContinuous() ||
        outcomeType(result,markers) != b.scalarType(Sort.real_)) return Report.init;
    auto e = new Extremes(a,b,syntax,markers);
    if (!e.read(result.reduction.output.id)) return Report.init;
    Profile p, q;
    if (!Profile.of(e.entry.program,p) || e.first !is null && !Profile.of(e.first.program,q)) { fail("no density"); return Report.init; }
    auto top = e.top, from = e.first is null, other = !from && !p.same(q);
    auto above = top ? "true" : "false", ranked = p.ranked(above);
    // A constant is left if a number is drawn, and never comes back, or it can be the one that is left at the end.
    auto s = from ? e.start.form.value : Q(0);
    auto partly = from && !(p.box && (top ? s <= p.lo : s >= p.hi) && e.count.number);
    // How many numbers are drawn, and how many of them there are besides the one that is left.
    auto all = from ? e.count : e.count.plus(1), rest = all.plus(-1);
    if (other && (!rest.number || p.box && q.box || !rest.one && (p.box || q.box))) { fail("other densities"); return Report.init; }
    auto mass = Q(1);
    foreach (x; e.factors) mass = mass*x;
    if (!normalize && e.factors.length) return Report.init;

    Report r;
    auto terms = r.terms = new ObservedTerms;
    auto single = from || e.first.program.term == e.entry.program.term;
    string code(ref Drawn d, string mark, Profile p) {
        return d.defined(mark,false,d.program.term)[1] ~ "theorem entry" ~ mark ~ "_number (ξ : Env) : " ~ ns ~ "Number (entry" ~ mark ~ " ξ) " ~ p.lean ~ ".pdf :=\n  " ~ ns ~ "number_drawn " ~ p.ranked(above) ~ ".weighed " ~ p.proof ~ "\n";
    }
    terms.definitions = single ? code(*e.entry,"",p) : code(*e.first,"₁",q) ~ code(*e.entry,"₂",p);
    auto entry = single ? "(entry ξ)" : "(entry₂ ξ)", known = single ? "(entry_number ξ)" : "(entry₂_number ξ)", start = from ? argument(e.start.value) : null;
    auto first = from ? "(" ~ source ~ "point " ~ start ~ ")" : single ? entry : "(entry₁ ξ)", rounds = argument(e.count.N);
    auto fold = "(" ~ source ~ "fold " ~ first ~ " " ~ rounds ~ " " ~ entry ~ " " ~ e.rank ~ ")";
    // That the constant is on this side of the numbers that are drawn.
    string side(string rule, bool first, Q end) {
        auto x = e.start.form, y = rationalForm(end);
        return "(" ~ ns ~ rule ~ (top ? "above " : "below ") ~ RealTerms.init.ordered(first ? x : y,first ? y : x,false) ~ ")";
    }
    string pdf, found, weighed, total, share;
    if (partly) {
        pdf = "(" ~ ns ~ "behind " ~ above ~ " " ~ start ~ " " ~ p.lean ~ " " ~ rounds ~ ")";
        share = "(Distribution.Selector.fraction " ~ above ~ " " ~ p.lean ~ " " ~ start ~ " ^ " ~ rounds ~ ")";
        found = ns ~ "Number.extreme_with " ~ ranked ~ " " ~ start ~ " " ~ known ~ " " ~ rounds;
        weighed = "(" ~ ns ~ "behind_weighed " ~ ranked ~ " " ~ start ~ " " ~ rounds ~ ")";
        total = "(" ~ ns ~ "behind_total " ~ ranked ~ " " ~ start ~ " " ~ rounds ~ ")";
    } else if (other) {
        auto last = argument(rest.plus(-1).N), ranks = ranked ~ " " ~ q.ranked(above);
        pdf = "(" ~ ns ~ "mixed " ~ above ~ " " ~ q.lean ~ " " ~ p.lean ~ " " ~ last ~ ")";
        found = ns ~ "Number.extreme_of " ~ ranked ~ " " ~ known ~ " " ~ q.ranked(above) ~ " (entry₁_number ξ)";
        weighed = "(" ~ ns ~ "mixed_weighed " ~ ranks ~ " " ~ last ~ ")";
        total = "(" ~ ns ~ "mixed_total " ~ ranks ~ " " ~ last ~ ")";
    } else {
        auto N = argument((from ? rest : e.count).N);
        pdf = "(Distribution.OrderFold.pdf " ~ above ~ " " ~ p.lean ~ " " ~ N ~ ")";
        found = from ? ns ~ "Number.extreme_from " ~ ranked ~ " " ~ known ~ " " ~ side("box_from_",top,top ? p.lo : p.hi) :
            ns ~ "Number.extreme " ~ ranked ~ " " ~ known ~ " " ~ (single ? known : "(entry₁_number ξ)");
        weighed = "(" ~ ns ~ "extreme_weighed " ~ ranked ~ " " ~ N ~ ")";
        total = "(Distribution.OrderFold.total " ~ ranked ~ ".toFamily " ~ N ~ ")";
    }
    auto claim = partly ? "Partly " ~ fold ~ " " ~ share ~ " " ~ start ~ " " ~ pdf : "Number " ~ fold ~ " " ~ pdf, law = partly ? "Partly" : "Number";
    terms.definitions ~= "theorem extreme_number (ξ : Env) : " ~ ns ~ claim ~ " :=\n  " ~ found ~ "\n#qsym_check_axioms extreme_number\n";
    // With the factors in front of the program.
    string scaled(string rule, string x) {
        foreach_reverse (y; e.factors) x = "(" ~ source ~ rule ~ RealTerms.init.positive(rationalForm(y)) ~ " " ~ x ~ ")";
        return x;
    }
    auto whole = fold;
    foreach_reverse (y; e.factors) whole = "(" ~ source ~ "scaled " ~ rationalForm(y).expression ~ " " ~ whole ~ ")";
    terms.claim = ns ~ "Returns @answer@ " ~ e.returned ~ " " ~ e.failure ~ " " ~ whole;
    terms.evaluation = e.proof.replace("@first@",first).replace("@entry@",entry);
    enum evaluated = " (evaluated γ ξ ρ) ";
    auto marked = markers ? "marked_" : "";
    terms.law = "(" ~ ns ~ "Returns." ~ marked ~ "image" ~ (normalize ? "_normalized" : "") ~ " measurable_id" ~ evaluated ~ scaled("Law.scaled ","(" ~ ns ~ law ~ ".law (extreme_number ξ) " ~ weighed ~ " " ~ total ~ ")") ~ " " ~ ns ~ "Spelled.same)";

    // How the density is shown.
    enum x = "@axis@";
    string chance(Profile p) { return p.box ? p.line(top) : p.bellChance(top); }
    string powered(Count k, string x) { return k.zero ? "" : k.power(x); }
    string shown;
    if (other) {
        // One of them is left, and the others are not.
        string component(Profile u, Profile v, string scale, string power) {
            if (u.box) {
                auto height = (u.hi-u.lo).inverse;
                return u.support ~ (height.one ? "" : text("·(",height,")")) ~ "·" ~ power;
            }
            if (!v.box) return density(u.mean,u.variance,x,scale,power);
            auto d = density(u.mean,u.variance,x,scale);
            string guard = top ? text(v.lo,"≤",x) : text(x,"≤",v.hi), inside = top ? text(x,"≤",v.hi) : text(v.lo,"≤",x), outside = top ? text(v.hi,"<",x) : text(x,"<",v.lo);
            return "[" ~ guard ~ "]·(([" ~ inside ~ "]·" ~ power ~ "+[" ~ outside ~ "])·" ~ d[1 .. $-1] ~ ")";
        }
        auto less = powered(rest.plus(-1),chance(p));
        auto l = component(q,p,"",rest.power(chance(p))), m = component(p,q,rest.one ? "" : rest.factor,less ~ (less.length ? "·" : "") ~ chance(q));
        if (!q.box && p.box) { auto y = l; l = m; m = y; }
        shown = "(" ~ l ~ "+" ~ m ~ ")";
    } else if (p.box) {
        auto line = p.line(top), width = p.hi-p.lo, inside = partly && (top ? s > p.lo : s < p.hi);
        if (!rest.one && line[0] == '-') line = "(" ~ line ~ ")";
        auto scale = all.number ? (all.value/width).toString : width.one ? all.factor : all.factor ~ (width.integral ? text("/",width) : text("·",width.inverse));
        auto support = !inside ? p.support : top ? text("[",s,"<",x,"∧",x,"≤",p.hi,"]") : text("[",p.lo,"≤",x,"∧",x,"<",s,"]"), power = powered(rest,line);
        shown = !power.length && scale == "1" ? support : "(" ~ support ~ "·(" ~ (!power.length ? scale : (scale == "1" ? "" : scale ~ "·") ~ power) ~ "))";
    } else {
        shown = density(p.mean,p.variance,x,all.one ? "" : all.factor,powered(rest,chance(p)));
        if (partly) shown = text("([",top ? text(s,"<",x) : text(x,"<",s),"]·",shown[1 .. $]);
    }
    // The probability of the constant.
    string constant;
    auto beyond = partly && p.box && (top ? s >= p.hi : s <= p.lo), t = Q(0);
    if (partly) {
        if (p.box) t = beyond ? Q(1) : (top ? s <= p.lo : s >= p.hi) ? Q(0) : (top ? s-p.lo : p.hi-s)/(p.hi-p.lo);
        else if (s == p.mean) t = Q(1)/Q(2);
        if (t.zero && p.box) constant = "[" ~ e.count.n ~ "=0]·";
        else if (!t.one) constant = raised(!t.zero ? t.toString : chanceAt(s,p,top),t,e.count) ~ "·";
        constant ~= text("δ(",s,")[@axis@]");
    }
    auto literal = partly ? "(some (" ~ ns ~ "partly " ~ share ~ " " ~ start ~ " " ~ pdf ~ "))" : "Distribution.Convolution.law " ~ pdf;
    r.law = Collected(beyond ? constant : shown ~ "·λ[@axis@]" ~ (partly ? "+" ~ constant : ""),"ℝ",literal,mass.toString,null,null,"0",mass.toString);
    if (!partly) r.law.density = shown;
    r.relation = (markers ? "Marked" : "") ~ (normalize ? "BoundedNormalized" : "BoundedEq");
    r.indexed = r.symbolicLaw = true;
    r.scalarParameters = e.lengths;
    if (!mean || other || partly && !p.box) return r;

    // The mean.
    string value, average, lemma;
    if (p.box) {
        auto gap = p.hi-p.lo, end = top ? p.hi : p.lo, sign = top ? "-" : "+";
        auto parts = text("(",p.hi,") - (",p.lo,")"), others = argument(rest.N);
        Q m;
        bool exact = all.number && (!partly || all.value <= Q(16)), outside = partly && !beyond && (top ? s < p.lo : s > p.hi);
        if (beyond) {
            exact = false;
            lemma = "mean_beyond " ~ ranked ~ " " ~ side("box_beyond_",!top,end) ~ " " ~ rounds;
            average = "(" ~ start ~ ")";
        } else if (outside) {
            exact = false;
            lemma = "mean_outside " ~ ranked ~ " " ~ side("box_from_",top,top ? p.lo : p.hi) ~ " (" ~ ns ~ "box_mean_" ~ (top ? "above " : "below ") ~ p.proper ~ ") " ~ rounds;
            average = text("(if ",e.count.N," = 0 then ",start," else ((",end,") ",sign," (",parts,") / (((",e.count.N," - 1 : ℕ) : ℝ) + 2)))");
        } else if (partly) {
            lemma = "box_mean_with_" ~ (top ? "above " : "below ") ~ p.proper ~ " " ~ RealTerms.init.ordered(rationalForm(p.lo),e.start.form,false) ~ " " ~ RealTerms.init.ordered(e.start.form,rationalForm(p.hi),false) ~ " " ~ rounds;
            average = text("((",end,") ",sign," (",parts,") / (((",e.count.N," : ℕ) : ℝ) + 1) * (1 - ((",top ? text(start," - (",p.lo,")") : text("(",p.hi,") - ",start),") / (",parts,")) ^ ",all.number ? all.plus(1).N : "(" ~ e.count.N ~ " + 1)","))");
            if (exact) {
                auto power = t;
                foreach (_; 0 .. all.value.integer) power = power*t;
                m = gap/(all.value+Q(1))*(Q(1)-power);
            }
        } else {
            auto N = from ? others : rounds;
            lemma = "box_mean_" ~ (top ? "above " : "below ") ~ p.proper ~ " " ~ N;
            average = text("((",end,") ",sign," (",parts,") / (((",N," : ℕ) : ℝ) + 2))");
            m = all.number ? gap/(all.value+Q(1)) : Q(0);
        }
        lemma = ns ~ lemma;
        if (exact) {
            m = top ? end-m : end+m;
            RealTerms reals;
            auto l = reals.read(average);
            average = "(" ~ m.toString ~ ")";
            lemma = "(" ~ lemma ~ ").trans " ~ reals.equal(l,rationalForm(m));
            value = m.toString;
        } else if (beyond) value = s.toString;
        else {
            value = (!top && end.zero ? "" : end.toString ~ sign) ~ (gap.integral ? gap.toString : "(" ~ gap.toString ~ ")") ~ "/" ~ all.plus(1).factor;
            if (partly && !t.zero) value ~= "·(1-" ~ all.plus(1).power("(" ~ t.toString ~ ")") ~ ")";
            if (outside) value = (s.zero ? "" : "[" ~ e.count.n ~ "=0]·" ~ (s < Q(0) ? "(" ~ s.toString ~ ")" : s.toString) ~ "+") ~ "[0<" ~ e.count.n ~ "]·(" ~ value ~ ")";
        }
    } else if (rest.number && (rest.one || rest.value == Q(2))) {
        auto three = !rest.one;
        lemma = ns ~ (three ? "triple" : "pair") ~ "_mean_" ~ (top ? "above " : "below ") ~ p.proper;
        average = text("((",p.mean,") ",top ? "+" : "-",three ? " 3 / 2 * " : " ","Real.sqrt ((",p.variance,") / Real.pi))");
        value = (p.mean.zero ? (top ? "" : "-") : p.mean.toString ~ (top ? "+" : "-")) ~ (three ? "3/2·" : "") ~ "sqrt(" ~ (p.variance.one ? "" : p.variance.toString ~ "·") ~ "π⁻¹)";
    } else return r;
    r.law.score = "fun x => (x : ℝ)";
    r.law.mean = value;
    r.leanMean = average;
    terms.meanClaim = "Distribution." ~ (normalize ? "ConditionalMean " : "RawIntegral ") ~ (markers ? "(Distribution.bindValue @d@ (some some))" : "@d@") ~ " (fun x => (x : ℝ)) (@mean@)";
    terms.mean = "(" ~ ns ~ "Returns." ~ marked ~ (normalize ? "mean" : "raw") ~ evaluated ~ "_ " ~ scaled("Mean.scaled ","(" ~ ns ~ law ~ ".mean (extreme_number ξ) " ~ total ~ " (" ~ lemma ~ "))") ~ ")";
    return r;
}
// The number `t`, or another one if that is zero, to the power of a number of rounds.
private string raised(string x, Q t, Count k) {
    if (!t.zero && k.number && k.value <= Q(16)) {
        auto y = Q(1);
        foreach (_; 0 .. k.value.integer) y = y*t;
        return y.toString;
    }
    return k.power("(" ~ x ~ ")");
}
// The probability that a number with a normal law is below `s`, or above it.
private string chanceAt(Q s, Profile p, bool upper) {
    import qsym.ir : Builtin, Session;
    import qsym.simplify : simplify;
    import qsym.text : Syntax;
    auto session = Session.open(), a = session.arena;
    auto z = a.mul(a.real_(upper ? s-p.mean : p.mean-s),a.call(Builtin.sqrtR,[a.real_((Q(2)*p.variance).inverse)]));
    auto x = simplify(a,a.add(a.mul(a.real_(Q(1)/Q(2)),a.call(Builtin.erfR,[z])),a.real_(Q(1)/Q(2))));
    return Syntax(null).format(a,x.output);
}

@system unittest {
    import core.exception : AssertError;
    import qsym.ir : Session;
    import std.string : replace;
    auto session = Session.open(), a = session.arena;
    void check(string term, string shown, string mean, bool markers = false, bool normalize = true, size_t line = __LINE__) {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        syntax.declare("n:ℕ");
        auto result = syntax.run(a,term), loop = result;
        // As it is before it becomes a law of paths.
        if (result.bindings.beforePaths(loop.reduction)) result = loop;
        auto r = extremeReport(a,result,markers,normalize,&syntax,true);
        if (r.measure("x") != shown || r.law.mean != mean) throw new AssertError(r.measure("x") ~ " with mean " ~ r.law.mean,__FILE__,line);
    }
    enum unit = "weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD())", wide = "weightD(λ(t:ℝ).[(-3)≤t∧t≤5]/8,lebesgueD())";
    string normal(string m, string v) { return "weightD(λ(t:ℝ).exp(-(t-" ~ m ~ ")^2/(2*" ~ v ~ "))/sqrt(2*π*" ~ v ~ "),lebesgueD())"; }
    enum larger = "if x<y then y else x", smaller = "if x<y then x else y";
    // The count of the rounds goes down to zero, or up.
    string down(string draw, string rule, string start, string n) {
        return "(μ₀(k:ℕ×ℝ→Distribution(ℝ)).λ(s:ℕ×ℝ).if get(s,0)=0 then δ(get(s,1)) else bindD(" ~ draw ~ ",λ(y:ℝ).k((get(s,0) sub 1," ~ rule.replace("x","get(s,1)") ~ "))))((" ~ n ~ "," ~ start ~ "))";
    }
    string up(string draw, string rule, string start, string n) {
        return "(μ₀(k:ℤ×ℝ→Distribution(ℝ)).λ(s:ℤ×ℝ).if get(s,0)<" ~ n ~ " then bindD(" ~ draw ~ ",λ(y:ℝ).k((get(s,0)+1," ~ rule.replace("x","get(s,1)") ~ "))) else δ(get(s,1)))(((0:ℤ)," ~ start ~ "))";
    }
    string drawn(string draw, string loop) { return "bindD(" ~ draw ~ ",λ(z:ℝ)." ~ loop ~ ")"; }
    foreach (loop; [&down,&up]) {
        check(drawn(wide,loop(wide,larger,"z","37")),"([-3≤x∧x≤5]·(19/4·(x·(1/8)+3/8)^37))·λ[x]","187/39");
        check(drawn(wide,loop(wide,larger,"z","n")),"([-3≤x∧x≤5]·((n+1)/8·(x·(1/8)+3/8)^n))·λ[x]","5-8/(n+2)");
        check(drawn(unit,loop(unit,smaller,"z","n")),"([0≤x∧x≤1]·((n+1)·(-x+1)^n))·λ[x]","1/(n+2)");
        check(loop(unit,smaller,"1","11"),"([0≤x∧x≤1]·(11·(-x+1)^10))·λ[x]","1/12");
        check(loop(unit,larger,"0","n"),"([0≤x∧x≤1]·(n·x^(n-1)))·λ[x]+[n=0]·δ(0)[x]","1-1/(n+1)");
        check(loop(unit,larger,"1/2","3"),"([1/2<x∧x≤1]·(3·x^2))·λ[x]+1/8·δ(1/2)[x]","49/64");
        check(loop(wide,smaller,"1","n"),"([-3≤x∧x<1]·(n/8·(-x·(1/8)+5/8)^(n-1)))·λ[x]+(1/2)^n·δ(1)[x]","-3+8/(n+1)·(1-(1/2)^(n+1))");
        check(loop(unit,larger,"(-1)","n"),"([0≤x∧x≤1]·(n·x^(n-1)))·λ[x]+[n=0]·δ(-1)[x]","[n=0]·(-1)+[0<n]·(1-1/(n+1))");
        check(loop(unit,larger,"1","11"),"δ(1)[x]","1");
        check(loop(normal("0","1"),larger,"0","n"),"([0<x]·n·sqrt(2·π)⁻¹·(1/2·erf(x·(1/2)·sqrt(2))+1/2)^(n-1)·exp(-1/2·x^2))·λ[x]+(1/2)^n·δ(0)[x]","");
        check(drawn(normal("0","1"),loop(normal("0","1"),larger,"z","n")),"((n+1)·sqrt(2·π)⁻¹·(1/2·erf(x·(1/2)·sqrt(2))+1/2)^n·exp(-1/2·x^2))·λ[x]","");
    }
    // Rounds that are written out, also from a constant and with factors in front.
    string written(string draw, string rule, string start, size_t n) {
        auto x = "δ(m)";
        foreach_reverse (i; 0 .. n) x = "bindD(" ~ draw ~ ",λ(y:ℝ).bindD(" ~ rule.replace("then y","then δ(y)").replace("then x","then δ(x)").replace("else y","else δ(y)").replace("else x","else δ(x)").replace("x",i ? "m" : start) ~ ",λ(m:ℝ)." ~ x ~ "))";
        return x;
    }
    check(written(unit,larger,"(0:ℝ)",10),"([0≤x∧x≤1]·(10·x^9))·λ[x]","10/11");
    check(written(normal("0","1"),smaller,"(0:ℝ)",3),"([x<0]·3·sqrt(2·π)⁻¹·(-1/2·erf(x·(1/2)·sqrt(2))+1/2)^2·exp(-1/2·x^2))·λ[x]+1/8·δ(0)[x]","");
    check("addD(scaleD(1/2,zeroD(ℝ)),scaleD(1/2," ~ written(unit,larger,"(0:ℝ)",10) ~ "))","([0≤x∧x≤1]·(10·x^9))·λ[x]","10/11");
    // Something is lost, or both cases return the same number.
    foreach (rule; ["if x<y then δ(x) else zeroD(ℝ)","if x<y then zeroD(ℝ) else δ(x)","if x<y then δ(x) else scaleD(1/2,δ(y))","zeroD(ℝ)"]) {
        check(drawn(unit,drawn(unit,rule).replace("λ(z","λ(y")).replace("λ(z","λ(x"),"","");
        check("bindD(" ~ unit ~ ",λ(y:ℝ)." ~ rule.replace("(x)","((0:ℝ))").replace("x","0") ~ ")","","");
    }
    check("scaleD(1/3," ~ drawn(unit,down(unit,smaller,"z","n")) ~ ")","([0≤x∧x≤1]·((n+1)·(-x+1)^n))·λ[x]","1/(n+2)");
    check(drawn(normal("(-1)","2"),down(normal("(-1)","2"),larger,"z","40")),"(41·sqrt(4·π)⁻¹·(1/2·erf((x+1)·(1/4)·sqrt(4))+1/2)^40·exp(-1/4·(x+1)^2))·λ[x]","");
}
