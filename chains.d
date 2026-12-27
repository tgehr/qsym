/// Loops with finitely many states inside of a program, where the number of
/// rounds is written out. In every round something can be drawn and tested, and
/// this leads from one state to another one. A number that was drawn before can
/// be kept, if it is only compared: then there is a state for every side of what
/// it is compared with. The weights of the results are found one round after the
/// other, and the program goes on with each result. `Chains.lean` has the theorems.
module qsym.chains;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.cellproof : compact;
import qsym.cylinder : Next, Node, Reading;
import qsym.drawdata : Definitions;
import qsym.drawn : Drawn, Several;
import qsym.ir : Arena, Number, Rational, Sort, Term;
import qsym.loopbody : bounds, stays;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.realdata : Data;
import qsym.realterm : Closed, RealTerms, rationalForm;
import qsym.types : TypeId, TypeKind;
import std.algorithm : all, canFind, endsWith, startsWith;
import std.array : join, replace;
import std.bigint : BigInt;
import std.conv : text, to;

@safe:

private alias Q = Rational;
private alias Kind = OpenValue.Kind;
private alias argument = OpenEvaluation.argument;
private enum ns = "Distribution.Rows.", rounds = "Distribution.Rounds.";

private bool fail(string why) {
    debug(cells) { import std.stdio : stderr; () @trusted { stderr.writeln("chain: ",why); }(); }
    return false;
}

/// The loops of a program that is read.
package struct Loops {
    Reading* r;
    uint root; // the whole program
    /// What the certificate defines for them.
    Definitions definitions;
    private Chain*[] chains;
    private uint sources; // that have names

    /// What a loop stands for, with what follows it.
    Node run(uint id, Next next) {
        for (size_t i;; ++i) {
            auto c = new Chain(r.a,r.b,r.e.lengths);
            OpenValue x;
            Data condition;
            if (!c.open(id,r.e.variables) || !r.value(c.input,x,condition)) return Node.init;
            if (condition.known) return r.either(condition,() => run(id,next));
            auto ways = c.ways(x);
            if (i >= ways.length) return Node.init;
            c.way = ways[i];
            auto y = known(c,x);
            if (y is null) continue;
            auto n = y.within(r,definitions,c.input,next,() => run(id,next));
            // Lean knows the whole program by its name.
            if (n.known && id == root) n.proof = "(" ~ ns ~ "applied " ~ n.proof ~ ")";
            return n;
        }
    }
    // The chain from this state on, which can be known.
    private Chain* known(Chain* c, OpenValue x) {
        if (!c.starts(x)) return null;
        foreach (y; chains) if (y.key == c.key) return y.complete ? y : null;
        chains ~= c;
        if (!c.build || !c.define(definitions,sources)) return null;
        c.complete = true;
        return c;
    }
}

private struct Chain {
    Arena a;
    Bindings b;
    Term[] lengths;

    string key;          // what it depends on
    bool complete;
    uint input;          // the first state, as it is written

    /* How the loop is written. */

    private uint function_, inside;
    private bool kernel;
    private TypeId type, result;
    private TypeId[] fields;      // of the state
    private bool reals_() { return result == b.scalarType(Sort.real_); }
    private bool whole;           // The number of the round is an integer.
    private OpenValue[] outside;  // the variables around the loop

    /// The number of rounds. The loop goes down to zero, or up to `top`.
    static struct Way { uint n, top; bool rising; }
    Way way;

    private BoundNode node(uint i) { return i == uint.max ? BoundNode.init : b.node(b.at(i)); }

    bool open(uint id, OpenValue[] variables) {
        auto app = node(id), f = app.op == BoundOp.apply ? node(app.a) : BoundNode.init;
        function_ = app.a;
        input = app.b;
        kernel = f.op == BoundOp.distributionKernel;
        if (!kernel && f.op != BoundOp.fixed) return false;
        auto g = node(f.a), s = !kernel ? g : g.op == BoundOp.lambda ? node(g.a) : BoundNode.init;
        if (s.op != BoundOp.lambda) return false;
        inside = s.a;
        type = b.type(b.at(input));
        result = b.typePool.view(b.type(b.at(id))).fields[0];
        auto t = b.typePool.view(type);
        if (t.kind == TypeKind.tuple) fields = t.fields.dup;
        else if (t.kind == TypeKind.vector) foreach (_; 0 .. t.length) fields ~= t.fields[0];
        else fields = [type];
        if (!fields.length || fields.length > 16) return false;
        whole = fields[0] == b.scalarType(Sort.integer);
        if (!whole && fields[0] != b.scalarType(Sort.natural)) return false;
        // Only the values that are the same everywhere can be read.
        key = text(function_);
        foreach (i, x; variables) {
            OpenValue y;
            auto place = cast(uint)(variables.length-1-i);
            if (b.depends(b.at(function_),place)) {
                if (!settled(x,y)) return fail("a variable outside of the loop");
                key ~= ";" ~ y.value;
            }
            outside ~= y.known ? OpenEvaluation.bound(y) : y;
        }
        return true;
    }
    /// How many rounds there can be from this state on.
    Way[] ways(OpenValue x) {
        auto parts = components(x);
        if (parts.length != fields.length || parts[0].kind != Kind.exact || !parts[0].form.number) return null;
        enum most = 1000;
        auto from = parts[0].form.value;
        if (from < Q(0) || from > Q(most)) return null;
        Way[] all;
        if (!from.zero) all ~= Way(cast(uint)from.integer);
        foreach (t; bounds(a,b,inside)) {
            Number q;
            if (b.literalNumber(t,q) && q.re > from && q.re-from <= Q(most)) all ~= Way(cast(uint)(q.re-from).integer,cast(uint)q.re.integer,true);
        }
        return all;
    }

    /* States. */

    /// Something that a number is compared with, where the others are the ones
    /// that are kept. Behind it there are the states for both cases.
    private static struct Test { string op, left, right; bool holds; }
    private static struct Side {
        Test test;           // which divides it
        Side* yes, no;
        Test[] path;         // how it was reached
        size_t state;        // in the pass with this number
        uint pass;
    }
    /// A part of a state besides the number of the round: a value, a number that
    /// is kept, or `slope·j+rest` with `j` rounds left.
    private static struct Part {
        OpenValue value;
        bool line;
        Q slope, rest;
        Sort sort;
        bool kept() const { return !line && !value.value.length; }
        bool falls() const { return line && sort == Sort.natural && slope < Q(0); } // a difference of natural numbers
    }
    private static struct Raw { string key; Part[] parts; Side* root; }
    private static struct State {
        Part[] parts;
        Side* side;
        size_t depth;        // rounds that were gone at least
        OpenValue result;
        bool over;
        string stop, round;  // proofs
        size_t kind;         // of what is drawn
        size_t[] next;
    }
    private static struct Kindred { Drawn drawn; Q[] weights; size_t[] order; string mark, leads; }
    private Raw*[] raws;
    private Raw* start;
    private State[] states;
    private Kindred[] kinds;
    private uint pass;
    private bool refined, bounded, last;

    /// The number `j` of rounds that are left, as the state has it.
    private enum At { first, next, previous, last }
    private OpenValue left(ref OpenEvaluation e, At at) {
        OpenValue x;
        final switch (at) {
            case At.last:
                x = OpenEvaluation.literal(Q(0),Sort.natural);
                x.form = rationalForm(Q(0));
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
            case At.first: x = OpenEvaluation.literal(Q(way.n),Sort.natural); break;
        }
        return x;
    }
    /// The number of the round.
    private OpenValue number(ref OpenEvaluation e, At at) {
        auto x = left(e,at);
        if (way.rising) {
            auto n = OpenEvaluation.literal(Q(way.top),Sort.natural);
            auto form = e.reals.subtracted(n.form,x.form);
            if (whole) {
                x.reading = "((Int.cast_sub _ _).trans (congrArg₂ (fun p q : ℝ => p - q) ((Int.cast_natCast _).trans " ~ n.reading ~ ") ((Int.cast_natCast _).trans " ~ x.reading ~ ")))";
                x.value = "(((" ~ n.value ~ " : ℕ) : ℤ) - ((" ~ x.value ~ " : ℕ) : ℤ))";
            } else {
                auto least = at == At.first ? "le_rfl" : at == At.next ? "hj" : at == At.previous ? "(Nat.le_of_lt hj)" : "(Nat.zero_le _)";
                if (way.top != way.n) least = "(Nat.le_trans " ~ least ~ " (Nat.le_of_ble_eq_true rfl))";
                x.reading = "((Nat.cast_sub " ~ least ~ ").trans (congrArg₂ (fun p q : ℝ => p - q) " ~ n.reading ~ " " ~ x.reading ~ "))";
                x.value = "(" ~ n.value ~ " - " ~ argument(x.value) ~ ")";
            }
            x.form = form;
        } else if (whole) {
            x.value = "((" ~ x.value ~ " : ℕ) : ℤ)";
            x.reading = "((Int.cast_natCast _).trans " ~ x.reading ~ ")";
        }
        return x;
    }
    private OpenValue[] components(OpenValue x) {
        auto kind = b.typePool.view(type).kind;
        if (kind != TypeKind.tuple && kind != TypeKind.vector) return [x];
        OpenValue[] xs;
        for (; x.kind == Kind.pair; x = x.parts[1]) xs ~= x.parts[0];
        return x.kind == Kind.row ? xs ~ x.parts : xs ~ x;
    }
    private OpenValue state(OpenValue rank, OpenValue[] xs) {
        auto kind = b.typePool.view(type).kind;
        if (kind == TypeKind.vector) return OpenValue.list(rank ~ xs);
        if (kind != TypeKind.tuple) return rank;
        // The last part is a vector.
        auto parts = rank ~ xs, x = OpenValue.list(parts[$-1 .. $]);
        foreach_reverse (y; parts[0 .. $-1]) x = OpenValue.tuple(y,x);
        return x;
    }
    // A value without variables.
    private static bool settled(OpenValue x, out OpenValue y) {
        with (Kind) switch (x.kind) {
            case real_:
                if (!x.plain || !x.form.number) return false;
                y = OpenValue.number(real_,rationalForm(x.form.value),"rfl");
                y.value = "(" ~ y.form.expression ~ " : ℝ)";
                return true;
            case exact:
                if (!x.plain || !x.form.number) return false;
                foreach (s, sort; [" : ℕ)": Sort.natural," : ℤ)": Sort.integer," : ℚ)": Sort.rational]) if (x.value.endsWith(s)) {
                    y = OpenEvaluation.literal(x.form.value,sort);
                    y.proof = "rfl";
                    return true;
                }
                return false;
            case truth:
                if (!x.value.length) return false;
                y = OpenValue.decided(x.value == "true","rfl");
                return true;
            case pair:
                OpenValue p, q;
                if (!settled(x.parts[0],p) || !settled(x.parts[1],q)) return false;
                y = OpenValue.tuple(p,q);
                return true;
            case row:
                auto parts = x.parts.dup;
                foreach (ref p; parts) { OpenValue q; if (!settled(p,q)) return false; p = q; }
                y = OpenValue.list(parts);
                return true;
            default: return false;
        }
    }
    // The real numbers of a state have places among those that can be kept.
    private bool[] reals;
    private bool real_(size_t i) const { return reals[i]; }
    private size_t kept() const {
        size_t n;
        foreach (i; 0 .. fields.length-1) n += real_(i);
        return n;
    }
    private string name(size_t i) const {
        size_t k;
        foreach (j; 0 .. i) k += real_(j);
        auto x = "kept", n = kept;
        foreach (_; 0 .. k) x ~= ".2";
        return k+1 < n ? x ~ ".1" : x;
    }
    private string keptType() const {
        auto n = kept;
        string x = n ? "ℝ" : "Unit";
        foreach (_; 1 .. n ? n : 1) x ~= " × ℝ";
        return x;
    }
    private static string together(string[] xs) {
        if (!xs.length) return "()";
        auto x = xs[$-1];
        foreach_reverse (y; xs[0 .. $-1]) x = "(" ~ y ~ ", " ~ x ~ ")";
        return x.length && x[0] == '(' ? x : "(" ~ x ~ ")";
    }
    // The parts of the state `i`, or of one that follows it.
    private OpenValue[] parts(ref OpenEvaluation e, Part[] xs, At at, size_t i) {
        OpenValue[] all;
        foreach (k, x; xs) all ~= x.kept ? e.realVariable(name(k)) : x.line ? line(e,x,at,i) : x.value;
        return all;
    }
    private OpenValue line(ref OpenEvaluation e, Part x, At at, size_t i) {
        auto j = left(e,at), s = x.sort, k = x.falls ? -x.slope : x.slope;
        j = e.embedding(j.form,j.value,j.reading,Sort.natural,s);
        auto y = e.combined(false,e.numeral(k,s),j,s);
        if (!x.falls) return e.sum(y,e.numeral(x.rest,s),s);
        // There are not too many rounds left.
        string proof = "(Nat.zero_le _)";
        if (at != At.last && i != size_t.max) proof = text("(Nat.le_trans (Nat.mul_le_mul_left ",k," ",at == At.next ? "hw.1" : "(Nat.le_of_succ_le_succ hw.1)",") (Nat.le_of_ble_eq_true rfl))");
        auto z = e.numeral(x.rest,s), w = OpenValue.number(Kind.exact,e.reals.subtracted(z.form,y.form),"-");
        w.value = "(" ~ z.value ~ " - " ~ y.value ~ ")";
        w.reading = "((Nat.cast_sub " ~ proof ~ ").trans (congrArg₂ (fun p q : ℝ => p - q) " ~ z.reading ~ " " ~ y.reading ~ "))";
        return w;
    }

    /// The chain begins here.
    bool starts(OpenValue x) {
        reals = null;
        foreach (t; fields[1 .. $]) reals ~= t == b.scalarType(Sort.real_);
        Part[] now;
        string[] values;
        string k;
        RealTerms reals_;
        if (!read(reals_,components(x)[1 .. $],now,values,k)) return fail("the first state");
        key ~= text("|",way.n,",",way.top,",",way.rising,"|",k);
        start = raw(k,now);
        return true;
    }
    // The parts of a state, and the numbers in it that can be kept.
    private bool read(ref RealTerms reals, OpenValue[] xs, out Part[] now, out string[] values, out string key) {
        foreach (i, x; xs) {
            Part y;
            if (settled(x,y.value)) {
                key ~= y.value.value ~ ";";
                if (real_(i)) values ~= "0";
            } else if (x.kind == Kind.real_ && x.plain && real_(i)) {
                key ~= "#;";
                values ~= x.form.expression;
            } else {
                y.line = true;
                if (x.kind != Kind.exact || !x.plain || !x.form.poly.known || !b.typePool.scalarSort(fields[i+1],y.sort)) return fail("a part of a state: " ~ x.value);
                foreach (p; x.form.poly.parts) {
                    if (!p.monomial.length) { y.rest = p.factor; continue; }
                    auto v = p.monomial[0].variable;
                    if (p.monomial.length > 1 || p.monomial[0].exponent != 1 || v & 1 || reals.atoms[v/2].name != "index" || reals.atoms[v/2].index != "j") return fail("a part of a state: " ~ x.value);
                    y.slope = p.factor;
                }
                if (y.sort != Sort.rational && !(y.slope.integral && y.rest.integral)) return fail("a part of a state: " ~ x.value);
                key ~= text(y.slope,"j+",y.rest,";");
            }
            now ~= y;
        }
        return true;
    }
    private Raw* raw(string key, Part[] now) {
        foreach (x; raws) if (x.key == key) return x;
        auto x = new Raw(key,now.dup,new Side);
        raws ~= x;
        return x;
    }

    /* A state is entered: which side of the numbers the kept ones are on. */

    private alias Go = Node delegate(size_t state, string proof) @safe;
    private Data condition(Reading* r, Test t, string[] values) {
        string put(string x) {
            if (!values.length) return x;
            foreach (i; 0 .. fields.length-1) if (real_(i)) x = x.replace(name(i),text("#",place(i),"#"));
            foreach (i, v; values) x = x.replace(text("#",i,"#"),"(" ~ v ~ ")");
            return x;
        }
        return Data.of(t.op,Data.read(r.e.reals.read(put(t.left)).term),Data.read(r.e.reals.read(put(t.right)).term));
    }
    private size_t place(size_t i) const { size_t k; foreach (j; 0 .. i) k += real_(j); return k; }
    private Node side(Reading* r, Raw* x, Side* s, string[] values, string[] proofs, size_t depth, scope Go go) {
        if (s.yes is null) {
            if (s.pass != pass) {
                if (states.length >= limit) { fail("too many states"); return Node.init; }
                foreach (y; x.parts) if (y.falls && y.rest+y.slope*Q(way.n-cast(uint)depth) < Q(0)) { fail("a part of a state that is not natural"); return Node.init; }
                s.pass = pass;
                s.state = states.length;
                states ~= State(x.parts,s,depth);
            }
            return go(s.state,(proofs ~ "trivial").join(", "));
        }
        auto c = condition(r,s.test,values);
        bool holds;
        string proof;
        auto gap = c.args[1].polynomial.plus(c.args[0].polynomial,Q(-1));
        if (gap.known && (!gap.parts.length || gap.parts.length == 1 && !gap.parts[0].monomial.length)) {
            // Both sides are numbers.
            auto q = gap.parts.length ? gap.parts[0].factor : Q(0), strict = s.test.op == ".lt";
            holds = strict ? q > Q(0) : q >= Q(0);
            RealTerms reals;
            auto x_ = reals.read(c.args[0].written(null)), y = reals.read(c.args[1].written(null));
            proof = holds ? "(decide_eq_true " ~ reals.ordered(x_,y,strict) ~ ")" : "(decide_eq_false (" ~ (strict ? "not_lt" : "not_le") ~ ".2 " ~ reals.ordered(y,x_,!strict) ~ "))";
        } else if (!r.e.assumed(c.toString,holds,proof)) return divided(r,c,() => side(r,x,s,values,proofs,depth,go));
        return side(r,x,holds ? s.yes : s.no,values,proofs ~ proof,depth,go);
    }
    // Something depends on a condition. If it is on a number that is kept, there
    // are two states from now on.
    private Node divided(Reading* r, Data c, scope Node delegate() @safe again) {
        if (r.overDraws(c.toString).known) return r.either(c,again);
        divide(r,c);
        return Node.init;
    }
    private size_t current = size_t.max; // the state that is read
    private void divide(Reading* r, Data c) {
        if (current == size_t.max || refined || c.head != ".le" && c.head != ".lt") return;
        string[] names;
        foreach (ref x; r.e.reals.atoms) names ~= x.expression;
        foreach (x; c.args) if (!x.reads((i) => names[i].startsWith("kept"))) { fail("a condition on " ~ x.toString); return; }
        auto s = states[current].side;
        if (s.path.length >= 16) return;
        auto t = Test(c.head,c.args[0].written(names),c.args[1].written(names));
        s.test = t;
        s.yes = new Side;
        s.no = new Side;
        t.holds = true;
        s.yes.path = s.path ~ t;
        t.holds = false;
        s.no.path = s.path ~ t;
        refined = true;
    }

    /* The states are read one after the other. */

    private enum limit = 64;
    private Reading* reading(size_t i, At at) {
        auto r = new Reading(a,b);
        r.withFunctions;
        r.withNumbers = true;
        r.valuedRules = rounds ~ "Valued.";
        r.e.lengths = lengths;
        r.undecided = (Data c) { divide(r,c); };
        auto g = OpenEvaluation.functionVariable("g");
        r.e.variables = outside ~ g ~ OpenEvaluation.bound(state(number(r.e,at),parts(r.e,states[i].parts,at,i)));
        if (at == At.next) {
            // There is another round.
            auto j = left(r.e,At.previous), n = left(r.e,At.first);
            r.know(Data.of(".le",Data.of(".add",Data.read(j.form.term),Data(".one")),Data.read(n.form.term)),"(" ~ ns ~ "next_le hj " ~ j.reading ~ " " ~ n.reading ~ ")");
        }
        return r;
    }
    // Under what is known of the numbers that are kept.
    private Node known(Reading* r, size_t i, size_t k, scope Node delegate() @safe f) {
        auto path = states[i].side.path;
        if (k == path.length) return f();
        auto proof = "hw";
        foreach (_; 0 .. k+bounded) proof ~= ".2";
        return r.under(condition(r,path[k],null),path[k].holds,"(" ~ proof ~ ".1)",() => known(r,i,k+1,f));
    }
    bool build() {
        // Pass by pass, until no state is divided any more. The last one is for the proofs.
        for (pass = 1; pass < 48; ++pass) {
            if (!explore) {
                if (refined) continue;
                return false;
            }
            if (last) return true;
            last = true;
            bounded = states.canFind!((ref s) => !s.over && (s.depth >= way.n || s.parts.canFind!(x => x.falls)));
        }
        return fail("too many sides");
    }
    private bool explore() {
        states = null;
        kinds = null;
        refined = false;
        current = size_t.max;
        auto r = new Reading(a,b);
        bool any;
        // All sides of the first state.
        void enter(Side* s) @safe {
            if (s.yes !is null) { enter(s.yes); enter(s.no); return; }
            any = side(r,start,s,null,null,0,(size_t, string) => Node("-")).known;
        }
        enter(start.root);
        if (!any) return false;
        for (size_t i; i < states.length; ++i) {
            if (states[i].over) continue;
            current = i;
            if (!stops(i) || states[i].depth < way.n && !round(i)) return false;
        }
        return true;
    }
    // What is returned if there are no more rounds.
    private bool stops(size_t i) {
        auto r = reading(i,At.last);
        OpenValue x, y;
        Data c;
        auto found = known(r,i,0,() => Node(r.value(inside,x,c) ? "-" : null)).known;
        if (found && c.known) { divide(r,c); return false; }
        if (!found || x.kind != Kind.law || !x.parts.length || !returned(x.parts[0],y)) return fail("the end of a loop");
        states[i].result = y;
        states[i].stop = x.proof;
        return true;
    }
    // A result, which can be marked.
    private static bool returned(OpenValue x, out OpenValue y) {
        if (x.kind != Kind.law) return settled(x,y);
        if (!x.parts.length) { y = Reading.law(x.value,"rfl",null); return true; }
        OpenValue z;
        if (!settled(x.parts[0],z)) return false;
        y = Reading.law("(Distribution.Presentation.dirac " ~ argument(z.value) ~ ")","rfl",[z]);
        return true;
    }
    private bool round(size_t i) {
        auto d = Several(a,b,null);
        Several.End ended;
        if (!d.read([b.scalarType(Sort.natural)],() {
            auto r = reading(i,At.next);
            r.call = (uint id, Next next) => called(r,i,id,next,ended);
            return r;
        },(Reading* r, Several.End end) {
            ended = end;
            return known(r,i,0,() => r.run(inside,Next((OpenValue x) => ends(r,x,end),() => reals_ ? "total" : string.init,true)));
        })) return refined ? false : fail("a round");
        auto p = &d.parts[0];
        if (p.program.parameters.length) return fail("a round that depends on something");
        auto s = &states[i];
        s.next = null;
        foreach (x; p.outcomes) s.next ~= cast(size_t)x.form.value.integer;
        p.numbered;
        size_t k;
        while (k < kinds.length && (kinds[k].drawn.program.term != p.program.term || kinds[k].drawn.outcomes.length != p.outcomes.length)) ++k;
        if (k == kinds.length) kinds ~= Kindred(*p);
        s.kind = k;
        s.round = d.proof;
        return true;
    }
    // The loop ends in a round.
    private Node ends(Reading* r, OpenValue x, Several.End end) {
        OpenValue y;
        if (!returned(x,y)) { fail("a result in a round"); return Node.init; }
        size_t i;
        while (i < states.length && !(states[i].over && states[i].result.value == y.value)) ++i;
        if (i == states.length) {
            if (i >= limit) return Node.init;
            states ~= State(start.parts,null,0,y,true);
        }
        auto p = text("(over ",i," rfl rfl)");
        return r.valued ? Node(".void","⟨_, " ~ p ~ "⟩") : end(r,[OpenEvaluation.literal(Q(i),Sort.natural)],(string) => p);
    }
    private Node called(Reading* r, size_t i, uint id, Next next, Several.End end) {
        auto n = node(id), f = r.e.term(n.a);
        if (!next.last || f.kind != Kind.function_ || f.value != "g") return Node.init;
        return entered(r,n.b,At.previous,states[i].depth+1,() => called(r,i,id,next,end),(size_t t, string there, string state) {
            auto p = text("(next ",t," rfl ",there,")");
            if (r.valued) return Node(".void","(" ~ ns ~ "valued_call " ~ state ~ " " ~ p ~ ")");
            return end(r,[OpenEvaluation.literal(Q(t),Sort.natural)],(string) => "(" ~ rounds ~ "called " ~ state ~ " " ~ p ~ ")");
        },i);
    }
    // The state that a term has as its value: its number, the numbers that are
    // kept with the proof that it is the right side, and the proof for the value.
    private Node entered(Reading* r, uint id, At at, size_t depth, scope Node delegate() @safe again, scope Node delegate(size_t, string, string) @safe go, size_t from = size_t.max) {
        OpenValue x;
        Data c;
        if (!r.value(id,x,c)) { fail("the next state"); return Node.init; }
        if (c.known) return divided(r,c,again);
        auto parts = components(x);
        auto rank = number(r.e,at);
        if (parts.length != fields.length || parts[0].kind != Kind.exact || !parts[0].plain || parts[0].form.poly.key != rank.form.poly.key) { fail("the number of a round"); return Node.init; }
        Part[] now;
        string[] values;
        string key;
        if (!read(*r.e.reals,parts[1 .. $],now,values,key)) return Node.init;
        OpenValue[] here;
        foreach (i, x_; now) {
            if (!x_.kept) { here ~= x_.line ? line(r.e,x_,at,from) : x_.value; continue; }
            auto y = OpenValue.number(Kind.real_,parts[i+1].form,"rfl");
            y.value = y.form.expression;
            here ~= y;
        }
        auto proof = r.e.evaluates(id,state(rank,here));
        if (!proof.length) { fail("the value of a state"); return Node.init; }
        auto x_ = raw(key,now);
        return side(r,x_,x_.root,values,null,depth,(size_t t, string when) {
            if (bounded) {
                auto least = from == size_t.max ? "(Nat.le_of_ble_eq_true rfl)" : "(Nat.le_trans (Nat.le_of_succ_le_succ hw.1) (Nat.le_of_ble_eq_true rfl))";
                when = least ~ ", " ~ when;
            }
            return go(t,together(values) ~ " " ~ (when == "trivial" ? when : "⟨" ~ when ~ "⟩"),proof);
        });
    }

    /* The chain as a definition, and what is drawn in its rounds. */

    private string chain, table, proof, numbers; // its name and that of its weights, the proof for it, and the numbers of states, rounds and the denominator
    private Q scale;

    bool define(ref Definitions definitions, ref uint sources) {
        scale = Q(1);
        auto before = definitions.code;
        string code;
        foreach (ref k; kinds) {
            string mark;
            foreach (c; text(++sources)) { auto i = 3*(c-'0'); mark ~= "₀₁₂₃₄₅₆₇₈₉"[i .. i+3]; }
            k.mark = mark;
            auto l = k.drawn.law(mark,null,null,true,false,false,definitions);
            if (!l.known || l.report.cases.length != 1 || l.report.cases[0].condition.length) return fail("the law of a round");
            code ~= l.code;
            auto law = &l.report.cases[0].report.law;
            if (!law.atoms.length) return fail("the law of a round");
            foreach (i, v; law.values) {
                auto factor = law.factors[i];
                auto q = Q(1);
                if (factor.length) {
                    auto x = RealTerms.init.read(factor[0 .. $-"·".length]);
                    if (!x.number) return fail("a weight that is no fraction");
                    q = x.value;
                }
                k.order ~= v[1 .. $-1].to!size_t;
                k.weights ~= q;
                scale = common(scale,q);
            }
            if (scale.words > 8) return fail("a long denominator");
        }
        foreach (ref k; kinds) {
            // The weights, as the law has them.
            string evidence, row;
            foreach (i, q; k.weights) {
                auto w = q*scale;
                string x;
                if (q.one) x = "(" ~ ns ~ "Weights.point rfl)";
                else x = "(" ~ ns ~ "Weights.scaled " ~ Closed.equal("(" ~ Data.number(q).written(null) ~ ")",text("((",w," : ℕ) : ℝ) / ((",scale," : ℕ) : ℝ)")) ~ ")";
                evidence = i ? "(" ~ ns ~ "Weights.add " ~ evidence ~ " " ~ x ~ ")" : x;
                row ~= text(i ? ", " : "","(",w,", ",k.order[i],")");
            }
            k.leads = "[" ~ row ~ "]";
            code ~= text("\ntheorem entry",k.mark,"_leads (ξ : Env) : ",ns,"Leads (entry",k.mark," ξ) ",k.leads," ",scale," :=\n  (entry",k.mark,"_law ξ).leads ",evidence,"\n#qsym_check_axioms entry",k.mark,"_leads\n");
        }
        // The states.
        auto H = keptType, types = "(" ~ b.leanType(type) ~ " : Binding.Ty).denote (" ~ b.leanType(result) ~ " : Binding.Ty).denote (" ~ H ~ ")";
        string[] all, rows;
        string stop = ".none", round = ".none", leads = ".none";
        OpenEvaluation e = OpenEvaluation(a,b,new RealTerms,null);
        foreach (i, ref s; states) {
            auto here = state(number(e,At.previous),parts(e,s.parts,At.previous,i)).value;
            auto place = "(fun (j : ℕ) (kept : " ~ H ~ ") => " ~ here ~ ")";
            auto open = !s.over && s.depth < way.n;
            auto when = s.over ? "False" : condition(s);
            auto weights = open ? kinds[s.kind].leads : text("[(",scale,", 0)]");
            string[] row;
            if (open) foreach (n, w; kinds[s.kind].weights) row ~= text("(",w*scale,", ",s.next[kinds[s.kind].order[n]],")");
            else row ~= text("(",scale,", ",i,")");
            rows ~= "[" ~ row.join(", ") ~ "]";
            all ~= text("⟨",place,",\n      (fun (j : ℕ) (kept : ",H,") => ",when,"), ",s.result.value,", ",s.over,", ",open ? "entry" ~ kinds[s.kind].mark ~ " ξ" : ".point 0",", ",weights,", ",open ? text(s.next) : text("[",i,"]"),"⟩");
            auto at = (string j) => s.over ? "False" : condition(s).replace("j ≤",j ~ " ≤");
            stop = "(.next " ~ stop ~ "\n      " ~ (s.over ? "(fun _ _ (h : False) => h.elim)" : "(fun g kept (hw : " ~ at("0") ~ ") => " ~ s.stop ~ ")") ~ ")";
            round = "(.next " ~ round ~ "\n      " ~ (s.over ? "(fun _ _ _ _ (h : False) => h.elim)" : !open ? "(fun _ _ _ _ h => absurd h.1 (Nat.not_succ_le_zero _))" :
                "(fun j hj g kept (hw : " ~ at("j + 1") ~ ") T f u total tame over next => " ~ ns ~ "leading (entry" ~ kinds[s.kind].mark ~ " ξ) " ~ text(s.next) ~ " f u rfl\n        " ~ s.round ~ ")") ~ ")";
            leads = "(.next " ~ leads ~ " " ~ (open ? "(entry" ~ kinds[s.kind].mark ~ "_leads ξ)" : "(" ~ ns ~ "leads_point rfl)") ~ ")";
        }
        definitions.code = before ~ code;
        auto body = "(fun s => [" ~ all.join(",\n    ") ~ "].getD s " ~ all[0] ~ ")";
        chain = definitions.add("chain","Env → ℕ → " ~ ns ~ "Stand " ~ types,"fun ξ => " ~ body[1 .. $-1],false);
        table = definitions.add("weights","List (List (ℕ × ℕ))","[" ~ rows.join(", ") ~ "]");
        numbers = text("(Q := ",ns,reals_ ? "Whole" : "Any",") (C := ",chain," ξ) (W := ",table,") (N := ",states.length,") (d := ",scale,") (n := ",way.n,")");
        proof = "⟨" ~ stop ~ ",\n      " ~ round ~ ",\n      " ~ leads ~ ", rfl⟩";
        return true;
    }
    private static Q common(Q x, Q y) {
        // The least common multiple of a number and a denominator.
        auto gap = x/Q(y.denominator,BigInt(1));
        return x*Q(gap.denominator,BigInt(1));
    }
    // For which numbers this is the state, with `j` rounds left.
    private string condition(ref State s) {
        string x = "True";
        foreach_reverse (t; s.side.path) x = "decide (" ~ t.left ~ (t.op == ".le" ? " ≤ " : " < ") ~ t.right ~ ") = " ~ (t.holds ? "true" : "false") ~ " ∧ " ~ x;
        return bounded ? text("j ≤ ",way.n-s.depth," ∧ ",x) : x;
    }

    /* Inside of a program. */

    /// What the loop stands for, where the program goes on with every result.
    Node within(Reading* r, ref Definitions definitions, uint input, Next next, scope Node delegate() @safe again) {
        if (r.valued) return Node.init;
        current = size_t.max;
        auto total = reals_ ? next.total() : ns ~ "any";
        if (!total.length) return Node.init;
        auto calls = stays(b,inside,1,"h");
        if (!calls.length) return Node.init;
        // Every result has a value for the test.
        auto behind = new Node[states.length];
        string values = ".none";
        foreach (i, ref s; states) {
            behind[i] = next.run(s.result);
            if (!behind[i].known || !compact(behind[i].term)) { fail("behind the loop"); return Node.init; }
            values = "(.next " ~ values ~ " (" ~ ns ~ "value_at (xs := " ~ r.list ~ ") " ~ behind[i].term ~ " " ~ r.tame ~ " rfl " ~ behind[i].proof ~ "))";
        }
        auto x = entered(r,input,At.first,0,again,(size_t s, string there, string state) {
            auto weights = evolved(s);
            auto y = Node(".void",ns ~ "Mix.none");
            string row;
            foreach_reverse (i, w; weights) if (!w.zero) {
                auto z = behind[i];
                z.leaves = z.leaves.dup;
                z = r.scaled(Data.of(".div",whole_(w.numerator.to!string),whole_(w.denominator.to!string)),z);
                if (!z.known || z.leaves.length+y.leaves.length > limit) return Node.init;
                y = Node("(.add " ~ z.term ~ " " ~ y.term ~ ")","(" ~ ns ~ "Mix.next rfl " ~ behind[i].proof ~ "\n        " ~ y.proof ~ ")",z.leaves ~ y.leaves);
                row = text("(",i,", ",w.numerator,", ",w.denominator,")",row.length ? ", " : "") ~ row;
            }
            // The weights of the states after the last round.
            auto after = definitions.claim("after",text(ns,"agreed (",ns,"evolve ",table," ",states.length," ",scale," ",way.n," ",way.n," (1, ",ns,"bump (List.replicate ",states.length," 0) ",s," 1)) [",row,"] = true"));
            y.proof = text("(run ",s," rfl ",there," ",state," _ ",after," _\n        ",y.proof,")");
            return y;
        });
        if (!x.known) return x;
        auto rule = "loop " ~ numbers ~ (kernel ? " (.inl rfl)" : " (.inr rfl)") ~ " (fun _ _ h _ => " ~ calls ~ ")";
        x.proof = "(" ~ ns ~ "Chained." ~ rule ~ "\n      " ~ proof ~ " " ~ total ~ "\n      " ~ values ~ "\n      fun run => " ~ x.proof ~ ")";
        return x;
    }
    private static Data whole_(string n) { return Data.of(".nat",Data(n)); }
    // The weights of all states after the last round.
    private Q[] evolved(size_t from) {
        auto now = new Q[states.length];
        foreach (ref x; now) x = Q(0);
        now[from] = Q(1);
        foreach (_; 0 .. way.n) {
            auto then = new Q[states.length];
            foreach (ref x; then) x = Q(0);
            foreach (i, x; now) if (!x.zero) {
                auto s = &states[i];
                if (s.over || s.depth >= way.n) { then[i] = then[i]+x; continue; }
                foreach (k, w; kinds[s.kind].weights) { auto t = s.next[kinds[s.kind].order[k]]; then[t] = then[t]+x*w; }
            }
            now = then;
        }
        return now;
    }
}

@system unittest {
    import core.exception : AssertError;
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    import qsym.report : queryReport;
    auto session = Session.open(), a = session.arena;
    string draw(string x, string body) { return "bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(" ~ x ~ ":ℝ)." ~ body ~ ")"; }
    string coin(string yes, string no) { return "bindD(addD(scaleD(1/3,δ(true)),scaleD(2/3,δ(false))),λ(b:𝔹).if b then " ~ yes ~ " else " ~ no ~ ")"; }
    // A loop with a state `s`, and what it returns.
    string loop(string state, string result, string body, string first) { return "(μ₀(f:" ~ state ~ "→Distribution(" ~ result ~ ")).λ(s:" ~ state ~ ")." ~ body ~ ")(" ~ first ~ ")"; }
    void check(string term, string shown, string mean, bool markers = false, size_t line = __LINE__) {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        auto x = syntax.run(a,term);
        auto r = queryReport(a,x,markers,"x",false,false,true,&syntax);
        auto law = r.available ? r.measure("x") : "";
        if (law != shown || r.law.mean != mean || r.available && !r.terms.evaluation.canFind("Chained.loop"))
            throw new AssertError(law ~ " with mean " ~ r.law.mean,__FILE__,line);
    }
    // A number that is kept is on one side of a third, and a new one is drawn on this side.
    string toggle(string result, string value, uint n) {
        return draw("x",loop("ℕ×𝔹×ℝ",result,"if get(s,0)=0 then δ(" ~ value ~ ") else if get(s,2)<1/3 then " ~ draw("y","f((get(s,0) sub 1,¬get(s,1),y))") ~
            " else f((get(s,0) sub 1,get(s,1),get(s,2)))",text("(",n,",false,x)")));
    }
    check(toggle("𝔹","get(s,1)",12),"132860/531441·δ(true)[x]+398581/531441·δ(false)[x]","132860/531441");
    check(toggle("ℝ","[get(s,1)]*(9/2)",12),"398581/531441·δ(0)[x]+132860/531441·δ(9/2)[x]","66430/59049");
    // The loop starts in different states, and with different numbers of rounds. Then there are two numbers that are kept.
    check(draw("y",loop("ℕ×ℝ×ℕ","ℕ","if get(s,0)=0 then δ(get(s,2)) else if get(s,1)<1/3 then " ~ draw("u","f((get(s,0) sub 1,u,if get(s,2)=3 then 3 else get(s,2)+1))") ~ " else f((get(s,0) sub 1,get(s,1),0))",
        "(if y<1/4 then 12 else 7,y,if y<1/8 then 1 else 0)")),"354253/354294·δ(0)[x]+41/354294·δ(3)[x]","41/118098");
    enum two = "if get(s,0)=0 then δ(get(s,3)) else ";
    check(draw("x",draw("y",loop("ℕ×ℝ×ℝ×ℕ","ℕ",two ~ draw("z","if get(s,1)<1/3 then f((get(s,0) sub 1,z,get(s,2),1)) else if get(s,2)<1/2 then f((get(s,0) sub 1,get(s,1),z,2)) else f((get(s,0) sub 1,get(s,2),get(s,1),0))"),"(7,x,y,0)"))),
        "133279/139968·δ(0)[x]+1/2187·δ(1)[x]+6625/139968·δ(2)[x]","2219/23328");
    // Parts of a state that change with the number of the round, which goes up.
    check(loop("ℤ×ℕ","ℕ","if get(s,0)<40 then " ~ coin("f((get(s,0)+1,floorN(get(s,0))+1))","f((get(s,0)+1,2*floorN(get(s,0))))") ~ " else δ(get(s,1))","(3,0)"),
        "1/3·δ(40)[x]+2/3·δ(78)[x]","196/3");
    // Results in a round, and failures.
    string three(string result, string value) {
        return loop("ℕ×ℕ",result,"if get(s,0)<20 then " ~ coin("if get(s,1)=2 then " ~ value ~ " else f((get(s,0)+1,get(s,1)+1))","f((get(s,0)+1,0))") ~ " else δ(" ~ (result == "ℕ" ? "get(s,1)" : "δ(get(s,1))") ~ ")","(0,0)");
    }
    check(three("ℕ","δ(7)"),"1451788672/3486784401·δ(0)[x]+6138880/43046721·δ(1)[x]+56770624/1162261467·δ(2)[x]+1367434577/3486784401·δ(7)[x]","10409915063/3486784401");
    check(three("ℕ","zeroD(ℕ)"),"22684198/33114841·δ(0)[x]+7769520/33114841·δ(1)[x]+2661123/33114841·δ(2)[x]","13091766/33114841");
    check(three("Distribution(ℕ)","δ(zeroD(ℕ))"),"1451788672/3486784401·δ(0)[x]+6138880/43046721·δ(1)[x]+56770624/1162261467·δ(2)[x]","13091766/33114841",true);
    // Programs behind a loop.
    check("bindD(" ~ three("ℕ","zeroD(ℕ)") ~ ",λ(r:ℕ)." ~ draw("u","δ(u+r)") ~ ")",
        "([0≤x∧x<1]·(22684198/33114841)+[1≤x∧x<2]·(7769520/33114841)+[2≤x∧x≤3]·(2661123/33114841))·λ[x]","59298373/66229682");
    // Too many states, and tests of several numbers.
    check(loop("ℕ×ℕ","ℕ","if get(s,0)<100 then " ~ coin("f((get(s,0)+1,2*get(s,1)+1))","f((get(s,0)+1,get(s,1)+3))") ~ " else δ(get(s,1))","(0,0)"),"","");
    check(draw("x",loop("ℕ×ℝ","𝔹","if get(s,0)=0 then δ(get(s,1)<1/2) else " ~ draw("y","if y<get(s,1) then f((get(s,0) sub 1,y)) else f((get(s,0) sub 1,get(s,1)))"),"(20,x)")),"","");
}
