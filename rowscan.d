/// Loops that read a row which was drawn. They read the next entry in every
/// round and have finitely many states, or they look for a word in the row.
/// What they return is what a machine says of the entries, whose law is known.
/// The theorems are in `RowScan.lean`.
module qsym.rowscan;

import qsym.automaton : Automaton, substringAutomaton;
import qsym.binding : BoundNode, BoundOp;
import qsym.countdown : Countdown;
import qsym.cylinder : Reading;
import qsym.ir : Rational, Sort;
import qsym.number : Number;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.passage : Passage;
import qsym.rowread : moved, Row;
import qsym.rowvalue : isRow;
import qsym.realdata : Data;
import qsym.realterm : rationalForm;
import qsym.report : renameWord;
import qsym.types : TypeId, TypeKind;
import std.algorithm : canFind;
import std.array : join;
import std.conv : text;

@safe:

private alias Q = Rational;
private alias Kind = OpenValue.Kind;
private alias argument = OpenEvaluation.argument;
private enum ns = "Distribution.Rows.";

private bool fail(string why) {
    debug(cells) { import std.stdio : stderr; () @trusted { stderr.writeln("scan: ",why); }(); }
    return false;
}

/// The type of such a number in Lean.
package string leanType(Sort s) { return s == Sort.natural ? "ℕ" : s == Sort.integer ? "ℤ" : s == Sort.rational ? "ℚ" : "ℝ"; }

private Passage.Value known(bool value) { return (ref OpenEvaluation e) => OpenValue.decided(value,"rfl"); }

/// What such a loop returns.
package struct Scan {
    Passage way;       // The program around it is read in this way.
    Row* row;          // It reads this one.
    // Its results are points at points at the values, or just points, or numbers.
    private uint points;
    private string point(string x) const {
        foreach (_; 0 .. points) x = "(Distribution.Presentation.dirac " ~ argument(x) ~ ")";
        return x;
    }
    /// The value of a recursion on numbers, which was found before.
    static struct Stage {
        Countdown down;
        Passage.Variables variables;
        string proof;
        static Stage* of(ref Passage way, uint id, Passage.Variables variables) {
            auto x = new Stage(Countdown(way.b),variables);
            if (!x.down.open(id) || !x.down.points || !x.down.read(() => evaluation(way,variables))) return null;
            x.proof = "(" ~ ns ~ "Points.value rfl " ~ x.down.started ~ "\n      " ~ x.down.steps ~ ")";
            return x;
        }
        private static OpenEvaluation evaluation(ref Passage way, Passage.Variables variables) {
            auto e = way.evaluation;
            if (variables !is null) e.variables = variables(e);
            return e;
        }
    }
    package Stage* stage;

    Automaton machine; // It says `true` for the same rows.
    uint[] word;       // It looks for this one, ...
    bool looks;
    size_t left;       // ... but not in so many entries at the end.
    /// The word can also be another row, which was drawn before, with so many letters.
    Row* letters;
    size_t many;
    /// Every entry changes a number by one, up from `from` over a barrier, and
    /// it has to stay above that. At the end it has to be `to`, if there is one.
    static struct Walk { ulong from, to; bool ends, flipped; }
    Walk walk;
    bool walks;
    /// Every entry changes a number `y`: it becomes the first or the second one of
    /// these if the entry is `false` or `true`. It begins with `start`, and what is
    /// returned is `last`.
    bool counts;
    OpenValue[2] changes;
    OpenValue start, last;
    uint begins;       // the term of the first number
    Sort number, result;
    /// The function of the number and an entry.
    string step() const { return "(fun (y : " ~ leanType(number) ~ ") (b : Bool) => bif b then " ~ changes[1].value ~ " else " ~ changes[0].value ~ ")"; }

    /// The value as Lean writes it, for the list of the entries, and definitions for that.
    string event, definitions, proof;
    string value() const { return of(row.list); }
    /// The same as a value of the type of the loop.
    OpenValue whole() const {
        auto x = OpenValue.passed(value,"rfl");
        foreach (_; 0 .. points) x = Passage.law(x);
        return x;
    }
    private string of(string xs) const {
        if (letters !is null) return text("(Distribution.Automaton.sought ",many," (",letters.list," ++ ",xs,"))");
        if (counts) return "(" ~ renameWord(last.value,"y","(List.foldl " ~ step ~ " " ~ argument(start.value) ~ " " ~ xs ~ ")") ~ ")";
        return "(" ~ event ~ " " ~ (left ? text("(",xs,".take (",N," - ",left,"))") : xs) ~ ")";
    }
    private string N;

    private uint inside;
    private bool kernel, counted;
    private Countdown down;     // if it is asked for a number of rounds
    private TypeId type;        // of the states
    // The parts of a state: the number of the round, the rest of the row, or a register.
    private enum Part { number, rest, register }
    private Part[] parts;
    private Sort[] kinds;       // the sorts of all parts
    private uint[] first;       // the parts of the first state
    private Sort[] sorts;       // of the registers
    private Passage.Variables outer, around; // at the call, and of the body

    private BoundNode node(uint i) { return way.node(i); }
    // The parts of a tuple that is written out.
    private uint[] components(uint id) {
        auto t = way.b.type(way.b.at(id));
        auto kind = way.b.typePool.view(t).kind;
        TypeId entry;
        if (kind != TypeKind.tuple && kind != TypeKind.vector || isRow(way.b,t,entry)) return [id];
        uint[] xs;
        auto n = node(id);
        for (; n.op == BoundOp.pair; n = node(id)) { xs ~= n.a; id = n.b; }
        if (n.op != BoundOp.vectorCons) return null;
        for (; n.op == BoundOp.vectorCons; n = node(n.b)) xs ~= n.a;
        return n.op == BoundOp.vectorNil ? xs : null;
    }
    private size_t vector; // so many parts at the end of a tuple are one
    private T together(T)(T[] all, scope T delegate(T,T) @safe pair, scope T delegate(T[]) @safe list) {
        if (!vector) return all[0];
        auto x = list(all[$-vector .. $]);
        foreach_reverse (y; all[0 .. $-vector]) x = pair(y,x);
        return x;
    }
    // The state in this round, with these registers. A proof says that there are so many places.
    private OpenValue state(ref OpenEvaluation e, OpenValue number, string within, OpenValue[] registers) {
        OpenValue[] all;
        size_t k;
        foreach (i, p; parts) final switch (p) {
            case Part.number: all ~= counter(number,kinds[i]); break;
            case Part.rest: all ~= row.rest(e,number,within); break;
            case Part.register: all ~= registers[k++]; break;
        }
        return together!OpenValue(all,(x,y) => OpenValue.tuple(x,y),(xs) => OpenValue.list(xs));
    }
    private string proved(string[] all) {
        return together!string(all,(x,y) => "(Known.pair " ~ x ~ " " ~ y ~ ")",(xs) {
            auto p = "Known.nil";
            foreach_reverse (x; xs) p = "(Known.cons " ~ x ~ " " ~ p ~ ")";
            return p;
        });
    }

    private bool open(uint id) {
        auto app = node(id), f = app.op == BoundOp.apply ? node(app.a) : BoundNode.init;
        auto b = way.b;
        around = outer;
        down = Countdown(b);
        counted = down.open(app.a) && !down.points;
        if (!counted && stage !is null && f.op == BoundOp.variable && way.reading(outer).e.term(app.a).value == Countdown.staged) {
            counted = true;
            down = stage.down;
            around = stage.variables;
        }
        if (counted) inside = down.inside;
        else {
            kernel = f.op == BoundOp.distributionKernel;
            if (!kernel && f.op != BoundOp.fixed) return false;
            auto g = node(f.a), s = !kernel ? g : g.op == BoundOp.lambda ? node(g.a) : BoundNode.init;
            if (s.op != BoundOp.lambda) return false;
            inside = s.a;
        }
        type = b.type(b.at(app.b));
        first = components(app.b);
        if (!first.length) return false;
        auto t = b.typePool.view(type);
        TypeId entry;
        TypeId[] fields = [type];
        if (!isRow(b,type,entry) && (t.kind == TypeKind.vector || t.kind == TypeKind.tuple)) {
            if (t.kind == TypeKind.tuple) fields = t.fields.dup;
            else { fields = null; foreach (_; first) fields ~= t.fields[0]; }
            if (fields.length != first.length) return false;
            vector = 1;
            while (vector < fields.length && fields[$-1-vector] == fields[$-1]) ++vector;
        }
        foreach (i, x; fields) {
            Sort sort = Sort.boolean;
            if (isRow(b,x,entry)) {
                if (parts.canFind(Part.rest)) return false;
                parts ~= Part.rest;
            } else {
                if (b.typePool.view(x).kind != TypeKind.boolean && (!b.typePool.scalarSort(x,sort) || sort != Sort.natural && sort != Sort.integer && sort != Sort.rational && (!counts || sort != Sort.real_))) return false;
                // The first part can be the number of the round.
                auto number = !i && (sort == Sort.natural || sort == Sort.integer);
                parts ~= number ? Part.number : Part.register;
                if (!number) sorts ~= sort;
            }
            kinds ~= sort;
        }
        return parts.canFind(Part.number) || parts.canFind(Part.rest);
    }

    // The number of a round, or of the entries.
    private static OpenValue counter(OpenValue x, Sort sort) {
        if (sort == Sort.natural) return x;
        x.value = "((" ~ x.value ~ " : ℕ) : ℤ)";
        x.reading = x.reading == "rfl" ? "(Int.cast_natCast _)" : "((Int.cast_natCast _).trans " ~ x.reading ~ ")";
        return x;
    }
    // The value of a register, and its proof.
    private bool constant(Reading* r, uint id, Sort sort, out OpenValue x, out string proof) {
        Data c;
        OpenValue y;
        if (!r.value(id,y,c) || c.known) return false;
        proof = y.proof;
        if (sort == Sort.boolean) {
            if (y.kind != Kind.truth || !y.value.length) return false;
            x = OpenValue.decided(y.holds,"rfl");
            return true;
        }
        if (y.kind != Kind.exact || !y.form.number) return false;
        x = OpenEvaluation.literal(y.form.value,sort);
        return true;
    }

    // A number that can depend on others, as Lean writes it.
    private bool changed(ref OpenEvaluation e, uint id, out OpenValue x) {
        x = e.term(id);
        if (!x.plain || !x.form.poly.known || x.kind != (number == Sort.real_ ? Kind.real_ : Kind.exact)) return false;
        if (x.kind == Kind.exact) x = e.written(x.form,number);
        else x.value = x.form.expression;
        return x.known;
    }

    /* The body of the loop in a state. */

    // What it does: it calls itself with this state, or it returns something.
    private static struct Round {
        OpenValue[] next;
        OpenValue value; // a number that it returns
        bool calls, returned;
        string proof;
    }
    private alias Registers = OpenValue[] delegate(ref OpenEvaluation) @safe;
    private enum Place { inside, last } // the number of a round, or that of the entries
    private bool round(Place place, Registers registers, void delegate(Reading*) @safe facts, out Round x) {
        Passage.Value number = (ref OpenEvaluation e) => place == Place.last ? row.size(e) : e.exactVariable("j",Sort.natural);
        auto within = place == Place.last ? "(Nat.le_refl _)" : "(Nat.le_of_lt hj)";
        auto p = way;
        p.still = true;
        p.computed = null;
        p.guarded = null;
        p.facts = facts;
        row.asked = false;
        Passage.State s;
        s.id = inside;
        if (alone !is null) s = *alone;
        else s.variables = (ref OpenEvaluation e) {
            auto g = OpenEvaluation.functionVariable("g");
            return (around is null ? null : around(e)) ~ (counted ? down.variables(e,g) : [g]) ~ OpenEvaluation.bound(state(e,number(e),within,registers is null ? null : registers(e)));
        };
        if (place == Place.inside && parts.canFind(Part.rest)) p.row = (Reading* r, uint id) {
            OpenValue x;
            auto proof = moved(r,id,row);
            if (proof.length) {
                x = row.moved(r.e);
                x.proof = proof;
            }
            return x;
        };
        string[] steps;
        if (!p.goes(s,steps)) return false;
        if (s.id == uint.max) {
            auto e = p.evaluation;
            auto v = s.value(e);
            foreach (_; 1 .. points) {
                if (v.kind != Kind.law || !v.parts.length) return fail("a failure in the loop");
                v = v.parts[0];
            }
            if (counts ? v.kind != Kind.exact && v.kind != Kind.real_ || !v.plain : v.kind != Kind.truth || !v.value.length) return fail("the value of the loop");
            if (counts) {
                x.value = v;
                if (v.kind == Kind.real_) x.value.value = v.form.expression;
            } else x.returned = v.holds;
            x.proof = Passage.chained(steps);
            return true;
        }
        auto n = node(s.id);
        if (n.op != BoundOp.apply || s.next.length) return fail("a round");
        auto r = p.reading(s.variables);
        string call = "calls";
        auto f = n.a;
        if (counted && !down.points) {
            auto k = node(f), index = k.op == BoundOp.apply ? Countdown.lower(r.e,k.b) : null;
            if (!index.length) return fail("another number of rounds");
            f = k.a;
            call = "recalled " ~ index;
        }
        auto g = r.e.term(f);
        if (g.kind != Kind.function_ || g.value != "g") return fail("another function");
        auto ids = components(n.b);
        if (ids.length != first.length) return fail("the next state");
        auto all = new string[ids.length];
        size_t k;
        foreach (i, part; parts) {
            final switch (part) {
                case Part.number: all[i] = r.e.evaluates(ids[i],counter(Row.next(r.e,number(r.e)),kinds[i])); break;
                case Part.rest:
                    auto y = r.e.term(ids[i]), z = row.moved(r.e);
                    if (y.kind == Kind.pair && y.value == z.value) all[i] = y.proof;
                    break;
                case Part.register:
                    if (next_ !is null) all[i] = r.e.evaluates(ids[i],next_(r.e));
                    else if (counts) {
                        OpenValue y;
                        if (!changed(r.e,ids[i],y)) return fail("a number");
                        all[i] = r.e.evaluates(ids[i],y);
                        x.next ~= y;
                    } else {
                        OpenValue y;
                        if (!constant(r,ids[i],sorts[k++],y,all[i])) return fail("a register");
                        x.next ~= y;
                    }
                    break;
            }
            if (!all[i].length) return fail(text("the next state: ",part));
        }
        x.calls = true;
        x.proof = Passage.chained(steps ~ ("(" ~ ns ~ call ~ " " ~ proved(all) ~ ")"));
        return true;
    }
    private Data one() { return Data(".one"); }
    private void left_(Reading* r, size_t places, bool fits) {
        auto j = r.e.exactVariable("j",Sort.natural), n = row.size(r.e), t = rationalForm(Q(places));
        auto here = Data.of(".add",Data.read(j.form.term),Data.read(t.term)), end = Data.read(n.form.term);
        auto cast_ = places == 1 ? "Nat.cast_one" : "Nat.cast_ofNat";
        if (fits) r.know(Data.of(".le",here,end),"(" ~ ns ~ "fits h rfl " ~ cast_ ~ " " ~ n.reading ~ ")");
        else r.know(Data.of(".le",Data.of(".add",end,one),here),"(" ~ ns ~ "misses h rfl " ~ cast_ ~ " " ~ n.reading ~ ")");
    }

    /* Finitely many states. */

    private static struct State { OpenValue[] registers; bool live, value; }
    private bool states(OpenValue[] start, out string[] stop, out string[] rounds, out State[] all) {
        all = [State(start,true)];
        size_t place(State x) {
            foreach (i, ref y; all) {
                if (y.live != x.live) continue;
                bool same = true;
                if (x.live) { foreach (k, ref z; y.registers) if (z.value != x.registers[k].value) same = false; }
                else same = y.value == x.value;
                if (same) return i;
            }
            all ~= x;
            return all.length-1;
        }
        for (size_t k; k < all.length; ++k) {
            if (all.length > 64) return fail("too many states");
            if (!all[k].live) {
                stop ~= "(fun h _ _ => " ~ ns ~ "ends rfl h)";
                rounds ~= "(fun h _ _ _ _ _ _ => " ~ ns ~ "ends rfl h)";
                machine.next ~= [cast(uint)k,cast(uint)k];
                continue;
            }
            Round x;
            row.forget;
            auto now = all[k].registers;
            Registers registers = (ref OpenEvaluation e) => now;
            if (!round(Place.last,registers,null,x) || x.calls) return fail("at the end");
            all[k].value = x.returned;
            stop ~= "(fun _ m g => " ~ x.proof ~ ")";
            uint[] next;
            string[2] proofs;
            foreach (bit; 0 .. 2) {
                row.known = [Row.Entry("hj",known(bit != 0),"hb")];
                row.counted = true;
                row.places = 1;
                row.there = (size_t k) => "hj";
                scope(exit) row.forget;
                if (!round(Place.inside,registers,(Reading* r) => within(r),x)) return fail("in a round");
                next ~= cast(uint)place(x.calls ? State(x.next,true) : State(null,false,x.returned));
                proofs[bit] = "(fun hb => " ~ ns ~ (x.calls ? "goes_on" : "goes_out") ~ " rfl " ~ x.proof ~ ")";
            }
            rounds ~= "(fun _ j hj m g => " ~ ns ~ "both_bits " ~ proofs[0] ~ " " ~ proofs[1] ~ ")";
            machine.next ~= next;
        }
        foreach (ref x; all) machine.accepting ~= x.value;
        return true;
    }
    // In a round there is a place left.
    private void within(Reading* r) {
        auto j = r.e.exactVariable("j",Sort.natural), n = row.size(r.e);
        auto end = Data.read(n.form.term);
        r.know(Data.of(".le",Data.of(".add",Data.read(j.form.term),one),end),"(" ~ ns ~ "next_le hj rfl " ~ n.reading ~ ")");
        if (!n.form.number) r.know(Data.of(".le",one,end),"(" ~ ns ~ "some_place hj " ~ n.reading ~ ")");
    }

    /* A number that every entry changes, in the same way in all rounds. */

    private bool numbers(out string stop, out string rounds) {
        Registers registers = (ref OpenEvaluation e) => [number == Sort.real_ ? e.realVariable("y") : e.exactVariable("y",number)];
        static bool fixed(string x) { return renameWord(x,"j","-") == x; }
        Round x;
        row.forget;
        if (!round(Place.last,registers,null,x) || x.calls) return fail("at the end");
        last = x.value;
        stop = "(fun y _ m g => " ~ x.proof ~ ")";
        string[2] proofs;
        foreach (bit; 0 .. 2) {
            row.known = [Row.Entry("hj",known(bit != 0),"hb")];
            row.counted = true;
            row.places = 1;
            row.there = (size_t k) => "hj";
            scope(exit) row.forget;
            if (!round(Place.inside,registers,(Reading* r) => within(r),x) || !x.calls || !fixed(x.next[0].value)) return fail("in a round");
            changes[bit] = x.next[0];
            proofs[bit] = "(fun hb => " ~ ns ~ "goes_on rfl " ~ x.proof ~ ")";
        }
        rounds = "(fun y _ j hj m g => " ~ ns ~ "both_bits " ~ proofs[0] ~ "\n      " ~ proofs[1] ~ ")";
        return true;
    }

    /* Numbers that go one up or one down, until they are below a barrier. */

    private bool heights(OpenValue start, out Q low, out string stop, out string rounds) {
        if (!start.form.number || !start.form.value.small) return false;
        OpenValue[] at(Q t) { return [OpenEvaluation.literal(t,Sort.integer)]; }
        Row.Entry entry(bool bit) { return Row.Entry("hj",known(bit),"hb"); }
        // One round for each value of the entry.
        bool both(Registers registers, out Round[2] x, void delegate(Reading*) @safe more = null) {
            foreach (bit; 0 .. 2) {
                row.known = [entry(bit != 0)];
                row.counted = true;
                row.places = 1;
                row.there = (size_t k) => "hj";
                scope(exit) row.forget;
                if (!round(Place.inside,registers,(Reading* r) { within(r); if (more !is null) more(r); },x[bit])) return false;
            }
            return true;
        }
        bool found;
        foreach (k; 0 .. 65) {
            low = start.form.value-Q(k);
            Round[2] x;
            auto values = at(low);
            if (!both((ref OpenEvaluation e) => values,x)) return false;
            bool up(size_t i) { return x[i].calls && x[i].next[0].form.number && x[i].next[0].form.value == low+Q(1); }
            if (!k) walk.flipped = up(0);
            auto down = walk.flipped ? 1 : 0;
            if (!up(1-down)) return false;
            if (!x[down].calls) { found = !x[down].returned; break; }
            if (!x[down].next[0].form.number || x[down].next[0].form.value != low-Q(1)) return false;
        }
        if (!found) return fail("no barrier");
        walk.from = (start.form.value-low).integer;
        // What is said at the end.
        size_t[] last;
        size_t all;
        foreach (h; 0 .. walk.from+65) {
            Round x;
            auto values = at(low+Q(h));
            if (!round(Place.last,(ref OpenEvaluation e) => values,null,x) || x.calls) return false;
            ++all;
            if (x.returned) last ~= h;
        }
        if (last.length != 1 && last.length != all) return fail("the last number");
        walk.ends = last.length == 1;
        walk.to = last[0];
        // The number at some height.
        OpenValue height(ref OpenEvaluation e, size_t more) {
            auto h = e.exactVariable("h",Sort.natural);
            foreach (_; 0 .. more) h = Row.next(e,h);
            return above(e,low,h);
        }
        string ending(size_t more, void delegate(Reading*) @safe facts, bool value) {
            Round x;
            return round(Place.last,(ref OpenEvaluation e) => [height(e,more)],facts,x) && !x.calls && x.returned == value ? x.proof : null;
        }
        void delegate(Reading*) @safe beside(bool above) {
            return (Reading* r) {
                auto h = r.e.exactVariable("h",Sort.natural), k = OpenEvaluation.literal(Q(walk.to),Sort.natural);
                auto x = Data.read((above ? k : h).form.term), y = Data.read((above ? h : k).form.term);
                r.know(Data.of(".le",Data.of(".add",x,one),y),"(" ~ ns ~ "next_le hh rfl rfl)");
            };
        }
        if (walk.ends) {
            Round x;
            if (!round(Place.last,(ref OpenEvaluation e) => [above(e,low,OpenEvaluation.literal(Q(walk.to),Sort.natural))],null,x) || x.calls || !x.returned) return false;
            auto below = walk.to ? ending(0,beside(false),false) : "-", above = ending(0,beside(true),false);
            if (!below.length || !above.length) return fail("the numbers beside the last one");
            stop = text("(",ns,"around (out := ",points > 1 ? ns ~ "success" : points ? "Distribution.Presentation.dirac" : "id",") (k := ",walk.to,") ",walk.to ? "(fun h hh m g => " ~ below ~ ")" : "(fun h hh => absurd hh (Nat.not_lt_zero h))","\n      (fun m g => ",x.proof,")\n      (fun h hh m g => ",above,"))");
        } else {
            auto p = ending(0,null,true);
            if (!p.length) return fail("the last number");
            stop = "(" ~ ns ~ "any_height (fun h _ _ => " ~ ns ~ "ends rfl h) (fun h _ m g => " ~ p ~ "))";
        }
        // The rounds. The next number is written with its height, too.
        string moves(bool lowest) {
            string[2] proofs;
            foreach (bit; 0 .. 2) {
                auto up = (bit == 0) == walk.flipped;
                Round x;
                row.known = [entry(bit != 0)];
                row.counted = true;
                row.places = 1;
                row.there = (size_t k) => "hj";
                scope(exit) row.forget;
                next_ = lowest && !up ? null : (ref OpenEvaluation e) => lowest ? above(e,low,OpenEvaluation.literal(Q(1),Sort.natural)) : height(e,up ? 2 : 0);
                scope(exit) next_ = null;
                if (!round(Place.inside,(ref OpenEvaluation e) => [lowest ? above(e,low,OpenEvaluation.literal(Q(0),Sort.natural)) : height(e,1)],(Reading* r) => within(r),x)) return null;
                if (x.calls != (next_ !is null) || !x.calls && x.returned) return null;
                proofs[bit] = "(fun hb => " ~ ns ~ (x.calls ? "goes_on" : "goes_out") ~ " rfl " ~ x.proof ~ ")";
            }
            return "_ j hj m g => " ~ ns ~ "both_bits " ~ proofs[0] ~ "\n      " ~ proofs[1] ~ ")";
        }
        auto lowest = moves(true), higher = lowest.length ? moves(false) : null;
        if (!higher.length) return fail("in a round");
        rounds = "(" ~ ns ~ "heights (fun h _ _ _ _ _ _ => " ~ ns ~ "ends rfl h)\n      (fun " ~ lowest ~ "\n      (fun h " ~ higher ~ ")";
        return true;
    }
    // The number `low + h`.
    private static OpenValue above(ref OpenEvaluation e, Q low, OpenValue h) {
        h.value = "((" ~ h.value ~ " : ℕ) : ℤ)";
        h.reading = h.reading == "rfl" ? "(Int.cast_natCast _)" : "((Int.cast_natCast _).trans " ~ h.reading ~ ")";
        return e.sum(OpenEvaluation.literal(low,Sort.integer),h,Sort.integer);
    }
    private Passage.Value next_; // how the next number is written

    /* A word. */

    // The proof for all rows whose next entries are these ones of the word.
    private string compared(size_t places) {
        void delegate(Reading*) @safe facts;
        if (alone is null) facts = (Reading* r) => left_(r,places,true);
        Round x;
        if (!round(Place.inside,null,facts,x)) {
            auto n = row.known.length;
            debug(cells) { import std.stdio : stderr; () @trusted { stderr.writeln("scan: ",places," places, ",n," known, asked ",row.asked," for ",row.place); }(); }
            if (!row.asked || row.place != n || n == places) return null;
            // The other value of the entry leads to the next round.
            string first(Passage.Value value, Passage.Value otherwise) {
                auto before = row.known, inside = text("h",n), here = text("b",n);
                row.known = before ~ Row.Entry(inside,otherwise,here);
                Round y;
                auto other = round(Place.inside,null,facts,y) && (alone is null ? y.calls : !y.calls && !y.returned);
                row.known = before ~ Row.Entry(inside,value,here);
                auto p = other ? compared(places) : null;
                row.known = before;
                return p.length ? text("(fun h",n," => ⟨fun b",n," => ",p,", fun b",n," => ",y.proof,"⟩)") : null;
            }
            if (letters !is null) {
                if (n >= many) return null;
                auto here = letter(n);
                return first(letterAt(n),(ref OpenEvaluation e) => OpenValue.passed("(!" ~ here ~ ")","rfl"));
            }
            foreach (bit; [true,false]) {
                word ~= bit;
                auto p = first(known(bit),known(!bit));
                if (p.length) return p;
                word.length = n;
            }
            return null;
        }
        // All letters of another row have to be read for this.
        if (letters !is null && row.known.length != many) return null;
        return !x.calls && x.returned ? x.proof : null;
    }
    /// A program without a loop can compare all entries of the row with a word.
    bool compares(Passage.State s, uint points) {
        this.points = points;
        auto e = way.evaluation;
        auto size = row.size(e);
        if (!size.form.number || size.form.value > Q(64) || size.form.value <= Q(0)) return false;
        auto n = cast(size_t)size.form.value.integer;
        alone = new Passage.State;
        *alone = s;
        row.places = n;
        row.there = (size_t k) => below(k,n);
        scope(exit) { row.forget; alone = null; }
        string p;
        bool found(Row* letters) {
            if (letters !is null && !spells(letters) || letters !is null && many != n) return false;
            word = null;
            row.known = null;
            p = compared(n);
            if (letters !is null) letters.forget;
            return p.length && (letters !is null || word.length == n);
        }
        bool any = found(null);
        foreach (x; way.rows.all) if (!any) any = found(x);
        if (!any) return false;
        looks = true;
        machine = substringAutomaton(word);
        proof = text("(",ns,"all_compared (word := ",written,") (out := fun b => ",point("b"),") (r := ",row.name,") (of_decide_eq_true rfl)\n      ",p,")");
        if (letters is null) event = "Distribution.Automaton.contains " ~ written;
        return letters !is null ? sought : turned;
    }
    private Passage.State* alone;
    private static string below(size_t k, size_t n) { return text("(of_decide_eq_true rfl : ",k," < ",n,")"); }
    // The word as Lean writes it.
    private string written() {
        string[] bits;
        foreach (x; word) bits ~= x ? "true" : "false";
        if (letters !is null) foreach (k; 0 .. many) bits ~= letter(k);
        return "[" ~ bits.join(", ") ~ "]";
    }
    // The law is that of the letters and the entries behind them.
    private bool sought() {
        if (row.lists.length > 1) return fail("several rows and a random word");
        proof = text("(Eq.trans ",proof,"\n      (congrArg (fun b : Bool => some ",point("b"),") (Distribution.Automaton.sought_rows ",letters.name," ",row.name,").symm))");
        return true;
    }
    // Whether another row can be the word: its length is a number, and its entries get names.
    private bool spells(Row* x) {
        letters = null;
        auto e = way.evaluation;
        auto size = x.size(e);
        if (x is row || x.lists.length > 1 || x.type != row.type || !size.form.number || size.form.value > Q(8) || size.form.value <= Q(0)) return false;
        letters = x;
        many = cast(size_t)size.form.value.integer;
        auto n = many;
        foreach (k; 0 .. n) x.known ~= Row.Entry(below(k,n),letterAt(k),"rfl");
        x.places = n;
        x.there = (size_t k) => below(k,n);
        return true;
    }
    private string letter(size_t k) { return text("(",letters.name," ⟨",k,", of_decide_eq_true rfl⟩)"); }
    private Passage.Value letterAt(size_t k) { return (ref OpenEvaluation e) => OpenValue.passed(letter(k),"rfl"); }
    private bool findsRow(out string proof) {
        foreach (x; way.rows.all) {
            if (!spells(x)) continue;
            auto found = finds(proof);
            x.forget;
            if (found && !left) return true;
        }
        letters = null;
        return false;
    }
    private bool finds(out string proof) {
        row.counted = true;
        row.there = (size_t k) => text("(",ns,"among ",k," h rfl)");
        scope(exit) row.forget;
        foreach (places; 1 .. 65) {
            word = null;
            row.known = null;
            row.places = places;
            if (letters !is null && places != many) continue;
            auto p = compared(places);
            if (!p.length) continue;
            if (letters is null && !word.length) return fail("no word");
            Round x;
            row.places = 0;
            if (!round(Place.inside,null,(Reading* r) => left_(r,places,false),x) || x.calls || x.returned) return fail("behind the last place");
            left = letters is null ? places-word.length : 0;
            proof = "⟨fun j h m g => " ~ p ~ ",\n      fun j h m g => " ~ x.proof ~ "⟩";
            return true;
        }
        return false;
    }

    /// Whether this is a loop of one of these forms.
    bool read(uint id, Passage.Variables outer) {
        this.outer = outer;
        // Whether the result is a number.
        auto type_ = way.b.type(way.b.at(id));
        for (points = 0; way.b.typePool.view(type_).kind == TypeKind.distribution; ++points) type_ = way.b.typePool.view(type_).fields[0];
        counts = way.b.typePool.scalarSort(type_,result) && result != Sort.boolean && result != Sort.complex;
        if (!open(id) || counts && sorts.length != 1) return fail("another program");
        auto r = way.reading(outer);
        auto starts = new string[first.length];
        OpenValue[] start;
        foreach (i, ref part; parts) {
            OpenValue x;
            if (part == Part.number) {
                starts[i] = r.e.evaluates(first[i],counter(OpenEvaluation.literal(Q(0),Sort.natural),kinds[i]));
                // The rest of the row tells the number of the round, too.
                if (!starts[i].length && parts.canFind(Part.rest)) { part = Part.register; sorts = kinds[i] ~ sorts; }
            }
            if (part == Part.rest) {
                x = r.e.term(first[i]);
                if (row.is_(x)) starts[i] = x.proof;
            } else if (part == Part.register && counts) {
                number = kinds[i];
                begins = first[i];
                if (!changed(r.e,first[i],x)) return fail("the first number");
                this.start = x;
                starts[i] = r.e.evaluates(first[i],x);
            } else if (part == Part.register) {
                if (!constant(r,first[i],kinds[i],x,starts[i])) return fail("the first state");
                start ~= x;
            }
            if (!starts[i].length) { debug(cells) fail(r.dumped(first[i],6)); return fail(text("the first ",part)); }
        }
        string enough;
        if (counted) {
            if (!down.points && !down.read(() => Stage.evaluation(way,outer))) return fail("the recursion");
            enough = down.enough(() => Stage.evaluation(way,around),row.size);
            if (!enough.length) return fail("the number of rounds");
        }
        auto e = way.evaluation;
        N = row.size(e).value;
        auto types = text(" (ι := Binding.Ty.denote ",way.b.leanType(type),") (δ := Binding.Ty.denote ",way.b.leanType(way.b.type(way.b.at(id))),")");
        auto loop = "(" ~ ns ~ "Loops." ~ (counted ? down.points ? "staged rfl rfl " ~ enough ~ " " : "counted rfl rfl " ~ down.started ~ "\n      " ~ enough ~ "\n      " ~ down.steps ~ "\n      " : (kernel ? "kernel" : "itself") ~ " rfl ") ~ proved(starts) ~ ")";
        string states_(string argument, OpenValue[] registers) { return "(fun (j : ℕ)" ~ argument ~ " => " ~ state(e,e.exactVariable("j",Sort.natural),"-",registers).value ~ ")"; }
        string list(T)(T[] xs) { return "![" ~ xs.join(", ") ~ "]"; }
        if (counts) {
            string stop, inner;
            if (!numbers(stop,inner)) return false;
            proof = text("(",ns,"Scans.value",types," (live := fun _ => true) (step := ",step,") (out := fun y : ",leanType(number)," => ",point(last.value),") (r := ",row.name,") (s := ",argument(this.start.value),")\n      ",
                states_(" (y : " ~ leanType(number) ~ ")",[OpenValue.passed("y","-")])," ",loop," rfl\n      ⟨",stop,",\n      ",inner,",\n      fun _ h _ => Bool.noConfusion h⟩)");
            return turned;
        }
        if (!sorts.length && !parts.canFind(Part.rest)) {
            string p;
            if (!finds(p) && !findsRow(p)) return fail("no search");
            looks = true;
            if (letters is null) machine = substringAutomaton(word);
            event = "Distribution.Automaton.contains " ~ written;
            proof = text("(",ns,"Finds.",left ? "first" : "value",types," (word := ",written,") (out := fun b => ",point("b"),") (r := ",row.name,") (t := ",left+(letters is null ? word.length : many),")",left ? text(" (k := ",left,")") : "","\n      ",states_("",null)," ",loop," (of_decide_eq_true rfl) rfl\n      ",p,")");
            if (letters !is null) return sought;
            return turned;
        }
        string[] stop, rounds;
        State[] all;
        if (!states(start,stop,rounds,all)) {
            Q low;
            string over, inner;
            if (sorts.length != 1 || sorts[0] != Sort.integer || !heights(start[0],low,over,inner)) return false;
            walks = true;
            auto height = OpenValue.passed(text("(",OpenEvaluation.literal(low,Sort.integer).value," + ((s.getD 0 : ℕ) : ℤ))"),"-");
            enum library = "Distribution.Ballot.";
            auto step = walk.flipped ? "(fun s b => " ~ library ~ "step s (!b))" : library ~ "step", accept = walk.ends ? text("(",library,"accept ",walk.to,")") : "Option.isSome";
            definitions = text("\ndef scanned (xs : List Bool) : Bool := ",accept," (xs.foldl ",step," (some ",walk.from,"))\n");
            event = "scanned";
            proof = text("(",ns,"Scans.value",types," (σ := Option ℕ) (live := Option.isSome) (step := ",step,") (out := fun s => ",point("(" ~ accept ~ " s)"),") (r := ",row.name,") (s := some ",walk.from,")\n      ",states_(" (s : Option ℕ)",[height])," ",loop," rfl\n      ⟨",over,",\n      ",inner,",\n      ",ns,"below_stays",walk.flipped ? "_flipped" : "","⟩)");
            return turned;
        }
        auto finite = text("Fin ",all.length);
        // The registers do not matter in a state in which nothing is read.
        OpenValue[] registers;
        foreach (i, sort; sorts) {
            string[] xs;
            foreach (ref x; all) xs ~= (x.live ? x.registers : start)[i].value;
            registers ~= OpenValue.passed(text("((",list(xs)," : ",finite," → ",sort == Sort.boolean ? "Bool" : sort == Sort.natural ? "ℕ" : sort == Sort.integer ? "ℤ" : "ℚ",") s)"),"-");
        }
        string[] zero, one, accepts, lives;
        foreach (i, ref x; all) {
            zero ~= text(machine.next[i][0]);
            one ~= text(machine.next[i][1]);
            accepts ~= text(x.value);
            lives ~= text(x.live);
        }
        definitions = text("\ndef moves : ",finite," → Bool → ",finite," := fun i b => (if b then ",list(one)," else ",list(zero),") i\ndef accepts : ",finite," → Bool := ",list(accepts),
            "\ndef scanned (xs : List Bool) : Bool := accepts (xs.foldl moves 0)\n");
        event = "scanned";
        string cases(string[] xs) {
            auto p = "Known.forall_nil";
            foreach_reverse (x; xs) p = "(Known.forall_cons " ~ x ~ "\n      " ~ p ~ ")";
            return p;
        }
        proof = text("(",ns,"Scans.value",types," (live := ",list(lives),") (step := moves) (out := fun s => ",point("(accepts s)"),") (r := ",row.name,") (s := 0)\n      ",states_(" (s : " ~ finite ~ ")",registers)," ",loop," rfl\n      ⟨",
            cases(stop),",\n      ",cases(rounds),",\n      of_decide_eq_true rfl⟩)");
        return turned;
    }
    // The value is said of the lists of the rows that were drawn.
    private bool turned() {
        if (row.listed == "rfl") return true;
        auto x = of("xs");
        proof = "(Eq.trans " ~ proof ~ "\n      (congrArg (fun xs : List Bool => some " ~ point(x) ~ ") " ~ row.listed ~ "))";
        return true;
    }
}
