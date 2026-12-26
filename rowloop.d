/// Rows whose entries do not depend on each other: a loop writes one in every
/// round, a function appends one to the row that it returned for the number
/// below, or the row is written out and nothing is drawn. What a round draws is
/// a program of its own (`Rows.Entry`). So the laws of finitely many results and
/// of densities are those of an entry, too. `RowLoop.lean` and `RowLaw.lean`
/// have the theorems.
module qsym.rowloop;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.cellproof : NumberProgram;
import qsym.choicereport : choiceOf;
import qsym.collected : outcomeType;
import qsym.cylinder : Leaf, Next, Node, Reading;
import qsym.densityreport : densityOf;
import qsym.drawdata : Definitions;
import qsym.evidence : one, zero;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort, Term;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.parameters : Cases;
import qsym.product : ProductPrinter;
import qsym.realdata : Data;
import qsym.realterm : RealForm, RealTerms, rationalForm;
import qsym.report : ObservedTerms, Report;
import qsym.rowproduct : lengthNames;
import qsym.samecalls : SameCalls;
import qsym.sharedproof : withNames;
import qsym.spec : Parameter;
import qsym.types : TypeId, TypeKind;
import std.algorithm : canFind, endsWith, startsWith;
import std.array : join, replace;
import std.conv : text;

@safe:

private alias Q = Rational;
private alias Kind = OpenValue.Kind;
private alias argument = OpenEvaluation.argument;
private enum ns = "Distribution.Rows.", rounds = "Distribution.Rounds.";

private string leanType(Sort s) { return s == Sort.natural ? "ℕ" : s == Sort.integer ? "ℤ" : s == Sort.rational ? "ℚ" : "ℝ"; }
private bool exact(Sort s) { return s == Sort.natural || s == Sort.integer || s == Sort.rational; }
/// A row is a pair of its length and a function for what stands at every place.
private bool isRow(Bindings b, TypeId t, out TypeId entry) {
    auto v = b.typePool.view(t);
    if (v.kind != TypeKind.tuple || v.fields.length != 2 || v.fields[0] != b.scalarType(Sort.natural)) return false;
    auto f = b.typePool.view(v.fields[1]);
    if (f.kind != TypeKind.function_ || f.fields[0] != b.scalarType(Sort.natural)) return false;
    entry = f.fields[1];
    return true;
}

private bool fail(string why) {
    debug(cells) { import std.stdio : stderr; () @trusted { stderr.writeln("row: ",why); }(); }
    return false;
}

/// How a program fills a row.
private struct Fill {
    Arena a;
    Bindings b;
    FunctionSyntax* syntax;
    bool marked;             // Its results are.

    string n, N;             // the length, as it is shown and for Lean
    Term count;
    Term[] lengths;
    TypeId entry;            // of what stands in the row
    string carrier;          // the same for Lean
    bool finite;             // An entry has finitely many values.
    NumberProgram program;   // of an entry
    OpenValue[string] values;
    Reading reading_;
    Term[] numbers;          // that the program of an entry depends on
    Cases.Given[] given;     // what is known of these
    string making, proof;    // the function that makes an entry, and the proof of `Filled`
    string recursion_;       // that the function of a loop which counts down has a value

    private uint input, inside, fuel = uint.max, recursion;
    private bool kernel, counted;
    private bool grows;      // The row is as long as the number of rounds that are over.
    private bool headed;     // A function of the length writes behind the row that it returns for one less.
    private TypeId type;     // of the state
    private uint[] parts;    // of the first state behind the number of the round
    private bool whole;      // This number is an integer.
    private size_t array;    // the part that is the row
    private string blank;    // what stands in it at the start
    private string starting; // the proof that this is so

    private BoundNode node(uint i) { return i == uint.max ? BoundNode.init : b.node(b.at(i)); }

    // The parts of a tuple that is written out.
    private uint[] components(uint id) {
        uint[] xs;
        auto n = node(id);
        for (; n.op == BoundOp.pair; n = node(id)) { xs ~= n.a; id = n.b; }
        if (n.op != BoundOp.vectorCons) return xs.length ? null : [id];
        for (; n.op == BoundOp.vectorCons; n = node(n.b)) xs ~= n.a;
        return n.op == BoundOp.vectorNil ? xs : null;
    }
    // A term without variables that are bound here.
    private bool closedTerm(uint id, out Term t) { return OpenEvaluation(a,b,null,null).closedTerm(id,t); }

    // Natural numbers in a condition that do not depend on the state.
    private void numbersIn(Term t, ref Term[] all) {
        Number n;
        if (a.sort(t) == Sort.natural) { if (!all.canFind(t)) all ~= t; }
        else if (b.literalNumber(t,n)) { if (n.im.zero && n.re.integral && n.re > Q(0)) numbersIn(a.number(n,Sort.natural),all); }
        else foreach (i; 0 .. a.view(t).arity) numbersIn(a.viewChild(t,i),all);
    }
    private void bounds(uint id, ref Term[] all) {
        Term t;
        if (closedTerm(id,t)) { numbersIn(t,all); return; }
        auto n = node(id);
        if (n.op == BoundOp.primitive) foreach (x; [n.a,n.b]) if (x != uint.max) bounds(x,all);
    }
    /// How long the row can be: it has this length from the beginning, or grows until a test of the loop fails.
    Term[] counts() {
        Term first;
        if (headed) return closedTerm(input,first) ? [first] : null;
        auto row = node(parts[array]);
        if (row.op != BoundOp.pair || !closedTerm(row.a,first)) return null;
        Number number;
        grows = b.literalNumber(first,number) && number.re.zero;
        if (!grows) return [first];
        Term[] all;
        for (auto n = node(inside); n.op == BoundOp.conditional; n = node(n.c)) bounds(n.a,all);
        return all;
    }

    bool open(uint id) {
        auto app = node(id), f = app.op == BoundOp.apply ? node(app.a) : BoundNode.init;
        input = app.b;
        if (f.op == BoundOp.apply) {
            // The function for a number that counts down.
            auto m = node(f.a).op == BoundOp.fixed ? node(node(f.a).a) : BoundNode.init, c = m.op == BoundOp.lambda ? node(m.a) : BoundNode.init;
            auto s = c.op == BoundOp.conditional ? node(c.c) : BoundNode.init, l = s.op == BoundOp.sequence ? node(s.b) : BoundNode.init;
            if (l.op != BoundOp.lambda || node(c.b).op != BoundOp.lambda || node(node(c.b).a).op != BoundOp.distributionZero) return false;
            counted = true;
            recursion = m.a;
            fuel = f.b;
            inside = l.a;
        } else {
            kernel = f.op == BoundOp.distributionKernel;
            if (!kernel && f.op != BoundOp.fixed) return false;
            auto g = node(f.a), s = !kernel ? g : g.op == BoundOp.lambda ? node(g.a) : BoundNode.init;
            if (s.op != BoundOp.lambda) return false;
            inside = s.a;
        }
        type = b.type(b.at(input));
        if (!counted && type == b.scalarType(Sort.natural)) {
            auto result = b.typePool.view(b.type(b.at(id))).fields[0];
            if (marked) result = b.typePool.view(result).fields[0];
            headed = grows = isRow(b,result,entry);
            return headed && entries;
        }
        auto all = components(input), t = b.typePool.view(type);
        if (t.kind != TypeKind.tuple || all.length != t.fields.length || all.length < 2) return false;
        whole = t.fields[0] == b.scalarType(Sort.integer);
        if (!whole && t.fields[0] != b.scalarType(Sort.natural)) return false;
        parts = all[1 .. $];
        array = size_t.max;
        foreach (i, x; t.fields[1 .. $]) {
            Sort s;
            if (isRow(b,x,entry)) {
                if (array != size_t.max) return false;
                array = i;
            } else if (b.typePool.scalarSort(x,s) && (exact(s) || s == Sort.real_)) registers ~= Register(i,s);
            else return false;
        }
        if (array == size_t.max) return false;
        isRow(b,t.fields[array+1],entry);
        return entries;
    }
    private bool entries() {
        finite = entry != b.scalarType(Sort.real_);
        carrier = ProductPrinter(a,b).carrier(entry);
        return carrier.length != 0;
    }
    private bool long_(Term length) {
        count = length;
        if (!lengthNames(a,count,*syntax,lengths,n,N)) return false;
        auto all_ = evaluation(new RealTerms).exactly(count);
        N = all_.value;
        return all_.known;
    }

    /* Numbers that change in the same way in every round. */

    private static struct Register {
        size_t part;
        Sort sort;
        enum Way { fixed, affine, geometric, power }
        Way way;
        Q factor;      // added, or multiplied with
        uint exponent;
        string step, proof; // a function, and what it does to the number
    }
    private Register[] registers;

    // Where a loop calls itself, and how many variables are bound there.
    private static struct Call { uint argument, depth; }
    private bool calls(uint id, uint depth, ref Call[] all) {
        auto place = depth+(counted ? 2 : 1);
        if (!b.depends(b.at(id),place)) return true;
        auto n = node(id);
        auto f = n.op == BoundOp.apply ? node(n.a) : BoundNode.init;
        if (counted && f.op == BoundOp.apply) f = node(f.a);
        if (f.op == BoundOp.variable && f.data == place) {
            if (b.depends(b.at(n.b),place) || all.length == 64) return false;
            foreach (x; all) if (x.argument == n.b && x.depth == depth) return true;
            all ~= Call(n.b,depth);
            return true;
        }
        if (n.op == BoundOp.lambda) return calls(n.a,depth+1,all);
        foreach (x; [n.a,n.b,n.c]) if (x != uint.max && !calls(x,depth,all)) return false;
        return true;
    }
    // How a register changes, which has to be the same for all calls.
    private bool steady(ref Register r, Call[] all) {
        foreach (i, c; all) {
            auto e = evaluation(new RealTerms);
            auto y = r.sort == Sort.real_ ? e.realVariable("y") : e.exactVariable("y",r.sort);
            auto xs = new OpenValue[parts.length];
            xs[r.part] = y;
            e.variables = new OpenValue[counted ? 2 : 1] ~ state(OpenValue.init,xs) ~ new OpenValue[c.depth];
            auto ids = components(c.argument);
            if (ids.length != parts.length+1) return false;
            auto x = e.term(ids[r.part+1]);
            if (!x.plain || !x.form.poly.known) return false;
            string value, reading;
            if (r.sort == Sort.real_) { value = x.form.expression; reading = "rfl"; }
            else {
                x = e.written(x.form,r.sort);
                if (!x.known) return false;
                value = x.value;
                reading = x.reading;
            }
            auto step = text("(fun y : ",leanType(r.sort)," => ",value,")");
            if (i) { if (step != r.step) return false; continue; }
            r.step = step;
            auto constant = Q(0);
            bool found;
            foreach (p; x.form.poly.parts) {
                if (!p.monomial.length) { constant = p.factor; continue; }
                if (found || p.monomial.length > 1 || p.monomial[0].variable != 0) return false;
                found = true;
                r.factor = p.factor;
                r.exponent = p.monomial[0].exponent;
            }
            if (!found) return false;
            RealForm target;
            if (r.exponent > 1) {
                if (!constant.zero || !r.factor.one) return false;
                r.way = Register.Way.power;
                target = e.reals.raised(y.form,r.exponent);
            } else if (r.factor.one) {
                r.way = constant.zero ? Register.Way.fixed : Register.Way.affine;
                r.factor = constant;
                target = e.reals.added(y.form,rationalForm(constant));
            } else {
                if (!constant.zero) return false;
                r.way = Register.Way.geometric;
                target = e.reals.multiplied(rationalForm(r.factor),y.form);
            }
            auto same = e.reals.equal(x.form,target);
            r.proof = "(fun y => " ~ (reading == "rfl" ? same : "(" ~ reading ~ ").trans " ~ same) ~ ")";
        }
        return true;
    }
    // Its value at the start, in round `j`, and behind it.
    private OpenValue register(ref OpenEvaluation e, Register r, At at) {
        auto s = first(e,r);
        if (!s.known || r.way == Register.Way.fixed || at == At.first) return s;
        auto j = e.reals.index("j"), q = rationalForm(r.factor), reals = e.reals;
        auto f = r.step ~ " " ~ argument(s.value), v = r.sort == Sort.real_ ? "(fun x : ℝ => x)" : "(fun x : " ~ leanType(r.sort) ~ " => (x : ℝ))";
        OpenValue x;
        x.kind = s.kind;
        x.plain = true;
        if (at == At.last) return OpenValue.passed("(" ~ ns ~ "after " ~ f ~ " " ~ argument(N) ~ ")","rfl");
        string rule, before;
        final switch (r.way) {
            case Register.Way.fixed: assert(0);
            case Register.Way.affine: rule = "affine"; x.form = reals.added(s.form,reals.multiplied(q,j)); break;
            case Register.Way.geometric: rule = "geometric"; x.form = reals.multiplied(s.form,reals.power(q,"j")); break;
            case Register.Way.power: rule = "power"; before = text(r.exponent," "); x.form = reals.power(s.form,text("(",r.exponent,power)); break;
        }
        x.value = "(" ~ ns ~ "after " ~ f ~ " j)";
        x.reading = "(" ~ ns ~ "after_" ~ rule ~ " (v := " ~ v ~ ") (f := " ~ r.step ~ ") " ~ before ~ (s.reading.length ? s.reading : "rfl") ~ " " ~ r.proof ~ " j)";
        if (at == At.round) return x;
        auto y = x;
        y.value = "(" ~ ns ~ "after " ~ f ~ " (j + 1))";
        string way;
        final switch (r.way) {
            case Register.Way.fixed: assert(0);
            case Register.Way.affine: way = "t + " ~ argument(q.expression); y.form = reals.added(x.form,q); break;
            case Register.Way.geometric: way = argument(q.expression) ~ " * t"; y.form = reals.multiplied(q,x.form); break;
            case Register.Way.power: way = text("t ^ ",r.exponent); y.form = reals.raised(x.form,r.exponent); break;
        }
        y.reading = "((" ~ r.proof ~ " " ~ x.value ~ ").trans (congrArg (fun t : ℝ => " ~ way ~ ") " ~ x.reading ~ "))";
        return y;
    }
    private OpenValue first(ref OpenEvaluation e, Register r) {
        auto x = e.term(parts[r.part]);
        if (!x.plain) return OpenValue.init;
        if (r.sort == Sort.real_) { x.value = x.form.expression; return x; }
        if (x.value.length && x.reading.length) return x;
        auto y = e.written(x.form,r.sort);
        if (!y.known) return y;
        y.proof = "(Known.exactly " ~ OpenEvaluation.castOf(r.sort) ~ "_injective " ~ x.proof ~ " " ~ y.reading ~ " " ~ e.reals.equal(x.form,y.form) ~ ")";
        return y;
    }

    /* States. */

    private enum At { first, round, next, last }
    private OpenEvaluation evaluation(RealTerms* reals) {
        auto e = OpenEvaluation(a,b,reals,null);
        e.lengths = lengths;
        e.functions = true;
        return e;
    }
    private Reading* reading(string rules = null) {
        auto r = new Reading(a,b);
        r.withFunctions;
        r.withNumbers = true;
        r.e.lengths = lengths;
        r.also = (string x) => named(r,x) != Term.init;
        if (rules.length) r.rules = rules;
        return r;
    }
    private enum power = " ^ j : ℕ)"; // behind the base of an exponent
    /// The number of a round.
    private OpenValue natural(ref OpenEvaluation e, At at) {
        if (at == At.last) return e.exactly(count);
        if (at == At.first) {
            auto x = OpenValue.number(Kind.exact,RealForm.numeral("0",".zero",Q(0)),null);
            x.value = "0";
            x.reading = "Nat.cast_zero";
            return x;
        }
        auto x = e.exactVariable("j",Sort.natural);
        if (at == At.next) {
            x.form = e.reals.added(x.form,rationalForm(Q(1)));
            x.value = "(j + 1)";
            x.reading = "(Nat.cast_succ j)";
        }
        return x;
    }
    private OpenValue rank(ref OpenEvaluation e, At at) {
        auto x = natural(e,at);
        if (!whole) return x;
        x.value = "((" ~ x.value ~ " : ℕ) : ℤ)";
        x.reading = x.reading == "rfl" ? "(Int.cast_natCast _)" : "((Int.cast_natCast _).trans " ~ x.reading ~ ")";
        return x;
    }
    private static OpenValue state(OpenValue rank, OpenValue[] xs) {
        // The last part is a vector.
        auto all = rank ~ xs, x = OpenValue.list(all[$-1 .. $]);
        foreach_reverse (y; all[0 .. $-1]) x = OpenValue.tuple(y,x);
        return x;
    }
    private OpenValue[] others(ref OpenEvaluation e, At at, string entries) {
        auto xs = new OpenValue[parts.length];
        foreach (r; registers) xs[r.part] = register(e,r,at);
        xs[array] = row(e,at,entries);
        return xs;
    }
    private OpenValue size(ref OpenEvaluation e, At at) { return grows ? natural(e,at) : e.exactly(count); }
    private OpenValue row(ref OpenEvaluation e, At at, string entries) {
        OpenValue f;
        f.kind = Kind.function_;
        f.value = "(" ~ ns ~ "cells " ~ blank ~ " " ~ argument(natural(e,at).value) ~ " " ~ entries ~ ")";
        f.proof = "rfl";
        f.at_ = &stands;
        return OpenValue.tuple(size(e,at),OpenValue.list([f]));
    }
    private string sigma() {
        auto e = evaluation(new RealTerms);
        return "(fun (j : ℕ) (ω : ℕ → " ~ carrier ~ ") => " ~ state(rank(e,At.round),others(e,At.round,"ω")).value ~ ")";
    }

    /* What stands at a place, before that of this round, there, or behind it. */

    private enum Where { outside, before, here, behind, beyond }
    private Where where;
    private OpenValue written(ref OpenEvaluation e, string name) {
        Sort s;
        if (!b.typePool.scalarSort(entry,s)) return OpenValue.passed(name,"rfl");
        return s == Sort.real_ ? e.realVariable(name) : exact(s) ? e.exactVariable(name,s) : OpenValue.passed(name,"rfl");
    }
    // In the row of a state.
    private OpenValue stands(ref OpenEvaluation e, OpenValue x, out string same) {
        if (where == Where.outside) return OpenValue.init;
        auto i = where == Where.here ? natural(e,At.round) : e.exactVariable("i",Sort.natural);
        if (x.form.poly.key != i.form.poly.key) return OpenValue.init;
        same = "(Known.exactly Nat.cast_injective " ~ x.proof ~ " rfl " ~ e.reals.equal(x.form,i.form) ~ ")";
        if (where == Where.before) {
            auto y = written(e,"(ω i)");
            y.proof = "(" ~ ns ~ "cells_before hi)";
            return y;
        }
        auto behind = "(" ~ ns ~ "cells_behind " ~ (where == Where.here ? "(Nat.le_refl j)" : "(Nat.le_of_lt hi)") ~ ")";
        if (where == Where.beyond || blankValue.absent) return OpenValue.missing(blankValue.absent ? behind : "(" ~ behind ~ ".trans (if_neg (Nat.not_lt.2 hn)))");
        auto y = again(e,blankValue,entry);
        if (!y.known) return y;
        y.proof = "(" ~ behind ~ ".trans (if_pos " ~ (where == Where.here ? "hj" : "hn") ~ "))";
        return y;
    }
    private OpenValue blankValue; // before the end
    // The same value over other atoms.
    private OpenValue again(ref OpenEvaluation e, OpenValue x, TypeId type) {
        with (Kind) switch (x.kind) {
            case real_: x.form = e.reals.read(x.form.expression); return x;
            case exact:
                Sort s;
                if (!b.typePool.scalarSort(type,s) || !x.form.number) return OpenValue.init;
                x.form = OpenEvaluation.literal(x.form.value,s).form;
                return x;
            case truth, other: return x;
            case pair, row:
                // The last part of a tuple is a vector.
                auto t = b.typePool.view(type);
                size_t place;
                bool all(ref OpenValue y) {
                    y.parts = y.parts.dup;
                    foreach (i, ref z; y.parts) {
                        if (y.kind == pair && i) return all(z);
                        z = again(e,z,t.fields[t.kind == TypeKind.tuple ? place++ : 0]);
                        if (!z.known) return false;
                    }
                    return true;
                }
                return all(x) ? x : OpenValue.init;
            default: return OpenValue.init;
        }
    }

    // The body of a function at such a place, which has a value or none.
    private bool at(Reading* r, uint body, Where w, out OpenValue x) {
        auto before = where;
        where = w;
        scope(exit) where = before;
        auto j = w == Where.outside || w == Where.beyond ? OpenValue.init : natural(r.e,At.round), n = r.e.exactly(count), i = w == Where.here ? j : r.e.exactVariable("i",Sort.natural);
        Data form(OpenValue y) { return Data.read(y.form.term); }
        auto next = (OpenValue y, OpenValue z) => Data.of(".le",Data.of(".add",form(y),one),form(z));
        Node read() {
            Data c;
            bool found = r.value(body,x,c);
            if (w == Where.here) needed = c;
            return found && !c.known && (x.absent || x.value.length) ? Node("-") : Node.init;
        }
        Node inner() {
            final switch (w) {
                case Where.outside: return r.under(next(i,n),true,"(" ~ ns ~ "next_le hn rfl " ~ n.reading ~ ")",&read);
                case Where.before: return r.under(next(i,j),true,"(" ~ ns ~ "next_le hi rfl rfl)",&read);
                case Where.here: return read;
                case Where.behind: return r.under(next(j,i),true,"(" ~ ns ~ "next_le hi rfl rfl)",() => r.under(next(i,n),true,"(" ~ ns ~ "next_le hn rfl " ~ n.reading ~ ")",&read));
                case Where.beyond: return r.under(Data.of(".le",form(n),form(i)),true,"(" ~ ns ~ "least_le hn " ~ n.reading ~ " rfl)",&read);
            }
        }
        return r.within(r.environment(i),&inner).known;
    }
    private Data needed; // a condition that the entry of a round depends on
    private uint function_(uint id) {
        // `(n, λ(i). …)`
        auto row = node(id), f = row.op == BoundOp.pair ? node(row.b) : BoundNode.init;
        auto g = f.op == BoundOp.vectorCons ? node(f.a) : BoundNode.init;
        return g.op == BoundOp.lambda ? g.a : uint.max;
    }
    // Nothing stands in it.
    private bool nothing(uint body, out string p) {
        auto r = reading;
        auto i = r.e.exactVariable("i",Sort.natural);
        OpenValue x;
        auto found = r.within(r.environment(i),() {
            Data c;
            return r.value(body,x,c) && !c.known && x.absent ? Node("-") : Node.init;
        }).known;
        p = "(congrArg some (" ~ ns ~ "cells_first (fun i => " ~ x.proof ~ ")))";
        return found;
    }
    // The row at the start.
    private bool empty() {
        auto body = function_(parts[array]);
        if (body == uint.max) return false;
        if (grows) {
            blank = "(fun _ => none)";
            blankValue = OpenValue.missing(null);
            return nothing(body,starting);
        }
        auto r = reading, q = reading;
        OpenValue x, y;
        if (!at(r,body,Where.outside,x) || !at(q,body,Where.beyond,y) || !y.absent) return false;
        blankValue = x;
        blank = x.absent ? "(fun _ => none)" : "(fun i => if i < " ~ N ~ " then some " ~ argument(x.value) ~ " else none)";
        starting = "(congrArg some (" ~ ns ~ "cells_first (fun i => (Nat.lt_or_ge i " ~ argument(N) ~ ").elim (fun hn => " ~ x.proof ~ (x.absent ? "" : ".trans (if_pos hn).symm") ~ ") (fun hn => " ~
            y.proof ~ (x.absent ? "" : ".trans (if_neg (Nat.not_lt.2 hn)).symm") ~ "))))";
        return true;
    }
    // The row of the next state, with the entry that is new in it.
    private string next(Reading* r, uint id, out OpenValue v) {
        auto body = function_(id);
        if (body == uint.max) return null;
        auto size = r.e.evaluates(node(id).a,size(r.e,At.next));
        if (!size.length) return null;
        // The atoms of the variable `i` do not outlive its scope.
        auto atoms = r.e.reals.atoms.length;
        OpenValue x, y, z;
        if (!at(r,body,Where.before,x)) return null;
        // Entries that were written before stay the same, and those behind them, too.
        auto old = written(r.e,"(ω i)");
        if (x.kind != old.kind) return null;
        if (x.kind == Kind.other) { if (x.value != old.value) return null; }
        else {
            if (x.form.poly.key != old.form.poly.key) return null;
            if (x.kind == Kind.real_) x.proof = r.e.shown(x,old.form);
        }
        r.e.reals.forget(atoms);
        if (!at(r,body,Where.here,v) || v.absent) return null;
        atoms = r.e.reals.atoms.length;
        if (!at(r,body,Where.behind,y) || !at(r,body,Where.beyond,z)) return null;
        r.e.reals.forget(atoms);
        if (!z.absent || y.absent != blankValue.absent || !y.absent && y.value != blankValue.value) return null;
        return "(Known.pair " ~ size ~ " (Known.cons (congrArg some (" ~ ns ~ "cells_write (fun i hi => " ~ x.proof ~ ") " ~ v.proof ~ " (fun i hi => (Nat.lt_or_ge i " ~ argument(N) ~ ").elim (fun hn => " ~
            y.proof ~ (y.absent ? "" : ".trans (if_pos hn).symm") ~ ") (fun hn => " ~ z.proof ~ (y.absent ? "" : ".trans (if_neg (Nat.not_lt.2 hn)).symm") ~ ")))) Known.nil))";
    }

    /* Calls. */

    private void enter(Reading* r, At at) {
        auto s = OpenEvaluation.bound(state(rank(r.e,at),others(r.e,at,"ω"))), g = OpenEvaluation.functionVariable("g");
        r.e.variables = [g] ~ (counted ? [below(r.e)] : null) ~ s;
    }
    // The number of a loop that counts down.
    private static OpenValue below(ref OpenEvaluation e) {
        auto m = e.exactVariable("m",Sort.natural);
        m.form = e.reals.added(m.form,rationalForm(Q(1)));
        m.value = "(m + 1)";
        m.reading = "(Nat.cast_succ m)";
        return OpenEvaluation.bound(m);
    }
    // The state of a call, as it is behind this round.
    private string following(Reading* r, uint id, out OpenValue v) {
        auto ids = components(id);
        if (ids.length != parts.length+1) return null;
        auto all = new string[ids.length];
        all[0] = r.e.evaluates(ids[0],rank(r.e,At.next));
        if (!all[0].length) return null;
        foreach (x; registers) {
            auto y = register(r.e,x,At.next);
            all[x.part+1] = becomes(r.e,ids[x.part+1],y);
            if (!all[x.part+1].length) return null;
        }
        all[array+1] = next(r,ids[array+1],v);
        if (!all[array+1].length) return null;
        return together(all);
    }
    private static string becomes(ref OpenEvaluation e, uint id, OpenValue y) {
        auto p = e.evaluates(id,y);
        return p.length && y.kind == Kind.real_ && y.reading.length ? "(" ~ p ~ ".trans (congrArg some " ~ y.reading ~ ".symm))" : p;
    }
    private static string together(string[] all) {
        auto p = "(Known.cons " ~ all[$-1] ~ " Known.nil)";
        foreach_reverse (x; all[0 .. $-1]) p = "(Known.pair " ~ x ~ " " ~ p ~ ")";
        return p;
    }
    // The function that is called, or the number for which it is asked.
    private bool itself(Reading* r, uint f, out string index) {
        if (counted) {
            auto k = node(f);
            if (k.op != BoundOp.apply) return false;
            index = lower(r.e,k.b);
            f = k.a;
            if (!index.length) return false;
        }
        auto g = r.e.term(f);
        return g.kind == Kind.function_ && g.value == "g";
    }
    // `m sub 1`
    private static string lower(ref OpenEvaluation e, uint id, string name = "m") {
        auto m = e.exactVariable(name,Sort.natural), x = e.term(id);
        if (x.kind != Kind.exact || !x.plain || x.form.poly.key != m.form.poly.key) return null;
        return "(Known.exactly Nat.cast_injective " ~ x.proof ~ " rfl " ~ e.reals.equal(x.form,m.form) ~ ")";
    }
    private Node called(Reading* r, uint id, Next next) {
        auto n = node(id);
        string index;
        if (!next.last || !itself(r,n.a,index)) return Node.init;
        OpenValue v;
        needed = Data.init;
        auto p = following(r,n.b,v);
        if (!p.length) return needed.known ? r.either(needed,() => called(r,id,next)) : Node.init;
        return result(r,v,"(" ~ (counted ? ns ~ "recalls " ~ index : rounds ~ "called") ~ " " ~ p ~ " (next " ~ argument(v.value) ~ "))");
    }
    // The leaf for an entry.
    private Node result(Reading* r, OpenValue v, string p) {
        Leaf l;
        if (!finite) {
            if (v.kind != Kind.real_) return Node.init;
            auto t = r.overDraws(v.form.term);
            if (!t.known) return Node.init;
            l.results = [t];
            l.numbers = [t.polynomial];
            return Node("(.point [] [" ~ t.toString ~ "])",p,[l]);
        }
        size_t i;
        while (i < outcomes.length && outcomes[i].value != v.value) ++i;
        if (i == outcomes.length) {
            if (!settled(r,v) || i == 64) return Node.init;
            outcomes ~= v;
        }
        l.label = [text("(true, ",i,")")];
        return Node(text("(.point [(true, ",i,")] [])"),p,[l]);
    }
    private OpenValue[] outcomes; // of an entry
    // The numbers in it over the parameters.
    private static bool settled(Reading* r, ref OpenValue x) {
        with (Kind) switch (x.kind) {
            case truth: return x.value.length != 0;
            case real_, exact:
                if (!x.plain) return false;
                auto t = r.overDraws(x.form.term);
                x.data = t.toString;
                return t.known && t.closed;
            case pair, row:
                x.parts = x.parts.dup;
                foreach (ref y; x.parts) if (!settled(r,y)) return false;
                return true;
            default: return false;
        }
    }

    /* The proofs. */

    private static Leaf lost() {
        Leaf l;
        l.label = ["(false, 0)","(false, 0)"];
        return l;
    }
    private enum failed = "(.point [(false, 0), (false, 0)] [])";
    // In a round there are places left, and so there is at least one.
    private Node inside_(Reading* r, scope Node delegate() @safe f) {
        auto here = natural(r.e,At.round), end = r.e.exactly(count);
        auto reached = Data.of(".le",Data.of(".add",Data.read(here.form.term),one),Data.read(end.form.term)), some = Data.of(".le",one,Data.read(end.form.term));
        return r.under(reached,true,"(" ~ ns ~ "next_le hj rfl " ~ end.reading ~ ")",() => end.form.number ? f() : r.under(some,true,"(" ~ ns ~ "some_place hj " ~ end.reading ~ ")",f));
    }
    // What the program of an entry depends on, and what it returns.
    private bool program_(Reading* r, Node round) {
        reading_ = *r;
        if (!NumberProgram.part(round,false,r.parameters,"-","-",program)) return fail("the program of a round");
        known(r,natural(r.e,At.round),r.e.exactly(count));
        program.parameters = r.parameters;
        foreach (x; r.parameters) numbers ~= named(r,x);
        if (finite) {
            string[] vs;
            foreach (i, v; outcomes) { vs ~= v.value; values[text("(true, ",i,")")] = v; }
            making = text("(fun v => [",vs.join(", "),"].getD (v.getD 0 (false, 0)).2.toNat ",argument(vs[0]),")");
        } else program.everywhere = false;
        return true;
    }
    private static string over(Reading* r, string proof) {
        return (r.parameters.length ? "letI : RealTerm.Values := .of [" ~ r.parameters.join(", ") ~ "]\n        " : "") ~ proof;
    }
    private string done(string proof) {
        return "(" ~ ns ~ "Filled.done (mark := " ~ mark ~ ") " ~ (blankValue.absent ? "(fun _ _ => rfl)" : "(fun _ hn => if_neg (Nat.not_lt.2 hn))") ~ " " ~ proof ~ ")";
    }

    /* A recursion that writes behind what it returns for the number below. */

    private OpenValue marks(OpenValue x) { return marked ? Reading.law("(Distribution.Presentation.dirac " ~ x.value ~ ")",null,[x]) : x; }
    private string drawn; // the program behind the call
    private Node before(Reading* r, uint id, Next next) {
        auto n = node(id);
        auto index = lower(r.e,n.b,"j");
        auto g = r.e.term(n.a);
        if (!index.length || g.kind != Kind.function_ || g.value != "g") return Node.init;
        auto x = next.run(marks(row(r.e,At.round,"ω")));
        if (!x.known) return x;
        auto fails = ns ~ "nothing";
        if (marked) {
            auto z = next.run(Reading.law("(Distribution.Presentation.zero : Distribution.D (" ~ ns ~ "Row " ~ carrier ~ "))",null,null));
            if (z.term != failed) return Node.init;
            fails = "(" ~ ns ~ "only " ~ z.proof ~ ")";
        }
        drawn = x.term;
        x.proof = "(" ~ rounds ~ "called " ~ index ~ " (before _ " ~ fails ~ " (fun ω f tame next =>\n        " ~ withNames(x.proof,"s") ~ ")))";
        return x;
    }
    private bool extends() {
        blank = "(fun _ => none)";
        blankValue = OpenValue.missing(null);
        // For zero.
        auto r = reading;
        void enter(At at) { r.e.variables = [OpenEvaluation.functionVariable("g"),OpenEvaluation.bound(natural(r.e,at))]; }
        enter(At.first);
        r.e.rows = (uint id) {
            auto body = function_(id);
            string p;
            if (body == uint.max || !nothing(body,p)) return OpenValue.init;
            auto length = r.e.evaluates(node(id).a,size(r.e,At.first)), x = row(r.e,At.first,"ω");
            x.proof = "(Known.pair " ~ length ~ " (Known.cons " ~ p ~ " Known.nil))";
            return length.length ? x : OpenValue.init;
        };
        auto x = r.e.point(inside);
        if (x.kind != Kind.law || !x.parts.length || x.parts[0].value != marks(row(r.e,At.first,"ω")).value) return fail("for zero");
        auto start = x.proof;
        // The next number.
        r = reading;
        enter(At.next);
        r.tame = "tame";
        OpenValue longer(OpenValue v) {
            auto y = row(r.e,At.next,"(Function.update ω j " ~ argument(v.value) ~ ")");
            y.parts[1].parts[0].parts = [v];
            return y;
        }
        r.e.rows = (uint id) {
            OpenValue v, y;
            needed = Data.init;
            auto p = next(r,id,v);
            if (!p.length) {
                if (needed.known) y.data = needed.toString;
                return y;
            }
            y = longer(v);
            y.proof = p;
            return y;
        };
        r.call = (uint id, Next next) => before(r,id,next);
        auto finish = Next((OpenValue y) {
            if (marked) {
                if (y.kind != Kind.law) return Node.init;
                if (!y.parts.length) return Node(failed,"(failed _ rfl)",[lost]);
                y = y.parts[0];
            }
            if (y.kind != Kind.pair || y.parts[1].kind != Kind.row || !y.parts[1].parts.length || !y.parts[1].parts[0].parts.length) return Node.init;
            auto v = y.parts[1].parts[0].parts[0];
            return y.value == longer(v).value ? result(r,v,"(next " ~ argument(v.value) ~ ")") : Node.init;
        },() => cast(string)null,true);
        auto round = inside_(r,() => r.run(inside,finish));
        if (!round.known || round.term != drawn) return fail("the next number");
        auto q = reading(rounds ~ "All.");
        q.e.variables = [OpenEvaluation.functionVariable("g"),OpenEvaluation.bound(natural(q.e,At.next))];
        string same;
        auto calls = SameCalls(b,q,0,(uint call, ref Data c) {
            auto index = lower(q.e,node(call).b,"j");
            return index.length ? index ~ " hs" : null;
        });
        inside_(q,() { same = calls.of(inside); return Node(same.length ? "-" : null); });
        if (!same.length) return fail("not the same");
        if (!program_(r,round)) return false;
        auto e = evaluation(new RealTerms);
        auto N_ = e.evaluates(input,e.exactly(count));
        if (!N_.length) return fail("the number");
        proof = done("(" ~ ns ~ "Grows.counted " ~ (kernel ? "(.inl rfl)" : "(.inr rfl)") ~ " rfl " ~ N_ ~ " (fun n ω => " ~ mark ~ " (n, ![" ~ ns ~ "cells (fun _ => none) n ω])) rfl" ~
            "\n      ⟨fun g ω => " ~ start ~ ",\n      fun j hj g T u U failed before =>\n        " ~ over(r,withNames(round.proof)) ~ ",\n      fun j hj g h hs =>\n        " ~ over(q,withNames(same)) ~ "⟩)");
        return true;
    }

    /// Whether the row `id` is written out. Its entries are not drawn. The proof
    /// begins with that of the point, which is `pointed` of the proof of the row.
    bool certain(uint id, scope string delegate(string) @safe pointed) {
        Term length;
        if (!isRow(b,b.type(b.at(id)),entry) || !entries || node(id).op != BoundOp.pair || !closedTerm(node(id).a,length) || !long_(length)) return false;
        // Short rows are written out in other reports.
        auto body = function_(id);
        Number number;
        if (body == uint.max || b.literalNumber(length,number) && number.re <= Q(128)) return false;
        // The value at every place, and that there is none behind the end.
        auto e = evaluation(new RealTerms);
        auto size = e.evaluates(node(id).a,e.exactly(count));
        auto r = reading, q = reading, s = reading;
        OpenValue x, y, v;
        if (!size.length || !at(q,body,Where.beyond,y) || !y.absent) return false;
        if (!at(r,body,Where.outside,x) || x.absent) return false;
        auto round = inside_(s,() => at(s,body,Where.here,v) && !v.absent ? result(s,v,"rfl") : Node.init);
        if (!round.known || !program_(s,round)) return fail("the value of a row");
        auto value = v.value;
        proof = "(" ~ ns ~ "Filled.certain (mark := " ~ mark ~ ") (fun j => " ~ value ~ ") " ~ pointed("(Known.pair " ~ size ~ " (Known.cons rfl Known.nil))") ~
            "\n      (fun i => (Nat.lt_or_ge i " ~ argument(N) ~ ").elim (fun hn => " ~ x.proof ~ ".trans (if_pos hn).symm) (fun hn => " ~ y.proof ~ ".trans (if_neg (Nat.not_lt.2 hn)).symm))" ~
            "\n      (fun j hj f u => rfl))";
        return true;
    }

    /// Whether this is such a loop, with the program of its entries.
    bool read(Term length) {
        Call[] all;
        if (!long_(length)) return fail("another length");
        if (headed) return extends;
        if (!calls(inside,0,all) || !all.length) return fail("no calls");
        foreach (ref r; registers) if (!steady(r,all)) return fail("a register");
        if (!empty) return fail("the row at the start");
        // The first state, and what is returned at the end.
        auto e = evaluation(new RealTerms);
        auto starts = new string[parts.length+1];
        starts[0] = e.evaluates(input == uint.max ? input : components(input)[0],rank(e,At.first));
        foreach (r; registers) { auto x = first(e,r); starts[r.part+1] = r.sort == Sort.real_ ? e.shown(x,x.form) : becomes(e,parts[r.part],x); }
        auto size = e.evaluates(node(parts[array]).a,size(e,At.first));
        starts[array+1] = size.length ? "(Known.pair " ~ size ~ " (Known.cons " ~ starting ~ " Known.nil))" : null;
        foreach (x; starts) if (!x.length) return fail("the first state");
        auto r = reading;
        enter(r,At.last);
        OpenValue x;
        Data c;
        if (!r.value(inside,x,c) || c.known || x.kind != Kind.law || !x.parts.length) return fail("the end");
        auto stop = x.proof;
        x = x.parts[0];
        if (marked) {
            if (x.kind != Kind.law || !x.parts.length) return false;
            x = x.parts[0];
        }
        if (x.value != row(r.e,At.last,"ω").value) return fail("another result");
        // A round.
        r = reading;
        enter(r,At.round);
        r.tame = "tame";
        r.call = (uint id, Next next) => called(r,id,next);
        auto finish = Next((OpenValue x) => marked && x.kind == Kind.law && !x.parts.length ? Node(failed,"(failed _ rfl)",[lost]) : Node.init,() => cast(string)null,true);
        auto round = inside_(r,() => r.run(inside,finish));
        if (!round.known) return fail("a round");
        string same;
        if (!counted) {
            auto q = reading(rounds ~ "All.");
            scope(success) same = over(q,withNames(same));
            enter(q,At.round);
            auto calls = SameCalls(b,q,0,(uint call, ref Data c) {
                OpenValue v;
                needed = Data.init;
                auto p = following(q,node(call).b,v);
                if (!p.length) c = needed;
                return p.length ? p ~ " (hs " ~ argument(v.value) ~ ")" : null;
            });
            inside_(q,() { same = calls.of(inside); return Node(same.length ? "-" : null); });
            if (!same.length) return fail("not the same");
        }
        if (!program_(r,round)) return false;
        auto fills = "⟨fun m g ω => " ~ stop ~ ",\n      fun j hj m g ω T f u tame next failed =>\n        " ~ over(r,withNames(round.proof)) ~ "⟩";
        auto start = "(fun ω => " ~ together(starts) ~ ")";
        if (counted) {
            string counts;
            if (!steps(counts)) return fail("the recursion");
            proof = "(" ~ ns ~ "Fills.counted rfl rfl " ~ enough ~ "\n      " ~ counts ~ "\n      " ~ sigma ~ "\n      " ~ start ~ "\n      " ~ fills ~ ")";
            recursion_ = "(" ~ ns ~ "Counts.defined rfl " ~ started ~ "\n      " ~ counts ~ ")";
        } else proof = "(" ~ ns ~ "Fills.loop " ~ (kernel ? "(.inl rfl)" : "(.inr rfl)") ~ " rfl\n      " ~ sigma ~ "\n      " ~ start ~ "\n      " ~ fills ~ "\n      (fun j hj g h ω hs =>\n        " ~ same ~ "))";
        proof = done(proof);
        return true;
    }
    string mark() { return marked ? "Distribution.Presentation.dirac" : "(fun x => x)"; }
    string failure() { return marked ? "(some Distribution.Presentation.zero)" : "none"; }

    /* A recursion on natural numbers that has the loop as its values. */

    private string started, enough;
    private bool steps(out string all) {
        // The number at the start is enough.
        auto e = evaluation(new RealTerms);
        auto x = e.term(fuel);
        if (x.kind != Kind.exact || !x.plain) return false;
        auto y = x.value.length && x.reading.length ? x : e.written(x.form,Sort.natural);
        if (!y.known) return false;
        started = "(Known.exactly Nat.cast_injective " ~ x.proof ~ " " ~ y.reading ~ " " ~ e.reals.equal(x.form,y.form) ~ ")";
        auto n = e.exactly(count), d = e.reals.subtracted(e.reals.subtracted(x.form,n.form),rationalForm(Q(1)));
        auto least = e.reals.ordered(RealForm.numeral("0",".zero",Q(0)),d,false);
        if (!least.length) return false;
        enough = started ~ "\n      (" ~ ns ~ "enough " ~ n.reading ~ " " ~ y.reading ~ " " ~ e.reals.equal(x.form,y.form) ~ " " ~ least ~ ")";
        // What the function is for zero, and for other numbers.
        auto c = node(recursion);
        auto z = evaluation(new RealTerms);
        z.variables = [OpenValue.init,OpenEvaluation.bound(natural(z,At.first))];
        auto none = z.term(c.a);
        auto f = evaluation(new RealTerms);
        f.variables = [OpenEvaluation.functionVariable("k"),below(f)];
        auto some = f.term(c.a);
        auto s = node(c.c);
        auto g = evaluation(new RealTerms);
        g.variables = [OpenEvaluation.functionVariable("(fun _ : ℕ => some g)"),below(g)];
        auto call = node(s.a);
        auto index = call.op == BoundOp.apply && node(call.a).op == BoundOp.variable && node(call.a).data == 1 ? lower(g,call.b) : null;
        if (!none.holds || !some.fails || !index.length) return false;
        auto same = congruent(c.c,f);
        if (!same.length) return false;
        all = "⟨fun k => Known.chosen_true _ " ~ none.proof ~ " rfl,\n      fun k m => " ~ rule("same_cases","rfl " ~ same) ~ ",\n      fun g m => Known.chosen_false _ " ~ some.proof ~ " (" ~ ns ~ "follows (Known.called rfl " ~ index ~ "))⟩";
        return true;
    }
    private static string rule(string name, string x) { return "(" ~ ns ~ name ~ " " ~ x ~ ")"; }
    // The same value for a function that has the value at `m` everywhere, if it is only asked for this one.
    private string congruent(uint id, ref OpenEvaluation e) {
        auto place = cast(uint)e.variables.length-1;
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
                if (k.op != BoundOp.lambda || depends(n.a)) return null;
                auto real_ = b.typePool.view(b.type(b.at(id))).fields[0] == b.scalarType(Sort.real_) ? "_real" : "";
                auto p = under(k.a);
                return p.length ? rule("same_next" ~ real_,"(fun _ => " ~ p ~ ")") : null;
            case BoundOp.distributionAdd:
                auto p = congruent(n.a,e), q = p.length ? congruent(n.b,e) : null;
                return q.length ? "(congrArg₂ Distribution.addValue " ~ p ~ " " ~ q ~ ")" : null;
            case BoundOp.distributionScale: return depends(n.a) ? null : wrapped(rounds ~ "same_scale",congruent(n.b,e));
            case BoundOp.distributionWeight: return depends(n.a) ? null : wrapped(rounds ~ "same_weight",congruent(n.b,e));
            case BoundOp.guard: return depends(n.a) ? null : wrapped(rounds ~ "same_guard",congruent(n.b,e));
            default: return null;
        }
    }

    /* The numbers that an entry depends on. */

    /// The variable for the place of an entry in what is shown.
    Term index() { return a.variable(Sort.natural,cast(uint)syntax.scalar.variables.length); }
    private Term real_(Term t) {
        auto s = a.sort(t);
        if (s == Sort.natural) { t = a.call(Builtin.castNZ,[t]); s = Sort.integer; }
        if (s == Sort.integer) { t = a.call(Builtin.castZQ,[t]); s = Sort.rational; }
        return s == Sort.rational ? a.call(Builtin.castQR,[t]) : t;
    }
    // One of the atoms, as it is shown.
    private Term named(Reading* r, string expression) {
        import std.conv : to;
        if (auto t = expression in r.e.closedTerms) return real_(*t);
        if (expression.startsWith("(ξ.real ")) return a.variable(Sort.real_,expression["(ξ.real ".length .. $-1].to!uint);
        foreach (ref x; r.e.reals.atoms) if (x.expression == expression) {
            if (x.name == "index") return x.index == "j" ? real_(index) : Term.init;
            if (x.name != "power") return Term.init;
            auto exponent = index;
            if (x.index != "j") {
                if (!x.index.startsWith("(") || !x.index.endsWith(power)) return Term.init;
                exponent = a.call(Builtin.powNN,[a.number(Number(cast(long)x.index[1 .. $-power.length].to!uint),Sort.natural),index]);
            }
            auto q = x.argument.value;
            if (x.argument.number && q.integral && q > Q(0)) return real_(a.call(Builtin.powNN,[a.number(Number(q),Sort.natural),exponent]));
            auto below = x.argument.number ? a.real_(q) : named(r,x.argument.expression);
            return below == Term.init ? below : a.call(Builtin.powRN,[below,exponent]);
        }
        return Term.init;
    }
    // Facts about them that hold in every round.
    private void known(Reading* r, OpenValue j, OpenValue n) {
        auto all = r.parameters.length;
        bool present(string x) { return r.parameters[0 .. all].canFind(x); }
        void add(string condition, string proof) {
            auto c = r.overDraws(condition);
            if (c.known) given ~= Cases.Given(c,proof);
        }
        auto J = j.form.term, L = n.form.term;
        foreach (i; 0 .. r.e.reals.atoms.length) {
            auto x = r.e.reals.atoms[i];
            if (!present(x.expression)) continue;
            auto t = r.e.reals.atomForm(i).term;
            if (x.sign.length) add("(.lt .zero " ~ t ~ ")","(decide_eq_true " ~ x.sign ~ ")");
            else if (x.least.length) add("(.le .zero " ~ t ~ ")","(decide_eq_true " ~ x.least ~ ")");
            if (x.name == "power" && x.argument.number && x.argument.value > Q(0)) {
                auto q = x.argument, one_ = rationalForm(Q(1));
                if (q.value <= Q(1)) add("(.le " ~ t ~ " .one)","(" ~ ns ~ "power_le_one " ~ r.e.reals.ordered(rationalForm(Q(0)),q,false) ~ " " ~ r.e.reals.ordered(q,one_,false) ~ " _)");
                else add("(.le .one " ~ t ~ ")","(" ~ ns ~ "one_le_power " ~ r.e.reals.ordered(one_,q,false) ~ " _)");
            }
        }
        bool open;
        foreach (p; n.form.poly.parts) foreach (m; p.monomial) if (!present(r.e.reals.atoms[m.variable/2].expression)) open = true;
        if (open) return;
        if (present(j.form.expression)) add("(.le (.add " ~ J ~ " .one) " ~ L ~ ")","(" ~ ns ~ "next_le hj rfl " ~ n.reading ~ ")");
        else if (!n.form.number) add("(.le .one " ~ L ~ ")","(" ~ ns ~ "some_place hj " ~ n.reading ~ ")");
    }
}

/// A program that returns such a row.
private struct RowProgram {
    Arena a;
    Bindings b;
    FunctionSyntax* syntax;
    bool markers, normalize, mean;
    Fill fill;

    // What is known of a part: the proof of `Agrees` behind that of the loop,
    // which stands in the place of `@filled@`, and whether its results are marked.
    private static struct Part { string proof, average; bool marked, whole; }

    private BoundNode node(uint i) { return i == uint.max ? BoundNode.init : b.node(b.at(i)); }
    private Reading* reading() {
        auto r = new Reading(a,b);
        r.withFunctions;
        r.withNumbers = true;
        return r;
    }
    private string out_() { return "(" ~ ns ~ "row (" ~ ns ~ "first " ~ argument(fill.N) ~ " x.2))"; }

    private Part filled() {
        return Part("(" ~ ns ~ "Agrees.fill (out := " ~ ns ~ "row) (mark := " ~ fill.mark ~ ") @laws@ (fun _ => @filled@))",
            "(" ~ ns ~ "Averages.fill hi @means@ (fun _ => @filled@))",fill.marked,true);
    }
    private bool read(uint id, out Part p) {
        auto n = node(id);
        switch (n.op) {
            case BoundOp.apply:
                auto f = &fill;
                TypeId unused;
                Fill first;
                first.a = a;
                first.b = b;
                first.syntax = syntax;
                first.marked = !isRow(b,b.typePool.view(b.type(b.at(id))).fields[0],unused);
                if (!first.open(id)) return fail("another loop");
                bool found;
                foreach (n_; first.counts) {
                    *f = first;
                    if (f.read(n_)) { found = true; break; }
                }
                if (!found) return false;
                asked = node(id).a;
                p = filled;
                return true;
            case BoundOp.distributionDirac:
                auto row = node(n.a).op == BoundOp.distributionDirac ? node(n.a).a : n.a;
                fill.a = a;
                fill.b = b;
                fill.syntax = syntax;
                fill.marked = row != n.a;
                if (!fill.certain(row,(string p) => fill.marked ? "(Known.dirac (Known.dirac " ~ p ~ "))" : "(Known.dirac " ~ p ~ ")")) return fail("not a certain row");
                p = filled;
                return true;
            case BoundOp.guard:
                // The loop has a value if the function for this number has one.
                auto d = node(n.a);
                if (!read(n.b,p) || !fill.recursion_.length) return false;
                auto k = node(asked), s = node(d.a);
                if (d.op == BoundOp.defined ? d.a != asked : d.op != BoundOp.member || s.op != BoundOp.domain || s.a != k.a || d.b != k.b) return fail("another guard");
                if (d.op == BoundOp.member) fill.recursion_ = fill.recursion_.replace("Counts.defined","Counts.asked");
                p.proof = "(" ~ ns ~ "Agrees.guard rfl (fun _ => " ~ fill.recursion_ ~ ")\n      " ~ p.proof ~ ")";
                p.average = "(" ~ ns ~ "Averages.guard rfl (fun _ => " ~ fill.recursion_ ~ ")\n      " ~ p.average ~ ")";
                p.whole = false;
                return true;
            case BoundOp.distributionBind:
                auto k = node(n.b);
                if (k.op != BoundOp.lambda || !read(n.a,p)) return false;
                auto row = OpenValue.passed(out_,"rfl");
                auto r = reading;
                r.e.variables = [OpenEvaluation.bound(p.marked ? Reading.law("(Distribution.Presentation.dirac " ~ out_ ~ ")","rfl",[row]) : row)];
                auto x = r.e.point(k.a);
                if (x.kind != Kind.law || !x.parts.length) return false;
                auto y = x.parts[0], marked = y.kind == Kind.law;
                if (marked) { if (!y.parts.length) return false; y = y.parts[0]; }
                if (y.value != row.value) return false;
                auto fails = "(" ~ ns ~ "unfailing)";
                if (p.marked) {
                    // A failure goes on.
                    auto q = reading;
                    q.e.variables = [OpenEvaluation.bound(Reading.law("(Distribution.Presentation.zero : Distribution.D (" ~ ns ~ "Row " ~ fill.carrier ~ "))","rfl",null))];
                    auto z = q.e.point(k.a);
                    if (!marked || z.kind != Kind.law || !z.parts.length || z.parts[0].kind != Kind.law || z.parts[0].parts.length) return false;
                    fails = "(" ~ ns ~ "failing (fun x => " ~ z.proof ~ "))";
                }
                p.proof = "(" ~ ns ~ "Agrees.pass rfl " ~ p.proof ~ " (fun x => " ~ x.proof ~ ") " ~ fails ~ ")";
                p.average = "(" ~ ns ~ "Averages.pass rfl " ~ p.average ~ " (fun x => " ~ x.proof ~ ") " ~ fails ~ ")";
                p.marked = marked;
                p.whole = false;
                return true;
            default: return fail(text("another part: ",n.op));
        }
    }
    private uint asked = uint.max; // the function of a loop that counts down

    Report report(uint root) {
        Part p;
        if (!read(root,p) || p.marked != markers) return Report.init;
        auto f = &fill;
        auto type = f.carrier;
        Sort number;
        if (mean && b.typePool.view(f.entry).kind != TypeKind.boolean && !b.typePool.scalarSort(f.entry,number)) return Report.init;
        // The place of an entry has a name that is not used otherwise.
        auto i = "i";
        while (i == "@axis@" || syntax.scalar.variables.canFind!(x => x.name == i)) i ~= "₁";
        auto variables = syntax.scalar.variables.dup ~ Parameter(i,Sort.natural);
        Definitions definitions;
        string make;
        auto q = f.program;
        if (f.finite) {
            q.making = "(making ξ j)";
            make = "(fun v _ => making ξ j v)";
        } else make = "Distribution.Cylinder.number";
        auto tame = f.finite ? "(fun c u => " ~ ns ~ "Entry.tame_still (fun _ _ _ => rfl) _ u)" : "(fun c u => " ~ ns ~ "Entry.tame_number _ _ c u)";
        auto x = Cases.entry(a,b,q,f.numbers,variables,f.given,Cases.Entry(f.finite,make,tame),normalize,(NumberProgram q, ref e, ref shown) {
            foreach (l; q.leaves) if (l.label.length > 1) return Report.init; // a failure
            return f.finite ? choiceOf(a,b,q,f.values,f.reading_,f.entry,normalize,e,shown,true) : densityOf(a,b,q,normalize,e,shown);
        },type,definitions,mean);
        if (!x.law.literal.length || mean && !x.law.mean.length) { fail(x.law.literal.length ? "no mean of an entry" : "no law of an entry"); return Report.init; }

        Report r;
        auto law = &r.law;
        auto N = argument(f.N), item = "@axis@[" ~ i ~ "]";
        r.symbolicLaw = r.indexed = true;
        r.scalarParameters = f.lengths;
        r.relation = f.finite ? normalize ? "Normalized" : "TotalEq" : (markers ? "Marked" : "") ~ (normalize ? "ImageNormalized" : "ImageEq");
        law.leanType = "(" ~ ns ~ "Row " ~ type ~ ")";
        // The law of an entry, or its only value.
        auto single = value(x);
        auto shown = x.measure(item,true);
        law.display = single.length ? "δ([" ~ single ~ " for " ~ i ~ " in 0.." ~ f.n ~ "])[@axis@]" : "∏(" ~ i ~ "<" ~ f.n ~ "). (" ~ shown ~ ")";
        auto literal = "(" ~ x.law.literal ~ ").getD .zero";
        if (x.law.literal.startsWith("some (") && closes(x.law.literal["some ".length .. $])) literal = x.law.literal["some (".length .. $-1];
        law.literal = "Distribution.IndependentProduct.independent " ~ N ~ " (fun j : ℕ => " ~ literal ~ ")\n    " ~ ns ~ "row";
        law.mass = law.successMass = "1";
        law.error = "0";
        // The certificate.
        auto terms = r.terms = new ObservedTerms;
        string code;
        if (f.finite) code ~= "\nnoncomputable def making (ξ : Env) (j : ℕ) : Distribution.Cylinder.Label → " ~ type ~ " :=\n  " ~ f.making ~ "\n";
        code ~= definitions.code;
        enum quantified = " (ξ : Env) (j : ℕ) (hj : j < ";
        auto entry = "⟨[" ~ q.parameters.join(", ") ~ "], " ~ program(x) ~ ", " ~ make ~ "⟩";
        code ~= "\nnoncomputable def entry (ξ : Env) (j : ℕ) : " ~ ns ~ "Entry " ~ type ~ " :=\n  " ~ entry ~ "\n";
        code ~= "\ntheorem entry_law" ~ quantified ~ N ~ ") :\n    " ~ x.terms.lawClaim.replace(entry,"(entry ξ j)").replace("(@law@)","(" ~ literal ~ ")") ~ " :=\n  " ~ x.terms.law ~ "\n#qsym_check_axioms entry_law\n";
        if (mean)
            code ~= "\ntheorem entry_mean" ~ quantified ~ N ~ ") :\n    " ~ x.terms.meanClaim.replace(entry,"(entry ξ j)").replace("(@mean@)","(" ~ x.leanMean ~ ")") ~ " :=\n  " ~ x.terms.mean ~ "\n#qsym_check_axioms entry_mean\n";
        terms.definitions = code;
        auto filled = f.proof;
        if (p.whole) {
            // The loop is all of the program.
            terms.claim = ns ~ "Filled @answer@ (fun ω => " ~ f.mark ~ " (" ~ ns ~ "row (" ~ ns ~ "first " ~ N ~ " ω))) " ~ f.failure ~ " " ~ N ~ " (entry ξ)";
            terms.evaluation = f.proof;
            filled = "(evaluated γ ξ ρ)";
        }
        string put(string s) { return s.replace("@filled@",filled).replace("@laws@","(entry_law ξ)").replace("@means@","(entry_mean ξ)"); }
        auto shape = f.finite ? "" : normalize ? "image_" : "image", all = f.finite && !normalize ? "total" : normalize ? "normalized" : "";
        terms.law = "(" ~ ns ~ "Agrees." ~ (markers ? "marked_" : "") ~ shape ~ all ~ (f.finite ? "" : " ((" ~ ns ~ "measurable_row " ~ N ~ ").comp measurable_snd)") ~ "\n      " ~ put(p.proof) ~ ")";
        if (mean) {
            r.indexedMean(f.n,N,i,x.law.mean,"(fun j : ℕ => " ~ x.leanMean ~ ")");
            r.meanFromLaw = false;
            law.score = x.law.score;
            auto place = ns ~ "place (β := " ~ type ~ ") (" ~ x.law.score ~ ") i.val";
            terms.meanClaim = "∀ i : Fin " ~ N ~ ", Distribution." ~ (normalize ? "ConditionalMean " : "RawIntegral ") ~ (markers ? "(Distribution.bindValue @d@ (some some))" : "@d@") ~ " (" ~ place ~ ") (@mean@ i)";
            terms.mean = "(fun i => have hi := i.isLt;\n      " ~ ns ~ "Averages." ~ (markers ? "marked_" : "") ~ (normalize ? "mean" : "raw") ~ " (" ~ place ~ ")\n      (" ~ ns ~ "Averages.at_place hi " ~ put(p.average) ~ "))";
        }
        return r;
    }
    // The program in the statement on an entry.
    private static string program(ref const Report x) {
        import std.string : indexOf, lastIndexOf;
        auto s = x.terms.lawClaim, i = s.indexOf("⟨["), j = s[i .. $].indexOf("], ")+i+"], ".length;
        return s[j .. j+s[j .. $].indexOf(", ")];
    }
    private static bool closes(string s) {
        uint open;
        foreach (i, c; s) {
            if (c == '(' || c == '[') ++open;
            else if (c == ')' || c == ']') { if (!--open) return i+1 == s.length; }
        }
        return false;
    }
    // A tuple with 1 and 0 for truth values.
    private static string numericBits(string s) {
        string all;
        size_t from;
        void add(size_t end) {
            auto x = s[from .. end];
            all ~= x == "true" ? "1" : x == "false" ? "0" : x;
            if (end < s.length) all ~= s[end];
            from = end+1;
        }
        foreach (i, c; s) if (c == '(' || c == ',' || c == ')') add(i);
        add(s.length);
        return all;
    }
    // The only value of an entry, if there is one.
    private string value(ref const Report x) {
        if (x.cases.length != 1 || x.cases[0].condition.length) return null;
        auto r = &x.cases[0].report;
        if (r.law.atoms.length) {
            if (r.law.atoms.length > 1 || r.law.factors[0].length) return null;
            auto kind = b.typePool.view(fill.entry).kind, s = r.law.values[0];
            if (kind == TypeKind.boolean) return s == "(true)" ? "1" : "0";
            return kind == TypeKind.tuple || kind == TypeKind.vector ? numericBits(s) : s[1 .. $-1];
        }
        enum end = "[@axis@]";
        auto s = r.law.display;
        return s.startsWith("δ(") && s.endsWith(")" ~ end) && closes(s["δ".length .. $-end.length]) ? s["δ(".length .. $-(")" ~ end).length] : null;
    }
}

/// The report on a program that fills a row and returns it.
package Report rowLoop(Arena a, FunctionResult result, bool markers, bool normalize, FunctionSyntax* syntax, bool mean = false) {
    auto b = result.bindings;
    if (syntax is null || b is null || result.exhausted || result.lowered || result.scalarOnly) return Report.init;
    auto type = outcomeType(result,markers);
    TypeId entry;
    if (type == TypeId.init || !isRow(b,type,entry)) return Report.init;
    auto p = new RowProgram(a,b,syntax,markers,normalize,mean);
    return p.report(result.reduction.output.id);
}

@system unittest {
    import core.exception : AssertError;
    import qsym.ir : Session;
    import std.string : replace;
    auto session = Session.open(), a = session.arena;
    enum row = "(ℕ×(ℕ→𝔹))", state = "(ℤ×" ~ row ~ ")", size = "get(get(s,1),0)", load = "get(get(s,1),1)(i)";
    void check(string term, string shown, string mean, bool markers = true, bool normalize = true, size_t line = __LINE__) {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        syntax.declare("n:ℕ");
        auto result = syntax.run(a,term), loop = result;
        // As it is before it becomes a law of paths.
        if (result.bindings.beforePaths(loop.reduction)) result = loop;
        auto r = rowLoop(a,result,markers,normalize,&syntax,mean != "none");
        if (r.measure("x") != shown || r.law.mean != (mean == "none" ? "" : mean)) throw new AssertError(r.measure("x") ~ " with mean " ~ r.law.mean,__FILE__,line);
    }
    // A row that grows until it has `n` entries. All of the rounds that are lost only change the mass.
    string longer(string s, string bit) {
        auto size = "get(" ~ s ~ ",0)";
        return "(" ~ size ~ "+1,λ(i:ℕ).guard(i<" ~ size ~ "+1,if i<" ~ size ~ " then guard(i<" ~ size ~ ",get(" ~ s ~ ",1)(i)) else guard(¬nonzeroN(i sub " ~ size ~ "),get(((" ~ bit ~ ",):𝔹^1),i sub " ~ size ~ "))))";
    }
    string next(string bit) { return "k(((get(s,0)+1," ~ longer("get(s,1)",bit) ~ "):" ~ state ~ "))"; }
    auto grown = "(μ₀(k:" ~ state ~ "→Distribution(Distribution(" ~ row ~ "))).λ(s:" ~ state ~ ").if get(s,0)<n then addD(scaleD(2/3," ~ next("false") ~ "),scaleD(1/3," ~ next("true") ~ ")) " ~
        "else if " ~ size ~ "=n then δ(δ(get(s,1))) else δ(zeroD(" ~ row ~ ")))(((((0:ℕ):ℤ),(0,λ(i:ℕ).undefined(𝔹))):" ~ state ~ "))";
    enum shown = "∏(i<n). (2/3·δ(0)[x[i]]+1/3·δ(1)[x[i]])";
    check(grown,shown,"[1/3 for i in 0..n]");
    check(grown,shown,"[1/3 for i in 0..n]",true,false);
    string bound(string n) { return grown.replace("<n then","<" ~ n ~ " then").replace("=n then","=" ~ n ~ " then"); }
    foreach (n; ["divN(n,2)","divN(n,n+1)","floorN(log(n+1))"]) check(bound(n),shown.replace("<n","<" ~ n),"[1/3 for i in 0.." ~ n ~ "]");
    foreach (n; ["divN(n,n)","floorN(log(n))","n sub 1"]) check(bound(n),"","");
    check(grown.replace("2/3","1/3"),shown.replace("2/3","1/2").replace("1/3","1/2"),"[1/2 for i in 0..n]");
    check(grown.replace("2/3","1/3"),"","",true,false);
    check(grown.replace("true,","false,"),"δ([0 for i in 0..n])[x]","[0 for i in 0..n]");
    foreach (x; [["get(get(s,1),1)(i)","false"],["get(s,0)+1","get(s,0)+2"],["=n then","=n+1 then"]]) check(grown.replace(x[0],x[1]),"","");
    // A row of this length whose entries are written one after the other.
    string filled(string draw, string entry) {
        return ("(μ₀(k:S→Distribution(R)).λ(s:S).if get(s,0)<(n:ℤ) then bindD(" ~ draw ~ ",λ(u:ℝ).k(((get(s,0)+1,(get(get(s,1),0),λ(i:ℕ).guard(i<get(get(s,1),0),if (i:ℤ)=get(s,0) then " ~ entry ~
            " else get(get(s,1),1)(i)))):S))) else δ(get(s,1)))((((0:ℤ),(n,λ(i:ℕ).undefined(E))):S))").replace("S","(ℤ×R)");
    }
    enum unit = "weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD())";
    check(filled(unit,"2*u+1").replace("R","(ℕ×(ℕ→ℝ))").replace("E","ℝ"),"∏(i<n). (([1≤x[i]∧x[i]≤3]·(1/2))·λ[x[i]])","[2 for i in 0..n]",false);
    check(filled(unit,"u*(n:ℝ)<(get(s,0):ℝ)").replace("R",row).replace("E","𝔹"),"∏(i<n). ((1-n⁻¹·i)·δ(0)[x[i]]+n⁻¹·i·δ(1)[x[i]])","[n⁻¹·i for i in 0..n]",false);
    check(filled(unit,"if u<1/3 then get(s,0) else 7").replace("R","(ℕ×(ℕ→ℤ))").replace("E","ℤ"),"∏(i<n). (1/3·δ(i)[x[i]]+2/3·δ(7)[x[i]])","[1/3·i+14/3 for i in 0..n]",false);
    // An entry that depends on the one before.
    check(filled(unit,"if u<1/3 then get(get(s,1),1)(0) else 7").replace("R","(ℕ×(ℕ→ℤ))").replace("E","ℤ"),"","",false);
    // A function that writes behind the row that it returned for the number below.
    auto headed = "(μ₀(k:ℕ→Distribution(" ~ row ~ ")).λ(m:ℕ).if m=0 then δ(((0:ℕ),λ(i:ℕ).undefined(𝔹))) else bindD(k(m sub 1),λ(r:" ~ row ~ ").addD(scaleD(2/3,δ(" ~ longer("r","false") ~ ")),scaleD(1/3,δ(" ~ longer("r","true") ~ ")))))";
    check(headed ~ "(n)",shown,"[1/3 for i in 0..n]",false);
    check(headed ~ "(2*n+1)",shown.replace("<n","<2·n+1"),"[1/3 for i in 0..2·n+1]",false);
    check(headed.replace("true,","get(r,0)=0,") ~ "(n)","","",false);
    // Rows without draws.
    check("δ((n,λ(i:ℕ).guard(i<n,i*i+1)))","δ([i·i+1 for i in 0..n])[x]","[i^2+1 for i in 0..n]",false);
    check("δ(δ((n,λ(i:ℕ).guard(i<n,(i=i,n)))))","δ([(1,n) for i in 0..n])[x]","none");
    check("δ(δ((n,λ(i:ℕ).guard(i<n,(i=i,n)))))","","");
    check("δ((n,λ(i:ℕ).guard(i<n+1,i)))","","",false);
}
