/// Loops that fill rows: they write one entry of each in every round, a function
/// appends one to the row that it returned for the number below, or a row is
/// written out and nothing is drawn. The entries do not depend on each other.
/// Behind the loop there can be another program, which gets the rows. The
/// theorems are in `RowLoop.lean`.
module qsym.rowloop;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.cylinder : Next, Node, Reading;
import qsym.drawn : Drawn, Several;
import qsym.evidence : one;
import qsym.functional : FunctionSyntax;
import qsym.ir : Arena, Number, Op, Rational, Sort, Term;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.parameters : Cases;
import qsym.realdata : Data;
import qsym.realterm : RealForm, RealTerms, rationalForm;
import qsym.rowproduct : lengthNames;
import qsym.rowvalue : isRow;
import qsym.samecalls : SameCalls;
import qsym.sharedproof : withNames;
import qsym.types : TypeId, TypeKind;
import std.algorithm : canFind;
import std.array : join, replace;
import std.conv : text;

@safe:

private alias Q = Rational;
private alias Kind = OpenValue.Kind;
private alias argument = OpenEvaluation.argument;
private enum ns = "Distribution.Rows.", rounds = "Distribution.Rounds.";

private string leanType(Sort s) { return s == Sort.natural ? "ℕ" : s == Sort.integer ? "ℤ" : s == Sort.rational ? "ℚ" : "ℝ"; }
private bool exact(Sort s) { return s == Sort.natural || s == Sort.integer || s == Sort.rational; }
private bool fail(string why) {
    debug(cells) { import std.stdio : stderr; () @trusted { stderr.writeln("row: ",why); }(); }
    return false;
}

/// How a program fills one or more rows of the same length.
package struct Fill {
    Arena a;
    Bindings b;
    FunctionSyntax* syntax;
    bool marked;             // Its results are.
    /// Variables for an evaluation, which has numbers of its own.
    alias Variables = OpenValue[] delegate(ref OpenEvaluation) @safe;
    Variables outer;         // those around it

    string n, N;             // the length, as it is shown and for Lean
    Term count;
    Term[] lengths;
    Several drawn;           // for one place
    string proof;            // that the loop draws these entries and goes on
    uint rest = uint.max;    // the program behind it. Without one the row is returned.
    string recursion_;       // that the function of a loop which counts down has a value

    private uint input, inside, fuel = uint.max, recursion;
    private bool kernel, counted;
    private bool grows;      // The row is as long as the number of rounds that are over.
    private bool headed;     // A function of the length writes behind the row that it returns for one less.
    private TypeId type;     // of the state
    private uint[] parts;    // of the first state behind the number of the round
    private bool whole;      // This number is an integer.
    private static struct Array {
        size_t part;         // of the state
        TypeId type;         // of an entry
        string blank;        // what stands in it at the start
        OpenValue value;     // the same before the end
        string starting;     // the proof that this is so
    }
    private Array[] arrays;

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
        foreach (i, x; arrays) {
            auto row = node(parts[x.part]);
            Term length;
            if (row.op != BoundOp.pair || !closedTerm(row.a,length) || i && length != first) return null;
            first = length;
        }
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
            TypeId type;
            headed = grows = isRow(b,result,type);
            arrays = [Array(0,type)];
            return headed && drawable;
        }
        auto all = components(input), t = b.typePool.view(type);
        if (t.kind != TypeKind.tuple || all.length != t.fields.length || all.length < 2) return false;
        whole = t.fields[0] == b.scalarType(Sort.integer);
        if (!whole && t.fields[0] != b.scalarType(Sort.natural)) return false;
        parts = all[1 .. $];
        foreach (i, x; t.fields[1 .. $]) {
            Sort s;
            TypeId row;
            if (isRow(b,x,row)) arrays ~= Array(i,row);
            else if (b.typePool.scalarSort(x,s) && (exact(s) || s == Sort.real_)) registers ~= Register(i,s);
            else return false;
        }
        return arrays.length != 0 && drawable;
    }
    // There can be entries of these types.
    private bool drawable() {
        drawn = Several(a,b,syntax);
        foreach (x; arrays) if (!Drawn(a,b,syntax).of(x.type)) return false;
        return true;
    }
    private TypeId[] types() { TypeId[] ts; foreach (x; arrays) ts ~= x.type; return ts; }
    // Which part of all that is drawn stands in a row, and in the functions of all rows.
    private string entry(size_t k, string x) const { return drawn.parts.length < 2 ? x : "(" ~ drawn.place(drawn.part(k),x) ~ ")"; }
    package string content(size_t k, string x) const {
        if (arrays.length == 1) return x;
        foreach (_; 0 .. k) x ~= ".2";
        return k+1 < arrays.length ? x ~ ".1" : x;
    }
    /// The function in Lean that puts the rows together.
    string make() const {
        string[] xs;
        foreach (k, _; arrays) xs ~= ns ~ "entries" ~ (arrays.length == 1 ? "" : " (xs.map fun x => " ~ entry(k,"x") ~ ")");
        return arrays.length == 1 ? xs[0] : "(fun xs => (" ~ xs.join(", ") ~ "))";
    }
    /// The type of the functions.
    string made() const {
        string[] xs;
        foreach (k, _; arrays) xs ~= "(Fin 1 → ℕ → Option " ~ drawn.parts[drawn.part(k)].carrier ~ ")";
        auto y = xs[$-1];
        foreach_reverse (x; xs[0 .. $-1]) y = "(" ~ x ~ " × " ~ y ~ ")";
        return y;
    }
    /// Whether this is the length of the rows.
    bool isLength(OpenValue x) {
        Number q;
        return x.kind == Kind.exact && (x.value == N || x.form.number && b.literalNumber(count,q) && q.re == x.form.value);
    }
    /// How a row stands in a value, if the functions of the rows have this name.
    string row(size_t k, string f) const { return "(" ~ N ~ ", " ~ content(k,f) ~ ")"; }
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
            e.variables ~= new OpenValue[counted ? 2 : 1] ~ state(OpenValue.init,xs) ~ new OpenValue[c.depth];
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
        auto f = r.step ~ " " ~ argument(s.value), v = r.sort == Sort.real_ ? "(fun x : ℝ => x)" : "(fun x : " ~ leanType(r.sort) ~ " => (x : ℝ))";
        OpenValue x;
        x.kind = s.kind;
        x.plain = true;
        if (at == At.last) return OpenValue.passed("(" ~ ns ~ "after " ~ f ~ " " ~ argument(N) ~ ")","rfl");
        auto j = e.reals.index("j"), q = rationalForm(r.factor), reals = e.reals;
        string rule, before;
        final switch (r.way) {
            case Register.Way.fixed: assert(0);
            case Register.Way.affine: rule = "affine"; x.form = reals.added(s.form,reals.multiplied(q,j)); break;
            case Register.Way.geometric: rule = "geometric"; x.form = reals.multiplied(s.form,reals.power(q,"j")); break;
            case Register.Way.power: rule = "power"; before = text(r.exponent," "); x.form = reals.power(s.form,text("(",r.exponent,Drawn.power)); break;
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

    private OpenValue[] around(ref OpenEvaluation e) { return outer is null ? null : outer(e); }
    private size_t outside() { auto e = OpenEvaluation(a,b,new RealTerms,null); return around(e).length; }
    private enum At { first, round, next, last }
    private OpenEvaluation evaluation(RealTerms* reals) {
        auto e = OpenEvaluation(a,b,reals,null);
        e.lengths = lengths;
        e.functions = true;
        e.variables = around(e);
        return e;
    }
    private Reading* reading(string rules = null) {
        auto r = new Reading(a,b);
        r.withFunctions;
        r.withNumbers = true;
        r.e.lengths = lengths;
        r.e.variables = around(r.e);
        r.also = (string x) => Drawn(a,b,syntax).named(r,x) != Term.init;
        if (rules.length) r.rules = rules;
        return r;
    }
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
    // The last parts of the same type are a vector.
    private size_t vector() {
        auto t = b.typePool.view(type);
        size_t n = 1;
        while (n < t.fields.length && t.fields[$-1-n] == t.fields[$-1]) ++n;
        return n;
    }
    private OpenValue state(OpenValue rank, OpenValue[] xs) {
        auto n = vector;
        auto all = rank ~ xs, x = OpenValue.list(all[$-n .. $]);
        foreach_reverse (y; all[0 .. $-n]) x = OpenValue.tuple(y,x);
        return x;
    }
    private OpenValue[] others(ref OpenEvaluation e, At at, string entries) {
        auto xs = new OpenValue[parts.length];
        foreach (r; registers) xs[r.part] = register(e,r,at);
        foreach (k, x; arrays) xs[x.part] = row(e,at,k,entries);
        return xs;
    }
    private OpenValue size(ref OpenEvaluation e, At at) { return grows ? natural(e,at) : e.exactly(count); }
    private OpenValue row(ref OpenEvaluation e, At at, size_t k, string entries) {
        OpenValue f;
        f.kind = Kind.function_;
        f.value = "(" ~ ns ~ "cells " ~ arrays[k].blank ~ " " ~ argument(natural(e,at).value) ~ " " ~ (arrays.length == 1 ? entries : "(fun i => " ~ entry(k,"(" ~ entries ~ " i)") ~ ")") ~ ")";
        f.proof = "rfl";
        f.at_ = (ref OpenEvaluation e, OpenValue x, out string same) => stands(k,e,x,same);
        return OpenValue.tuple(size(e,at),OpenValue.list([f]));
    }
    private string sigma() {
        auto e = evaluation(new RealTerms);
        return "(fun (j : ℕ) (ω : ℕ → " ~ drawn.carrier ~ ") => " ~ state(rank(e,At.round),others(e,At.round,"ω")).value ~ ")";
    }

    /* What stands at a place, before that of this round, there, or behind it. */

    private enum Where { outside, before, here, behind, beyond }
    private Where where;
    private OpenValue written(ref OpenEvaluation e, size_t k) {
        Sort s;
        auto name = entry(k,"(ω i)");
        if (!b.typePool.scalarSort(arrays[k].type,s)) return OpenValue.passed(name,"rfl");
        return s == Sort.real_ ? e.realVariable(name) : exact(s) ? e.exactVariable(name,s) : OpenValue.passed(name,"rfl");
    }
    // In the row of a state.
    private OpenValue stands(size_t k, ref OpenEvaluation e, OpenValue x, out string same) {
        if (where == Where.outside) return OpenValue.init;
        auto i = where == Where.here ? natural(e,At.round) : e.exactVariable("i",Sort.natural);
        if (x.form.poly.key != i.form.poly.key) return OpenValue.init;
        same = "(Known.exactly Nat.cast_injective " ~ x.proof ~ " rfl " ~ e.reals.equal(x.form,i.form) ~ ")";
        if (where == Where.before) {
            auto y = written(e,k);
            y.proof = "(" ~ ns ~ "cells_before hi)";
            return y;
        }
        auto behind = "(" ~ ns ~ "cells_behind " ~ (where == Where.here ? "(Nat.le_refl j)" : "(Nat.le_of_lt hi)") ~ ")";
        auto blank = arrays[k].value;
        if (where == Where.beyond || blank.absent) return OpenValue.missing(blank.absent ? behind : "(" ~ behind ~ ".trans (if_neg (Nat.not_lt.2 hn)))");
        auto y = again(e,blank,arrays[k].type);
        if (!y.known) return y;
        y.proof = "(" ~ behind ~ ".trans (if_pos " ~ (where == Where.here ? "hj" : "hn") ~ "))";
        return y;
    }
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
    // A row at the start.
    private bool empty(ref Array x) {
        auto body = function_(parts[x.part]);
        if (body == uint.max) return false;
        if (grows) {
            x.blank = "(fun _ => none)";
            x.value = OpenValue.missing(null);
            return nothing(body,x.starting);
        }
        auto r = reading, q = reading;
        OpenValue y;
        if (!at(r,body,Where.outside,x.value) || !at(q,body,Where.beyond,y) || !y.absent) return false;
        auto none = x.value.absent;
        x.blank = none ? "(fun _ => none)" : "(fun i => if i < " ~ N ~ " then some " ~ argument(x.value.value) ~ " else none)";
        x.starting = "(congrArg some (" ~ ns ~ "cells_first (fun i => (Nat.lt_or_ge i " ~ argument(N) ~ ").elim (fun hn => " ~ x.value.proof ~ (none ? "" : ".trans (if_pos hn).symm") ~ ") (fun hn => " ~
            y.proof ~ (none ? "" : ".trans (if_neg (Nat.not_lt.2 hn)).symm") ~ "))))";
        return true;
    }
    // A row of the next state, with the entry that is new in it.
    private string next(Reading* r, uint id, size_t k, out OpenValue v) {
        auto body = function_(id);
        if (body == uint.max) return null;
        auto size = r.e.evaluates(node(id).a,size(r.e,At.next));
        if (!size.length) return null;
        // The atoms of the variable `i` do not outlive its scope.
        auto atoms = r.e.reals.atoms.length;
        OpenValue x, y, z;
        if (!at(r,body,Where.before,x)) return null;
        // Entries that were written before stay the same, and those behind them, too.
        auto old = written(r.e,k);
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
        auto blank = arrays[k].value;
        if (!z.absent || y.absent != blank.absent || !y.absent && y.value != blank.value) return null;
        return "(Known.pair " ~ size ~ " (Known.cons (congrArg some (" ~ ns ~ (arrays.length == 1 ? "cells_write" : "cells_write_of (fun x : " ~ drawn.carrier ~ " => " ~ entry(k,"x") ~ ") (ω := ω) (v := @entries@)") ~ " (fun i hi => " ~ x.proof ~ ") " ~ v.proof ~
            " (fun i hi => (Nat.lt_or_ge i " ~ argument(N) ~ ").elim (fun hn => " ~ y.proof ~ (y.absent ? "" : ".trans (if_pos hn).symm") ~ ") (fun hn => " ~ z.proof ~ (y.absent ? "" : ".trans (if_neg (Nat.not_lt.2 hn)).symm") ~ ")))) Known.nil))";
    }

    /* Calls. */

    private void enter(Reading* r, At at) {
        auto s = OpenEvaluation.bound(state(rank(r.e,at),others(r.e,at,"ω"))), g = OpenEvaluation.functionVariable("g");
        r.e.variables = around(r.e) ~ g ~ (counted ? [below(r.e)] : null) ~ s;
    }
    // The number of a loop that counts down.
    private static OpenValue below(ref OpenEvaluation e) {
        auto m = e.exactVariable("m",Sort.natural);
        m.form = e.reals.added(m.form,rationalForm(Q(1)));
        m.value = "(m + 1)";
        m.reading = "(Nat.cast_succ m)";
        return OpenEvaluation.bound(m);
    }
    // The state of a call, as it is behind this round, and what was written in the rows.
    private string following(Reading* r, uint id, out OpenValue[] vs) {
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
        vs.length = arrays.length;
        foreach (k, x; arrays) {
            all[x.part+1] = next(r,ids[x.part+1],k,vs[k]);
            if (!all[x.part+1].length) return null;
        }
        auto p = together(all);
        return arrays.length == 1 ? p : p.replace("@entries@",drawn.joined(",",(size_t i) => vs[drawn.order[i]].value));
    }
    private static string becomes(ref OpenEvaluation e, uint id, OpenValue y) {
        auto p = e.evaluates(id,y);
        return p.length && y.kind == Kind.real_ && y.reading.length ? "(" ~ p ~ ".trans (congrArg some " ~ y.reading ~ ".symm))" : p;
    }
    private string together(string[] all) {
        auto n = vector, p = "Known.nil";
        foreach_reverse (x; all[$-n .. $]) p = "(Known.cons " ~ x ~ " " ~ p ~ ")";
        foreach_reverse (x; all[0 .. $-n]) p = "(Known.pair " ~ x ~ " " ~ p ~ ")";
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
        OpenValue[] vs;
        needed = Data.init;
        auto p = following(r,n.b,vs);
        if (!p.length) return needed.known ? r.either(needed,() => called(r,id,next)) : Node.init;
        return ended(r,vs,(string v) => "(" ~ (counted ? ns ~ "recalls " ~ index : rounds ~ "called") ~ " " ~ p ~ " (next " ~ v ~ "))");
    }
    private Several.End ended; // where the program of an entry ends

    /* The proofs. */

    // In a round there are places left, and so there is at least one.
    private Node inside_(Reading* r, scope Node delegate() @safe f) {
        auto here = natural(r.e,At.round), end = r.e.exactly(count);
        auto reached = Data.of(".le",Data.of(".add",Data.read(here.form.term),one),Data.read(end.form.term)), some = Data.of(".le",one,Data.read(end.form.term));
        return r.under(reached,true,"(" ~ ns ~ "next_le hj rfl " ~ end.reading ~ ")",() => end.form.number ? f() : r.under(some,true,"(" ~ ns ~ "some_place hj " ~ end.reading ~ ")",f));
    }
    // The program of the entries, with what is known of the numbers that it depends on.
    private bool entries(scope Reading* delegate() @safe enter, scope Node delegate(Reading*) @safe run) {
        if (!drawn.read(types,enter,(Reading* r, Several.End end) {
            ended = end;
            return inside_(r,() => run(r));
        })) return false;
        known(drawn.reading,natural(drawn.reading.e,At.round),drawn.reading.e.exactly(count));
        return true;
    }
    private alias over = Drawn.over;
    // Behind the rows there is nothing.
    private string done() {
        string[] xs;
        foreach (k, ref x; arrays) xs ~= "(" ~ ns ~ (arrays.length == 1 ? "cells_done " : "cells_done_of (fun x : " ~ drawn.carrier ~ " => " ~ entry(k,"x") ~ ") ") ~ (x.value.absent ? "(fun _ _ => rfl)" : "(fun _ hn => if_neg (Nat.not_lt.2 hn))") ~ " ω)";
        auto y = xs[$-1];
        foreach_reverse (x; xs[0 .. $-1]) y = "(congrArg₂ Prod.mk " ~ x ~ " " ~ y ~ ")";
        return y;
    }

    /* The program behind it. */

    // The row as a value, where this is its function.
    private OpenValue whole_(ref OpenEvaluation e, string f) {
        auto g = OpenValue.passed("(" ~ f ~ " 0)","rfl"), x = OpenValue.list([g]);
        g.kind = Kind.function_;
        x.parts = [g];
        x.value = f;
        return OpenValue.tuple(e.exactly(count),x);
    }
    private OpenValue behind(ref OpenEvaluation e, string f) {
        auto xs = others(e,At.last,"ω");
        foreach (k, x; arrays) xs[x.part] = whole_(e,content(k,f));
        return state(rank(e,At.last),xs);
    }
    /// The variables behind the loop, and what is returned if there is no program behind it. The functions of the rows have this name.
    Variables after(string f) { return (ref OpenEvaluation e) => around(e) ~ new OpenValue[counted ? 2 : 1] ~ OpenEvaluation.bound(behind(e,f)); }
    OpenValue delegate(ref OpenEvaluation) @safe returned(string f) { return (ref OpenEvaluation e) => marks(whole_(e,f)); }
    // The way from the body of the loop to the program behind it.
    private string leaves(Reading* r, uint id) {
        auto n = node(id);
        if (n.op == BoundOp.conditional || n.op == BoundOp.guard) {
            Data c;
            auto p = r.term(n.a,c);
            auto way = p.holds ? n.op == BoundOp.guard ? "guard" : "yes" : p.fails && n.op == BoundOp.conditional ? "no" : null;
            if (!way.length) return null;
            auto x = leaves(r,p.holds && n.op == BoundOp.conditional || n.op == BoundOp.guard ? n.b : n.c);
            return x.length ? "(" ~ ns ~ "goes_" ~ way ~ " rfl " ~ p.proof ~ " " ~ x ~ ")" : null;
        }
        rest = id;
        return "(" ~ ns ~ "leaves" ~ (counted ? "_counted" : "") ~ " rfl (congrArg (fun c => " ~ behind(r.e,"c").value ~ ") " ~ done ~ "))";
    }

    /* A recursion that writes behind what it returns for the number below. */

    private OpenValue marks(OpenValue x) { return marked ? Reading.law("(Distribution.Presentation.dirac " ~ x.value ~ ")",null,[x]) : x; }
    private string behindCall; // the program behind the call
    private Node before(Reading* r, uint id, Next next) {
        auto n = node(id);
        auto index = lower(r.e,n.b,"j");
        auto g = r.e.term(n.a);
        if (!index.length || g.kind != Kind.function_ || g.value != "g") return Node.init;
        auto x = next.run(marks(row(r.e,At.round,0,"ω")));
        if (!x.known) return x;
        auto fails = ns ~ "nothing";
        if (marked) {
            auto z = next.run(Reading.law("(Distribution.Presentation.zero : Distribution.D (" ~ ns ~ "Row " ~ drawn.parts[0].carrier ~ "))",null,null));
            if (z.term != Drawn.failed) return Node.init;
            fails = "(" ~ ns ~ "only " ~ z.proof ~ ")";
        }
        behindCall = x.term;
        x.proof = "(" ~ rounds ~ "called " ~ index ~ " (before _ " ~ fails ~ " (fun ω f tame next =>\n        (" ~ ns ~ "tested (" ~ withNames(x.proof,"s") ~ ")))))";
        return x;
    }
    private bool extends() {
        arrays[0].blank = "(fun _ => none)";
        arrays[0].value = OpenValue.missing(null);
        // For zero.
        auto r = reading;
        void enter(Reading* r, At at) { r.e.variables = around(r.e) ~ OpenEvaluation.functionVariable("g") ~ OpenEvaluation.bound(natural(r.e,at)); }
        enter(r,At.first);
        r.e.rows = (uint id) {
            auto body = function_(id);
            string p;
            if (body == uint.max || !nothing(body,p)) return OpenValue.init;
            auto length = r.e.evaluates(node(id).a,size(r.e,At.first)), x = row(r.e,At.first,0,"ω");
            x.proof = "(Known.pair " ~ length ~ " (Known.cons " ~ p ~ " Known.nil))";
            return length.length ? x : OpenValue.init;
        };
        auto x = r.e.point(inside);
        if (x.kind != Kind.law || !x.parts.length || x.parts[0].value != marks(row(r.e,At.first,0,"ω")).value) return fail("for zero");
        auto start = x.proof;
        // The next number.
        OpenValue longer(ref OpenEvaluation e, OpenValue v) {
            auto y = row(e,At.next,0,"(Function.update ω j " ~ argument(v.value) ~ ")");
            y.parts[1].parts[0].parts = [v];
            return y;
        }
        if (!entries(() {
            auto r = reading;
            enter(r,At.next);
            r.e.rows = (uint id) {
                OpenValue v, y;
                needed = Data.init;
                auto p = next(r,id,0,v);
                if (!p.length) {
                    if (needed.known) y.data = needed.toString;
                    return y;
                }
                y = longer(r.e,v);
                y.proof = p;
                return y;
            };
            r.call = (uint id, Next next) => before(r,id,next);
            return r;
        },(Reading* r) => r.run(inside,Next((OpenValue y) {
            if (marked) {
                if (y.kind != Kind.law) return Node.init;
                if (!y.parts.length) return Node(Drawn.failed,"(failed _ rfl)",[Drawn.lost]);
                y = y.parts[0];
            }
            if (y.kind != Kind.pair || y.parts[1].kind != Kind.row || !y.parts[1].parts.length || !y.parts[1].parts[0].parts.length) return Node.init;
            auto v = y.parts[1].parts[0].parts[0];
            return y.value == longer(r.e,v).value ? ended(r,[v],(string x) => "(next " ~ x ~ ")") : Node.init;
        },() => cast(string)null,true)))) return fail("the next number");
        auto round = drawn.whole;
        if (round.term != behindCall) return fail("what is behind the call");
        auto q = reading(rounds ~ "All.");
        enter(q,At.next);
        string same;
        auto calls = SameCalls(b,q,outside,(uint call, ref Data c) {
            auto index = lower(q.e,node(call).b,"j");
            return index.length ? index ~ " hs" : null;
        });
        inside_(q,() { same = calls.of(inside); return Node(same.length ? "-" : null); });
        if (!same.length) return fail("not the same");
        auto e = evaluation(new RealTerms);
        auto N_ = e.evaluates(input,e.exactly(count));
        if (!N_.length) return fail("the number");
        proof = "(" ~ ns ~ "Grows.counted " ~ (kernel ? "(.inl rfl)" : "(.inr rfl)") ~ " rfl " ~ N_ ~ " (fun n ω => " ~ mark ~ " (n, ![" ~ ns ~ "cells (fun _ => none) n ω]))" ~
            "\n      (fun ω => congrArg (fun c => some (.dirac (" ~ mark ~ " (" ~ N ~ ", c)))) " ~ done ~ ")" ~
            "\n      ⟨fun g ω => " ~ start ~ ",\n      fun j hj g T u U failed before =>\n        " ~ over(drawn.reading,withNames(round.proof)) ~ ",\n      fun j hj g h hs =>\n        " ~ over(q,withNames(same)) ~ "⟩)";
        return true;
    }

    /// Whether the row `id` is written out. Its entries are not drawn. The proof
    /// begins with that of the point, which is `pointed` of the proof of the row.
    bool certain(uint id, scope string delegate(string) @safe pointed) {
        Term length;
        TypeId type;
        if (!isRow(b,b.type(b.at(id)),type)) return false;
        arrays = [Array(0,type)];
        if (!drawable || node(id).op != BoundOp.pair || !closedTerm(node(id).a,length) || !long_(length)) return false;
        // Short rows are written out in other reports.
        auto body = function_(id);
        Number number;
        if (body == uint.max || b.literalNumber(length,number) && number.re <= Q(128)) return false;
        // The value at every place, and that there is none behind the end.
        auto e = evaluation(new RealTerms);
        auto size = e.evaluates(node(id).a,e.exactly(count));
        auto r = reading, q = reading;
        r.withComparisons = true;
        OpenValue x, y, v;
        if (!size.length || !at(q,body,Where.beyond,y) || !y.absent) return false;
        if (!at(r,body,Where.outside,x) || x.absent) return false;
        if (!entries(() {
            auto s = reading;
            s.withComparisons = true;
            return s;
        },(Reading* s) => at(s,body,Where.here,v) && !v.absent ? ended(s,[v],(string x) => "rfl") : Node.init)) return fail("the value of a row");
        auto value = v.value;
        proof = "(" ~ ns ~ "certain (out := fun r => " ~ mark ~ " (" ~ N ~ ", r)) (fun j => " ~ value ~ ") " ~ pointed("(Known.pair " ~ size ~ " (Known.cons rfl Known.nil))") ~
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
        foreach (ref x; arrays) if (!empty(x)) return fail("a row at the start");
        // The first state, and what is returned at the end.
        auto e = evaluation(new RealTerms);
        auto starts = new string[parts.length+1];
        starts[0] = e.evaluates(input == uint.max ? input : components(input)[0],rank(e,At.first));
        foreach (r; registers) { auto x = first(e,r); starts[r.part+1] = r.sort == Sort.real_ ? e.shown(x,x.form) : becomes(e,parts[r.part],x); }
        foreach (ref x; arrays) {
            auto size = e.evaluates(node(parts[x.part]).a,size(e,At.first));
            starts[x.part+1] = size.length ? "(Known.pair " ~ size ~ " (Known.cons " ~ x.starting ~ " Known.nil))" : null;
        }
        foreach (x; starts) if (!x.length) return fail("the first state");
        // A round.
        if (!entries(() {
            auto r = reading;
            enter(r,At.round);
            r.call = (uint id, Next next) => called(r,id,next);
            return r;
        },(Reading* r) => r.run(inside,Next((OpenValue x) => marked && x.kind == Kind.law && !x.parts.length ? Node(Drawn.failed,"(failed _ rfl)",[Drawn.lost]) : Node.init,() => cast(string)null,true)))) return fail("a round");
        // The end.
        auto r = reading;
        enter(r,At.last);
        auto stop = leaves(r,inside);
        if (!stop.length) return fail("the end");
        string same;
        if (!counted) {
            auto q = reading(rounds ~ "All.");
            scope(success) same = over(q,withNames(same));
            enter(q,At.round);
            auto calls = SameCalls(b,q,outside,(uint call, ref Data c) {
                OpenValue[] vs;
                needed = Data.init;
                auto p = following(q,node(call).b,vs);
                if (!p.length) { c = needed; return null; }
                auto v = drawn.joined(",",(size_t i) => vs[drawn.order[i]].value);
                return p ~ " (hs " ~ argument(v) ~ ")";
            });
            inside_(q,() { same = calls.of(inside); return Node(same.length ? "-" : null); });
            if (!same.length) return fail("not the same");
        }
        auto fills = "⟨fun m g ω => " ~ stop ~ ",\n      fun j hj m g ω T f u tame next failed =>\n        " ~ drawn.proof ~ "⟩";
        auto last = evaluation(new RealTerms);
        auto states = sigma ~ "\n      (fun c => " ~ behind(last,"c").value ~ ")", start = "(fun ω => " ~ together(starts) ~ ")";
        if (counted) {
            string counts;
            if (!steps(counts)) return fail("the recursion");
            proof = "(" ~ ns ~ "Fills.counted rfl rfl " ~ enough ~ "\n      " ~ counts ~ "\n      " ~ states ~ "\n      " ~ start ~ "\n      " ~ fills ~ ")";
            recursion_ = "(" ~ ns ~ "Counts.defined rfl " ~ started ~ "\n      " ~ counts ~ ")";
        } else proof = "(" ~ ns ~ "Fills.loop " ~ (kernel ? "(.inl rfl)" : "(.inr rfl)") ~ " rfl\n      " ~ states ~ "\n      " ~ start ~ "\n      " ~ fills ~ "\n      (fun j hj g h ω hs =>\n        " ~ same ~ "))";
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
        z.variables ~= [OpenValue.init] ~ OpenEvaluation.bound(natural(z,At.first));
        auto none = z.term(c.a);
        auto f = evaluation(new RealTerms);
        f.variables ~= [OpenEvaluation.functionVariable("k"),below(f)];
        auto some = f.term(c.a);
        auto s = node(c.c);
        auto g = evaluation(new RealTerms);
        g.variables ~= [OpenEvaluation.functionVariable("(fun _ : ℕ => some g)"),below(g)];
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

    // Facts about them that hold in every round.
    private void known(Reading* r, OpenValue j, OpenValue n) {
        auto all = r.parameters.length;
        bool present(string x) { return r.parameters[0 .. all].canFind(x); }
        void add(string condition, string proof) {
            auto c = r.overDraws(condition);
            if (c.known) foreach (ref x; drawn.parts) x.given ~= Cases.Given(c,proof);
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
