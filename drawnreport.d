/// Programs that draw rows and other things one after the other, which do not
/// depend on each other, and return what they make of these. One statement says
/// what such a program draws (`Rows.Draws`). The law and the means follow from
/// it and those of the parts.
module qsym.drawnreport;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.collected : outcomeType;
import qsym.cylinder : Leaf, Next, Node, Reading;
import qsym.drawdata : Definitions;
import qsym.drawn : Drawn, Several;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Sort, Term;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.report : ObservedTerms, Report, renameWord;
import qsym.realdata : Data;
import qsym.realterm : RealTerms;
import qsym.rowloop : Fill;
import qsym.rowvalue : carrierOf, hasRows, isRow;
import qsym.sharedproof : withNames;
import qsym.spec : Parameter;
import qsym.types : TypeId, TypeKind;
import std.algorithm : all, any, canFind, count, countUntil;
import std.array : join, replace, split;
import std.conv : text;

@safe:

private alias Kind = OpenValue.Kind;
private alias argument = OpenEvaluation.argument;
private enum ns = "Distribution.Rows.", queue = ns ~ "Queue.", source = ns ~ "Source.";

private bool fail(string why) {
    debug(cells) { import std.stdio : stderr; () @trusted { stderr.writeln("drawn: ",why); }(); }
    return false;
}

/// Something that is drawn on its own: the entries of rows, or values that do
/// not depend on each other. In Lean it is a tuple of these.
private struct Part {
    Fill* row;       // the loop that fills the rows
    Several values;  // without one
    string name;     // of the tuple
    string[] marks;  // of the names of the programs in the certificate
    Drawn.Law[] laws;

    ref Several drawn() return { return row !is null ? row.drawn : values; }
    ref const(Several) drawn() return const { return row !is null ? row.drawn : values; }
    size_t length() const { return drawn.parts.length; }
    /// How one of the rows or values stands in a value, and how it is found in the tuple `x`.
    string value(size_t k) const { return row !is null ? row.row(k,name) : drawn.place(drawn.part(k),name); }
    string place(size_t k, string x) const { return row !is null ? row.content(k,x) : drawn.place(drawn.part(k),x); }
    string carrier() const { return row !is null ? row.made : drawn.carrier; }

    // The names in the certificate have a number of a place as an argument, and that it is one.
    private string named(size_t i, string what, bool condition = false) const { return "(entry" ~ marks[i] ~ what ~ " ξ" ~ (row is null ? "" : condition ? " j hj" : " j") ~ ")"; }
    private string all(string function_, scope string delegate(size_t) @safe of, size_t from = 0) const {
        auto x = of(length-1);
        foreach_reverse (i; from .. length-1) x = "(" ~ function_ ~ " " ~ of(i) ~ " " ~ x ~ ")";
        return x;
    }
    // For every place of the rows. A theorem on it is the function for that.
    private string everywhere(string x, string single, string arguments) const { return row is null ? x : length == 1 ? "(" ~ single ~ " ξ)" : "(fun " ~ arguments ~ " => " ~ x ~ ")"; }
    string source_() const {
        auto x = everywhere(all(source ~ "and",(size_t i) => named(i,"")),"entry" ~ marks[0],"j");
        return row !is null ? "(" ~ source ~ "fill " ~ argument(row.N) ~ " " ~ x ~ " " ~ row.make ~ ")" : x;
    }
    // The law of the entries, or of the values.
    private string each() const { return all(ns ~ "pair",(size_t i) => "(" ~ laws[i].literal ~ ")"); }
    string literal() const { return row !is null ? "Distribution.IndependentProduct.independent " ~ argument(row.N) ~ " (fun j : ℕ => " ~ unbracketed(each) ~ ") " ~ row.make : "some " ~ each; }
    private static string unbracketed(string x) { return Drawn.closes(x) ? x[1 .. $-1] : x; }
    string law() const {
        auto x = everywhere(all(source ~ "Law.pair",(size_t i) => named(i,"_law",true)),"entry" ~ marks[0] ~ "_law","j hj");
        if (row is null) return x;
        if (length == 1) return "(" ~ source ~ "Law.fill (" ~ ns ~ "measurable_entries _) " ~ x ~ ")";
        string y;
        foreach_reverse (k; 0 .. length) {
            auto z = "(" ~ ns ~ "measurable_entries_of " ~ projected(drawn.place(drawn.part(k),"")) ~ " _)";
            y = y.length ? "(" ~ z ~ ".prodMk " ~ y ~ ")" : z;
        }
        return "(" ~ source ~ "Law.fill " ~ y ~ " " ~ x ~ ")";
    }
    /// The same for one of several rows or values.
    string literal(size_t k) const {
        auto x = laws[drawn.part(k)].literal;
        return row is null ? "some (" ~ x ~ ")" : "Distribution.IndependentProduct.independent " ~ argument(row.N) ~ " (fun j : ℕ => " ~ x ~ ") " ~ ns ~ "entries";
    }
    string law(size_t k, bool normalize) const {
        auto place = drawn.part(k);
        auto x = keeping(length,0,normalize,(size_t i) => i == place,(size_t i) => named(i,"_law",true),(size_t i) => mass(i),source ~ "Law.pair");
        return row is null ? x : "(" ~ source ~ "Law.fill_of (fun x : " ~ drawn.carrier ~ " => " ~ drawn.place(place,"x") ~ ") (" ~ ns ~ "measurable_entries _) (fun j hj => " ~ x ~ "))";
    }
    /// That it has a mass.
    private string mass(size_t i) const { return named(i,"_mean",true) ~ ".mass"; }
    string massive() const {
        auto x = all(ns ~ "both",(size_t i) => mass(i));
        return row is null ? x : "(" ~ ns ~ "masses fun j hj => " ~ x ~ ")";
    }
    /// The mean of a number in one of the rows or values, which is `score` of it.
    string mean(size_t k) const {
        auto place = drawn.part(k);
        auto score = laws[place].report.law.score;
        auto x = length == 1 && row !is null ? "(entry" ~ marks[0] ~ "_mean ξ)" : among(length,place,named(place,"_mean",true),(string x) => "(" ~ score ~ ") " ~ x,(size_t i) => drawn.parts[i].carrier,(size_t i) => mass(i));
        if (row is null) return x;
        auto first = length == 1 ? "place_first _" : "place_first_of (fun x : " ~ drawn.carrier ~ " => " ~ drawn.place(place,"x") ~ ") _";
        return "(" ~ source ~ "Mean.fill i.isLt (t := fun x : " ~ carrier ~ " => " ~ number(k,"x") ~ ")" ~ (length == 1 ? "" : " (g := fun x : " ~ drawn.carrier ~ " => (" ~ score ~ ") " ~ drawn.place(place,"x") ~ ")") ~
            " (fun ω => " ~ ns ~ first ~ " i.isLt _ ω) " ~ (length == 1 ? x : "(fun j hj => " ~ x ~ ")") ~ ")";
    }
    /// This number, for the tuple `x`.
    string number(size_t k, string x) const {
        auto i = drawn.part(k), score = laws[i].report.law.score;
        return row is null ? "(" ~ score ~ ") " ~ place(k,x) : ns ~ "place (β := " ~ drawn.parts[i].carrier ~ ") (" ~ score ~ ") i.val " ~ row.row(k,x);
    }
}
// A function that takes components, such as `.2.1`, is measurable.
private string projected(string path) {
    string x;
    for (; path.length; path = path[2 .. $]) {
        auto y = path[1] == '1' ? "measurable_fst" : "measurable_snd";
        x = x.length ? "(" ~ y ~ ".comp " ~ x ~ ")" : y;
    }
    return x.length ? x : "measurable_id";
}
// The place of one of `n` things in a tuple, of which the first ones are not there.
private string place(size_t n, size_t k, string x, size_t from = 0) {
    foreach (_; from .. k) x ~= ".2";
    return k+1 < n ? x ~ ".1" : x;
}
// The mean of something that is among `n` others, from its own mean. It is the function `at`.
private string among(size_t n, size_t k, string proof, scope string delegate(string) @safe at, scope string delegate(size_t) @safe type, scope string delegate(size_t) @safe mass) {
    string all(string op, size_t from, scope string delegate(size_t) @safe of) {
        auto x = of(n-1);
        foreach_reverse (i; from .. n-1) x = op.length ? "(" ~ op ~ " " ~ of(i) ~ " " ~ x ~ ")" : "(" ~ of(i) ~ " × " ~ x ~ ")";
        return x;
    }
    if (k+1 < n) proof = "(" ~ source ~ "Mean.first (fun x : " ~ type(k) ~ " => " ~ at("x") ~ ") " ~ proof ~ " " ~ all(ns ~ "both",k+1,mass) ~ ")";
    foreach_reverse (l; 0 .. k) proof = "(" ~ source ~ "Mean.behind (fun x : " ~ all(null,l+1,type) ~ " => " ~ at(argument(place(n,k,"x",l+1))) ~ ") " ~ mass(l) ~ " " ~ proof ~ ")";
    return proof;
}
// The law of those of `n` things from `i` on that are kept, by the laws of all
// of them. Of one with a function in `partly` only the value of this is kept.
private string keeping(size_t n, size_t i, bool normalize, scope bool delegate(size_t) @safe keep, scope string delegate(size_t) @safe law, scope string delegate(size_t) @safe mass, string and, const string[] partly = null) {
    string all(string op, scope string delegate(size_t) @safe of) {
        auto x = of(n-1);
        foreach_reverse (j; i+1 .. n-1) x = "(" ~ op ~ " " ~ of(j) ~ " " ~ x ~ ")";
        return x;
    }
    string one(string law, string mass) { return normalize ? "(" ~ law ~ ".1 rfl)" : "(" ~ source ~ "Law.one " ~ law ~ " " ~ mass ~ ")"; }
    if (i+1 == n) return law(i);
    bool later;
    foreach (j; i+1 .. n) if (keep(j)) later = true;
    auto f = partly.length && partly[i].length ? "_of " ~ partly[i] ~ " " : " ";
    if (!keep(i)) return "(" ~ source ~ "Law.second " ~ law(i) ~ " " ~ one(law(i),mass(i)) ~ " " ~ keeping(n,i+1,normalize,keep,law,mass,and,partly) ~ ")";
    if (later) return "(" ~ and ~ f ~ law(i) ~ " " ~ keeping(n,i+1,normalize,keep,law,mass,and,partly) ~ ")";
    auto rest = all(and,law);
    return "(" ~ source ~ "Law.first" ~ f ~ law(i) ~ " " ~ rest ~ " " ~ one(rest,all(ns ~ "both",mass)) ~ ")";
}
/// A number, a truth value or a row in a value, with its place as it is shown and in Lean.
private struct Unit {
    OpenValue value;
    TypeId type;
    string axis, place;
    bool moves; // It depends on what is drawn.
}

private struct Chain {
    Arena a;
    Bindings b;
    FunctionSyntax* syntax;
    bool markers, normalize, mean;
    Part[] parts;
    OpenValue result; // without a marker
    Term[] lengths;   // of rows, with certificates that they are defined

    private BoundNode node(uint i) { return i == uint.max ? BoundNode.init : b.node(b.at(i)); }
    private TypeId typeOf(uint id) { return b.typePool.view(b.type(b.at(id))).fields[0]; }
    private Reading* reading(Variables variables) {
        auto r = new Reading(a,b);
        r.withFunctions;
        r.withNumbers = true;
        r.e.lengths = lengths;
        if (variables !is null) r.e.variables = variables(r.e);
        return r;
    }
    private OpenEvaluation evaluation() {
        auto e = OpenEvaluation(a,b,new RealTerms,null);
        e.lengths = lengths;
        return e;
    }

    /* What a program does before it draws something, and between that. */

    // Every evaluation has numbers of its own.
    private alias Variables = Fill.Variables;
    private alias Value = OpenValue delegate(ref OpenEvaluation) @safe;
    private static struct Frame { uint id; Variables variables; }
    private static struct State {
        uint id = uint.max;    // the program
        Variables variables;
        Value value;           // or what it has returned
        Frame[] next;          // the programs that get this, the last one first
    }
    // The same value over the numbers of another evaluation.
    private Value kept(Reading* r, OpenValue v, TypeId type) {
        if (v.kind == Kind.law && v.parts.length) {
            auto inside = kept(r,v.parts[0],b.typePool.view(type).fields[0]);
            return (ref OpenEvaluation e) => law(inside(e));
        }
        return (ref OpenEvaluation e) => visit(v,type,"","",(Unit u) => again(r,e,u.value,u.type));
    }
    private OpenValue again(Reading* r, ref OpenEvaluation e, OpenValue x, TypeId type) {
        Sort s;
        with (Kind) switch (x.kind) {
            case exact:
                if (x.form.number && b.typePool.scalarSort(type,s)) return OpenEvaluation.literal(x.form.value,s);
                if (auto t = x.form.expression in r.e.closedTerms) return e.exactly(*t);
                return OpenValue.passed(x.value,"rfl");
            case real_: x.form = e.reals.read(x.form.expression); return x;
            case pair:
                // The length of a row.
                auto y = x;
                y.parts = [again(r,e,x.parts[0],b.scalarType(Sort.natural)),x.parts[1]];
                return y;
            default: return x;
        }
    }
    private static OpenValue law(OpenValue x) { return Reading.law("(Distribution.Presentation.dirac " ~ argument(x.value) ~ ")","rfl",[x]); }
    // A loop was read already, because a condition in front of it says that it has a value.
    private Fill* known;
    private uint knownId = uint.max;

    // The programs that do not call others.
    private bool loops(uint id) {
        bool[uint] seen;
        bool visit(uint i) {
            if (i == uint.max || i in seen) return false;
            seen[i] = true;
            auto n = node(i);
            if (n.op == BoundOp.fixed || n.op == BoundOp.distributionKernel) return true;
            if (n.op == BoundOp.scalar) return false;
            return visit(n.a) || visit(n.b) || visit(n.c);
        }
        return visit(id);
    }
    // Every step has the proof that the program behind it is the same.
    private bool goes(ref State s, ref string[] steps) {
        foreach (_; 0 .. 1024) {
            void passed(Value v, string proof) {
                auto f = s.next[$-1];
                steps ~= "(" ~ queue ~ "passed " ~ proof ~ ")";
                s = State(f.id,(ref OpenEvaluation e) => (f.variables is null ? null : f.variables(e)) ~ OpenEvaluation.bound(v(e)),null,s.next[0 .. $-1]);
            }
            void step(string proof, uint id) {
                steps ~= s.next.length ? "(" ~ queue ~ "same " ~ proof ~ ")" : proof;
                s.id = id;
            }
            if (s.id == uint.max) {
                if (!s.next.length) return true;
                passed(s.value,"rfl");
                continue;
            }
            auto n = node(s.id);
            auto r = reading(s.variables);
            Data c;
            switch (n.op) {
                case BoundOp.distributionDirac, BoundOp.variable:
                    OpenValue x;
                    if (!r.value(s.id,x,c) || c.known || x.kind != Kind.law || !x.parts.length) return false;
                    auto v = kept(r,x.parts[0],typeOf(s.id));
                    if (s.next.length) passed(v,x.proof);
                    else {
                        steps ~= x.proof;
                        s = State(uint.max,null,v);
                    }
                    break;
                case BoundOp.conditional:
                    auto p = r.term(n.a,c);
                    if (!p.holds && !p.fails) return true;
                    step("(" ~ ns ~ "goes_" ~ (p.holds ? "yes" : "no") ~ " rfl " ~ p.proof ~ " rfl)",p.holds ? n.b : n.c);
                    break;
                case BoundOp.guard:
                    auto p = r.term(n.a,c);
                    auto proof = p.holds ? p.proof : has(n.a,n.b,s.variables);
                    if (!proof.length) return true;
                    step("(" ~ ns ~ "goes_guard rfl " ~ proof ~ " rfl)",n.b);
                    break;
                case BoundOp.distributionBind:
                    auto k = node(n.b);
                    // A law that is known already is a point.
                    auto draws = node(n.a).op != BoundOp.variable && node(n.a).op != BoundOp.distributionDirac;
                    if (k.op != BoundOp.lambda || typeOf(s.id) == b.scalarType(Sort.real_) || draws && !loops(s.id)) return true;
                    // Lean does not find the type of the results of the whole program.
                    steps ~= "(" ~ queue ~ "opened " ~ (s.next.length ? "" : "(B := " ~ b.leanType(typeOf(s.id)) ~ ") (K := .done) ") ~ "rfl)";
                    s.next ~= Frame(k.a,s.variables);
                    s.id = n.a;
                    break;
                default: return true;
            }
        }
        return false;
    }
    // That a loop which counts down has a value, if the condition is this one.
    private string has(uint condition, uint id, Variables variables) {
        while (node(id).op == BoundOp.distributionBind) id = node(id).a;
        auto d = node(condition), f = node(id).op == BoundOp.apply ? node(id).a : uint.max, k = node(f), s = node(d.a);
        if (f == uint.max || !(d.op == BoundOp.defined && d.a == f || d.op == BoundOp.member && s.op == BoundOp.domain && s.a == k.a && d.b == k.b)) return null;
        auto x = loop(id,variables);
        if (x is null || !x.recursion_.length) return null;
        known = x;
        knownId = id;
        return d.op == BoundOp.member ? x.recursion_.replace("Counts.defined","Counts.asked") : x.recursion_;
    }
    private Fill* loop(uint id, Variables variables) {
        if (id == knownId) return known;
        TypeId unused;
        auto first = Fill(a,b,syntax);
        first.marked = b.typePool.view(typeOf(id)).kind == TypeKind.distribution;
        first.outer = variables;
        first.lengths = lengths;
        if (!first.open(id)) { fail("another loop"); return null; }
        foreach (n; first.counts) {
            auto f = new Fill;
            *f = first;
            if (!f.read(n)) continue;
            lengths = f.lengths;
            return f;
        }
        return null;
    }
    private static string chained(string[] steps) {
        auto x = steps[$-1];
        foreach_reverse (y; steps[0 .. $-1]) x = "(Eq.trans " ~ y ~ "\n      " ~ x ~ ")";
        return x;
    }

    /* What is drawn. */

    /// The proof that the program draws the parts from here on, and returns the
    /// result. Or it returns this without another draw.
    private string draws(State s, out bool still) {
        string[] steps;
        if (!goes(s,steps)) { fail("a value"); return null; }
        if (s.id == uint.max) {
            auto e = evaluation;
            auto v = s.value(e);
            if (markers) {
                if (v.kind != Kind.law || !v.parts.length) return null;
                v = v.parts[0];
            }
            result = v;
            still = true;
            return steps.length ? chained(steps) : "rfl";
        }
        Part p;
        State t;
        t.next = s.next;
        string x;
        if (parts.length == 9) return null;
        auto digit = digits(parts.length+1), marked = b.typePool.view(typeOf(s.id)).kind == TypeKind.distribution;
        if (loops(s.id)) {
            if (node(s.id).op != BoundOp.apply) { fail(text("another part: ",node(s.id).op)); return null; }
            p.row = loop(s.id,s.variables);
            if (p.row is null) return null;
            p.name = "r" ~ digit;
            x = p.row.proof;
            if (p.row.rest == uint.max) t.value = p.row.returned(p.name);
            else {
                t.id = p.row.rest;
                t.variables = p.row.after(p.name);
            }
        } else {
            p.name = "v" ~ digit;
            x = value(s,marked,p,t.value);
            if (!x.length) { fail("the value of a part"); return null; }
        }
        parts ~= p;
        if (s.next.length) {
            auto fails = "" ~ ns ~ "none_fails";
            if (marked) {
                // The programs behind it say what comes of a failure.
                State z;
                z.value = (ref OpenEvaluation e) => Reading.law("Distribution.Presentation.zero","rfl",null);
                z.next = s.next;
                string[] ends;
                auto e = evaluation;
                if (!goes(z,ends) || z.id != uint.max) { fail("behind a failure"); return null; }
                auto v = z.value(e);
                if (v.kind != Kind.law || v.parts.length) { fail("a failure"); return null; }
                fails = "(" ~ ns ~ "only ⟨Distribution.Presentation.zero, rfl, " ~ chained(ends) ~ "⟩)";
            }
            x = "(" ~ ns ~ "Draws.run " ~ x ~ "\n      " ~ fails ~ ")";
        }
        bool last;
        auto y = draws(t,last);
        if (!y.length) return null;
        // The rest returns what is said to be returned.
        if (!last) x = "(" ~ ns ~ "Draws.next " ~ x ~ "\n      (fun " ~ p.name ~ " => " ~ y ~ "))";
        else if (y != "rfl") x = "(" ~ ns ~ "Draws.goes " ~ x ~ "\n      (fun " ~ p.name ~ " => " ~ y ~ "))";
        return steps.length ? "(" ~ ns ~ "Draws.same " ~ chained(steps) ~ "\n      " ~ x ~ ")" : x;
    }

    // The numbers, truth values and rows in a value, and the same with others in their places.
    private OpenValue visit(OpenValue v, TypeId type, string axis, string place, scope OpenValue delegate(Unit) @safe f) {
        TypeId unused;
        auto t = b.typePool.view(type);
        bool several = t.kind == TypeKind.tuple && v.kind == Kind.pair || t.kind == TypeKind.vector && v.kind == Kind.row;
        if (!several || isRow(b,type,unused)) return f(Unit(v,type,axis,place));
        size_t n;
        OpenValue one(OpenValue x, string at) {
            auto i = n++;
            return visit(x,t.fields[t.kind == TypeKind.tuple ? i : 0],text("get(",axis,",",i,")"),at,f);
        }
        // The last part of a tuple is a vector.
        OpenValue from(OpenValue x, string at) {
            if (x.kind == Kind.pair) { auto y = one(x.parts[0],at ~ ".1"); return OpenValue.tuple(y,from(x.parts[1],at ~ ".2")); }
            OpenValue[] ys;
            foreach (i, y; x.parts) ys ~= one(y,text("(",at," ",i,")"));
            return OpenValue.list(ys);
        }
        return from(v,place);
    }
    // A program without loops. There are values in what it returns that are not always the same.
    private string value(State s, bool marked, ref Part p, out Value returned) {
        auto type = typeOf(s.id);
        if (marked) type = b.typePool.view(type).fields[0];
        OpenValue[] ys;
        Unit[][] seen;
        auto r = reading(s.variables);
        auto first = r.run(s.id,Next((OpenValue y) {
            if (marked) {
                if (y.kind != Kind.law) return Node.init;
                if (!y.parts.length) return Node("-","-",[Leaf.init]);
                y = y.parts[0];
            }
            Unit[] units;
            visit(y,type,"","",(Unit u) {
                if (u.value.kind == Kind.real_) { auto t = r.overDraws(u.value.form.term); u.moves = !t.known || !t.closed; }
                units ~= u;
                return u.value;
            });
            if (seen.length && seen[0].length != units.length) return Node.init;
            seen ~= units;
            ys ~= y;
            return Node("-","-",[Leaf.init]);
        },() => "-",true));
        if (!first.known || !seen.length) { fail("no program"); return null; }
        size_t[] places;
        TypeId[] types;
        foreach (i, u; seen[0]) if (!seen.all!(x => !x[i].moves && x[i].value.value == u.value.value)) { places ~= i; types ~= u.type; }
        if (!places.length) { fail("nothing is drawn"); return null; }
        p.values = Several(a,b,syntax);
        if (!p.values.read(types,() {
            auto r = reading(s.variables);
            r.also = (string x) => Drawn(a,b,syntax).named(r,x) != Term.init;
            return r;
        },(Reading* r, Several.End end) => r.run(s.id,Next((OpenValue y) {
            if (marked) {
                if (!y.parts.length) return Node(Drawn.failed,"(failed _ rfl)",[Drawn.lost]);
                y = y.parts[0];
            }
            size_t i;
            OpenValue[] vs;
            visit(y,type,"","",(Unit u) { if (places.canFind(i++)) vs ~= u.value; return u.value; });
            return end(r,vs,(string v) => "(next " ~ v ~ ")");
        },() => "(fun y => ⟨_, next y⟩)",true)))) { fail("dependent values"); return null; }
        auto drawn = &p.values, name = p.name;
        // The value with these in their places.
        auto whole = (ref OpenEvaluation e) {
            size_t i, k;
            return visit(ys[0],type,"","",(Unit u) => places.canFind(i++) ? variable(e,drawn.place(drawn.part(k++),name),u.type) : again(r,e,u.value,u.type));
        };
        returned = marked ? (ref OpenEvaluation e) => law(whole(e)) : whole;
        auto e = evaluation;
        return "(show " ~ ns ~ "Draws _ (fun " ~ name ~ " => some (.dirac " ~ argument(returned(e).value) ~ ")) _ @" ~ name ~ "@ from fun T f u tame next failed =>\n        " ~ drawn.proof ~ ")";
    }
    private OpenValue variable(ref OpenEvaluation e, string name, TypeId type) {
        Sort s;
        if (!b.typePool.scalarSort(type,s)) return OpenValue.passed(name,"rfl");
        return s == Sort.real_ ? e.realVariable(name) : s == Sort.natural || s == Sort.integer || s == Sort.rational ? e.exactVariable(name,s) : OpenValue.passed(name,"rfl");
    }
    // A row without draws, which is written out.
    private string written(uint root) {
        auto n = node(root);
        if (n.op != BoundOp.distributionDirac) return null;
        auto id = !markers ? n.a : node(n.a).op == BoundOp.distributionDirac ? node(n.a).a : uint.max;
        auto f = new Fill(a,b,syntax);
        f.marked = markers;
        if (id == uint.max || !f.certain(id,(string p) => markers ? "(Known.dirac (Known.dirac " ~ p ~ "))" : "(Known.dirac " ~ p ~ ")")) return null;
        parts = [Part(f)];
        lengths = f.lengths;
        parts[0].name = "r₁";
        auto e = evaluation;
        result = f.returned("r₁")(e);
        if (markers) result = result.parts[0];
        return f.proof;
    }

    /* The report. */

    private static string digits(size_t n) {
        string x;
        foreach (c; text(n)) { auto i = 3*(c-'0'); x ~= "₀₁₂₃₄₅₆₇₈₉"[i .. i+3]; }
        return x;
    }
    // That a value is a measurable function of the parts that are kept.
    private string measurable(OpenValue v, size_t[] keep, string[string] places) {
        if (auto x = v.value in places) return *x;
        if (v.kind == Kind.pair) return "(" ~ measurable(v.parts[0],keep,places) ~ ".prodMk " ~ measurable(v.parts[1],keep,places) ~ ")";
        if (v.kind != Kind.row) return "measurable_const";
        auto x = ns ~ "measurable_nil";
        foreach_reverse (y; v.parts) x = "(" ~ ns ~ "measurable_cons " ~ measurable(y,keep,places) ~ " " ~ x ~ ")";
        return x;
    }

    Report report(uint root, TypeId type, string axis) {
        State s;
        s.id = root;
        bool still;
        auto proof = draws(s,still);
        if (!parts.length) proof = written(root);
        if (!proof.length || !parts.length) return Report.init;
        auto n = parts.length;

        // What the results are made of. The lengths of the rows are not shown.
        static struct Shown { size_t part, value; Unit unit; }
        Shown[] units;
        bool strange;
        visit(result,type,"@axis@","t",(Unit u) {
            if (parts.any!(p => p.row !is null && p.row.isLength(u.value))) return u.value;
            foreach (i, ref p; parts) foreach (k; 0 .. p.length) if (p.value(k) == u.value.value) {
                if (units.any!(x => x.part == i && x.value == k)) strange = true;
                units ~= Shown(i,k,u);
                return u.value;
            }
            strange = true;
            return u.value;
        });
        if (strange || !units.length) { fail("something else in the result: " ~ result.value); return Report.init; }
        // Some of the parts can be left out, or all rows or values of a part but one.
        size_t[] keep;
        enum everything = size_t.max;
        auto only = new size_t[n];
        only[] = everything;
        foreach (i, ref p; parts) {
            auto m = units.count!(x => x.part == i);
            if (m) keep ~= i;
            if (!m || m == p.length) continue;
            if (m > 1) { fail("some values of a part are not returned"); return Report.init; }
            only[i] = units[units.countUntil!(x => x.part == i)].value;
        }
        bool full = keep.length == n && only.all!(x => x == everything);

        // The place of an entry has a name that is not used otherwise.
        auto names = axis.split(","), i = "i";
        while (names.canFind(i) || syntax.scalar.variables.canFind!(x => x.name == i)) i ~= "₁";
        Definitions definitions;
        string code;
        bool finite = parts.all!(p => p.drawn.parts.all!(d => d.finite)), one = n == 1 && parts[0].length == 1;
        size_t programs;
        foreach (k, ref p; parts) {
            foreach (ref d; p.drawn.parts) {
                p.marks ~= one ? null : digits(++programs);
                auto l = d.law(p.marks[$-1],p.row !is null ? " (hj : j < " ~ p.row.N ~ ")" : null,syntax.scalar.variables ~ (p.row !is null ? [Parameter(i,Sort.natural)] : null),finite,normalize,mean || !full && !normalize,definitions);
                if (!l.known) { fail(text("no law of part ",k+1)); return Report.init; }
                code ~= l.code;
                p.laws ~= l;
            }
            proof = proof.replace("@" ~ p.name ~ "@",p.source_);
        }
        Report r;
        auto law = &r.law;
        r.symbolicLaw = r.indexed = true;
        r.scalarParameters = lengths;
        r.relation = finite ? normalize ? "Normalized" : "TotalEq" : (markers ? "Marked" : "") ~ (normalize ? "ImageNormalized" : "ImageEq");
        law.leanType = carrierOf(a,b,type);
        // Rows that are filled together have a product together, but for those without draws.
        string[] shown;
        ptrdiff_t[size_t] products;
        string[][size_t] factors;
        foreach (j, u; units) {
            auto p = &parts[u.part];
            auto l = &p.laws[p.drawn.part(u.value)];
            auto name = units.length == 1 ? "@axis@" : names.length == units.length ? names[j] : u.unit.axis;
            if (p.row is null) shown ~= l.report.measure(name,true);
            else if (l.single.length) shown ~= "δ([" ~ l.single ~ " for " ~ i ~ " in 0.." ~ p.row.n ~ "])[" ~ name ~ "]";
            else {
                if (u.part !in products) { products[u.part] = shown.length; shown ~= null; }
                factors[u.part] ~= l.report.measure(name ~ "[" ~ i ~ "]",true);
            }
        }
        static string times(string[] xs) { return xs.length == 1 ? xs[0] : "(" ~ xs.join(")·(") ~ ")"; }
        foreach (k, x; factors) shown[products[k]] = "∏(" ~ i ~ "<" ~ parts[k].row.n ~ "). (" ~ times(x) ~ ")";
        law.display = times(shown);

        string spelled;
        auto first = &parts[units[0].part];
        bool row = units.length == 1 && first.row !is null && result.value == first.value(units[0].value);
        // The function of a row, or the value, if this is the only one of its part that is left.
        auto left = result;
        string alone(size_t k) { return parts[k].row !is null ? "(" ~ parts[k].row.N ~ ", " ~ parts[k].name ~ ")" : parts[k].name; }
        foreach (k; keep) if (only[k] != everything) left = replaced(left,parts[k].value(only[k]),alone(k));
        string literal(size_t k) { return only[k] != everything ? parts[k].literal(only[k]) : parts[k].literal; }
        if (row) {
            auto l = literal(keep[0]);
            law.literal = l[0 .. $-"entries".length] ~ "row";
            spelled = ns ~ "Spelled.row";
        } else {
            law.literal = "some (.dirac " ~ argument(left.value) ~ ")";
            foreach_reverse (k; keep) law.literal = "Distribution.bindValue (" ~ literal(k) ~ ") (some fun " ~ parts[k].name ~ " =>\n    " ~ law.literal ~ ")";
            spelled = ns ~ "Spelled.last";
            foreach (_; 1 .. keep.length) spelled = "(" ~ ns ~ "Spelled.next fun _ => " ~ spelled ~ ")";
        }
        if (normalize || parts.all!(p => p.laws.all!(l => l.report.cases.all!(c => c.report.law.mass == "1")))) law.mass = law.successMass = "1";
        law.error = "0";

        // The certificate.
        auto terms = r.terms = new ObservedTerms;
        terms.definitions = code;
        string returned(OpenValue v, size_t[] which) {
            auto x = v.value;
            foreach (j, k; which) x = renameWord(x,parts[k].name,.place(which.length,j,"x"));
            return "fun x => some (.dirac " ~ (markers ? "(Distribution.Presentation.dirac " ~ argument(x) ~ ")" : argument(x)) ~ ")";
        }
        size_t[] every;
        foreach (k; 0 .. n) every ~= k;
        string joined(string name, scope string delegate(size_t) @safe of) {
            auto x = of(n-1);
            foreach_reverse (k; 0 .. n-1) x = "(" ~ name ~ " " ~ of(k) ~ " " ~ x ~ ")";
            return x;
        }
        terms.claim = ns ~ "Draws @answer@ (" ~ returned(result,every) ~ ") " ~ (markers ? "(some Distribution.Presentation.zero)" : "none") ~ "\n      " ~ joined(source ~ "and",(size_t k) => parts[k].source_);
        terms.evaluation = proof;
        auto drawn = "(evaluated γ ξ ρ)";
        if (!full) {
            string[] places;
            foreach (k; keep) places ~= only[k] != everything ? parts[k].place(only[k],.place(n,k,"x")) : .place(n,k,"x");
            auto function_ = places[$-1];
            foreach_reverse (x; places[0 .. $-1]) function_ = "(" ~ x ~ ", " ~ function_ ~ ")";
            auto tuple = parts[$-1].carrier;
            foreach_reverse (ref p; parts[0 .. $-1]) tuple = "(" ~ p.carrier ~ " × " ~ tuple ~ ")";
            drawn = "(" ~ ns ~ "Draws.through (p := fun x : " ~ tuple ~ " => " ~ function_ ~ ") (rest := " ~ returned(left,keep) ~ ")\n      " ~ drawn ~ ")";
        }
        auto partly = new string[n];
        foreach (k; keep) if (only[k] != everything) partly[k] = "(A := " ~ parts[k].source_ ~ ") (fun x : " ~ parts[k].carrier ~ " => " ~ parts[k].place(only[k],"x") ~ ")";
        auto lawful = keeping(n,0,normalize,(size_t k) => keep.canFind(k),(size_t k) => only[k] != everything ? parts[k].law(only[k],normalize) : parts[k].law,(size_t k) => parts[k].massive,source ~ "Law.and",partly);
        string images;
        if (!finite) {
            string[string] places;
            foreach (j, k; keep) foreach (v; 0 .. parts[k].length) {
                if (only[k] != everything && only[k] != v) continue;
                auto x = only[k] != everything ? "" : parts[k].place(v,"");
                auto y = projected(.place(keep.length,j,"") ~ x);
                places[only[k] != everything ? alone(k) : parts[k].value(v)] = parts[k].row !is null ? "(measurable_const.prodMk " ~ y ~ ")" : y;
            }
            images = " " ~ measurable(left,keep,places);
        }
        terms.law = "(" ~ ns ~ "Draws." ~ (markers ? "marked_" : "") ~ (finite ? "" : normalize ? "image_" : "image") ~ (normalize ? "normalized" : finite ? "total" : "") ~ images ~ " " ~ drawn ~ "\n      " ~ lawful ~ " " ~ spelled ~ ")";
        if (!mean) return r;

        // The means of all numbers.
        Sort number;
        if (!units.all!(u => parts[u.part].laws[parts[u.part].drawn.part(u.value)].report.law.mean.length && (b.typePool.scalarSort(u.unit.type,number) || b.typePool.view(u.unit.type).kind == TypeKind.boolean || rowOfNumbers(u.unit.type))) ||
            !parts.all!(p => p.laws.all!(l => l.report.law.mean.length))) { fail("no mean"); return Report.init; }
        string[] means, types, values, claims, proofs;
        foreach (j, u; units) {
            auto p = &parts[u.part];
            auto m = &p.laws[p.drawn.part(u.value)].report;
            auto ave = "(@mean@)";
            if (units.length > 1) { foreach (_; 0 .. j) ave ~= ".2"; if (j+1 < units.length) ave ~= ".1"; }
            auto place = ns ~ "place (β := " ~ p.drawn.parts[p.drawn.part(u.value)].carrier ~ ") (" ~ m.law.score ~ ") i.val";
            if (p.row !is null) {
                means ~= "[" ~ m.law.mean ~ " for " ~ i ~ " in 0.." ~ p.row.n ~ "]";
                types ~= "(Fin " ~ argument(p.row.N) ~ " → ℝ)";
                values ~= "(fun i => (fun j : ℕ => " ~ m.leanMean ~ ") i.val)";
            } else {
                means ~= m.law.mean;
                types ~= "ℝ";
                values ~= "(" ~ m.leanMean ~ ")";
            }
            auto score = p.row is null ? "(fun t => (" ~ m.law.score ~ ") " ~ u.unit.place ~ ")" : row ? "(" ~ place ~ ")" : "(fun t => " ~ place ~ " " ~ u.unit.place ~ ")";
            claims ~= (p.row is null ? "" : "∀ i : Fin " ~ argument(p.row.N) ~ ", ") ~ "Distribution." ~ (normalize ? "ConditionalMean " : "RawIntegral ") ~ (markers ? "(Distribution.bindValue @d@ (some some))" : "@d@") ~ " " ~ score ~ " (" ~ ave ~ (p.row is null ? "" : " i") ~ ")";
            proofs ~= (p.row is null ? "" : "fun i => ") ~ ns ~ "Draws." ~ (markers ? "marked_" : "") ~ (normalize ? "mean" : "raw") ~ " (evaluated γ ξ ρ) _ " ~
                among(n,u.part,p.mean(u.value),(string x) => p.number(u.value,x),(size_t k) => parts[k].carrier,(size_t k) => parts[k].massive);
        }
        if (row) {
            auto p = &parts[units[0].part];
            auto m = &p.laws[p.drawn.part(units[0].value)].report;
            r.indexedMean(p.row.n,p.row.N,i,m.law.mean,"(fun j : ℕ => " ~ m.leanMean ~ ")");
            r.meanFromLaw = false;
            law.score = m.law.score;
        } else {
            // As the result is put together.
            size_t next, all;
            void count(TypeId t) {
                TypeId unused;
                auto x = b.typePool.view(t);
                if (x.kind != TypeKind.tuple && x.kind != TypeKind.vector || isRow(b,t,unused)) { ++all; return; }
                foreach (k; 0 .. x.kind == TypeKind.tuple ? x.fields.length : x.length) count(x.fields[x.kind == TypeKind.tuple ? k : 0]);
            }
            count(type);
            string written(TypeId t) {
                TypeId unused;
                auto x = b.typePool.view(t);
                if (x.kind != TypeKind.tuple && x.kind != TypeKind.vector || isRow(b,t,unused)) return means[next++];
                string[] xs;
                foreach (k; 0 .. x.kind == TypeKind.tuple ? x.fields.length : x.length) xs ~= written(x.fields[x.kind == TypeKind.tuple ? k : 0]);
                return "(" ~ xs.join(",") ~ (xs.length == 1 ? ",)" : ")");
            }
            // The lengths of several rows can stand in front of them.
            law.mean = all == means.length ? written(type) : "(" ~ means.join(",") ~ ")";
            r.leanMean = values.length == 1 ? values[0] : "(" ~ values.join(", ") ~ ")";
            terms.averageType = types.join(" × ");
        }
        terms.meanClaim = claims.length == 1 ? claims[0] : "(" ~ claims.join(") ∧\n    (") ~ ")";
        terms.mean = proofs.length == 1 ? "(" ~ proofs[0] ~ ")" : "⟨" ~ proofs.join(",\n    ") ~ "⟩";
        return r;
    }
    private bool rowOfNumbers(TypeId type) {
        TypeId entry;
        Sort s;
        return isRow(b,type,entry) && (b.typePool.scalarSort(entry,s) || b.typePool.view(entry).kind == TypeKind.boolean);
    }
    // The value with another one for a part of it.
    private static OpenValue replaced(OpenValue v, string part, string with_) {
        if (v.value == part) { v.value = with_; return v; }
        if (v.kind == Kind.pair) return OpenValue.tuple(replaced(v.parts[0],part,with_),replaced(v.parts[1],part,with_));
        if (v.kind != Kind.row) return v;
        OpenValue[] xs;
        foreach (x; v.parts) xs ~= replaced(x,part,with_);
        return OpenValue.list(xs);
    }
}

/// The report on a program that draws rows, and perhaps other things, and
/// returns them. The parts of its result have the names in `axis`. Without
/// `rows` it can also return several other things that are independent.
package Report drawnReport(Arena a, FunctionResult result, bool markers, bool normalize, FunctionSyntax* syntax, string axis, bool mean = false, bool rows = true) {
    auto b = result.bindings;
    if (syntax is null || b is null || result.exhausted || result.lowered || result.scalarOnly) return Report.init;
    auto type = outcomeType(result,markers);
    if (type == TypeId.init || rows && !hasRows(b,type)) return Report.init;
    if (!rows && b.typePool.view(type).kind != TypeKind.tuple && b.typePool.view(type).kind != TypeKind.vector) return Report.init;
    auto p = new Chain(a,b,syntax,markers,normalize,mean);
    return p.report(result.reduction.output.id,type,axis);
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
        auto r = drawnReport(a,result,markers,normalize,&syntax,"x",mean != "none");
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
    // Two rows and another number behind them. The order of the results is another one.
    string behind(string rest) { return filled(unit,"2*u+1").replace("→Distribution(R)","→Distribution(T)").replace("δ(get(s,1))",rest).replace("R","(ℕ×(ℕ→ℝ))").replace("E","ℝ").replace("T","(ℝ×(ℕ×(ℕ→ℤ))×(ℕ×(ℕ→ℝ)))"); }
    auto second = filled(unit,"if u<1/3 then get(s,0) else 7").replace("R","(ℕ×(ℕ→ℤ))").replace("E","ℤ");
    check(behind("bindD(" ~ second ~ ",λ(r:(ℕ×(ℕ→ℤ))).bindD(" ~ unit ~ ",λ(v:ℝ).δ((v,r,get(s,1)))))"),
        "([0≤get(x,0)∧get(x,0)≤1]·λ[get(x,0)])·(∏(i<n). (1/3·δ(i)[get(x,1)[i]]+2/3·δ(7)[get(x,1)[i]]))·(∏(i<n). (([1≤get(x,2)[i]∧get(x,2)[i]≤3]·(1/2))·λ[get(x,2)[i]]))","(1/2,[1/3·i+14/3 for i in 0..n],[2 for i in 0..n])",false);
    // One of the parts depends on another one, or is the same for all that is drawn.
    check(behind("bindD(" ~ second ~ ",λ(r:(ℕ×(ℕ→ℤ))).bindD(" ~ unit ~ ",λ(v:ℝ).δ((v+get(get(s,1),1)(0),r,get(s,1)))))"),"","",false);
    check(behind("bindD(" ~ second ~ ",λ(r:(ℕ×(ℕ→ℤ))).δ(((0:ℝ),r,get(s,1))))"),"","",false);
    // One that is not returned is left out.
    check(filled(unit,"2*u+1").replace("→Distribution(R)","→Distribution((ℕ×(ℕ→ℤ)))").replace("δ(get(s,1))",second).replace("R","(ℕ×(ℕ→ℝ))").replace("E","ℝ"),
        "∏(i<n). (1/3·δ(i)[x[i]]+2/3·δ(7)[x[i]])","[1/3·i+14/3 for i in 0..n]",false);
    // One loop that fills two rows, in any order. Their entries do not depend on each other.
    string both(string x, string y, string result, string type) {
        string at(string v, string k) { return "(n,λ(i:ℕ).guard(i<n,if i=get(s,0) then " ~ v ~ " else get(get(s," ~ k ~ "),1)(i)))"; }
        return ("(μ₀(k:S→Distribution(" ~ type ~ ")).λ(s:S).if get(s,0)<n then bindD(" ~ unit ~ ",λ(u:ℝ).bindD(addD(scaleD(1/3,δ((1:ℤ))),scaleD(2/3,δ((0:ℤ)))),λ(v:ℤ).k((get(s,0)+1," ~ at(x,"1") ~ "," ~ at(y,"2") ~ ")))) else δ(" ~ result ~
            "))((0,(n,λ(i:ℕ).undefined(ℝ)),(n,λ(i:ℕ).undefined(ℤ))))").replace("S","ℕ×A×B").replace("A","(ℕ×(ℕ→ℝ))").replace("B","(ℕ×(ℕ→ℤ))");
    }
    enum first = "(([i≤@[i]∧@[i]≤i+1]·λ[@[i]]))", other = "2/3·δ(0)[@[i]]+1/3·δ(1)[@[i]]";
    check(both("i+u","v","(get(s,1),get(s,2))","A×B"),"∏(i<n). (" ~ first[1 .. $-1].replace("@","get(x,0)") ~ "·(" ~ other.replace("@","get(x,1)") ~ "))","([i+1/2 for i in 0..n],[1/3 for i in 0..n])",false);
    check(both("i+u","v","(get(s,2),get(s,1))","B×A"),"∏(i<n). ((" ~ other.replace("@","get(x,0)") ~ ")·" ~ first[1 .. $-1].replace("@","get(x,1)") ~ ")","([1/3 for i in 0..n],[i+1/2 for i in 0..n])",false);
    check(both("i+u","v","get(s,2)","B"),"∏(i<n). (" ~ other.replace("@","x") ~ ")","[1/3 for i in 0..n]",false);
    check(both("v+u","v","(get(s,1),get(s,2))","A×B"),"","",false);
}
