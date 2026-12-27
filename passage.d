/// The steps of a program between its draws: it chooses, checks something,
/// passes values on, or a loop computes one. For every step there is a proof
/// that the rest of the program is the same (`Rows.Queue`, `Rows.goes_yes`).
module qsym.passage;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.cylinder : Reading;
import qsym.ir : Arena, Sort, Term;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.realdata : Data;
import qsym.realterm : RealTerms;
import qsym.rowread : Rows;
import qsym.rowvalue : isRow;
import qsym.types : TypeId, TypeKind;
import std.array : replace;
import std.conv : text;

@safe:

private alias Kind = OpenValue.Kind;
private alias argument = OpenEvaluation.argument;
private enum ns = "Distribution.Rows.", queue = ns ~ "Queue.";

/// A number, a truth value or a row in a value, with its place as it is shown and in Lean.
package struct Unit {
    OpenValue value;
    TypeId type;
    string axis, place;
    bool moves; // It depends on what is drawn.
}

package struct Passage {
    Arena a;
    Bindings b;
    Term[] lengths; // of rows, with certificates that they are defined
    /// Rows that it reads.
    Rows* rows;
    /// Nothing is drawn any more.
    bool still;
    /// The proof that the condition in front of a program holds, which is about this program.
    string delegate(uint, uint, Variables) @safe guarded;
    /// The value of a loop that draws nothing. It can be a law, a truth value or a number.
    bool delegate(uint, Variables, out Value, out string) @safe computed;
    /// The value of a row that is written out.
    OpenValue delegate(Reading*, uint) @safe row;
    /// What is known of the numbers.
    void delegate(Reading*) @safe facts;

    // Every evaluation has numbers of its own.
    alias Variables = OpenValue[] delegate(ref OpenEvaluation) @safe;
    alias Value = OpenValue delegate(ref OpenEvaluation) @safe;
    static struct Frame { uint id; Variables variables; }
    static struct State {
        uint id = uint.max;    // the program
        Variables variables;
        Value value;           // or what it has returned
        Frame[] next;          // the programs that get this, the last one first
    }

    BoundNode node(uint i) { return i == uint.max ? BoundNode.init : b.node(b.at(i)); }
    TypeId typeOf(uint id) { return b.typePool.view(b.type(b.at(id))).fields[0]; }
    Reading* reading(Variables variables) {
        auto r = new Reading(a,b);
        r.withFunctions;
        r.withNumbers = true;
        r.e.lengths = lengths;
        if (rows !is null) r.e.rows = (uint id) {
            auto x = row is null ? OpenValue.init : row(r,id);
            return x.known ? x : rows.joined(r,id);
        };
        if (facts !is null) facts(r);
        if (variables !is null) r.e.variables = variables(r.e);
        if (still && computed !is null) {
            // One can stand in a value.
            auto depth = r.e.variables.length;
            r.e.loops = (uint id) {
                Value v;
                string proof;
                if (r.e.variables.length != depth || !computed(id,variables,v,proof)) return OpenValue.init;
                auto x = v(r.e);
                x.proof = proof;
                return x;
            };
        }
        return r;
    }
    OpenEvaluation evaluation() {
        auto e = OpenEvaluation(a,b,new RealTerms,null);
        e.lengths = lengths;
        return e;
    }

    // The same value over the numbers of another evaluation.
    Value kept(Reading* r, OpenValue v, TypeId type) {
        if (v.kind == Kind.law && v.parts.length) {
            auto inside = kept(r,v.parts[0],b.typePool.view(type).fields[0]);
            return (ref OpenEvaluation e) => law(inside(e));
        }
        return (ref OpenEvaluation e) => visit(v,type,"","",(Unit u) => again(r,e,u.value,u.type));
    }
    OpenValue again(Reading* r, ref OpenEvaluation e, OpenValue x, TypeId type) {
        Sort s;
        with (Kind) switch (x.kind) {
            case exact:
                if (x.form.number && b.typePool.scalarSort(type,s)) return OpenEvaluation.literal(x.form.value,s);
                if (auto t = x.form.expression in r.e.closedTerms) return e.exactly(*t);
                if (still && x.plain && x.reading.length) {
                    // It depends on the round.
                    foreach (i; 0 .. r.e.reals.atoms.length) if (r.e.reals.atoms[i].name == "index") e.exactVariable(r.e.reals.atoms[i].index,Sort.natural);
                    auto y = x;
                    y.form = e.reals.read(x.form.expression);
                    return y;
                }
                return OpenValue.passed(x.value,"rfl");
            case real_: x.form = e.reals.read(x.form.expression); return x;
            case pair:
                // The length of a row.
                auto y = x;
                if (rows !is null && rows.again(e,y)) return y;
                y.parts = [again(r,e,x.parts[0],b.scalarType(Sort.natural)),x.parts[1]];
                return y;
            default: return x;
        }
    }
    static OpenValue law(OpenValue x) { return Reading.law("(Distribution.Presentation.dirac " ~ argument(x.value) ~ ")","rfl",[x]); }
    /// The numbers, truth values and rows in a value, and the same with others in their places.
    OpenValue visit(OpenValue v, TypeId type, string axis, string place, scope OpenValue delegate(Unit) @safe f) {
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

    private static Variables followed(Variables before, Value v) {
        return (ref OpenEvaluation e) => (before is null ? null : before(e)) ~ OpenEvaluation.bound(v(e));
    }

    // What a program returns, whose value is this law.
    private static Value result(Value v) { return (ref OpenEvaluation e) => v(e).parts[0]; }

    /// Whether a program calls itself in it.
    bool loops(uint id) { return some(id,(BoundOp op) => op == BoundOp.fixed || op == BoundOp.distributionKernel); }
    /// Whether it draws nothing.
    bool certain(uint id) {
        return !some(id,(BoundOp op) {
            with (BoundOp) switch (op) {
                case distributionAdd, distributionScale, distributionWeight, distributionLebesgue, distributionSum, distributionPushforwardOn: return true;
                default: return false;
            }
        });
    }
    private bool some(uint id, scope bool delegate(BoundOp) @safe is_) {
        bool[uint] seen;
        bool visit(uint i) {
            if (i == uint.max || i in seen) return false;
            seen[i] = true;
            auto n = node(i);
            if (is_(n.op)) return true;
            if (n.op == BoundOp.scalar) return false;
            return visit(n.a) || visit(n.b) || visit(n.c);
        }
        return visit(id);
    }

    /// Follow the program until it draws something, or to its end. Every step
    /// has the proof that the program behind it is the same.
    bool goes(ref State s, ref string[] steps) {
        foreach (_; 0 .. 1024) {
            void passed(Value v, string proof) {
                auto f = s.next[$-1];
                steps ~= "(" ~ queue ~ "passed " ~ proof ~ ")";
                s = State(f.id,followed(f.variables,v),null,s.next[0 .. $-1]);
            }
            void returned(Value v, string proof) {
                if (s.next.length) { passed(v,proof); return; }
                steps ~= proof;
                s = State(uint.max,null,v);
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
            auto type = b.type(b.at(s.id));
            auto lawful = b.typePool.view(type).kind == TypeKind.distribution;
            // A program that is a value itself has no others behind it.
            bool valued() {
                OpenValue x;
                if (!r.value(s.id,x,c) || c.known || x.absent) return stops("a value: " ~ c.toString ~ text(" ",x.kind));
                returned(kept(r,x,type),x.proof);
                return true;
            }
            switch (n.op) {
                case BoundOp.distributionDirac, BoundOp.variable:
                    if (!lawful) { if (!valued) return false; break; }
                    OpenValue x;
                    if (!r.value(s.id,x,c) || c.known || x.kind != Kind.law || !x.parts.length) return stops("a value: " ~ c.toString ~ text(" ",x.kind));
                    returned(kept(r,x.parts[0],typeOf(s.id)),s.next.length ? x.proof : alone(x));
                    break;
                case BoundOp.conditional:
                    auto p = r.term(n.a,c);
                    if (!p.holds && !p.fails) return !still || stops("a condition: " ~ p.data);
                    step("(" ~ ns ~ "goes_" ~ (p.holds ? "yes" : "no") ~ " rfl " ~ p.proof ~ " rfl)",p.holds ? n.b : n.c);
                    break;
                case BoundOp.guard:
                    auto p = r.term(n.a,c);
                    auto proof = p.holds ? p.proof : guarded is null ? null : guarded(n.a,n.b,s.variables);
                    if (!proof.length) return !still || stops("a guard");
                    step("(" ~ ns ~ "goes_guard rfl " ~ proof ~ " rfl)",n.b);
                    break;
                case BoundOp.distributionBind:
                    auto k = node(n.b);
                    // A law that is known already is a point.
                    auto draws = !still && node(n.a).op != BoundOp.variable && node(n.a).op != BoundOp.distributionDirac;
                    if (k.op != BoundOp.lambda || typeOf(s.id) == b.scalarType(Sort.real_) || draws && !loops(s.id)) return !still;
                    // Lean does not find the type of the results of the whole program.
                    steps ~= "(" ~ queue ~ "opened " ~ (s.next.length ? "" : "(B := " ~ b.leanType(typeOf(s.id)) ~ ") (K := .done) ") ~ "rfl)";
                    s.next ~= Frame(k.a,s.variables);
                    s.id = n.a;
                    break;
                case BoundOp.apply:
                    Value v;
                    string proof;
                    if (still && node(n.a).op == BoundOp.lambda) {
                        OpenValue x;
                        if (!r.value(n.b,x,c) || c.known || x.absent) return stops("an argument");
                        step("(" ~ ns ~ "goes_with rfl " ~ x.proof ~ ")",node(n.a).a);
                        s.variables = followed(s.variables,kept(r,x,b.type(b.at(n.b))));
                        break;
                    }
                    if (computed is null || !computed(s.id,s.variables,v,proof)) return true;
                    returned(lawful ? result(v) : v,proof);
                    break;
                default:
                    if (lawful) return true;
                    if (!valued) return false;
                    break;
            }
        }
        return false;
    }
    private static bool stops(lazy string why) {
        debug(cells) { import std.stdio : stderr; auto x = why; () @trusted { stderr.writeln("passage: ",x); }(); }
        return false;
    }
    // The proof of a value. Lean finds the arguments of that of a real number only without the type that is expected.
    private static string alone(OpenValue x) {
        auto y = x;
        while (y.kind == Kind.law && y.parts.length) y = y.parts[0];
        return y.kind == Kind.real_ ? "(" ~ x.proof ~ " :)" : x.proof;
    }
    /// These steps one after the other.
    static string chained(string[] steps) {
        auto x = steps[$-1];
        foreach_reverse (y; steps[0 .. $-1]) x = "(Eq.trans " ~ y ~ "\n      " ~ x ~ ")";
        return x;
    }
}
