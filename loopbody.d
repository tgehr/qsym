/// The body of a loop keeps its value if more of its calls have one, which only
/// depends on how it is written (`LoopBody.Keeps`).
module qsym.loopbody;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.ir : Arena, Number, Rational, Sort, Term;
import qsym.openvalue : OpenEvaluation;
import std.algorithm : canFind;

@safe:

/// Natural numbers in the conditions at the top of a loop that do not depend on
/// its state. One of them can be the number of its rounds.
package Term[] bounds(Arena a, Bindings b, uint inside) {
    Term[] all;
    void numbers(Term t) {
        Number n;
        if (a.sort(t) == Sort.natural) { if (!all.canFind(t)) all ~= t; }
        else if (b.literalNumber(t,n)) { if (n.im.zero && n.re.integral && n.re > Rational(0)) numbers(a.number(n,Sort.natural)); }
        else foreach (i; 0 .. a.view(t).arity) numbers(a.viewChild(t,i));
    }
    BoundNode node(uint i) { return i == uint.max ? BoundNode.init : b.node(b.at(i)); }
    void visit(uint id) {
        Term t;
        if (OpenEvaluation(a,b,null,null).closedTerm(id,t)) { numbers(t); return; }
        auto n = node(id);
        if (n.op == BoundOp.primitive) foreach (x; [n.a,n.b]) if (x != uint.max) visit(x);
    }
    for (auto n = node(inside); n.op == BoundOp.conditional; n = node(n.c)) visit(n.a);
    return all;
}

/// The proof for a law in which the variable at this place is the function that
/// is called. There is none if it is used in another way.
package string keeps(Bindings b, uint id, uint place) {
    bool reads(uint x, uint at) { return b.depends(b.at(x),at); }
    if (!reads(id,place)) return "(.free rfl)";
    BoundNode node(uint i) { return b.node(b.at(i)); }
    string rule(string name, string[] xs...) {
        foreach (x; xs) {
            if (!x.length) return null;
            name ~= " " ~ x;
        }
        return "(." ~ name ~ ")";
    }
    // For a part that does not read it.
    string without(uint x) { return reads(x,place) ? null : "rfl"; }
    auto n = node(id);
    switch (n.op) {
        case BoundOp.apply:
            auto f = node(n.a);
            if (f.op == BoundOp.lambda) return rule("given",without(n.b),keeps(b,f.a,place+1));
            return f.op == BoundOp.variable && f.data == place ? rule("call","rfl",without(n.b)) : null;
        case BoundOp.distributionBind:
            auto k = node(n.b);
            if (k.op != BoundOp.lambda) return null;
            auto real_ = b.typePool.view(b.type(b.at(id))).fields[0] == b.scalarType(Sort.real_);
            return rule(real_ ? "real" : "bind",keeps(b,n.a,place),keeps(b,k.a,place+1));
        case BoundOp.distributionAdd: return rule("add",keeps(b,n.a,place),keeps(b,n.b,place));
        case BoundOp.distributionScale: return rule("scale",without(n.a),keeps(b,n.b,place));
        case BoundOp.distributionWeight: return rule("weight",without(n.a),keeps(b,n.b,place));
        case BoundOp.guard: return rule("guard",without(n.a),keeps(b,n.b,place));
        case BoundOp.conditional: return rule("choose",without(n.a),keeps(b,n.b,place),keeps(b,n.c,place));
        case BoundOp.sequence: return rule("seq",without(n.a),keeps(b,n.b,place));
        default: return null;
    }
}

/// The same about the values of the law, where `h` says that the function has
/// more of them. The rules are those of `LoopBody.Stays`.
package string stays(Bindings b, uint id, uint place, string h) {
    bool reads(uint x, uint at) { return b.depends(b.at(x),at); }
    if (!reads(id,place)) return ".refl";
    BoundNode node(uint i) { return b.node(b.at(i)); }
    string rule(string name, string[] xs...) {
        foreach (x; xs) {
            if (!x.length) return null;
            name ~= " " ~ x;
        }
        return "(" ~ name ~ ")";
    }
    string part(uint x) { return stays(b,x,place,h); }
    string under(uint x) { auto p = stays(b,x,place+1,h); return p.length ? "(fun _ => " ~ p ~ ")" : null; }
    auto n = node(id);
    enum called = "Distribution.Rows.stays_called";
    switch (n.op) {
        case BoundOp.apply:
            auto f = node(n.a);
            if (reads(n.b,place)) return null;
            if (f.op == BoundOp.lambda) return rule(called,under(f.a));
            return f.op == BoundOp.variable && f.data == place ? rule(called,h) : null;
        case BoundOp.distributionBind:
            auto k = node(n.b), needs = k.op == BoundOp.sequence;
            if (needs) {
                if (reads(k.a,place)) return null;
                k = node(k.b);
            }
            if (k.op != BoundOp.lambda) return null;
            auto real_ = b.typePool.view(b.type(b.at(id))).fields[0] == b.scalarType(Sort.real_);
            auto p = rule(real_ ? ".real" : ".bind",part(n.a),under(k.a));
            return needs ? rule(real_ ? ".after_real" : ".after",p) : p;
        case BoundOp.distributionAdd: return rule(".add",part(n.a),part(n.b));
        case BoundOp.distributionScale: return reads(n.a,place) ? null : rule(".scale",part(n.b));
        case BoundOp.distributionWeight: return reads(n.a,place) ? null : rule(".weight",part(n.b));
        case BoundOp.guard: return reads(n.a,place) ? null : rule(".guard",part(n.b));
        case BoundOp.conditional: return reads(n.a,place) ? null : rule(".choose",part(n.b),part(n.c));
        case BoundOp.sequence: return reads(n.a,place) ? null : rule(".seq",part(n.b));
        default: return null;
    }
}
