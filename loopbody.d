/// The body of a loop keeps its value if more of its calls have one, which only
/// depends on how it is written (`LoopBody.Keeps`).
module qsym.loopbody;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.ir : Sort;

@safe:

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
