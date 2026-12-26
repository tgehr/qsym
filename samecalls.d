/// A law in the body of a loop is the same for two functions that have the same
/// values where it calls them (`Rounds.same_…`).
module qsym.samecalls;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.cylinder : Next, Node, Reading;
import qsym.ir : Sort;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.realdata : Data;
import std.conv : text;

@safe:

private enum ns = "Distribution.Rounds.";

package struct SameCalls {
    Bindings b;
    Reading* q;   // with the rules of `Rounds.All`
    size_t place; // of the function among the variables
    /// The proof that a call has the same argument, and that the functions agree
    /// there. It can depend on a condition.
    string delegate(uint, ref Data) @safe call;

    private BoundNode node(uint i) { return i == uint.max ? BoundNode.init : b.node(b.at(i)); }

    string of(uint id) {
        auto g = cast(uint)(q.e.variables.length-1-place);
        bool depends(uint x, uint below = 0) { return b.depends(b.at(x),g+below); }
        if (!depends(id)) return "rfl";
        auto n = node(id);
        string rule(string name, string x) { return x.length ? "(" ~ ns ~ "same_" ~ name ~ " " ~ x ~ ")" : null; }
        auto real_ = b.typePool.view(b.type(b.at(id))).fields[0] == b.scalarType(Sort.real_) ? "_real" : "";
        switch (n.op) {
            case BoundOp.apply:
                auto f = q.e.term(n.a);
                Data c;
                if (f.kind != OpenValue.Kind.function_ || f.value != "g") return null;
                auto same = call(id,c);
                if (!same.length) {
                    if (!c.known) return null;
                    auto rules = q.rules;
                    scope(exit) q.rules = rules;
                    q.rules = ns ~ "same_";
                    return q.either(c,() {
                        auto outside = q.rules;
                        scope(exit) q.rules = outside;
                        q.rules = rules;
                        auto x = of(id);
                        return x.length ? Node("-",x) : Node.init;
                    }).proof;
                }
                return rule("call",same);
            case BoundOp.distributionBind:
                auto k = node(n.b);
                if (k.op != BoundOp.lambda) return null;
                if (depends(n.a)) return depends(k.a,1) ? null : rule("source" ~ real_,of(n.a));
                auto here = q.e.variables;
                return rule("rest" ~ real_,q.run(n.a,Next((OpenValue v) => q.within(here ~ OpenEvaluation.bound(v),() {
                    auto p = of(k.a);
                    return p.length ? Node("-",p) : Node.init;
                }),() => cast(string)null)).proof);
            case BoundOp.distributionAdd:
                auto x = of(n.a), y = x.length ? of(n.b) : null;
                return y.length ? "(congrArg₂ Distribution.addValue " ~ x ~ " " ~ y ~ ")" : null;
            case BoundOp.distributionScale: return depends(n.a) ? null : rule("scale",of(n.b));
            case BoundOp.distributionWeight: return depends(n.a) ? null : rule("weight",of(n.b));
            case BoundOp.guard: return depends(n.a) ? null : rule("guard",of(n.b));
            case BoundOp.conditional:
                Data c;
                auto p = q.term(n.a,c);
                if (p.kind != OpenValue.Kind.truth) return null;
                if (p.value.length) { auto x = of(p.holds ? n.b : n.c); return x.length ? rule(p.holds ? "yes" : "no",p.proof ~ " " ~ x) : null; }
                auto h = text("c",q.depth);
                string[2] both;
                foreach (i, ref x; both) {
                    q.under(Data.read(p.data),!i,h,() { x = of(i ? n.c : n.b); return Node(x.length ? "-" : null); });
                    if (!x.length) return null;
                }
                return rule("choose",p.proof ~ " (fun " ~ h ~ " => " ~ both[0] ~ ") (fun " ~ h ~ " => " ~ both[1] ~ ")");
            default: return null;
        }
    }
}
