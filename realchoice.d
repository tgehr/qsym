module qsym.realchoice;

import qsym.binding : Bindings, BoundOp;
import qsym.ir : Arena, Rational;
import qsym.randomwalkchecked : Walk;
import qsym.types : TypeKind;

@safe:

// Move a sum or a constant scale through a spine of real binds.
// Only manufacture the two premise terms. The export proves the
// distributivity step with integrability supplied by the leaves.
package bool splitRealChoice(Arena a, Bindings b, uint id, out uint left, out uint right, out Rational scale) {
    auto w = Walk(a,b);
    auto v = w.node(id);
    right = uint.max;
    if (v.op == BoundOp.distributionAdd) { left=v.a; right=v.b; return true; }
    if (w.scaleWeight(id,scale)) { left=v.b; return scale>=Rational(0); }
    if (v.op != BoundOp.distributionBind || w.node(v.b).op != BoundOp.lambda ||
        b.typePool.view(b.typePool.view(b.type(b.at(v.b))).fields[0]).kind != TypeKind.real_) return false;
    auto op = w.node(v.a).op;
    bool source = op == BoundOp.distributionAdd || op == BoundOp.distributionScale;
    if (!splitRealChoice(a,b,source ? v.a : w.node(v.b).a,left,right,scale)) return false;
    uint lift(uint part) {
        return b.distribution(b.context(b.at(id)),v.op,source ?
            [b.at(part),b.at(v.b)] : [b.at(v.a),b.lambda(b.at(part))]).id;
    }
    left=lift(left);
    if (right!=uint.max) right=lift(right);
    return true;
}
