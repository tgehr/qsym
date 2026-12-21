module qsym.boundpolynomial;

import qsym.binding : BoundOp;
import qsym.ir : Builtin, Op, Rational, Sort;
import qsym.orbit : Reader;

@safe:

private alias Q = Rational;
package alias Coefficients = Q[4];

package bool multiply(ref Coefficients p, Coefficients q) {
    Coefficients result;
    foreach (i,x; p) if (!x.zero) foreach (j,y; q) if (!y.zero) {
        if (i+j >= result.length) return false;
        result[i+j] = result[i+j] + x*y;
    }
    p = result;
    return true;
}

// Read the polynomial before deciding which, if any, inverse applies.
// Products and powers need not have been put into expanded form.
package bool readPolynomial(ref Reader r, uint id, out Coefficients p, uint depth = 0) {
    if (!r.budget || depth > 24) return false;
    --r.budget;
    if (r.local(id)) { p[1] = Q(1); return true; }
    if (r.constant(id,p[0])) return p[0].words <= 32;
    auto n = r.node(id);
    if (n.op != BoundOp.primitive) return false;
    auto op = r.a.view(r.a.at(n.data));
    if (op.sort != Sort.real_ || !readPolynomial(r,n.a,p,depth+1)) return false;
    if (op.op == Op.pow || (op.op == Op.builtin && op.value == Builtin.powRN)) {
        Q e;
        if (op.op == Op.pow) e = Q(op.value);
        else if (!r.constant(n.b,e)) return false;
        if (e != Q(2) && e != Q(3)) return false;
        auto q = p;
        if (!multiply(p,q) || (e == Q(3) && !multiply(p,q))) return false;
    } else {
        if (op.op != Op.add && op.op != Op.mul) return false;
        Coefficients q;
        if (!readPolynomial(r,n.b,q,depth+1)) return false;
        if (op.op == Op.add) {
            foreach (i,ref c; p) c = c+q[i];
        } else if (!multiply(p,q)) return false;
    }
    foreach (c; p) if (c.words > 32) return false;
    return true;
}
