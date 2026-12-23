module qsym.quadraticform;

import qsym.binding : BoundOp;
import qsym.ir : Builtin, Op, Rational, Sort;
import qsym.orbit : Reader;
import std.conv : text;

@safe:

private alias Q = Rational;

// Coefficients in the chosen input coordinates. An image
// applies to the entire expression, so square, multiply and add can be
// distributed between the draws and the final projection in any order.
package struct Form {
    Q constant;
    Q[3] linear;
    Q[3][3] matrix; // symmetric, so each mixed coefficient is split in half

    bool stationary() {
        foreach (x; linear) if (!x.zero) return false;
        return true;
    }
    bool quadratic() {
        foreach (row; matrix) foreach (x; row) if (!x.zero) return true;
        return false;
    }
    bool scalar() { return stationary && !quadratic; }

    bool combine(Form q, bool add) {
        if (!add && (quadratic && !q.scalar || q.quadratic && !scalar)) return false;
        foreach (i,ref row; matrix) foreach (j,ref x; row) {
            x = add ? x + q.matrix[i][j] : x*q.constant + constant*q.matrix[i][j] +
                (linear[i]*q.linear[j] + linear[j]*q.linear[i])/Q(2);
            if (x.words > 32) return false;
        }
        foreach (i,ref x; linear) {
            x = add ? x + q.linear[i] : x*q.constant + constant*q.linear[i];
            if (x.words > 32) return false;
        }
        constant = add ? constant+q.constant : constant*q.constant;
        return constant.words <= 32;
    }

    // Equal nonzero eigenvalues and a one-dimensional kernel. A nonzero
    // column of (scale I - M) supplies a rational normal without solving
    // for any square roots. Reconstruct the whole matrix before reporting.
    bool projection(out Q scale, out Q[3] normal) {
        foreach (i,row; matrix) scale = scale + row[i];
        scale = scale/Q(2);
        if (scale <= Q(0)) return false;
        auto residual = matrix;
        foreach (i,ref row; residual) row[i] = row[i] - scale;
        foreach (i,row; residual) if (!row[i].zero) {
            Q length;
            foreach (j,x; row) {
                normal[j] = x/row[i];
                length = length + normal[j]*normal[j];
            }
            if (normal[0] < Q(0)) foreach (ref x; normal) x = -x;
            foreach (j,r; residual) foreach (k,x; r)
                if (-length*x != scale*normal[j]*normal[k]) return false;
            return true;
        }
        return false;
    }
}

package bool polynomial(ref Reader r, uint id, Form[] inputs, out Form p, out string term, uint depth = 0) {
    if (!r.budget || depth > 24) return false;
    --r.budget;
    auto n = r.node(id);
    if (n.op == BoundOp.variable && n.data < inputs.length) {
        term = ["x","y","z"][inputs.length - 1 - n.data];
        p = inputs[n.data];
        return true;
    }
    if (r.constant(id,p.constant) && p.constant.words <= 32) {
        term = text("(",p.constant,")");
        return true;
    }
    if (n.op != BoundOp.primitive) return false;
    auto op = r.a.view(r.a.at(n.data));
    if (op.sort != Sort.real_) return false;
    Q power;
    bool square = op.op == Op.pow && op.value == 2 ||
        op.op == Op.builtin && op.value == Builtin.powRN && r.constant(n.b,power) && power == Q(2);
    if (!square && op.op != Op.add && op.op != Op.mul) return false;
    if (!polynomial(r,n.a,inputs,p,term,depth+1)) return false;
    if (square) {
        term = "(" ~ term ~ "^2)";
        return p.combine(p,false);
    }
    Form q;
    string right;
    if (!polynomial(r,n.b,inputs,q,right,depth+1)) return false;
    term = "(" ~ term ~ (op.op == Op.add ? "+" : "*") ~ right ~ ")";
    return p.combine(q,op.op == Op.add);
}
