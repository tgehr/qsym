module qsym.binomialrange;

import qsym.binding : Bindings, BoundOp;
import qsym.ir : Arena, Builtin, Op, Rational, Sort, Term;
import qsym.randomwalkchecked : Walk;

/// The finite kernel and the sum of independent Bernoulli trials have
/// identical scalar observations. Check every factor, both endpoints of
/// the range, the reported atom, and the possible outer failure marker.
/// In particular a free parameter is not itself evidence of a precondition.
package bool binomialRange(Arena a, Bindings b, uint id, out Term length,
                            out Rational probability, out uint parameter) @safe {
    import qsym.simplify : simplify;
    auto w = Walk(a,b);
    auto outer = w.node(id);
    bool guarded = outer.op == BoundOp.conditional;
    if (guarded && (!w.failure(outer.c) || w.node(outer.a).op != BoundOp.scalar)) return false;
    auto rows = w.node(guarded ? outer.b : id);
    if (rows.op != BoundOp.distributionRange || w.node(rows.a).op != BoundOp.scalar) return false;
    auto row = w.node(w.inside(rows.b,BoundOp.lambda));
    auto i = w.success(row.b);
    if (row.op != BoundOp.distributionScale || !w.variable(i,0)) return false;

    auto product = w.node(row.a), left = w.node(product.a);
    if (!w.primitive(row.a,Op.mul) || !w.primitive(product.a,Op.mul) ||
        !w.builtin(left.b,Builtin.powRN) || !w.builtin(product.b,Builtin.powRN)) return false;
    auto choose = left.a;
    foreach (castOp; [Builtin.castQR,Builtin.castZQ,Builtin.castNZ]) {
        if (!w.builtin(choose,castOp)) return false;
        choose = w.node(choose).a;
    }
    auto coeff = w.node(choose), first = w.node(left.b), rest = w.node(product.b);
    if (coeff.op != BoundOp.chooseN || w.node(coeff.a).op != BoundOp.scalar ||
        coeff.b != i || first.b != i || !w.builtin(rest.b,Builtin.subN) ||
        w.node(rest.b).a != coeff.a || w.node(rest.b).b != i ||
        w.node(first.a).op != BoundOp.scalar || w.node(rest.a).op != BoundOp.scalar) return false;
    length = a.at(w.node(coeff.a).data);
    auto bound = a.at(w.node(rows.a).data);
    if (bound != simplify(a,a.add(length,a.natural_(1))).output) return false;

    auto p = a.at(w.node(first.a).data), q = a.at(w.node(rest.a).data);
    if (guarded) {
        if (!w.scalar(first.a,Op.variable,Sort.real_) || q != a.sub(a.real_(1),p) ||
            a.at(w.node(outer.a).data) != a.and_(a.le(a.real_(0),p),a.le(p,a.real_(1)))) return false;
        parameter = first.a;
    } else {
        // Closed rationals retain exact casts to ℝ inside a binder.
        Term literal(Term t) {
            foreach (op; [Builtin.castQR,Builtin.castZQ,Builtin.castNZ]) {
                auto v = a.view(t);
                if (v.op == Op.builtin && v.value == op) t = a.viewChild(t,0);
            }
            return t;
        }
        p = literal(p);
        q = literal(q);
        if (!a.isNumber(p) || !a.isNumber(q)) return false;
        parameter = uint.max;
        probability = a.number(p).re;
        if (probability < Rational(0) || probability > Rational(1) ||
            !(probability+a.number(q).re).one) return false;
    }
    return true;
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    bool recognized(string bound = "n+1", string atom = "i", string power = "n sub i",
                    string complement = "1-p", string condition = "0≤p∧p≤1") {
        FunctionSyntax syntax;
        syntax.declare("n:ℕ");
        syntax.declare("p:ℝ");
        auto term = "if " ~ condition ~ " then rangeD(" ~ bound ~ ",λ(i:ℕ)." ~
            "scaleD((choose(n,i):ℝ)*p^i*(" ~ complement ~ ")^(" ~ power ~ "),δ(δ(" ~ atom ~ "))))" ~
            " else δ(zeroD(ℕ))";
        auto result = syntax.run(a,term);
        uint parameter;
        Term length;
        Rational q;
        return binomialRange(a,result.bindings,result.reduction.output.id,length,q,parameter);
    }
    assert(recognized());
    assert(!recognized("n"));
    assert(!recognized("n+1","i+1"));
    assert(!recognized("n+1","i","i sub n"));
    assert(!recognized("n+1","i","n sub i","p"));
    assert(!recognized("n+1","i","n sub i","1-p","p≤1"));
}
