module qsym.studentratio;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.cumulative : Cumulative;
import qsym.gaussianreport : Gaussian, kernel;
import qsym.ir : Arena, Builtin, Op, Rational, Sort;
import qsym.openvalue : OpenEvaluation, OpenValue, gaussianWeight;
import qsym.orbit : Reader;
import qsym.realterm : Closed, RealTerms;
import std.conv : text;

@safe:

private alias Q = Rational;
private string literal(Q q) { return text("(",q,")"); }

// On the positive half-line the event c + k·x/√(m·y) ≤ r is equivalent
// to x ≤ (r-c)·√m/k·√y. Match this event under an independent centered
// Gaussian x and chi-square y of shape 3/2. All variables belong to the
// reduced query, independently of the source syntax.
private struct Chart {
    Reader r;
    alias r this;

    bool op(uint i, Op tag) {
        auto n=node(i);
        return n.op==BoundOp.primitive && a.view(a.at(n.data)).op==tag;
    }
    bool call(uint i, Builtin tag) {
        return op(i,Op.builtin) && a.view(a.at(node(i).data)).value==tag;
    }
    bool line(BoundNode n, out uint body) {
        if (n.op!=BoundOp.distributionMass) return false;
        auto w=node(n.a);
        if (w.op!=BoundOp.distributionWeight || node(w.b).op!=BoundOp.distributionLebesgue ||
            node(w.a).op!=BoundOp.lambda) return false;
        body=node(w.a).a;
        return true;
    }
    bool number(uint i, Q q) {
        auto t=a.at(i);
        return a.isNumber(t) && a.sort(t)==Sort.real_ && a.number(t).re==q;
    }
    bool scalarCall(uint i, Builtin tag) {
        auto n=a.view(a.at(i));
        return n.op==Op.builtin && n.value==tag;
    }
    enum ns="Distribution.StudentRatio.";

    // Match the scalar factors in any order and association. Keep the
    // original product tree in the certificate and recompose it in ℝ.
    string coefficient(uint i, ref uint seen, ref uint fuel, out string expr) {
        if (!fuel) return null;
        --fuel;
        auto u=a.view(a.at(i));
        if (u.op==Op.mul) {
            string lhs,rhs;
            auto left=coefficient(u.a,seen,fuel,lhs), right=coefficient(u.b,seen,fuel,rhs);
            if (!left.length || !right.length) return null;
            expr=text("(",lhs," * ",rhs,")");
            return text("(Value.mul ",left," ",right,")");
        }
        if (number(i,Q(2))) {
            seen|=1;
            return expr="x";
        }
        if (u.op!=Op.inv) return null;
        auto v=a.view(a.at(u.a));
        if (scalarCall(u.a,Builtin.sqrtR) && scalarCall(v.a,Builtin.pi)) {
            seen|=2;
            return expr="y";
        }
        if (scalarCall(u.a,Builtin.powerR) && number(v.a,Q(2)) && number(v.b,Q(3)/Q(2))) {
            seen|=4;
            return expr="z";
        }
        return null;
    }
    bool density(uint i, out string factor) {
        if (!op(i,Op.mul) || node(node(i).a).op!=BoundOp.scalar || !op(node(i).b,Op.mul)) return false;
        // Three different leaves and exactly two multiplication nodes.
        uint seen, fuel=5;
        string expr;
        auto tree=coefficient(node(node(i).a).data,seen,fuel,expr);
        if (seen!=7 || !tree.length) return false;
        factor=text("(",ns,"factor (fun x y z => ",tree,") (fun x y z => congrArg some ",
            Closed.equal(expr,"x * (y * z)"),"))");
        auto w=node(node(i).b);
        if (!call(w.a,Builtin.sqrtR) || !local(node(w.a).a) || !call(w.b,Builtin.expR)) return false;
        auto e=node(w.b).a;
        return op(e,Op.mul) && local(node(e).a) && node(node(e).b).op==BoundOp.scalar &&
            number(node(node(e).b).data,Q(-1)/Q(2));
    }
    string shown(uint i, ref OpenEvaluation e, string target) {
        auto v=e.term(i);
        if (v.kind!=OpenValue.Kind.real_ || !v.plain) return null;
        return text("(Eq.trans ",v.proof," (congrArg some ",Closed.equal(v.form.expression,target),"))");
    }
    string scale(uint i, uint axis, ref OpenEvaluation e, out Q c) {
        Reader.Affine f;
        if (!affine(i,2,f) || !f.offset.zero || !f.slope[1-axis].zero) return null;
        c=f.slope[axis];
        if (c<=Q(0) || c.words>32) return null;
        return shown(i,e,text(axis?"x":"y"," * ",literal(c)));
    }

    Cumulative solve(BoundNode n, uint axis, string name) {
        uint body, inner;
        Gaussian g;
        string coefficientProof;
        if (!line(n,body) || !op(body,Op.mul) || !line(node(node(body).b),inner) ||
            !kernel(a,b,node(node(body).a),g) || !g.mean.zero || !op(inner,Op.mask) ||
            !density(node(inner).b,coefficientProof)) return Cumulative.init;
        auto event=node(inner).a;
        if (!op(event,Op.and_) || !op(node(event).a,Op.le) || !op(node(event).b,Op.and_))
            return Cumulative.init;
        auto domain=node(node(event).a), guard=node(node(event).b);
        if (!local(domain.b) || node(domain.a).op!=BoundOp.scalar || !number(node(domain.a).data,Q(0)) ||
            !op(guard.a,Op.nonzero) ||
            !local(node(guard.a).a) || !op(guard.b,Op.le)) return Cumulative.init;
        auto test=node(guard.b);
        if (node(test.b).op!=BoundOp.scalar) return Cumulative.init;
        auto bound=a.view(a.at(node(test.b).data));
        if (bound.op!=Op.variable || bound.value!=axis) return Cumulative.init;
        auto e=OpenEvaluation(a,b,new RealTerms,null);
        e.variables=[e.realVariable("x"),e.realVariable("y")];
        auto r0=text("(ξ.real ",axis,")");
        string eventProof="rfl";
        uint ratio=test.a;
        if (op(ratio,Op.add)) {
            auto sum=node(ratio);
            Q shift;
            bool left=constant(sum.a,shift);
            if (!left && !constant(sum.b,shift)) return Cumulative.init;
            auto c=shown(left?sum.a:sum.b,e,literal(shift));
            if (!c.length) return Cumulative.init;
            eventProof=text("(",ns,left?"shiftLeft ":"shiftRight ",r0," ",c," _)");
            r0=text("(",r0," - ",literal(shift),")");
            name=text("(",name,shift<Q(0)?"+":"-",shift<Q(0)?-shift:shift,")");
            ratio=left?sum.b:sum.a;
        }
        if (!op(ratio,Op.mul)) return Cumulative.init;
        auto point=node(ratio);
        if (!op(point.b,Op.inv) || !call(node(point.b).a,Builtin.sqrtR)) return Cumulative.init;
        Q k,m;
        auto p=scale(point.a,1,e,k),q=scale(node(node(point.b).a).a,0,e,m);
        if (!p.length || !q.length) return Cumulative.init;
        auto gauss=gaussianWeight(a,b,node(body).a,0,g.mean,g.variance);
        // The integrated curve depends on a single squared scale. Derive
        // both occurrences from it, including its reciprocal in atan.
        auto s=k*k*g.variance/m, t=s.inverse;
        auto v=literal(g.variance), u=literal(k), w=literal(m);
        auto hv=Closed.positive(v),hk=Closed.positive(u),hm=Closed.positive(w);
        if (!gauss.length || !hv.length || !hk.length || !hm.length) return Cumulative.init;
        auto hs=Closed.equal(literal(s),text(u,"^2 * ",v," / ",w));
        auto ht=Closed.equal(literal(t),text("1 / ",literal(s)));
        auto root=text("Real.sqrt ",literal(s));
        auto arg=text("(",r0," * Real.sqrt ",w," / ",u,")");
        auto value=text("(",r0," * (",r0,"^2 + ",literal(s),")⁻¹ * ",root,
            " + Real.arctan (",r0," * ",literal(t)," * ",root,")) * Real.pi⁻¹ + 1/2");
        auto proof=text("(",ns,"scaled (v := ",v,") (k := ",u,") (m := ",w,") (s := ",literal(s),
            ") (t := ",literal(t),") ",r0," ",hv," ",hk," ",hm," ",hs," ",ht,"\n        (",
            ns,"result (v := ",v,") ",hv," ",arg," (fun x =>\n          ",ns,"outer (x := x) (v := ",v,
            ") (z := ",arg,") (",gauss," x)\n            (fun y => ",ns,"guard (x := x) (y := y) (k := ",u,
            ") (m := ",w,") (r := ",r0,") ",hk," ",hm," ",p," ",q," ",eventProof,
            "\n              (fun hy => ",ns,"weight ",coefficientProof," hy)))))");
        auto factor=s.one?"":text("·sqrt(",s,")");
        auto display=text("(",name,"·(",name,"^2+",s,")⁻¹",factor,"+atan(",name,
            t.one?"":text("·(",t,")"),factor,"))·π⁻¹+1/2");
        return Cumulative(display,value,null,proof);
    }
}

package Cumulative studentRatio(Arena a, Bindings b, BoundNode n, uint axis, string x) {
    return Chart(Reader(a,b)).solve(n,axis,x);
}
