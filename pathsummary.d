module qsym.pathsummary;

import qsym.binding : Bindings, BoundTerm, BoundOp;
import qsym.collected : collected;
import qsym.product : productCollected;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Number, Rational, Sort, Term;
import qsym.orderedpath : CountedPath;
import qsym.report : Report;

@safe:

/// The final transition may forget the incoming state. Earlier transitions
/// still have to preserve constant scores, including missing ones. Passing
/// to the final step is only a terminal equality, never a rewrite of an
/// intermediate presentation.
private struct Refresh {
    Arena a;
    Bindings b;
    CountedPath path;
    BoundTerm input, dead;
    uint fuel = 512;

    /// Abstract only projections of the counter. Replacing the entire
    /// incoming state by a concrete tuple could hide a dependency on the
    /// carried value or make a partial operation look total.
    BoundTerm rankOnly(BoundTerm t, BoundTerm rank) {
        if (!fuel) return BoundTerm.init;
        --fuel;
        auto ctx = b.context(rank), n = b.node(t);
        if (!b.depends(t,0))
            return b.substitute(t,ctx,[b.bottom(ctx,b.type(input)),b.bottom(ctx,b.type(dead))]);
        if (n.op == BoundOp.first || n.op == BoundOp.get) {
            auto state = b.node(b.at(n.a));
            if (state.op != BoundOp.variable || state.data != 0) return BoundTerm.init;
            if (!path.vector && n.op == BoundOp.first) return rank;
            if (path.vector && n.op == BoundOp.get) {
                auto i = b.node(b.at(n.b));
                if (i.op == BoundOp.scalar && a.at(i.data) == a.natural_(0)) return rank;
            }
            return BoundTerm.init;
        }
        if (n.op != BoundOp.pair && n.op != BoundOp.vectorCons &&
            n.op != BoundOp.primitive && n.op != BoundOp.conditional) return BoundTerm.init;
        BoundTerm[] children;
        foreach (id; [n.a,n.b,n.c]) if (id != uint.max) {
            auto child = rankOnly(b.at(id),rank);
            if (child == BoundTerm.init) return BoundTerm.init;
            children ~= child;
        }
        return b.rebuild(t,ctx,children);
    }

    BoundTerm replacement(BoundTerm t) {
        auto ctx = b.push(b.empty(),b.type(b.at(b.node(input).a)));
        auto next = rankOnly(t,b.variable(ctx,0));
        if (next == BoundTerm.init || !b.totalCell(next)) return BoundTerm.init;
        auto i = path.upward ? a.number(Number(a.number(path.count).re - Rational(1)),Sort.integer)
                             : a.natural_(1);
        return b.substitute(next,b.empty(),[b.scalar(b.empty(),i)]);
    }

    /// Walk the transition tree in source order. Visit even zero-weight
    /// calls, since partial evaluation can make them observable.
    BoundTerm terminal(uint id, out Rational mass) {
        if (!fuel) return BoundTerm.init;
        --fuel;
        auto t = b.at(id), q = b.node(t), ctx = b.empty();
        if (q.op == BoundOp.distributionAdd) {
            Rational p,r;
            auto left = terminal(q.a,p);
            if (left == BoundTerm.init) return BoundTerm.init;
            auto right = terminal(q.b,r);
            if (right == BoundTerm.init) return BoundTerm.init;
            mass = p+r;
            return b.rebuild(t,ctx,[left,right]);
        }
        if (q.op == BoundOp.distributionScale) {
            auto c = b.node(b.at(q.a));
            Number k;
            if (c.op != BoundOp.scalar || !b.literalNumber(a.at(c.data),k) ||
                k.words > 64 || !k.im.zero || k.re < Rational(0)) return BoundTerm.init;
            auto d = terminal(q.b,mass);
            if (d == BoundTerm.init) return BoundTerm.init;
            mass = mass*k.re;
            return b.rebuild(t,ctx,[b.scalar(ctx,a.at(c.data)),d]);
        }
        if (q.op != BoundOp.apply) return BoundTerm.init;
        auto arg = b.at(q.b), suffix = replacement(b.at(b.node(arg).b));
        if (suffix == BoundTerm.init) return BoundTerm.init;
        auto state = b.rebuild(arg,ctx,[b.at(b.node(input).a),suffix]);
        mass = Rational(1);
        return b.substitute(b.at(path.stop),ctx,[state,dead]);
    }

    Report read(FunctionResult r, bool normalize) {
        auto root = r.reduction.output;
        if (b is null || b.dependent || b.telescope || r.lowered || r.exhausted ||
            r.scalarOnly || root == BoundTerm.init || !path.readPath(a,b,root.id) ||
            path.count == Term.init || !a.isNumber(path.count) ||
            a.number(path.count).re < Rational(1)) return Report.init;
        input = b.at(b.node(root).b);
        if (b.context(root) != b.empty() || !b.totalCell(input)) return Report.init;
        auto ctx = b.context(b.at(path.stop));
        dead = b.bottom(b.empty(),b.type(b.variable(ctx,1)));
        // An upward product already carries the end bound in its input.
        if (!path.upward)
            input = b.rebuild(input,b.empty(),[b.scalar(b.empty(),a.natural_(0)),b.at(path.seed)]);
        Rational mass;
        auto outLaw = terminal(path.row,mass);
        if (outLaw == BoundTerm.init || !mass.one) return Report.init;
        r.reduction = b.normalize(outLaw,4096,true);
        auto law = collected(a,r,normalize);
        if (!law.literal.length) law = productCollected(a,r,false,normalize);
        if (!law.literal.length || law.mass != "1") return Report.init;
        auto report = Report(law,normalize ? "Normalized" : "TotalEq","qsym_refresh");
        if (law.mean.length) {
            report.meanFromLaw = true;
            report.meanTactic = (normalize ? "refine (reported γ ξ ρ).mean _ _ ?_" :
                "refine ((reported γ ξ ρ) _).trans ?_") ~
                "\n  unfold displayed average\n  qsym_collect_pairing";
        }
        return report;
    }
}

package Report pathSummary(Arena a, FunctionResult r, bool normalize) {
    return Refresh(a,r.bindings).read(r,normalize);
}
