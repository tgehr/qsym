module qsym.scoreprobe;

import qsym.binding : Bindings, BoundOp, BoundTerm, BindingResult, Scope;
import qsym.finite : WeightedAtom, linearWeights;
import qsym.ir : Arena, Rational, Sort;
import qsym.product : ProductPrinter;

@safe:

/// The first proof is an equality for partial scores. An optional second
/// proof specializes its residual integrals to values of a total score.
/// The latter only proves a terminal observation, never a rewrite.
package struct ObservationProbe {
    BindingResult trace, coefficients;
    string[] arguments;
    bool flatInput;
}

/// Abstract applications of the score to closed values while retaining
/// every integral, mask and arithmetic operation. Independent real binders
/// make the existing scalar integration rules applicable. In the certificate
/// they are instantiated at the actual score values, including markers that
/// occur only on paths of zero mass.
package bool totalSupport(Arena a, Bindings b, bool markers, ObservationProbe* probe,
                          out WeightedAtom[] atoms) {
    auto root = probe.trace.output;
    bool flat = probe.flatInput;
    if (root == BoundTerm.init || !b.integrateContinuous() || b.node(root).op != BoundOp.lambda)
        return false;
    auto ctx = b.empty(), realType = b.scalarType(Sort.real_);
    uint budget = 8192;
    uint[uint] applications, positions;
    BoundTerm[] points;
    Rational[][uint] coordinates;
    bool integral;
    bool discover(uint id, uint depth) {
        if (!budget || depth > 64) return false;
        --budget;
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.apply) {
            auto f = b.node(b.at(n.a));
            if (f.op != BoundOp.variable || f.data != depth) return false;
            auto arg = b.at(n.b), value = b.node(arg);
            bool failure = markers && value.op == BoundOp.distributionZero;
            string literal;
            Rational[] values;
            if (failure) literal = flat ? "0" : "f .zero";
            else {
                if (markers && value.op != BoundOp.distributionDirac) return false;
                auto printer = ProductPrinter(a,b);
                string shown;
                // A variable, in particular an integration variable, is
                // not a literal point and cannot leave its binder.
                if (!printer.point(markers ? value.a : n.b,shown,literal,values)) return false;
                literal = markers && !flat ? "f (.dirac (" ~ literal ~ "))" : "f (" ~ literal ~ ")";
            }
            BoundTerm[] env;
            foreach (i; 0 .. b.depth(b.context(arg)))
                env ~= b.bottom(ctx,b.type(b.variable(b.context(arg),i)));
            auto closed = b.substitute(arg,ctx,env);
            if (auto index = closed.id in positions) applications[id] = *index;
            else {
                if (points.length == 32) return false;
                applications[id] = positions[closed.id] = cast(uint)points.length;
                points ~= flat ? closed : b.distribution(ctx,BoundOp.distributionDirac,[closed]);
                coordinates[points[$-1].id] = values;
                probe.arguments ~= literal;
            }
            return true;
        }
        switch (n.op) {
            case BoundOp.variable: return n.data < depth;
            case BoundOp.scalar, BoundOp.distributionLebesgue: return true;
            case BoundOp.lambda: return discover(n.a,depth+1);
            case BoundOp.distributionMass: integral = true; break;
            case BoundOp.distributionWeight, BoundOp.primitive: break;
            default: return false;
        }
        foreach (child; [n.a,n.b,n.c]) if (child != uint.max && !discover(child,depth)) return false;
        return true;
    }
    auto body = b.node(root).a;
    if (!discover(body,0) || !integral || !points.length) return false;
    auto count = cast(uint)points.length;
    auto scope_ = ctx;
    foreach (_; 0 .. count) scope_ = b.push(scope_,realType);
    BoundTerm abstractScore(uint id, Scope target, uint depth) {
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.apply)
            return b.variable(target,depth+count-1-applications[id]);
        if (n.op == BoundOp.scalar) return b.scalar(target,a.at(n.data));
        if (n.op == BoundOp.variable) return b.variable(target,n.data);
        if (n.op == BoundOp.lambda) {
            auto inner = b.push(target,b.type(b.variable(b.context(b.at(n.a)),0)));
            return b.lambda(abstractScore(n.a,inner,depth+1));
        }
        BoundTerm[] args;
        foreach (child; [n.a,n.b,n.c]) if (child != uint.max)
            args ~= abstractScore(child,target,depth);
        if (n.op == BoundOp.primitive) return b.primitive(a.at(n.data),args);
        return b.distribution(target,n.op,args);
    }
    auto term = abstractScore(body,scope_,0);
    foreach (_; 0 .. count) term = b.lambda(term);
    probe.coefficients = b.normalize(term,4096,true);
    if (probe.coefficients.exhausted) return false;
    auto reduced = probe.coefficients.output;
    foreach (_; 0 .. count) {
        auto n = b.node(reduced);
        if (n.op != BoundOp.lambda) return false;
        reduced = b.at(n.a);
    }
    if (!linearWeights(a,b,reduced.id,(id,w) {
        auto n = b.node(b.at(id));
        if (n.op != BoundOp.variable || n.data >= count || w < Rational(0)) return false;
        auto point = points[count-1-n.data];
        if (!flat || b.node(point).op != BoundOp.distributionZero)
            atoms ~= WeightedAtom(point,w);
        return true;
    }) || atoms.length > 512) return false;
    // The order in which the scalar simplifier arranges products should
    // not affect the order of the displayed outcomes.
    import std.algorithm : sort, cmp;
    sort!((x,y) => cmp(coordinates[x.dirac.id],coordinates[y.dirac.id]) < 0)(atoms);
    return true;
}
