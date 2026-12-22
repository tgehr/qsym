module qsym.retainedrows;

import qsym.binding : BoundOp, BoundTerm;
import qsym.collected : outcomeType;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Builtin, Number, Op, Operand, Rational, Sort, Term;
import qsym.simplify : simplify;
import qsym.report : Report, RetainedDensity, hasNegativeScale, rowSupport;
import qsym.spec : Parameter;
import qsym.text : Syntax;
import qsym.types : TypeId, TypeKind;
import std.array : join, split;
import std.conv : text;


/// Integrate out an arbitrary suffix which can filter a vector of
/// earlier coordinates but cannot change that vector. Keep the original
/// order of the integrals and their weights in the proved distribution.
package Report retainedRows(Arena a, FunctionResult result, ref FunctionSyntax syntax,
                            string axis, bool normalize) {
    auto b = result.bindings;
    if (b is null || result.exhausted || b.dependent || b.telescope ||
        syntax.scalar.variables.length || !b.integrateContinuous()) return Report.init;
    auto ty = outcomeType(result,false);
    if (ty == TypeId.init) return Report.init;
    auto v = b.typePool.view(ty);
    if (v.kind != TypeKind.vector || !v.dimension.constant || v.length < 2 ||
        v.length > 16 || v.fields[0] != b.scalarType(Sort.real_)) return Report.init;
    auto names = axis.split(",");
    if (v.length != names.length) return Report.init;
    auto count = cast(uint)v.length;
    auto root = result.reduction.output, body = root;
    BoundTerm[] priors;
    foreach (i; 0 .. count) {
        auto n = b.node(body);
        if (n.op != BoundOp.distributionBind) return Report.init;
        auto p = b.node(b.at(n.a)), k = b.node(b.at(n.b));
        if (k.op != BoundOp.lambda || p.op != BoundOp.distributionWeight ||
            b.node(b.at(p.b)).op != BoundOp.distributionLebesgue ||
            b.node(b.at(p.a)).op != BoundOp.lambda) return Report.init;
        priors ~= b.at(n.a);
        body = b.at(k.a);
    }
    if (b.node(body).op == BoundOp.distributionDirac || hasNegativeScale(a,result)) return Report.init;
    auto inner = b.context(body);
    BoundTerm point;
    uint[] order;
    string atom(uint id, uint depth) {
        auto row = b.node(b.at(id));
        uint[] positions = new uint[count];
        positions[] = uint.max;
        foreach (uint i; 0 .. count) {
            if (row.op != BoundOp.vectorCons) return null;
            auto x = b.node(b.at(row.a));
            if (x.op != BoundOp.variable || x.data < depth || x.data-depth >= count ||
                positions[x.data-depth] != uint.max) return null;
            positions[x.data-depth] = i;
            row = b.node(b.at(row.b));
        }
        if (row.op != BoundOp.vectorNil || order.length && positions != order) return null;
        if (!order.length) {
            order = positions;
            auto ctx = b.context(b.at(id));
            BoundTerm[] env;
            foreach (j; 0 .. depth) env ~= b.bottom(inner,b.type(b.variable(ctx,j)));
            foreach (j; 0 .. count) env ~= b.variable(inner,j);
            point = b.substitute(b.at(id),inner,env);
        }
        return "(.point rfl)";
    }
    auto witness = rowSupport(result,body.id,true,&atom);
    if (!witness.length || !order.length) return Report.init;
    auto ctx = b.empty();
    auto mass = b.normalize(b.distribution(ctx,BoundOp.distributionMass,[root]),4096,true);
    Number z;
    auto evidence = b.node(mass.output);
    if (mass.exhausted || evidence.op != BoundOp.scalar ||
        !b.literalNumber(a.at(evidence.data),z) || z.re.words > 128 || z.re < Rational(0) ||
        normalize && z.re.zero) return Report.init;
    auto retained = b.distribution(inner,BoundOp.distributionMass,[body]);
    auto leaf = b.distribution(inner,BoundOp.distributionDirac,[point]);
    auto packed = b.distribution(inner,BoundOp.distributionScale,[retained,leaf]);
    foreach_reverse (prior; priors)
        packed = b.distribution(b.context(prior),BoundOp.distributionBind,[prior,b.lambda(packed)]);
    auto normalizer = a.real_(normalize ? z.re.inverse : Rational(1));
    if (normalize) packed = b.distribution(ctx,BoundOp.distributionScale,[b.scalar(ctx,normalizer),packed]);
    auto weighted = b.normalize(packed,4096,true);
    if (weighted.exhausted) return Report.init;

    // For display multiply the weights on a path, substituting the named
    // axes for the binders only after eliminating the latent coordinates.
    Parameter[] params;
    string[] measures;
    foreach (name; names) {
        params ~= Parameter(name,Sort.real_);
        measures ~= "λ[" ~ name ~ "]";
    }
    BoundTerm[] env;
    foreach (i; order) env ~= b.scalar(ctx,a.variable(Sort.real_,i));
    auto product = a.real_(1);
    bool append(BoundTerm factor, uint n) {
        auto closed = b.substitute(factor,ctx,env[count-n..$]);
        auto reduced = b.normalize(closed,2048,true);
        auto t = b.node(reduced.output);
        if (reduced.exhausted || t.op != BoundOp.scalar) return false;
        product = a.mul(product,a.at(t.data));
        return true;
    }
    auto row = b.node(weighted.output);
    uint i;
    while (true) {
        if (row.op == BoundOp.distributionScale) {
            if (!append(b.at(row.a),i)) return Report.init;
            row = b.node(b.at(row.b));
        } else if (row.op == BoundOp.distributionBind && i < count) {
            auto p = b.node(b.at(row.a)), k = b.node(b.at(row.b));
            if (p.op != BoundOp.distributionWeight || k.op != BoundOp.lambda ||
                b.node(b.at(p.b)).op != BoundOp.distributionLebesgue) return Report.init;
            auto w = b.node(b.at(p.a));
            if (w.op != BoundOp.lambda || !append(b.at(w.a),++i)) return Report.init;
            row = b.node(b.at(k.a));
        } else break;
    }
    if (i != count || row.op != BoundOp.distributionDirac || b.at(row.a) != point) return Report.init;
    auto pdf = simplify(a,product);
    if (pdf.exhausted || a.sort(pdf.output) != Sort.real_) return Report.init;
    auto density = pdf.output;
    auto factors = a.multisetTerms(a.multiset(density,Op.mul));
    bool changed;
    foreach (ref f; factors) {
        if (a.sort(f.term) != Sort.real_) return Report.init;
        auto next = contrast(a,f.term);
        changed |= next != f.term;
        f.term = next;
    }
    if (changed) density = a.region(Op.mul,Sort.real_,factors);
    Report report;
    report.law.display = "(" ~ Syntax(params).format(a,density) ~ ")·" ~ measures.join("·");
    report.law.leanType = text("Fin ",count," → ℝ");
    report.law.mass = z.re.toString;
    report.tactic = witness;
    import qsym.proof : leanConstructor;
    report.restriction = new RetainedDensity(weighted,mass,false,count,
        leanConstructor(a,a.view(normalizer)));
    return report;
}

// For a contrast with a common scale, print the contrast once. Use
// erfc(u) = 1 + erf(-u) (ErrorFunctionBasis.complement and .reflect).
// Keep isolated tails, especially one-sided truncations, in erfc form.
private Term contrast(Arena a, Term tail) {
    auto e = a.view(tail);
    if (e.op != Op.builtin || e.value != Builtin.erfcR) return tail;
    auto factors = a.multisetTerms(a.multiset(a.at(e.a),Op.mul));
    foreach (i, factor; factors) {
        if (factor.count != 1 || a.view(factor.term).op != Op.add) continue;
        Operand[] terms;
        Term common;
        foreach (item; a.multisetTerms(a.multiset(factor.term,Op.add))) {
            Operand[] coeff, rest;
            bool negate = true;
            foreach (part; a.multisetTerms(a.multiset(item.term,Op.mul))) {
                if (a.isNumber(part.term)) {
                    auto q = a.number(part.term).re;
                    if (q < Rational(0)) {
                        if (part.count % 2) negate = !negate;
                        part.term = a.real_(-q);
                    }
                    coeff ~= part;
                } else if (a.view(part.term).op == Op.variable) rest ~= part;
                else coeff ~= part;
            }
            auto scale = a.region(Op.mul,Sort.real_,coeff);
            if (!rest.length || terms.length && scale != common) return tail;
            common = scale;
            auto v = a.region(Op.mul,Sort.real_,rest);
            terms ~= Operand(negate ? a.neg(v) : v,item.count);
        }
        if (terms.length < 2) continue;
        factors[i] = Operand(common,1);
        auto scale = a.region(Op.mul,Sort.real_,factors);
        auto radicand = Rational(1);
        Operand[] others;
        foreach (p; a.multisetTerms(a.multiset(scale,Op.mul))) {
            auto n = a.view(p.term);
            if (p.count == 1 && n.op == Op.builtin && n.value == Builtin.sqrtR &&
                a.isNumber(a.at(n.a)) && a.number(a.at(n.a)).re > Rational(0) &&
                radicand.words + a.number(a.at(n.a)).re.words <= 128)
                radicand = radicand * a.number(a.at(n.a)).re;
            else others ~= p;
        }
        if (!radicand.one) others ~= Operand(a.call(Builtin.sqrtR,[a.real_(radicand)]),1);
        auto reduced = simplify(a,a.region(Op.mul,Sort.real_,others));
        if (reduced.exhausted) return tail;
        auto phase = a.mul(a.region(Op.add,Sort.real_,terms),reduced.output);
        return a.add(a.call(Builtin.erfR,[phase]),a.real_(1));
    }
    return tail;
}
