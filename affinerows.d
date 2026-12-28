// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.affinerows;

import qsym.binding : BoundOp, BoundTerm, Scope;
import qsym.collected : outcomeType;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Builtin, Op, Number, Rational, Sort, Term;
import qsym.orbit : Reader;
import qsym.report : Report, RetainedDensity, hasNegativeScale, rowSupport;
import qsym.simplify : simplify;
import qsym.spec : Parameter;
import qsym.statisticsproof : StatisticsProofs;
import qsym.text : Syntax;
import qsym.types : TypeId, TypeKind;
import std.array : join, split;
import std.conv : text;

private alias Q = Rational;
private struct Axis {
    uint index = uint.max;
    Q shift, slope;
    Q[16] earlier;
    Q width() const { return slope < Q(0) ? -slope : slope; }
    bool unit() const {
        foreach (v; earlier) if (!v.zero) return false;
        return slope.one && shift.zero;
    }
}

/// Choose one pivot coordinate for each successive real draw. A pivot
/// may also involve preceding draws, so the chart need only be triangular.
/// Other coordinates may depend on several draws or repeat any of them.
/// Reparameterize in draw order, also substituting through subsequent
/// conditional weights. Leave masks inside the final retained mass.
package Report affineRows(Arena a, FunctionResult r, ref FunctionSyntax syntax,
                          string axis, bool markers, bool normalize) {
    auto b = r.bindings;
    if (b is null || r.exhausted || b.dependent || b.telescope ||
        syntax.scalar.variables.length || !b.integrateContinuous()) return Report.init;
    auto ty = outcomeType(r,markers);
    if (ty == TypeId.init) return Report.init;
    auto v = b.typePool.view(ty);
    if (v.kind != TypeKind.vector || !v.dimension.constant || v.length < 2 ||
        v.length > 16 || v.fields[0] != b.scalarType(Sort.real_)) return Report.init;
    auto names = axis.split(",");
    if (names.length != v.length) return Report.init;

    auto root = r.reduction.output, body = root;
    BoundTerm[] weights, prefixes;
    Reader read = Reader(a,b);
    while (weights.length < names.length) {
        auto n = b.node(body);
        if (n.op != BoundOp.distributionBind) break;
        auto p = read.node(n.a), k = read.node(n.b);
        if (k.op != BoundOp.lambda || p.op != BoundOp.distributionWeight ||
            read.node(p.b).op != BoundOp.distributionLebesgue ||
            read.node(p.a).op != BoundOp.lambda) break;
        prefixes ~= body;
        weights ~= b.at(read.node(p.a).a);
        body = b.at(k.a);
    }
    auto count = cast(uint)weights.length;
    if (!count || hasNegativeScale(a,r)) return Report.init;
    auto inner = b.context(body);
    BoundTerm point;
    string atom(uint id, uint depth) {
        auto t = b.at(id);
        if (depth) {
            if (depth > 32) return null;
            auto ctx = b.context(t);
            BoundTerm[] row;
            foreach (j; 0 .. depth) {
                if (b.depends(t,j)) return null;
                row ~= b.bottom(inner,b.type(b.variable(ctx,j)));
            }
            foreach (j; 0 .. count) row ~= b.variable(inner,j);
            t = b.substitute(t,inner,row);
        }
        if (point != BoundTerm.init && point != t) return null;
        point = t;
        return "(Distribution.Retained.atPoint rfl)";
    }
    auto witness = rowSupport(r,body.id,true,&atom);
    if (!witness.length || point == BoundTerm.init) return Report.init;
    // Trailing draws that contribute to the likelihood but do not reach
    // the observation belong to the scored suffix, not to the chart.
    uint hidden;
    while (hidden < count && !b.depends(point,hidden)) ++hidden;
    if (hidden == count) return Report.init;
    if (hidden) {
        count -= hidden;
        body = prefixes[count];
        inner = b.context(body);
        point = BoundTerm.init;
        witness = rowSupport(r,body.id,true,&atom);
        if (!witness.length || point == BoundTerm.init) return Report.init;
    }
    auto row = b.node(point);
    if (markers) {
        if (row.op != BoundOp.distributionDirac) return Report.init;
        row = read.node(row.a);
    }
    Axis[] inputs = new Axis[count]; // in de Bruijn order
    BoundTerm[] outputs;
    bool[] free = new bool[names.length];
    foreach (uint i; 0 .. cast(uint)names.length) {
        if (row.op != BoundOp.vectorCons) return Report.init;
        Reader.AffineForm!16 f;
        if (!read.affine(row.a,count,f)) return Report.init;
        outputs ~= b.at(row.a);
        row = read.node(row.b);
        // The first nonzero de Bruijn index is the last draw used.
        foreach (j; 0 .. count) if (!f.slope[j].zero) {
            if (inputs[j].index == uint.max) {
                if (f.offset.words > 64 || f.slope[j].words > 64) return Report.init;
                inputs[j] = Axis(i,-f.offset,f.slope[j].inverse,f.slope);
                free[i] = true;
            }
            break;
        }
    }
    if (row.op != BoundOp.vectorNil) return Report.init;
    // Solve the pivots by forward substitution. Each inverse is the
    // reciprocal diagonal times (current coordinate + an affine shift
    // in preceding coordinates). Neither draw reordering nor Fubini
    // assumptions are needed.
    foreach_reverse (j; 0 .. count) {
        auto x = &inputs[j];
        if (x.index == uint.max) return Report.init;
        auto forward = x.earlier;
        x.earlier[] = Q(0);
        foreach (k; j+1 .. count) if (!forward[k].zero) {
            if (forward[k].words > 64) return Report.init;
            auto c = -forward[k] * inputs[k].slope;
            x.shift = x.shift + c * inputs[k].shift;
            x.earlier[k] = x.earlier[k] + c;
            foreach (m; k+1 .. count) x.earlier[m] = x.earlier[m] + c * inputs[k].earlier[m];
        }
        if (x.shift.words > 64) return Report.init;
        foreach (c; x.earlier) if (c.words > 64) return Report.init;
    }

    auto ctx = b.empty();
    auto mass = b.normalize(b.distribution(ctx,BoundOp.distributionMass,[root]),4096,true);
    Number z;
    auto evidence = b.node(mass.output);
    if (mass.exhausted || evidence.op != BoundOp.scalar ||
        !b.literalNumber(a.at(evidence.data),z) || z.re.words > 128 || z.re < Q(0) ||
        normalize && z.re.zero) return Report.init;
    auto one = a.real_(1);
    auto plus = a.add(one,one,true), times = a.mul(one,one,true);
    BoundTerm[] inverse(Scope scope_, uint n) {
        BoundTerm[] env;
        foreach (j; 0 .. n) {
            auto x = inputs[count-n+j];
            auto t = b.variable(scope_,j);
            if (!x.unit) {
                auto offset = b.scalar(scope_,a.real_(x.shift));
                foreach (k; count-n+j+1 .. count) if (!x.earlier[k].zero) {
                    auto coeff = b.scalar(scope_,a.real_(x.earlier[k]));
                    auto z = b.primitive(times,[coeff,b.variable(scope_,k-(count-n))]);
                    offset = b.primitive(plus,[offset,z]);
                }
                auto shifted = b.primitive(plus,[t,offset]);
                t = b.primitive(times,[b.scalar(scope_,a.real_(x.slope)),shifted]);
            }
            env ~= t;
        }
        return env;
    }
    auto normalizer = a.real_(normalize ? z.re.inverse : Q(1));
    auto retained = b.distribution(inner,BoundOp.distributionMass,[body]);
    auto leaf = b.distribution(inner,BoundOp.distributionDirac,[point]);
    auto packed = b.substitute(b.distribution(inner,BoundOp.distributionScale,[retained,leaf]),inner,inverse(inner,count));
    string[] changes = new string[count];
    auto cert = StatisticsProofs(a,r);
    string number(Q x) {
        import qsym.proof : leanConstructor;
        return "((Expr.eval ξ " ~ leanConstructor(a,a.view(a.real_(x))) ~ ").getD 0)";
    }
    foreach_reverse (uint i; 0 .. count) {
        auto x = inputs[count-i-1];
        auto env = b.context(weights[i]);
        auto w = b.substitute(weights[i],env,inverse(env,i+1));
        if (!x.unit) {
            auto width = x.width.toString;
            auto positive = cert.positive(width);
            auto slope = cert.scalarAs(a.real_(x.slope),x.slope < Q(0) ? "-(" ~ width ~ ")" : width);
            // Keep a constant offset as a numeral. With earlier axes use
            // the corresponding scalar syntax, including its exact casts.
            auto offset = x.shift.toString;
            string shift;
            foreach (k; count-i .. count) if (!x.earlier[k].zero) {
                if (!shift.length) { offset = number(x.shift); shift = "rfl"; }
                offset ~= text(" + ",number(x.earlier[k])," * x",count-k-1);
            }
            if (!shift.length) shift = cert.scalarAs(a.real_(x.shift),offset);
            auto jac = cert.scalarAs(a.real_(x.width),width);
            if (!positive.length || !slope.length || !shift.length || !jac.length) return Report.init;
            changes[i] = text("reindex (",width,") (",offset,") ",x.slope < Q(0) ? "true " : "false ",
                positive," ",slope," ",shift," ",jac," (fun _ => rfl)");
            w = b.primitive(times,[b.scalar(env,a.real_(x.width)),w]);
        } else changes[i] = "step";
        auto k = b.lambda(packed), outer = b.context(k);
        auto dx = b.distribution(outer,BoundOp.distributionLebesgue,[]);
        auto prior = b.distribution(outer,BoundOp.distributionWeight,[b.lambda(w),dx]);
        packed = b.distribution(outer,BoundOp.distributionBind,[prior,k]);
    }
    if (normalize) packed = b.distribution(ctx,BoundOp.distributionScale,[b.scalar(ctx,normalizer),packed]);
    auto weighted = b.normalize(packed,4096,true);
    if (weighted.exhausted) return Report.init;

    // Evaluate the same inverse chart in the named coordinate system.
    // Densities use one Jacobian per draw; extra coordinates are atoms.
    Parameter[] params;
    foreach (n; names) params ~= Parameter(n,Sort.real_);
    BoundTerm[] named;
    foreach (x; inputs) {
        auto y = a.variable(Sort.real_,x.index);
        auto offset = a.real_(x.shift);
        foreach (k; 0 .. count) if (!x.earlier[k].zero)
            offset = a.add(offset,a.mul(a.real_(x.earlier[k]),a.variable(Sort.real_,inputs[k].index)));
        auto raw = x.unit ? y : a.mul(a.real_(x.slope),a.add(y,offset));
        named ~= b.scalar(ctx,raw);
    }
    Term value(BoundTerm raw, uint n) {
        auto reduced = b.normalize(b.substitute(raw,ctx,named[count-n..$]),2048,true);
        auto t = b.node(reduced.output);
        if (reduced.exhausted || t.op != BoundOp.scalar) return Term.init;
        return a.at(t.data);
    }
    auto score = value(retained,count);
    if (score == Term.init) return Report.init;
    auto pdf = a.mul(normalizer,score);
    string[] measures;
    foreach (uint i; 0 .. count) {
        auto x = inputs[count-i-1];
        auto p = value(weights[i],i+1);
        if (p == Term.init) return Report.init;
        pdf = a.mul(pdf,a.mul(a.real_(x.width),p));
        measures ~= "λ[" ~ names[x.index] ~ "]";
    }
    foreach (i,name; names) if (!free[i]) {
        auto t = value(outputs[i],count);
        if (t == Term.init) return Report.init;
        measures ~= "δ(" ~ Syntax(params).format(a,t) ~ ")[" ~ name ~ "]";
    }
    auto simplified = simplify(a,pdf);
    // A real weight may simplify to a numeric subtype, especially on
    // a box with a rational Jacobian. The output is used for printing.
    if (simplified.exhausted) return Report.init;
    Report report;
    report.law.display = "(" ~ Syntax(params).format(a,simplified.output) ~ ")·" ~ measures.join("·");
    report.law.leanType = text("Fin ",names.length," → ℝ");
    report.law.mass = z.re.toString;
    report.restriction = new RetainedDensity(weighted,mass,false,count,null,changes);
    // A closed cast uses a noncomputable domain check in Lean. Prove
    // totality compositionally instead of asking definitional equality
    // to reduce the entire vector, including its casts.
    string total(uint id) {
        auto n = read.node(id);
        enum prefix = "(Distribution.Retained.";
        if (n.op == BoundOp.distributionDirac)
            return prefix ~ "mark " ~ total(n.a) ~ ")";
        if (n.op == BoundOp.vectorCons)
            return prefix ~ "cons " ~ total(n.a) ~ " " ~ total(n.b) ~ ")";
        if (n.op == BoundOp.scalar) {
            auto t = a.at(n.data);
            Number x;
            if (a.view(t).op == Op.builtin && b.literalNumber(t,x)) {
                auto p = cert.scalarAs(t,x.re.toString);
                if (p.length) return prefix ~ "literal " ~ p ~ ")";
            }
        }
        if (n.op == BoundOp.primitive) {
            auto op = a.view(a.at(n.data));
            if (op.op == Op.add || op.op == Op.mul)
                return prefix ~ (op.op == Op.add ? "add " : "mul ") ~ total(n.a) ~ " " ~ total(n.b) ~ ")";
            if (op.op == Op.builtin) {
                auto f = cast(Builtin)op.value;
                if (f >= Builtin.castNZ && f <= Builtin.castQR)
                    return text(prefix,"cast Functions.",f," (fun _ => trivial) ",total(n.a),")");
            }
        }
        return "rfl";
    }
    report.tactic = total(point.id) ~ " " ~ witness;
    return report;
}

unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    bool represented(string fields) {
        FunctionSyntax syntax;
        auto r = syntax.run(a,"bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(x:ℝ)." ~
            "bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(y:ℝ).δ((" ~ fields ~ "))))");
        return affineRows(a,r,syntax,"u,v",false,true).available;
    }
    assert(represented("x+2*y,2-x"));
    assert(!represented("x*y,y"));
    assert(!represented("x+y,x-y")); // No pivot for the first draw.
}
