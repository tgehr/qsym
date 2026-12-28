module qsym.gaussiancomparison;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, kernel;
import qsym.ir : Arena, Builtin, Op, Rational, Session, Sort, Term;
import qsym.openvalue : OpenEvaluation, OpenValue, gaussianWeight;
import qsym.orbit : Reader;
import qsym.realterm : Closed, RealTerms;
import qsym.report : Report, ObservedTerms;
import qsym.types : TypeId, TypeKind;
import std.algorithm : reverse;
import std.array : join, split;
import std.conv : text;

@safe:

private alias Form = Reader.AffineForm!0;
private alias Q = Rational;
private enum ns = "Distribution.Gaussian.Comparison.";

private string lit(Q x) { return text("(",x,")"); }

private string linear(ref Form row, size_t n) {
    string[] parts;
    foreach (i,u; row.slope[0..n]) if (!u.zero) parts ~= text(lit(u)," * z",i);
    return parts.join(" + ");
}

private string affine(ref Form row, size_t n) {
    auto shift = linear(row,n);
    auto bias = lit(row.offset);
    return !shift.length ? bias : "(" ~ bias ~ " + (" ~ shift ~ "))";
}

/// One row of a triangular Gaussian system. The density's exact
/// expression is checked separately from its extracted parameters.
private struct Draw {
    Form mean;
    Q variance;
    uint weight;

    string evidence(ref Reader r, uint depth) {
        auto reals = new RealTerms;
        auto e = OpenEvaluation(r.a,r.b,reals,null);
        auto x = e.realVariable("x");
        foreach (i; 0..depth) e.variables ~= e.realVariable(text("z",i));
        e.variables ~= x;
        auto w = e.term(weight);
        if (w.kind != OpenValue.Kind.real_ || !w.plain) return null;
        auto shift = linear(mean,depth);
        return gaussianWeight(reals,w.form,(whole) => e.shown(w,whole),
            mean.offset,variance,shift.length ? "(" ~ shift ~ ")" : null);
    }
}

/// A comparison is a half-line test on a single affine score.
/// When removing a draw we update the score and its noise variance
/// together. A score may still depend on retained coordinates, but a
/// previous block's private coordinates must cancel completely.
private struct Gate {
    Form score;
    Q variance;
    string prefix, suffix;
    bool closed;
}

private struct Path {
    Reader r;
    uint n;
    bool scalar;
    Draw[] draws;
    Gate[] gates;
    uint start;
    uint[] order;
    string[] entries;

    bool draw(uint id) {
        auto d = r.node(id);
        if (d.op != BoundOp.distributionWeight || r.node(d.a).op != BoundOp.lambda ||
            r.node(d.b).op != BoundOp.distributionLebesgue) return false;
        auto center = new Form;
        Gaussian g;
        auto weight = r.node(d.a).a;
        if (!kernel(r.a,r.b,r.node(weight),g,cast(uint)draws.length+1,center)) return false;
        reverse(center.slope);
        draws ~= Draw(*center,g.variance,weight);
        return true;
    }

    bool test(uint id, bool flipped) {
        uint count = cast(uint)draws.length;
        if (count < start) return false;
        auto p = r.node(id);
        bool negated = flipped;
        uint depth;
        while (p.op == BoundOp.primitive && r.a.view(r.a.at(p.data)).op == Op.not_) {
            if (!r.budget) return false;
            --r.budget;
            ++depth;
            negated = !negated;
            p = r.node(p.a);
        }
        if (p.op != BoundOp.primitive) return false;
        auto op = r.a.view(r.a.at(p.data)).op;
        if (op != Op.lt && op != Op.le) return false;
        Form row, sub;
        if (!r.affine(negated ? p.b : p.a,count,row) || !r.affine(negated ? p.a : p.b,count,sub)) return false;
        row.offset = row.offset-sub.offset;
        foreach (i,ref c; row.slope) c = c-sub.slope[i];
        reverse(row.slope);
        auto closed = (op == Op.le) != negated;
        auto ray = closed ? "Iic" : "Iio";
        auto reals = new RealTerms;
        auto e = OpenEvaluation(r.a,r.b,reals,null);
        foreach (i; 0..count) e.variables ~= e.realVariable(text("z",i));
        auto u = e.term(p.a), v = e.term(p.b);
        if (u.kind != OpenValue.Kind.real_ || !u.plain || v.kind != OpenValue.Kind.real_ || !v.plain)
            return false;
        auto diff = negated ? v.form : u.form;
        auto other = negated ? u.form : v.form;
        string score(size_t i) { return text("(",lit(row.slope[i])," * z",i," + ",affine(row,i),")"); }
        auto eq = Closed.equal("(" ~ diff.expression ~ ") - (" ~ other.expression ~ ")",
            count == start ? affine(row,n) : score(count-1));
        auto lemma = negated ? (closed ? "notStrict" : "notClosed") : (closed ? "closed" : "strict");
        auto decision = text("(",ns,lemma," ",u.proof," ",v.proof," ",eq,")");
        foreach (_; 0..depth) decision = "(" ~ ns ~ "negative " ~ decision ~ ")";

        Q w;
        string[] steps;
        steps.length = count-start;
        string suffix;
        foreach_reverse (i; start..count) {
            auto c = row.slope[i];
            auto d = draws[i];
            auto a = lit(c), b = affine(row,i), m = affine(d.mean,i), s = lit(d.variance), t = lit(w);
            row.offset = row.offset+c*d.mean.offset;
            w = w+c*c*d.variance;
            if (w.words > 80 || row.offset.words > 80) return false;
            foreach (j; 0..i) {
                row.slope[j] = row.slope[j]+c*d.mean.slope[j];
                if (row.slope[j].words > 80) return false;
            }
            auto hr = Closed.equal(text(a," * ",m," + ",b),i == start ? affine(row,n) : score(i-1));
            auto ht = Closed.equal(text(a,"^2 * ",s," + ",t),lit(w));
            auto hp = d.evidence(r,i);
            auto positive = Closed.positive(s), nonneg = Closed.nonnegative(t);
            if (!hp.length || !positive.length || !nonneg.length) return false;
            steps[i-start] = text(scalar ? "(" ~ ns ~ "scalarTest " : "",
                "(",ns,"step ",m," ",s," ",a," ",b," ",t," measurableSet_",ray," ",
                positive," ",nonneg," ",hr," ",ht," ",hp," (fun z",i," =>\n        ");
            suffix ~= scalar ? ")))" : "))";
        }
        foreach (c; row.slope[n..start]) if (!c.zero) return false;
        auto begin = text("(",ns,"exactTest (Set.",ray," 0)");
        if (!w.zero) {
            auto positive = Closed.positive(lit(w));
            if (!positive.length) return false;
            begin = text("(",ns,"collapse (Set.",ray," 0) ",closed ? "(Or.inr rfl)" : "(Or.inl rfl)",
                " ",positive);
        }
        begin ~= text("\n        ",steps.join(""),"(",ns,flipped ? "elseGuard " : "guard ",decision," ");
        gates ~= Gate(row,w,begin," rfl)" ~ suffix ~ ")",closed);
        start = count;
        return true;
    }

    bool read(uint id) {
        start = n;
        auto d = r.node(id);
        while (d.op != BoundOp.distributionDirac) {
            if (!r.budget) return false;
            --r.budget;
            if (d.op == BoundOp.distributionBind) {
                auto k = r.node(d.b);
                if (k.op != BoundOp.lambda || !draw(d.a)) return false;
                d = r.node(k.a);
            } else if (d.op == BoundOp.conditional) {
                bool flip = r.node(d.b).op == BoundOp.distributionZero;
                if (r.node(flip ? d.b : d.c).op != BoundOp.distributionZero ||
                    !test(d.a,flip)) return false;
                d = r.node(flip ? d.c : d.b);
            } else return false;
        }
        if (!gates.length || start != draws.length) return false;
        // The result can return the retained draws in any order.
        order = new uint[n];
        order[] = uint.max;
        auto row = r.node(d.a);
        foreach (i; 0..n) {
            if (!scalar && row.op != BoundOp.vectorCons) return false;
            auto x = scalar ? row : r.node(row.a);
            if (x.op != BoundOp.variable || x.data >= start) return false;
            auto j = start-1-x.data;
            if (j >= n || order[j] != uint.max) return false;
            order[j] = i;
            entries ~= text("z",j);
            if (!scalar) row = r.node(row.b);
        }
        return scalar || row.op == BoundOp.vectorNil;
    }

    string evidence(out string literal) {
        string point = scalar ? "rfl" : "Known.nil";
        if (!scalar) foreach_reverse (v; entries)
            point = "(Known.cons (rfl : some " ~ v ~ " = some " ~ v ~ ") " ~ point ~ ")";
        auto proof = "(" ~ ns ~ "leaf (Known.dirac " ~ point ~ "))";
        string w = "1";
        foreach_reverse (ref g; gates) {
            proof = g.prefix ~ proof ~ g.suffix;
            auto factor = g.variance.zero ?
                text(ns,"atom (Set.",g.closed ? "Iic" : "Iio"," 0) ",affine(g.score,n)) :
                text("Distribution.Gaussian.Partition.cdf ",affine(g.score,n)," ",lit(g.variance)," 0");
            w = text(factor," * (",w,")");
        }
        proof = "(" ~ ns ~ "finish " ~ proof ~ ")";
        auto result = scalar ? entries[0] : "![" ~ entries.join(", ") ~ "]";
        literal = text("some (Distribution.Presentation.scale (",w,") (.dirac ",result,"))");
        foreach_reverse (i; 0..n) {
            auto hp = draws[i].evidence(r,i);
            if (!hp.length) return null;
            proof = text("(",ns,"retain ",hp," (fun z",i," =>\n        ",proof,"))");
            if (scalar) proof = "(" ~ ns ~ "scalarEq " ~ proof ~ ")";
            literal = text("Distribution.bindValue (Distribution.Convolution.law (Distribution.Gaussian.pdf ",
                affine(draws[i].mean,i)," ",lit(draws[i].variance),")) (some fun z",i," => ",literal,")");
        }
        return proof;
    }

    Term density(Arena a) {
        auto scale = a.real_(1), exponent = a.real_(0), pi = a.call(Builtin.pi,[]);
        foreach (i,j0; order) {
            auto residual = a.variable(Sort.real_,j0);
            foreach (j,c; draws[i].mean.slope) if (!c.zero)
                residual = a.sub(residual,a.mul(a.real_(c),a.variable(Sort.real_,order[j])));
            residual = a.sub(residual,a.real_(draws[i].mean.offset));
            auto width = a.real_(Q(2)*draws[i].variance);
            scale = a.div(scale,a.call(Builtin.sqrtR,[a.mul(width,pi)]));
            exponent = a.sub(exponent,a.div(a.pow(residual,2),width));
        }
        auto d = a.mul(scale,a.call(Builtin.expR,[exponent]));
        foreach (ref g; gates) {
            auto linear = a.real_(-g.score.offset);
            foreach (i,c; g.score.slope[0..n]) if (!c.zero)
                linear = a.sub(linear,a.mul(a.real_(c),a.variable(Sort.real_,order[i])));
            if (g.variance.zero) {
                d = a.mask(g.closed ? a.le(a.real_(0),linear) : a.lt(a.real_(0),linear),d);
                continue;
            }
            auto sd = a.call(Builtin.sqrtR,[a.real_(Q(2)*g.variance)]);
            auto e = a.call(Builtin.erfR,[a.div(linear,sd)]);
            d = a.mul(d,a.mul(a.real_(Q(2).inverse),a.add(e,a.real_(1))));
        }
        return d;
    }
}

/// Eliminate comparison blocks before an unnormalized observation. The
/// priors still have their original conditional means and evaluation order.
package Report gaussianComparisons(Arena a, FunctionResult result, string axis) {
    import qsym.simplify : simplify;
    import qsym.spec : Parameter;
    import qsym.text : Syntax;
    auto b = result.bindings;
    if (b is null || !b.integrateContinuous() || result.lowered || result.exhausted ||
        result.scalarOnly) return Report.init;
    auto ty = outcomeType(result,false);
    if (ty == TypeId.init) return Report.init;
    auto t = b.typePool.view(ty);
    auto scalar = t.kind == TypeKind.real_;
    if (!scalar && (t.kind != TypeKind.vector || !t.dimension.constant || !t.length ||
        b.typePool.view(t.fields[0]).kind != TypeKind.real_)) return Report.init;
    uint n = scalar ? 1 : cast(uint)t.length;
    auto names = axis.split(",");
    if (names.length != n) return Report.init;
    auto path = Path(Reader(a,b),n,scalar);
    if (!path.read(result.reduction.output.id)) return Report.init;
    Collected law;
    auto proof = path.evidence(law.literal);
    if (!proof.length) return Report.init;
    auto session = Session.open();
    auto arena = session.arena;
    auto simplified = simplify(arena,path.density(arena));
    if (simplified.exhausted) return Report.init;
    Parameter[] params;
    string[] measures;
    foreach (name; names) {
        params ~= Parameter(name,Sort.real_);
        measures ~= "λ[" ~ name ~ "]";
    }
    law.leanType = scalar ? "ℝ" : text("(Fin ",n," → ℝ)");
    law.display = "(" ~ Syntax(params).format(arena,simplified.output) ~ ")·" ~ measures.join("·");
    auto report = Report(law,"TotalEq",null);
    report.terms = new ObservedTerms(proof);
    report.terms.program = true;
    return report;
}
