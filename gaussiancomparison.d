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
    bool hidden;
    string joint;
    Q conditionalCovariance;

    /// Carry each projected coordinate through the same substitutions as
    /// the comparison scores. Its innovation need not be independent of
    /// either score, even when it occurs in neither guard syntactically.
    private struct Readout {
        Form row;
        Q variance;
        Q[] covariance;
        string model, value, proof, score;
    }
    Readout[] readings;
    Q[] scoreVariance, scoreCovariance;
    private string moment() {
        return gates.length == 2 ? "Distribution.Gaussian.Orthant.Moment." :
            "Distribution.Gaussian.Orthant.Triple.";
    }

    /// Condition the two remaining comparisons on one score at its boundary.
    /// Keep the signed angle explicit so opposite correlations cancel.
    Term face(Arena a, size_t i, Term pi) {
        auto j = (i+1)%3, k = (i+2)%3;
        auto v = scoreVariance[i];
        auto x = scoreCovariance[i], y = scoreCovariance[k];
        auto u = scoreVariance[j]-x*x/v;
        auto w = scoreVariance[k]-y*y/v;
        auto c = scoreCovariance[j]-x*y/v;
        auto quarter = a.real_(Q(4).inverse);
        if (c.zero) return quarter;
        auto sd = a.call(Builtin.sqrtR,[a.real_(u*w)]);
        auto sign = c < Q(0) ? Q(-1) : Q(1);
        auto angle = a.call(Builtin.asinR,[a.div(a.real_(sign*c),sd)]);
        return a.add(quarter,a.div(angle,a.mul(a.real_(Q(2)*sign),pi)));
    }

    bool describe(Arena a, TypeId ty, Term mass, ref Report report) {
        import qsym.productmean : describeMeans;
        import qsym.simplify : simplify;
        import qsym.text : Syntax;
        auto pi = a.call(Builtin.pi,[]);
        bool two = gates.length == 2;
        auto scaled = two ? a.mul(a.real_(4),mass) : mass;
        Term[] faces;
        if (!two) foreach (i; 0..3) faces ~= face(a,i,pi);
        // When all boundary densities share a rational scale, collect it in
        // the normalizer so cancellations in the numerator stay visible.
        bool common = !two && scoreVariance[0] == scoreVariance[1] &&
            scoreVariance[1] == scoreVariance[2];
        if (common) {
            auto width = simplify(a,a.call(Builtin.sqrtR,[a.real_(Q(2)*scoreVariance[0])]));
            common = !width.exhausted && a.isNumber(width.output);
            if (common) scaled = a.mul(a.real_(a.number(width.output).re),mass);
        }
        auto syntax = Syntax.init;
        string[] shown, values, proofs;
        foreach (ref x; readings) {
            auto h = a.real_(0);
            foreach (j,c; x.covariance) if (!c.zero) {
                auto sd = a.call(Builtin.sqrtR,[common ? pi : a.mul(a.real_(Q(2)*scoreVariance[j]),pi)]);
                auto weight = two ? a.real_(Q(-2)*c) : a.mul(a.real_(-c),faces[j]);
                h = a.add(h,a.div(weight,sd));
            }
            auto y = simplify(a,a.add(a.real_(x.row.offset),a.div(h,scaled)));
            if (y.exhausted) return false;
            shown ~= syntax.format(a,y.output);
            auto args = x.model ~ " " ~ x.value;
            values ~= text("(",moment,"value ",args,")");
            proofs ~= text("(Distribution.Normalized.mean (reported γ ξ ρ) ",x.score," _ (",
                moment,"finish ",args," ",x.proof,"))");
        }
        if (scalar) {
            report.law.mean = shown[0];
            report.law.score = readings[0].score;
            report.leanMean = values[0];
            report.terms.mean = proofs[0];
        } else {
            describeMeans(report.law,r.b.typePool,ty,(size_t i, out string display) {
                display = shown[i];
                return values[i];
            });
            report.terms.mean = "Known.forall_nil";
            foreach_reverse (p; proofs)
                report.terms.mean = "(Known.forall_cons " ~ p ~ " " ~ report.terms.mean ~ ")";
        }
        return true;
    }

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

    bool substitute(ref Form row, ref Q w, uint i) {
        auto c = row.slope[i];
        auto d = draws[i];
        row.offset = row.offset+c*d.mean.offset;
        w = w+c*c*d.variance;
        if (w.words > 80 || row.offset.words > 80) return false;
        foreach (j; 0..i) {
            row.slope[j] = row.slope[j]+c*d.mean.slope[j];
            if (row.slope[j].words > 80) return false;
        }
        return true;
    }

    /// Substitute a conditional mean and accumulate the residual variance.
    /// The same certificate works for private draws and retained coordinates.
    string eliminate(ref Form row, ref Q w, uint i, uint last, string extra = null) {
        auto c = row.slope[i];
        auto d = draws[i];
        auto a = lit(c), b = affine(row,i), m = affine(d.mean,i), s = lit(d.variance), t = lit(w);
        if (!substitute(row,w,i)) return null;
        auto center = i == last ? affine(row,last ? n : 0) :
            text("(",lit(row.slope[i-1])," * z",i-1," + ",affine(row,i-1),")");
        auto hr = Closed.equal(text(a," * ",m," + ",b),center);
        auto ht = Closed.equal(text(a,"^2 * ",s," + ",t),lit(w));
        auto positive = Closed.positive(s), nonneg = Closed.nonnegative(t);
        if (!hr.length || !ht.length || !positive.length || !nonneg.length) return null;
        return text(m," ",s," ",a," ",b," ",t,extra," ",positive," ",nonneg," ",hr," ",ht);
    }

    bool test(uint id, bool flipped, string flatten = null) {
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
        if (hidden && !gates.length) {
            // Keep the prefix of potential shared parents until both
            // gates are known. An inline draw is local to the first gate.
            uint keep = count - (flatten.length ? 1 : 0);
            while (keep > n && row.slope[keep-1].zero) --keep;
            if (keep <= n) return false;
            n = start = keep;
        }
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
        if (flatten.length) {
            // The deterministic maps have already supplied their values.
            u.proof = text("(rfl : some (",u.form.expression," : ℝ) = some ",u.form.expression,")");
            v.proof = text("(rfl : some (",v.form.expression," : ℝ) = some ",v.form.expression,")");
        }
        auto decision = text("(",ns,lemma," ",u.proof," ",v.proof," ",eq,")");
        foreach (_; 0..depth) decision = "(" ~ ns ~ "negative " ~ decision ~ ")";

        Q w;
        string[] steps;
        steps.length = count-start;
        string suffix;
        foreach_reverse (i; start..count) {
            auto args = eliminate(row,w,i,start," measurableSet_" ~ ray);
            auto hp = draws[i].evidence(r,i);
            if (!hp.length || !args.length) return false;
            steps[i-start] = text(scalar && !flatten.length ? "(" ~ ns ~ "scalarTest " : "",
                "(",ns,"step ",args," ",hp," (fun z",i," =>\n        ");
            suffix ~= scalar && !flatten.length ? ")))" : "))";
        }
        foreach (c; row.slope[n..start]) if (!c.zero) return false;
        auto begin = text("(",ns,"exactTest (Set.",ray," 0)");
        if (!w.zero) {
            auto positive = Closed.positive(lit(w));
            if (!positive.length) return false;
            begin = text("(",ns,"collapse (Set.",ray," 0) ",closed ? "(Or.inr rfl)" : "(Or.inl rfl)",
                " ",positive);
        }
        begin ~= text("\n        ",flatten,steps.join(""),"(",ns,flipped ? "elseGuard " : "guard ",decision," ");
        gates ~= Gate(row,w,begin," rfl)" ~ suffix ~ ")",closed);
        start = count;
        return true;
    }

    /// An inline sample can be followed by a deterministic real map and
    /// a comparison before its result is consumed by the branch. Compose
    /// these two total maps before analyzing the affine guard.
    bool inlineGuard(uint id, out uint next) {
        import qsym.binding : BoundTerm;
        auto outer = r.node(id);
        auto testBind = r.node(outer.a);
        if (testBind.op != BoundOp.distributionBind) return false;
        auto map = r.node(testBind.a);
        auto l = r.node(testBind.b), k = r.node(outer.b);
        if (l.op != BoundOp.lambda || k.op != BoundOp.lambda) return false;
        auto pred = r.node(l.a), branch = r.node(k.a);
        if (pred.op != BoundOp.distributionDirac || branch.op != BoundOp.conditional ||
            !r.local(branch.a) || r.node(branch.c).op != BoundOp.distributionZero) return false;
        auto composed = r.b.at(pred.a), ctx = r.b.context(composed), c = r.node(pred.a);
        if (c.op != BoundOp.primitive) return false;
        auto op = r.a.view(r.a.at(c.data)).op;
        if (op != Op.lt && op != Op.le) return false;
        // A change of variables may already have absorbed the real map into
        // the Gaussian density. Only compose a map if it is still present.
        bool mapped = map.op == BoundOp.distributionBind;
        if (!draw(mapped ? map.a : testBind.a)) return false;
        uint i = cast(uint)draws.length-1;
        auto e = OpenEvaluation(r.a,r.b,new RealTerms,null);
        foreach (j; 0..i) e.variables ~= e.realVariable(text("z",j));
        e.variables ~= e.realVariable(text("z",i));
        string lemma = "branchPoint ", evidence;
        if (mapped) {
            auto g = r.node(map.b);
            if (g.op != BoundOp.lambda) return false;
            auto value = r.node(g.a);
            if (value.op != BoundOp.distributionDirac) return false;
            auto x = r.b.at(value.a);
            if (r.b.context(x) != ctx) return false;
            auto f = e.term(value.a);
            if (f.kind != OpenValue.Kind.real_ || !f.plain) return false;
            lemma = text("flattenPoint (fun z",i," => ",f.form.expression,") ");
            evidence = text("(fun z",i," => Known.dirac ",f.proof,") ");
            BoundTerm[] args = [x];
            foreach (j; 1..i+1) args ~= r.b.variable(ctx,j);
            composed = r.b.substitute(composed,ctx,args);
        }
        e.variables[$-1] = e.realVariable("j");
        auto u = e.term(c.a), v = e.term(c.b);
        foreach (y; [u,v]) if (y.kind != OpenValue.Kind.real_ || !y.plain) return false;
        // The branch has a Boolean binder in place of this temporary draw.
        // RealTerms indexes every slot, including unused ones. Bind a dummy
        // real for its atom table outside the private Gaussian integral.
        auto flat = text("(Distribution.Gaussian.Orthant.",lemma,"(fun j => decide (",u.form.expression,
            op == Op.lt ? " < " : " ≤ ",v.form.expression,")) ",evidence,"(fun j => Distribution.Gaussian.Orthant.",
            op == Op.lt ? "lt " : "le ",u.proof," ",v.proof,") (let z",i," : ℝ := 0; @tail@) rfl (fun passed => ");
        if (scalar) flat = "(" ~ ns ~ "scalarTest " ~ flat;
        if (!test(composed.id,false,flat)) return false;
        gates[$-1].suffix ~= scalar ? ")))" : "))";
        next = branch.b;
        return true;
    }

    bool read(uint id) {
        auto visible = n;
        start = n;
        auto index = id;
        auto d = r.node(id);
        while (d.op != BoundOp.distributionDirac) {
            if (!r.budget) return false;
            --r.budget;
            if (d.op == BoundOp.distributionBind) {
                auto k = r.node(d.b);
                if (k.op != BoundOp.lambda) return false;
                if (r.node(d.a).op == BoundOp.distributionBind) {
                    if (!inlineGuard(index,index)) return false;
                } else {
                    if (!draw(d.a)) return false;
                    index = k.a;
                }
                d = r.node(index);
            } else if (d.op == BoundOp.conditional) {
                bool flip = r.node(d.b).op == BoundOp.distributionZero;
                if (r.node(flip ? d.b : d.c).op != BoundOp.distributionZero ||
                    !test(d.a,flip)) return false;
                index = flip ? d.c : d.b;
                d = r.node(index);
            } else return false;
        }
        if (!gates.length || start != draws.length) return false;
        // The result can return the retained draws in any order.
        order = new uint[visible];
        order[] = uint.max;
        auto row = r.node(d.a);
        foreach (i; 0..visible) {
            if (!scalar && row.op != BoundOp.vectorCons) return false;
            auto x = scalar ? row : r.node(row.a);
            if (x.op != BoundOp.variable || x.data >= start) return false;
            auto j = start-1-x.data;
            if (j >= visible || order[j] != uint.max) return false;
            order[j] = i;
            entries ~= text("z",j);
            if (!scalar) row = r.node(row.b);
        }
        return scalar || row.op == BoundOp.vectorNil;
    }

    /// Collapse each hidden innovation into the conditional bivariate
    /// probability. The two variances and their covariance use the same
    /// pre-substitution slopes as the certified Joint.add operation.
    bool project(ref string proof, ref string weight) {
        enum ortho = "Distribution.Gaussian.Orthant.";
        if (gates.length != 2 || gates[1].variance.zero || n <= order.length) return false;
        if (!gates[0].variance.zero) {
            auto v = lit(gates[0].variance), u = lit(gates[1].variance);
            auto hv = Closed.positive(v), hu = Closed.positive(u);
            if (!hv.length || !hu.length) return false;
            joint = text("(",ortho,"Joint.mk ",v," 0 ",u," ",hv," ",hu,")");
            proof = text("(",ortho,"independentPoint ",v," ",u," ",hv," ",hu," ",
                affine(gates[0].score,n)," ",affine(gates[1].score,n)," ",proof,")");
        }
        while (n > order.length) {
            auto i = n-1;
            auto d = draws[i];
            auto a = gates[0].score.slope[i], b = gates[1].score.slope[i];
            auto u = gates[1].variance;
            auto q = affine(d.mean,i), t = lit(d.variance);
            auto hp = d.evidence(r,i), ht = Closed.positive(t);
            if (!hp.length || !ht.length) return false;
            string[] shifted, old, change;
            foreach (ref g; gates) {
                auto k = g.score.slope[i];
                old ~= affine(g.score,n);
                if (!substitute(g.score,g.variance,i)) return false;
                shifted ~= affine(g.score,i);
                auto eq = Closed.equal(text(shifted[$-1]," + ",lit(k)," * (z",i," - ",q,")"),old[$-1]);
                if (!eq.length) return false;
                change ~= eq;
            }
            conditionalCovariance = conditionalCovariance + a*b*d.variance;
            if (conditionalCovariance.words > 80) return false;
            if (!joint.length) {
                // The first score is an exact threshold. Its innermost
                // contributing draw supplies the first positive variance.
                if (a.zero) return false;
                auto v = gates[0].variance, c = b/a;
                auto ev = Closed.equal(text(lit(a),"^2 * ",t),lit(v));
                auto ec = Closed.equal(text(lit(c)," * ",lit(a)),lit(b));
                auto ha = Closed.differ(lit(a),"0");
                auto hv = Closed.positive(lit(v)), hu = Closed.positive(lit(u));
                if (!ev.length || !ec.length || !ha.length || !hv.length || !hu.length) return false;
                joint = text("(",ortho,"Joint.mk ",lit(v)," ",lit(c)," ",lit(u)," ",hv," ",hu,")");
                auto side = gates[0].closed ? "(Set.Iic 0) (Or.inr rfl)" : "(Set.Iio 0) (Or.inl rfl)";
                proof = text("(",ortho,"latent ",side," ",q," ",t," ",shifted.join(" ")," ",lit(a)," ",lit(b),
                    " ",lit(v)," ",lit(c)," ",lit(u)," ",ht," ",ha," ",hv," ",hu," ",ev," ",ec," ",hp,
                    " (fun z",i," =>
        (",ortho,"shift ",old.join(" ")," ",change.join(" ")," ",proof,")))");
            } else {
                auto slopes = text(lit(a)," ",lit(b));
                proof = text("(",ortho,"hidden ",q," ",t," ",ht," ",shifted.join(" ")," ",slopes," ",joint,
                    " ",hp," (fun z",i," =>
        (",ortho,"shiftJoint ",old.join(" ")," ",change.join(" "),
                    " ",proof,")))");
                joint = text("(",ortho,"Joint.add ",joint," ",slopes," ",t," ",ht,")");
            }
            if (scalar) proof = "(" ~ ortho ~ "scalarPoint " ~ proof ~ ")";
            --n;
        }
        weight = text(ortho,"Joint.eval ",joint," ",affine(gates[0].score,n)," ",affine(gates[1].score,n));
        return true;
    }

    string evidence(out string literal) {
        string point = scalar ? "rfl" : "Known.nil";
        if (!scalar) foreach_reverse (v; entries)
            point = "(Known.cons (rfl : some " ~ v ~ " = some " ~ v ~ ") " ~ point ~ ")";
        auto proof = "(" ~ ns ~ "leaf (Known.dirac " ~ point ~ "))";
        string w = "1";
        foreach_reverse (ref g; gates) {
            import std.string : replace;
            import std.algorithm.searching : canFind;
            if (g.prefix.canFind("@tail@"))
                proof = g.prefix.replace("@tail@",proof) ~ "passed" ~ g.suffix;
            else proof = g.prefix ~ proof ~ g.suffix;
            auto factor = g.variance.zero ?
                text(ns,"atom (Set.",g.closed ? "Iic" : "Iio"," 0) ",affine(g.score,n)) :
                text("Distribution.Gaussian.Partition.cdf ",affine(g.score,n)," ",lit(g.variance)," 0");
            w = text(factor," * (",w,")");
        }
        if (hidden && !project(proof,w)) return null;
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

    /// For two or three tests, transport all scores together through the
    /// retained priors. Each independent innovation adds a rank-one matrix
    /// to the score covariance. The certificate conditions the second
    /// coordinate of each pair on the first, avoiding matrix inversion.
    bool orthant(Arena a, string point, ref string proof, ref string literal, out Term mass, bool mean) {
        enum ns = "Distribution.Gaussian.Orthant.";
        const count = gates.length;
        if (count != 2 && count != 3) return false;
        bool two = count == 2;
        Form[] rows;
        Q[] variance, covariance;
        string[] widths, positive, means;
        foreach (ref g; gates) {
            auto h = Closed.positive(lit(g.variance));
            if (!h.length) return false;
            auto row = g.score;
            row.slope = row.slope[0..n].dup;
            means ~= affine(row,n);
            rows ~= row;
            variance ~= g.variance;
            covariance ~= conditionalCovariance;
            widths ~= lit(g.variance);
            positive ~= h;
        }
        auto args = widths.join(" ") ~ " " ~ positive.join(" ");
        auto model = two ? text("(",ns,"Joint.mk ",widths[0]," 0 ",widths[1]," ",positive.join(" "),")") :
            text("(",ns,"base ",args,")");
        auto p = text("(",ns,two ? "two " : "leaf ",args," ",means.join(" ")," ",point,")");
        if (hidden) {
            model = joint;
            p = text("(",ns,"jointLeaf ",joint," ",means.join(" ")," ",point,")");
        }
        if (mean) {
            readings.length = n;
            foreach (i,k; order) {
                auto x = &readings[k];
                x.row.slope = new Q[n];
                x.covariance.length = count;
                x.row.slope[i] = Q(1);
                x.value = entries[k];
                string index = "0";
                foreach (_; 0..k) index = "(Fin.succ " ~ index ~ ")";
                x.score = scalar ? "(fun x : ℝ => x)" : "(fun x => scores x " ~ index ~ ")";
                x.model = text("(",moment,two ? "start " ~ model : "initial " ~ args,")");
                x.proof = text("(",moment,hidden ? "leaf " ~ model : (two ? "two " : "leaf ") ~ args,
                    " ",means.join(" ")," ",point," ",x.score,")");
            }
        }
        foreach_reverse (i; 0..n) {
            auto d = draws[i], m = affine(d.mean,i), s = lit(d.variance), hs = Closed.positive(s);
            if (!hs.length) return false;
            string[] center, slope, eq;
            foreach (j,ref row; rows) {
                auto c = row.slope[i];
                auto k = (j+1)%count;
                covariance[j] = covariance[j]+c*rows[k].slope[i]*d.variance;
                if (covariance[j].words > 80 || !substitute(row,variance[j],i)) return false;
                slope ~= lit(c);
                center ~= affine(row,i);
                auto h = Closed.equal(text(center[j]," + ",lit(c)," * (z",i," - ",m,")"),means[j]);
                if (!h.length) return false;
                eq ~= h;
            }
            auto shift = text("(",ns,two ? "reduce " : "reindex ",means.join(" ")," ",eq.join(" ")," ");
            auto direction = two ? slope.join(" ") : "(" ~ slope.join(", ") ~ ")";
            auto origin = two ? center.join(" ") : "(" ~ center.join(", ") ~ ")";
            p = text("(",ns,two ? "integrate " : "step ",m," ",s," ",hs," ",origin," ",direction," ",model,
                " (fun z",i," =>\n        ",shift,p,")))");
            foreach (ref x; readings) {
                auto coefficient = x.row.slope[i];
                foreach (j; 0..count) {
                    // Substitution only changes coefficients strictly before i.
                    x.covariance[j] = x.covariance[j]+coefficient*rows[j].slope[i]*d.variance;
                    if (x.covariance[j].words > 80) return false;
                }
                if (!substitute(x.row,x.variance,i)) return false;
                auto base = affine(x.row,i);
                auto c = lit(coefficient);
                auto h = Closed.equal(text(base," + ",c," * (z",i," - ",m,")"),x.value);
                if (!h.length) return false;
                x.proof = text("(",moment,"step ",m," ",s," ",hs," ",origin," ",base,
                    " ",direction," ",c," ",x.model," (fun z",i," =>\n        (",moment,
                    "reduce ",means.join(" ")," ",x.value," ",eq.join(" ")," ",h," ",x.proof,")))");
                x.model = text("(",moment,two ? "add " : "extend ",x.model," ",direction," ",c," ",s," ",hs,")");
                x.value = base;
            }
            model = text("(",ns,two ? "Joint.add " : "add ",model," ",direction," ",s," ",hs,")");
            means = center;
        }
        foreach (ref row; rows) if (!row.offset.zero) return false;
        scoreVariance = variance;
        scoreCovariance = covariance;
        auto angle = a.real_(0);
        foreach (i,c; covariance) {
            if (two && i) break;
            if (c.zero) continue;
            auto sd = a.call(Builtin.sqrtR,[a.real_(variance[i]*variance[(i+1)%count])]);
            angle = a.add(angle,a.call(Builtin.asinR,[a.div(a.real_(c),sd)]));
        }
        auto pi = a.call(Builtin.pi,[]);
        mass = a.add(a.real_(Q(two ? 4 : 8).inverse),a.div(angle,a.mul(a.real_(two ? 2 : 4),pi)));
        auto z = text(ns,two ? "Joint.prob " : "probability ",model);
        literal = text("Distribution.scaleValue (some (",z,")⁻¹) (",literal,")");
        proof = text("(",ns,two ? "normalizeTwo " : "normalize ",model," ",proof,"\n        ",p,")");
        return true;
    }

    bool condition(Arena a, ref string proof, ref string literal, out Term mass, bool mean) {
        enum pair = "Distribution.Gaussian.Pair.";
        auto point = scalar ? entries[0] : "![" ~ entries.join(", ") ~ "]";
        if (gates.length != 1) return orthant(a,point,proof,literal,mass,mean);
        if (mean) return false;
        auto row = gates[0].score;
        row.slope = row.slope[0..n].dup;
        auto m = affine(row,n), v = gates[0].variance;
        auto hr = Closed.equal(m,text("(",lit(row.slope[n-1])," * z",n-1," + ",affine(row,n-1),")"));
        auto positive = Closed.positive(lit(v));
        if (!hr.length || !positive.length) return false;
        auto p = text("(",pair,"single ",m," ",lit(v)," ",positive," ",hr," ",point,")");
        foreach_reverse (i; 0..n) {
            auto args = eliminate(row,v,i,0);
            if (!args.length) return false;
            p = text("(",pair,"step ",args," (fun z",i," =>\n        ",p,"))");
        }
        auto hv = Closed.positive(lit(v));
        if (!hv.length) return false;
        auto z = text("Distribution.Gaussian.Partition.cdf ",lit(row.offset)," ",lit(v)," 0");
        auto norm = text(pair,"normalizeSingle ",lit(row.offset)," ",lit(v)," ",hv);
        auto sd = a.call(Builtin.sqrtR,[a.real_(Q(2)*v)]);
        auto val = a.call(Builtin.erfR,[a.div(a.real_(-row.offset),sd)]);
        mass = a.mul(a.real_(Q(2).inverse),a.add(a.real_(1),val));
        literal = text("Distribution.scaleValue (some (",z,")⁻¹) (",literal,")");
        proof = text("(",norm," ",proof,"\n        ",p,")");
        return true;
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
        if (hidden) return d;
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

/// Eliminate comparison blocks before an observation. The
/// priors still have their original conditional means and evaluation order.
package Report gaussianComparisons(Arena a, FunctionResult result, string axis, bool normalize = false, bool mean = false) {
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
    if (!path.read(result.reduction.output.id)) {
        path = Path(Reader(a,b),n,scalar);
        path.hidden = true;
        if (!path.read(result.reduction.output.id)) return Report.init;
    }
    Collected law;
    auto proof = path.evidence(law.literal);
    if (!proof.length) return Report.init;
    auto session = Session.open();
    auto arena = session.arena;
    auto density = path.density(arena);
    if (mean && !normalize) return Report.init;
    Term mass;
    if (normalize) {
        if (!path.condition(arena,proof,law.literal,mass,mean)) return Report.init;
        density = arena.div(density,mass);
    }
    auto simplified = simplify(arena,density);
    if (simplified.exhausted) return Report.init;
    Parameter[] params;
    string[] measures;
    foreach (name; names) {
        params ~= Parameter(name,Sort.real_);
        measures ~= "λ[" ~ name ~ "]";
    }
    law.leanType = scalar ? "ℝ" : text("(Fin ",n," → ℝ)");
    auto syntax = Syntax(params);
    law.display = "(" ~ syntax.format(arena,simplified.output) ~ ")·";
    if (path.hidden) {
        string[] args;
        foreach (ref g; path.gates) {
            auto linear = arena.real_(-g.score.offset);
            foreach (i,c; g.score.slope[0..n]) if (!c.zero)
                linear = arena.sub(linear,arena.mul(arena.real_(c),arena.variable(Sort.real_,path.order[i])));
            auto arg = simplify(arena,arena.div(linear,arena.call(Builtin.sqrtR,[arena.real_(g.variance)])));
            if (arg.exhausted) return Report.init;
            args ~= syntax.format(arena,arg.output);
        }
        auto den = arena.call(Builtin.sqrtR,[arena.real_(path.gates[0].variance*path.gates[1].variance)]);
        auto rho = simplify(arena,arena.div(arena.real_(path.conditionalCovariance),den));
        if (rho.exhausted) return Report.init;
        law.display ~= "Φ₂(" ~ args.join(",") ~ "," ~ syntax.format(arena,rho.output) ~ ")·";
    }
    law.display ~= measures.join("·");
    auto report = Report(law,normalize ? "Normalized" : "TotalEq",null);
    report.terms = new ObservedTerms(proof);
    report.terms.program = true;
    if (mean && !path.describe(arena,ty,mass,report)) return Report.init;
    return report;
}
