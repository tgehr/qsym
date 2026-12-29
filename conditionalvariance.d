module qsym.conditionalvariance;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, kernel, square, weight;
import qsym.ir : Arena, Builtin, Op, Rational, Session, Sort, Term;
import qsym.orbit : Reader;
import qsym.randomwalkchecked : Walk;
import qsym.report : Report, ObservedTerms;
import qsym.realterm : Closed, RealTerms;
import qsym.openvalue : OpenEvaluation, OpenValue, gaussianWeight;
import qsym.statistics : Statistics;
import qsym.types : TypeId, TypeKind;
import std.array : join, split;
import std.conv : text;

@safe:
private alias Row = Reader.Affine;
private alias Q = Rational;

// Gain and translation of a full-rank box image. Carry the inverse
// affine forms through the same elementary row operations as the pivot.
private bool invert(Row[] matrix, out Row[] inverse, out Rational factor) {
    import std.algorithm : swap;
    auto n = matrix.length;
    inverse = new Row[n];
    auto a = matrix.dup;
    factor = Rational(1);
    foreach (i, row; a) {
        inverse[i].slope[i] = Rational(1);
        inverse[i].offset = -row.offset;
    }
    foreach (i; 0..n) {
        auto j = i;
        while (j<n && a[j].slope[i].zero) ++j;
        if (j==n) return false;
        if (j!=i) {
            swap(a[i],a[j]);
            swap(inverse[i],inverse[j]);
        }
        auto p = a[i].slope[i];
        factor = factor / (p<Rational(0) ? -p : p);
        if (factor.words>128) return false;
        foreach (l; 0..n) {
            a[i].slope[l] = a[i].slope[l] / p;
            inverse[i].slope[l] = inverse[i].slope[l] / p;
        }
        inverse[i].offset = inverse[i].offset / p;
        foreach (k; 0..n) if (k!=i) {
            auto q = a[k].slope[i];
            if (q.zero) continue;
            foreach (l; 0..n) {
                a[k].slope[l] = a[k].slope[l] - q*a[i].slope[l];
                inverse[k].slope[l] = inverse[k].slope[l] - q*inverse[i].slope[l];
                if (inverse[k].slope[l].words>128 || a[k].slope[l].words>128) return false;
            }
            inverse[k].offset = inverse[k].offset - q*inverse[i].offset;
        }
    }
    return true;
}

/// Read a checked Gaussian at the given binder depth. The mean is affine
/// in the surrounding variables, the variance affine in one selected
/// variable. Prove the guards, precision and scale independently.
package struct VarianceKernel {
    Walk w;
    alias w this;
    Q slope, offset, factor, zeroFactor;
    uint checkedWeight, zeroArgument, boundA, boundB, atom, depth, coordinate;
    Row location;
    Q correction, guardFactor, precisionScale;
    uint guardA, guardB;

    uint lambda(uint i) { return inside(i,BoundOp.lambda); }

    uint density(uint i) {
        auto d = node(i);
        if (d.op != BoundOp.distributionWeight || node(d.b).op != BoundOp.distributionLebesgue)
            return absent;
        return lambda(d.a);
    }

    bool multiple(uint id, Q q) {
        if (id == absent) return false;
        auto r = Reader(a,b);
        Row v;
        if (!r.affine(id,depth+1,v)) return false;
        foreach (j; 0..depth+1) if (j != coordinate+1 && !v.slope[j].zero) return false;
        return v.slope[coordinate+1] == slope*q && v.offset == offset*q;
    }

    bool checkSquare(uint id) {
        auto n = node(id);
        if (!primitive(id,Op.pow) || a.view(a.at(n.data)).value != 2) return false;
        auto r = Reader(a,b);
        Row diff;
        if (!r.affine(n.a,depth+1,diff)) return false;
        auto sign = -diff.slope[0];
        if (sign != Q(1) && sign != Q(-1)) return false;
        // Recover the full location on the open branch. The point
        // branch may already have substituted the zero of the variance.
        foreach (j; 0..depth) location.slope[j] = sign*diff.slope[j+1];
        location.offset = sign*diff.offset;
        return true;
    }

    bool checkExponent(uint id) {
        auto r = Reader(a,b);
        uint squares, widths;
        Q scalar = Q(1);
        bool visit(uint i, uint level) {
            if (level > 6) return false;
            if (primitive(i,Op.mul))
                return visit(node(i).a,level+1) && visit(node(i).b,level+1);
            if (checkSquare(i)) return ++squares == 1;
            if (primitive(i,Op.inv)) {
                Row width;
                if (!r.affine(node(i).a,depth+1,width) || width.slope[coordinate+1].zero) return false;
                foreach (j; 0..depth+1)
                    if (j != coordinate+1 && !width.slope[j].zero) return false;
                slope = width.slope[coordinate+1]/Q(2);
                offset = width.offset/Q(2);
                return ++widths == 1;
            }
            Q c;
            if (!r.constant(i,c)) return false;
            scalar = scalar*c;
            return scalar.words <= 32;
        }
        if (!visit(id,0) || !squares || !widths || scalar.zero) return false;
        // c / w = -1 / (2*v). A rational factor may have moved out
        // of the inverse independently of the other variance uses.
        precisionScale = -scalar;
        slope = slope/precisionScale;
        offset = offset/precisionScale;
        return slope.words <= 128 && offset.words <= 128;
    }

    bool checkDensity(uint i) {
        if (!primitive(i,Op.mul)) return false;
        auto e = node(i).a, f = node(i).b;
        if (!builtin(e,Builtin.expR)) { e = node(i).b; f = node(i).a; }
        if (!builtin(e,Builtin.expR) || !checkExponent(node(e).a) || !primitive(f,Op.inv))
            return false;
        auto root = node(f).a;
        if (!builtin(root,Builtin.sqrtR) || !primitive(node(root).a,Op.mul)) return false;
        // Collect rational factors on either side of π without
        // assuming a particular association of the normalizer.
        Q q = Q(1);
        int k;
        uint budget = 32, v = absent;
        bool collect(uint id, uint level) {
            if (level > 8) return false;
            auto n = node(id);
            if (primitive(id,Op.mul)) return collect(n.a,level+1) && collect(n.b,level+1);
            if (n.op != BoundOp.scalar) {
                if (v != absent) return false;
                v = id;
                return true;
            }
            Q c;
            int power;
            if (!Reader(a,b).constant(id,c) && !square(a,n.data,c,power,budget,true)) return false;
            k += power;
            q = q*c;
            return q.words <= 64;
        }
        return collect(node(root).a,0) && k == 1 && !q.zero && multiple(v,Q(2)/q);
    }

    // Index in introduction order. Density expressions have one more binder.
    bool track(uint i, uint n, uint index = 0) {
        if (index >= n || n >= location.slope.length) return false;
        coordinate = n-1-index;
        depth = n;
        auto choice = node(i), bound = node(choice.a), tag = node(choice.b);
        if (choice.op != BoundOp.conditional || !failure(choice.c) ||
            !primitive(choice.a,Op.le) || tag.op != BoundOp.distributionBind ||
            !variable(success(lambda(tag.b)),0)) return false;
        auto r = Reader(a,b);
        auto shape = node(tag.a), test = node(shape.a);
        Row point;
        atom = inside(shape.b,BoundOp.distributionDirac);
        if (shape.op != BoundOp.conditional || !primitive(shape.a,Op.not_) ||
            !primitive(test.a,Op.nonzero) || atom == absent || !r.affine(atom,depth,point))
            return false;
        // Read the variance from the precision, then check it in the
        // normalizer and in both guards. The nonnegative test may be
        // rescaled by a positive constant, the zero test by either sign.
        boundA = bound.a;
        boundB = bound.b;
        zeroArgument = node(test.a).a;
        checkedWeight = density(shape.c);
        auto guarded = node(checkedWeight);
        if (guarded.op == BoundOp.guard) {
            if (!primitive(guarded.a,Op.lt)) return false;
            guardA = node(guarded.a).a;
            guardB = node(guarded.a).b;
            checkedWeight = guarded.b;
        }
        Row u, v, z;
        if (!checkDensity(checkedWeight) || !r.affine(zeroArgument,depth,v) ||
            !r.affine(boundA,depth,u) || !r.affine(boundB,depth,z)) return false;
        auto t = coordinate;
        foreach (j; 0..depth) if (j != t)
            if (!v.slope[j].zero || z.slope[j] != u.slope[j]) return false;
        if (v.slope[t].zero || z.slope[t] == u.slope[t]) return false;
        // On the boundary any multiple of the variance vanishes.
        correction = (point.slope[t]-location.slope[t])/slope;
        if (correction.words > 128 || point.offset != location.offset + correction*offset)
            return false;
        foreach (j; 0..depth)
            if (j != t && point.slope[j] != location.slope[j]) return false;
        guardFactor = Q(0);
        if (guarded.op == BoundOp.guard) {
            Row l, h;
            if (!r.affine(guardA,depth+1,l) || !r.affine(guardB,depth+1,h) ||
                l.slope[t+1] == h.slope[t+1]) return false;
            foreach (j; 0..depth+1)
                if (j != t+1 && l.slope[j] != h.slope[j]) return false;
            guardFactor = slope/(h.slope[t+1]-l.slope[t+1]);
            if (guardFactor.words > 128 || guardFactor <= Q(0) ||
                guardFactor*(h.offset-l.offset) != offset) return false;
        }
        zeroFactor = slope/v.slope[t];
        factor = slope/(z.slope[t]-u.slope[t]);
        return factor > Q(0) && factor.words <= 128 && zeroFactor.words <= 128 &&
            factor*(z.offset-u.offset) == offset &&
            zeroFactor*v.offset == offset;
    }

    static string q(Q v) { return text("(",v,")"); }
    // Rebuild the density under the strictly positive branch. Infer the
    // precision and the normalization separately, at the actual binder
    // depth, and retain the original order of products in the proof.
    enum ns = "Distribution.ConditionalVariance.";

    static string at(ref OpenEvaluation e, uint id, string value) {
        auto u = e.term(id);
        if (u.kind != OpenValue.Kind.real_ || !u.plain) return null;
        return text("(Eq.trans ",u.proof," (congrArg some ",Closed.equal(u.form.expression,value),"))");
    }

    string weightProof(string v, string mean, string[] names) {
        auto e = OpenEvaluation(a,b,new RealTerms,names ~ "z");
        auto w = node(checkedWeight);
        bool flipped = builtin(w.a,Builtin.expR);
        auto exponential = node(flipped ? w.a : w.b);
        auto result = at(e,node(node(flipped ? w.b : w.a).a).a,"2 * Real.pi * " ~ v);
        if (!result.length) return null;
        auto hs = text("(",ns,"scale hv ",result,")");
        string exponent(uint id, out string value) {
            auto d = node(id);
            if (primitive(id,Op.mul)) {
                string l,r;
                auto p = exponent(d.a,l), h = exponent(d.b,r);
                if (!p.length || !h.length) return null;
                value = "(" ~ l ~ " * " ~ r ~ ")";
                return text("(Known.mul ",p," ",h,")");
            }
            if (primitive(id,Op.inv)) {
                if (!precisionScale.one) {
                    auto c = q(precisionScale), hc = Closed.differ(c,"0");
                    auto h = at(e,d.a,c ~ " * (2 * " ~ v ~ ")");
                    if (!h.length || !hc.length) return null;
                    value = "(" ~ c ~ "⁻¹ * (2 * " ~ v ~ ")⁻¹)";
                    return text("(",ns,"scaledPrecision ",c," ",hc," hv ",h,")");
                }
                auto hp = at(e,d.a,"2 * " ~ v);
                if (!hp.length) return null;
                value = "(2 * " ~ v ~ ")⁻¹";
                return text("(",ns,"precision hv ",hp,")");
            }
            auto l = e.term(id);
            if (l.kind != OpenValue.Kind.real_ || !l.plain) return null;
            value = l.form.expression;
            return l.proof;
        }
        string val;
        auto expr = exponent(exponential.a,val);
        if (!expr.length) return null;
        auto eq = Closed.equal(val,"-(2 * " ~ v ~ ")⁻¹ * (z - " ~ mean ~ ")^2");
        auto he = text("(",ns,"bell (Eq.trans ",expr," (congrArg some ",eq,")))");
        auto hp = flipped ? text("(",ns,"flipped ",he," ",hs,")") : text("(Known.mul ",hs," ",he,")");
        if (guardFactor.zero) return hp;
        auto l = e.term(guardA), h = e.term(guardB);
        if (l.kind != OpenValue.Kind.real_ || !l.plain || h.kind != OpenValue.Kind.real_ || !h.plain)
            return null;
        auto k = q(guardFactor), hk = Closed.positive(k);
        if (!hk.length) return null;
        auto diff = text(k," * ((",h.form.expression,") - (",l.form.expression,"))");
        return text("(",ns,"positiveGuard ",k," ",hk," ",l.proof," ",h.proof," ",
            Closed.equal(diff,v)," hv ",hp,")");
    }

    string drawProof(string v, string mean, string[] names, string choose = null) {
        auto guard = OpenEvaluation(a,b,new RealTerms,names);
        auto l = guard.term(boundA), r = guard.term(boundB);
        if (l.kind != OpenValue.Kind.real_ || !l.plain || r.kind != OpenValue.Kind.real_ || !r.plain)
            return null;
        auto zero = guard.term(zeroArgument);
        auto z = q(zeroFactor), hz = Closed.differ(z,"0");
        if (zero.kind != OpenValue.Kind.real_ || !zero.plain || !hz.length) return null;
        auto h0 = text(z," ",hz," ",zero.proof," ",Closed.equal(text(z," * (",zero.form.expression,")"),v));
        auto hp = weightProof(v,mean,names);
        auto k = q(factor), hk = Closed.positive(k);
        if (!hp.length || !hk.length) return null;
        auto diff = text(k," * ((",r.form.expression,") - (",l.form.expression,"))");
        auto ht = text("(",ns,"varianceGuard ",k," ",hk," ",l.proof," ",r.proof," ",Closed.equal(diff,v),")");
        auto head = ns ~ "choose " ~ mean ~ " " ~ v ~ " _ _ _";
        if (!correction.zero) {
            if (!choose.length) return null;
            auto d = q(correction);
            auto point = at(guard,atom,text(mean," + ",d," * ",v));
            if (!point.length) return null;
            head = text(ns,"chooseAtZero ",mean," ",v," ",d," ",point);
        } else if (choose.length) {
            auto point = at(guard,atom,mean);
            if (!point.length) return null;
            head = text(choose," ",mean," ",v," ",point);
        }
        return text(head," ",ht,"
        (",ns,"varianceZero ",h0,") (fun hv z => ",hp,")");
    }
}

/// A checked Gaussian whose location is itself a Gaussian innovation.
/// Match the guard, the zero-variance atom, the power and the normalization
/// separately. The same variance must occur under different binders.
private struct Conditional {
    VarianceKernel kernelReader;
    alias kernelReader this;
    Gaussian prior, innovation;
    Row center;
    uint priorWeight, innovationWeight;
    uint[2] outputs;

    bool read(uint id, Row[] matrix) {
        auto start = node(id);
        if (start.op != BoundOp.distributionBind || !weight(a,b,node(start.a),prior)) return false;
        uint source, result;
        if (!checkedBind(lambda(start.b),source,result)) return false;
        auto draw = node(source);
        if (draw.op != BoundOp.distributionBind || density(draw.a) == absent ||
            !kernel(a,b,node(density(draw.a)),innovation,2,&center) || !track(lambda(draw.b),2) ||
            !variable(atom,0))
            return false;
        priorWeight = density(start.a);
        innovationWeight = density(draw.a);
        auto point = node(success(result));
        auto r = Reader(a,b);
        foreach (index, ref row; matrix) {
            Row raw;
            if (point.op != BoundOp.vectorCons || !r.affine(point.a,3,raw) ||
                !raw.slope[1].zero) return false;
            outputs[index] = point.a;
            row.offset = raw.offset;
            row.slope[0] = raw.slope[2];
            row.slope[1] = raw.slope[0];
            point = node(point.b);
        }
        return point.op == BoundOp.vectorNil;
    }

    static string parameters(Row r) {
        return text(VarianceKernel.q(r.slope[0])," ",VarianceKernel.q(r.slope[1])," ",VarianceKernel.q(r.offset));
    }

    string evidence(Row[] M, Row[] inv, Q scale) {
        auto g = q(center.offset), h = q(center.slope[0]);
        auto i = q(slope), j = q(offset);
        auto v = text("(",i," * t + ",j,")");
        auto checked = drawProof(v,"u",["t","u"]);
        if (!checked.length) return null;
        auto branch = "(fun u => " ~ checked ~ ")";

        auto first = gaussianWeight(a,b,priorWeight,0,prior.mean,prior.variance);
        auto kernel = OpenEvaluation(a,b,new RealTerms,null);
        auto x = kernel.realVariable("x");
        kernel.variables = [kernel.realVariable("t"),x];
        auto density = kernel.term(innovationWeight);
        if (!first.length || density.kind != OpenValue.Kind.real_ || !density.plain) return null;
        auto second = gaussianWeight(kernel.reals,density.form,(whole) => kernel.shown(density,whole),
            center.offset,innovation.variance,"(" ~ h ~ " * t)");
        if (!second.length) return null;
        string forward(Row f, string x, string y) {
            return text("(",q(f.slope[0])," * ",x," + ",q(f.slope[1])," * ",y," + ",q(f.offset),")");
        }
        auto next = OpenEvaluation(a,b,new RealTerms,null);
        next.variables = [next.realVariable("t"),OpenValue.init,next.realVariable("y")];
        auto p = "Known.nil";
        foreach_reverse (idx,row; M) {
            auto output = at(next,outputs[idx],forward(row,"t","y"));
            if (!output.length) return null;
            p = text("(Known.cons ",output," ",p,")");
        }
        auto leaf = text("(fun y => ",ns,"success y (Known.dirac (Known.dirac ",p,")))");
        auto s = q(scale), pm = q(prior.mean), pv = q(prior.variance), w = q(innovation.variance);
        auto hs = Closed.positive(s), hu = Closed.positive(pv), hw = Closed.positive(w);
        auto hi = Closed.differ(i,"0");
        if (!hs.length || !hu.length || !hw.length || !hi.length) return null;
        auto row = text("(fun t => ",ns,"affineRow ",
            q(M[0].slope[1])," (",q(M[0].slope[0])," * t) ",q(M[0].offset)," ",
            q(M[1].slope[1])," (",q(M[1].slope[0])," * t) ",q(M[1].offset)," (",
            g," + ",h," * t) ",w," ",v," ",hw,"\n      ",second,"\n      ",branch,
            "\n      ",ns,"failed ",leaf,")");
        auto det = text("((",q(M[0].slope[0])," * ",q(M[1].slope[1])," - ",
            q(M[0].slope[1])," * ",q(M[1].slope[0]),") * ",s,")^2");
        string back(Row f, string target) {
            return text("(fun x y => ",Closed.equal(text(q(f.offset)," + ",q(f.slope[0])," * ",
                forward(M[0],"x","y")," + ",q(f.slope[1])," * ",forward(M[1],"x","y")),target),")");
        }
        return text("(",ns,"chart ",parameters(M[0])," ",parameters(M[1])," ",
            parameters(inv[0])," ",parameters(inv[1])," ",s," ",pm," ",pv," ",w," ",g," ",h,
            " ",i," ",j,"\n    ",hs," ",Closed.equal(det,"1"),"\n    ",back(inv[0],"x"),
            "\n    ",back(inv[1],"y"),"\n    ",hu," ",hw," ",hi,"\n    ",first,"\n    ",row,")");
    }

    Term pdf(Arena s, Row[] inverse, Q scale) {
        Term at(Row row) {
            auto z = s.real_(row.offset);
            foreach (j; 0..2) z = s.add(z,s.mul(s.real_(row.slope[j]),s.variable(Sort.real_,j)));
            return z;
        }
        auto x = at(inverse[0]), y = at(inverse[1]);
        auto v = s.add(s.mul(s.real_(slope),x),s.real_(offset));
        auto w = s.add(s.real_(innovation.variance),v);
        auto m = s.add(s.real_(center.offset),s.mul(s.real_(center.slope[0]),x));
        auto width = s.real_(Q(2)*prior.variance);
        auto widthY = s.mul(s.real_(2),w);
        auto pi = s.call(Builtin.pi,[]);
        auto norm = s.div(s.div(s.real_(scale),s.call(Builtin.sqrtR,[s.mul(width,pi)])),
            s.call(Builtin.sqrtR,[s.mul(widthY,pi)]));
        auto d = s.add(s.div(s.pow(s.sub(x,s.real_(prior.mean)),2),width),
            s.div(s.pow(s.sub(y,m),2),widthY));
        return s.mask(s.lt(s.real_(0),v),s.mul(norm,s.call(Builtin.expR,[s.neg(d)])));
    }
}

/// A joint density over named coordinates.
private Report present(Arena s, Term pdf, string[] names, string literal, string proof) {
    import qsym.simplify : simplify;
    import qsym.spec : Parameter;
    import qsym.text : Syntax;
    Parameter[] params;
    string[] measures;
    foreach (name; names) {
        params ~= Parameter(name,Sort.real_);
        measures ~= "λ[" ~ name ~ "]";
    }
    auto simplified = simplify(s,pdf);
    if (simplified.exhausted) return Report.init;
    Collected law;
    law.leanType = text("(Fin ",names.length," → ℝ)");
    law.literal = literal;
    law.display = "(" ~ Syntax(params).format(s,simplified.output) ~ ")·" ~ measures.join("·");
    auto result = Report(law,"ConditionalVariance.Marked",null);
    result.terms = new ObservedTerms(proof);
    result.terms.program = true;
    result.terms.lawClaim = "Distribution.ConditionalVariance.Marked @d@ @law@ @p@";
    return result;
}

package Report conditionalVariance(Arena a, FunctionResult result, string axis, Statistics* stats) {
    auto b = result.bindings;
    if (b is null || !b.integrateContinuous() || result.exhausted || result.scalarOnly || result.lowered ||
        stats is null || !stats.marked || !stats.evidence.one || stats.surviving.zero) return Report.init;
    auto ty = outcomeType(result,true);
    if (ty == TypeId.init) return Report.init;
    auto t = b.typePool.view(ty);
    if (t.kind != TypeKind.vector || !t.dimension.constant || t.length != 2 ||
        b.typePool.view(t.fields[0]).kind != TypeKind.real_) return Report.init;
    auto names = axis.split(",");
    if (names.length != 2) return Report.init;
    auto p = Conditional(VarianceKernel(Walk(a,b)));
    auto M = new Row[2];
    Row[] inverse;
    Q c;
    if (!p.read(result.reduction.output.id,M) || !invert(M,inverse,c)) return Report.init;
    string sum(Row r) {
        return text("(",r.offset,") + (",r.slope[0],")*z 0 + (",r.slope[1],")*z 1");
    }
    auto back = text("(fun z : Fin 2 → ℝ => ![",sum(inverse[0]),", ",sum(inverse[1]),"])");
    auto mean = text("(fun x : ℝ => (",p.center.offset,") + (",p.center.slope[0],")*x)");
    auto v = text("(fun x : ℝ => (",p.slope,")*x + (",p.offset,"))");
    auto prior = text("(",p.prior.mean,") (",p.prior.variance,")");
    auto proof = p.evidence(M,inverse,c);
    if (!proof.length) return Report.init;
    auto literal = text("fun z => (",c,") * Distribution.ConditionalVariance.joint ",
        "(Distribution.Gaussian.pdf ",prior,") ",mean," ",v," (",p.innovation.variance,") (",back," z)");
    auto arena = Session.open();
    auto report = present(arena.arena,p.pdf(arena.arena,inverse,c),names,literal,proof);
    if (!report.law.literal.length) return Report.init;
    report.law.error = (Q(1)-stats.surviving).toString;
    report.law.mass = "1";
    report.law.successMass = stats.surviving.toString;
    report.readings = stats;
    return report;
}
