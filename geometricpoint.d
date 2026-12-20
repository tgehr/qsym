module qsym.geometricpoint;

import qsym.binding : BoundOp;
import qsym.budget : Limit;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.geometricwindow : Interval;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort, Term;
import qsym.orbit : Reader;
import qsym.polynomial : Arithmetic, Polynomial;
import qsym.randomwalkchecked : Walk;
import qsym.report : Report;
import std.conv : text;

@safe:

/// A conditional moment can appear as a finite quotient or a difference
/// of two weighted tails. Compare them as fractions in q = 1-p, requiring
/// every denominator to be strictly positive on the retained parameter set.
/// In particular, do not cancel a pole in the reduced program.
private struct Fraction {
    Polynomial num, den;
    bool positive;
}

private struct Moments {
    Arena a;
    Term p, q, gap;
    bool strict;
    Arithmetic ar;

    bool parse(Term t, out Fraction f, uint depth = 0) {
        if (depth > 128) return false;
        ar.budget.spend();
        auto one = ar.constant(Number(1));
        if (a.isNumber(t)) {
            auto c = a.number(t);
            f = Fraction(ar.constant(c),one,c.re > Rational(0));
            return true;
        }
        if (t == p || t == q) {
            Polynomial x;
            ar.put(x,[q.id,1].idup,Number(t == q ? 1 : -1));
            f = Fraction(t == q ? x : ar.add(one,x),one,t == p || strict);
            return true;
        }
        auto n = a.view(t);
        Fraction l,r;
        if (!n.arity || !parse(a.at(n.a),l,depth+1)) return false;
        if (n.op == Op.inv) {
            f = Fraction(l.den,l.num,l.positive);
            return l.positive;
        }
        if (n.op == Op.pow) {
            auto k = cast(uint)n.value;
            f = Fraction(ar.power(l.num,k),ar.power(l.den,k),!k || l.positive);
            return true;
        }
        if ((n.op != Op.mul && n.op != Op.add) || !parse(a.at(n.b),r,depth+1)) return false;
        auto num = n.op == Op.mul ? ar.mul(l.num,r.num) :
            ar.add(ar.mul(l.num,r.den),ar.mul(l.den,r.num));
        f = Fraction(num,ar.mul(l.den,r.den),t == gap || l.positive && r.positive);
        return true;
    }

    bool matches(Term expression, long lo, long count) {
        if (count > uint.max) return false;
        auto mean = a.add(a.real_(lo),a.div(q,p));
        if (count) {
            auto power = a.pow(q,cast(uint)count);
            gap = a.sub(a.real_(1),power);
            mean = a.sub(mean,a.div(a.mul(a.real_(count),power),gap));
        }
        ar = new Arithmetic(a);
        Fraction actual,expected;
        try {
            return parse(expression,actual) && parse(mean,expected) &&
                ar.mul(actual.num,expected.den) == ar.mul(expected.num,actual.den);
        } catch (Limit e) { return false; }
    }
}

private struct Series {
    Walk w;
    alias w this;

    Term constant(uint i) {
        if (i == absent) return Term.init;
        auto n = node(i);
        return n.op == BoundOp.scalar ? a.canonical(a.at(n.data)) : Term.init;
    }

    bool read(uint root, out Term p, out long lo, out long count) {
        uint source,body;
        bool bound = checkedBind(root,source,body);
        auto outer = node(bound ? source : root);
        if (outer.op != BoundOp.conditional || !failure(outer.c)) return false;
        auto sum = node(outer.b);
        if (sum.op != BoundOp.distributionSum) return false;
        auto scale = node(inside(sum.a,BoundOp.lambda));
        if (scale.op != BoundOp.distributionScale || !primitive(scale.a,Op.mul)) return false;
        auto factor = node(scale.a);
        if (!scalar(factor.a,Op.variable,Sort.real_) || !builtin(factor.b,Builtin.powRN)) return false;
        p = constant(factor.a);
        auto one = a.real_(1), zero = a.real_(0), q = a.sub(one,p);
        auto valid = a.and_(a.lt(zero,p),a.le(p,one));
        auto ratio = node(factor.b);
        if (constant(outer.a) != valid || constant(ratio.a) != q || !variable(ratio.b,0)) return false;
        if (bound && !variable(success(scale.b),0)) return false;

        auto id = bound ? body : scale.b;
        auto bounds = Interval(Reader(a,b));
        auto row = node(id);
        while (row.op == BoundOp.conditional) {
            bool reverse = node(row.b).op == BoundOp.distributionZero;
            if (!reverse && node(row.c).op != BoundOp.distributionZero) break;
            if (!bounds.intersect(row.a,reverse)) return false;
            row = node(reverse ? row.c : row.b);
        }
        lo = bounds.lo;
        count = bounds.hi == long.max ? 0 : bounds.hi-lo;
        auto ok = lo ? a.and_(a.lt(zero,p),a.lt(p,one)) : valid;
        auto bad = a.or_(a.le(p,zero),lo ? a.le(one,p) : a.lt(one,p));
        if (row.op != BoundOp.conditional || constant(row.a) != bad || !failure(row.b)) return false;
        id = row.c;
        if (node(id).op == BoundOp.guard) {
            if (constant(node(id).a) != ok) return false;
            id = node(id).b;
        }
        auto value = constant(success(id));
        if (value == Term.init || a.sort(value) != Sort.real_) return false;
        auto mask = a.view(value);
        if (mask.op == Op.mask) {
            if (a.at(mask.a) != ok && a.at(mask.a) != valid) return false;
            value = a.at(mask.b);
        }
        return Moments(a,p,q,Term.init,lo != 0).matches(value,lo,count);
    }
}

/// A checked call returns one common point on the selected window.
/// At p = 1 a positive lower endpoint removes the entire series, whereas
/// an interval starting at zero still has mass one.
Report geometricPoint(Arena a, FunctionResult result, string axis, FunctionSyntax syntax) {
    auto b = result.bindings;
    if (outcomeType(result,true) != b.scalarType(Sort.real_)) return Report.init;
    Term parameter;
    long lo,count;
    auto series = Series(Walk(a,b));
    if (!series.read(result.reduction.output.id,parameter,lo,count)) return Report.init;
    auto slot = a.view(parameter).value;
    auto vars = syntax.scalar.variables;
    if (slot >= vars.length) return Report.init;
    auto p = vars[slot].name, P = text("(ξ.real ",slot,")");
    auto q = "(1-" ~ p ~ ")", Q = "(1 - " ~ P ~ ")";
    auto x = (lo ? text(lo,"+") : "") ~ q ~ "/" ~ p;
    auto X = (lo ? text(lo," + ") : "") ~ Q ~ " / " ~ P;
    if (count) {
        x ~= text("-",count,"·",q,"^",count,"/(1-",q,"^",count,")");
        X ~= text(" - ",count," * ",Q,"^",count," / (1 - ",Q,"^",count,")");
    }
    auto ok = "0<" ~ p ~ "∧" ~ p ~ (lo ? "<1" : "≤1");
    auto good = "0 < " ~ P ~ " ∧ " ~ P ~ (lo ? " < 1" : " ≤ 1");
    auto error = "[" ~ p ~ "≤0∨1" ~ (lo ? "≤" : "<") ~ p ~ "]";
    auto display = "if " ~ ok ~ " then δ(" ~ x ~ ")[@axis@] else 0";
    auto literal = "if " ~ good ~ " then some (δᵐ (" ~ X ~ ")) else Distribution.zeroValue";
    auto mean = "if " ~ ok ~ " then " ~ x ~ " else 0";
    auto law = Collected(display,"ℝ",literal,"1","fun x : ℝ => x",mean,error,"[" ~ ok ~ "]");
    auto tactic = text("qsym_geo_point ",P," ",lo," ",count);
    auto average = "intro h\n  refine ((reported γ ξ ρ).2.1 h).mean _ _ ?_\n" ~
        "  unfold displayed average\n  unfold errorProbability at h\n" ~
        "  split_ifs at * <;> first | rfl | norm_num at h";
    auto report = Report(law,"GeoPoint.Observed (errorProbability ξ)",tactic,average,true);
    report.meanFromLaw = report.symbolicLaw = true;
    report.leanError = "if " ~ good ~ " then 0 else 1";
    report.leanMean = "if " ~ good ~ " then " ~ X ~ " else 0";
    return report;
}
