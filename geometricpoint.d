module qsym.geometricpoint;

import qsym.binding : BoundOp;
import qsym.budget : Limit;
import qsym.collected : Collected;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.geometricwindow : Interval;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort, Term;
import qsym.orbit : Reader;
import qsym.polynomial : Arithmetic, Polynomial;
import qsym.randomwalkchecked : Walk;
import qsym.report : Report;
import std.conv : text;
import std.array : join, split;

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

// Read expressions on a constant outcome of a geometric sum. Keep the
// parameter-domain proof independent of the number and order of outputs.
private struct Point {
    Term[] coordinates;
    bool vector, conditionalMean;

    string coordinate(Arena a, Term x, Term p, Term q, string variable, bool lean) {
        if (x == p) return variable;
        if (x == q) return "(1-" ~ variable ~ ")";
        if (a.isNumber(x)) return "(" ~ a.number(x).re.toString ~ ")";
        auto n = a.view(x);
        string child(uint id, bool denominator = false) {
            auto term = a.at(id), op = a.view(term).op;
            auto result = coordinate(a,term,p,q,variable,lean);
            if (op == Op.mul && (denominator || n.op == Op.inv || n.op == Op.pow) ||
                op == Op.pow && n.op == Op.pow) return "(" ~ result ~ ")";
            return result;
        }
        auto l = child(n.a);
        if (n.op == Op.inv) return "(1/" ~ l ~ ")";
        if (n.op == Op.pow) return text(l,"^",n.value);
        if (n.op == Op.add) return "(" ~ l ~ "+" ~ child(n.b) ~ ")";
        auto r = a.view(a.at(n.b));
        if (r.op == Op.inv) return l ~ "/" ~ child(r.a,true);
        return l ~ (lean ? "*" : "·") ~ child(n.b);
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

    bool read(uint root, out Term p, out long lo, out long count, out Point point) {
        Term observation;
        auto gate = node(root);
        if (gate.op == BoundOp.conditional && node(gate.c).op == BoundOp.distributionZero) {
            observation = constant(gate.a);
            if (observation == Term.init) return false;
            root = gate.b;
        }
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
        if (observation != Term.init && observation != valid &&
            observation != a.and_(a.le(zero,p),a.le(p,one))) return false;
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
        auto result = success(id);
        bool collect(uint expression) {
            auto value = constant(expression);
            if (value == Term.init || a.sort(value) != Sort.real_) return false;
            auto mask = a.view(value);
            if (mask.op == Op.mask) {
                if (a.at(mask.a) != ok && a.at(mask.a) != valid) return false;
                value = a.at(mask.b);
            }
            point.coordinates ~= value;
            return true;
        }
        if (node(result).op == BoundOp.vectorCons) {
            point.vector = true;
            while (node(result).op == BoundOp.vectorCons) {
                if (!collect(node(result).a)) return false;
                result = node(result).b;
            }
            if (node(result).op != BoundOp.vectorNil) return false;
        } else if (!collect(result)) return false;

        auto moments = Moments(a,p,q,Term.init,lo != 0);
        if (!point.vector && moments.matches(point.coordinates[0],lo,count)) {
            point.conditionalMean = true;
            return true;
        }
        if (lo || count) return false;
        moments = Moments(a,p,q,Term.init,false,new Arithmetic(a));
        try {
            foreach (t; point.coordinates) {
                Fraction f;
                if (!moments.parse(t,f)) return false;
            }
        } catch (Limit e) { return false; }
        return true;
    }
}

/// A checked call returns one common point on the selected window.
/// At p = 1 a positive lower endpoint removes the entire series, whereas
/// an interval starting at zero still has mass one.
Report geometricPoint(Arena a, FunctionResult result, string axis, FunctionSyntax syntax) {
    auto b = result.bindings;
    Point point;
    Term parameter;
    long lo,count;
    auto series = Series(Walk(a,b));
    if (!series.read(result.reduction.output.id,parameter,lo,count,point)) return Report.init;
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
    string[] values, terms, zeros;
    if (!point.conditionalMean) {
        auto ratio = a.sub(a.real_(1),parameter);
        foreach (v; point.coordinates) {
            values ~= point.coordinate(a,v,parameter,ratio,p,false);
            terms ~= point.coordinate(a,v,parameter,ratio,P,true);
            zeros ~= "0";
        }
        x = values[0]; X = terms[0];
    }
    auto display = "if " ~ ok ~ " then δ(" ~ x ~ ")[@axis@] else 0";
    auto literal = "if " ~ good ~ " then some (δᵐ (" ~ X ~ ")) else Distribution.zeroValue";
    auto mean = "if " ~ ok ~ " then " ~ x ~ " else 0";
    auto law = Collected(display,"ℝ",literal,"1","fun x : ℝ => x",mean,error,"[" ~ ok ~ "]");
    if (point.vector) {
        auto names = axis.split(",");
        string[] factors;
        if (names.length == values.length) {
            foreach (i,v; values) factors ~= "δ(" ~ v ~ ")[" ~ names[i] ~ "]";
        } else factors ~= "δ(" ~ values.join(",") ~ ")[@axis@]";
        law.display = "if " ~ ok ~ " then " ~ factors.join("·") ~ " else 0";
        law.leanType = text("(Fin ",terms.length," → ℝ)");
        X = "![" ~ terms.join(", ") ~ "]";
        law.literal = "if " ~ good ~ " then some (δᵐ (" ~ X ~ ")) else Distribution.zeroValue";
        law.mean = "if " ~ ok ~ " then (" ~ values.join(",") ~ ") else (" ~ zeros.join(",") ~ ")";
        law.score = "fun x => x";
        law.componentMeans = terms;
    }
    auto tactic = text("qsym_geo_point ",P," ",lo," ",count);
    auto average = (point.vector ? "" : "intro h\n  ") ~ "refine ((reported γ ξ ρ).2.1 h).mean _ _ ?_\n" ~
        "  unfold displayed average\n  unfold errorProbability at h\n" ~
        "  split_ifs at * <;> first | rfl | norm_num at h";
    auto report = Report(law,"GeoPoint.Observed (errorProbability ξ)",tactic,average,true);
    report.meanFromLaw = report.symbolicLaw = true;
    report.leanError = "if " ~ good ~ " then 0 else 1";
    report.leanMean = "if " ~ good ~ " then " ~ X ~ " else 0";
    return report;
}
