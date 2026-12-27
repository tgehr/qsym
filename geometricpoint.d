module qsym.geometricpoint;

import qsym.binding : BoundOp;
import qsym.budget : Limit;
import qsym.collected : Collected;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort, Term;
import qsym.orbit : Reader;
import qsym.polynomial : Arithmetic, Polynomial;
import qsym.randomwalkchecked : Walk;
import qsym.report : Report;
import std.conv : text;
import std.array : join, split;

@safe:

/// Intersection of half-lines in one natural index. count == 0 is reserved
/// for an unbounded ray in LatticeLaw, so empty intersections are declined.
private struct Interval {
    Reader r;
    long lo, hi = long.max;

    bool intersect(uint id, bool complement = false) {
        auto n = r.node(id);
        if (n.op != BoundOp.primitive) return false;
        auto op = r.a.view(r.a.at(n.data));
        if (op.op == Op.not_) return intersect(n.a,!complement);
        if (op.op == (complement ? Op.or_ : Op.and_))
            return intersect(n.a,complement) && intersect(n.b,complement);
        if (op.op != Op.builtin) return false;
        auto code = cast(Builtin)op.value;
        if (code == Builtin.nonzeroZ || code == Builtin.nonzeroN) {
            auto i = n.a;
            if (code == Builtin.nonzeroZ) {
                auto cast_ = r.node(i);
                if (cast_.op != BoundOp.primitive) return false;
                auto f = r.a.view(r.a.at(cast_.data));
                if (f.op != Op.builtin || f.value != Builtin.castNZ) return false;
                i = cast_.a;
            }
            if (!r.local(i)) return false;
            if (complement) hi = 1;
            else if (!lo) lo = 1;
            return lo < hi;
        }
        bool strict = code == Builtin.ltN || code == Builtin.ltZ;
        if (!strict && code != Builtin.leN && code != Builtin.leZ) return false;
        Rational a,b,c,d;
        if (!r.linear(n.a,a,b) || !r.linear(n.b,c,d)) return false;
        // L ≤ R and L < R both reduce to slope*i ≤ bound.
        auto slope = complement ? d-b : b-d;
        auto bound = (complement ? a-c : c-a) - Rational(strict != complement);
        if (slope.zero) return bound >= Rational(0);
        auto cut = bound/slope;
        auto t = cut.numerator/cut.denominator;
        if (slope > Rational(0)) {
            if (!cut.integral && cut < Rational(0)) --t;
            if (t >= long.max-1) return false;
            if (t+1 < hi) {
                if (t < 0) return false;
                hi = t.toLong()+1;
            }
        } else {
            if (!cut.integral && cut > Rational(0)) ++t;
            if (t > lo) {
                if (t >= long.max) return false;
                lo = t.toLong();
            }
        }
        return lo < hi;
    }
}

/// A conditional moment can appear as a finite quotient or a difference
/// of two weighted tails. Compare them as fractions in q = 1-p, requiring
/// every denominator to be strictly positive on the retained parameter set.
/// In particular, do not cancel a pole in the reduced program.
private struct Fraction {
    Polynomial num, den;
    bool positive, nonnegative;
}

private struct Moments {
    Arena a;
    Term p, q, gap;
    bool strict;
    Arithmetic ar;
    long lower;

    // A shifted window has mass q^lower (1-q^count). Its zero test
    // can lose a factor p on the valid branch. Compare polynomials,
    // never values at sample points. The exponent cap limits expansion.
    bool evidence(Polynomial test, long count, bool zeroTest) {
        if (count <= 0 || count > 64 || lower < 0 || lower > 64) return false;
        auto delta = a.sub(a.real_(1),a.pow(q,cast(uint)count));
        if (lower) delta = a.mul(a.pow(q,cast(uint)lower),delta);
        Polynomial cut,rate;
        if (!ar.parse(delta,cut) || !ar.parse(p,rate)) return false;
        if (test == cut) return true;
        if (!zeroTest) return false;
        auto scaled = ar.mul(rate,test);
        return scaled == cut || !ar.add(test,cut).length || !ar.add(scaled,cut).length;
    }

    // Reassociate a finite geometric denominator after polynomial
    // normalization. The finite sum exhibits positivity even at p = 1.
    // Only total polynomials can be replaced here, so no pole is hidden.
    Term factors(Term t, long count, uint depth = 0) {
        if (count <= 0 || count > 64 || depth > 128) return t;
        ar.budget.spend();
        auto n = a.view(t);
        if (n.op == Op.inv) {
            // Several copies of the same evidence can be collected into
            // one power. Prove positivity of its base, then restore the
            // full exponent when replacing that base.
            auto denom = a.at(n.a);
            auto d = a.view(denom);
            uint exponent = 1;
            if (d.op == Op.pow) {
                exponent = cast(uint)d.value;
                denom = a.at(d.a);
            }
            Polynomial lhs, rhs;
            if (denom != gap && ar.parse(denom,lhs)) {
                bool shifted = lower != 0 && evidence(lhs,count,false);
                if (!shifted && (!ar.parse(gap,rhs) || lhs != rhs)) return t;
                auto sum = p;
                foreach (i; 1 .. cast(uint)count)
                    sum = a.add(sum,a.mul(p,i == 1 ? q : a.pow(q,i)));
                if (shifted) sum = a.mul(a.pow(q,cast(uint)lower),sum);
                return a.inv(exponent == 1 ? sum : a.pow(sum,exponent));
            }
        }
        if (n.op != Op.add && n.op != Op.mul && n.op != Op.pow && n.op != Op.inv) return t;
        auto l = factors(a.at(n.a),count,depth+1);
        if (n.op == Op.pow) return a.pow(l,cast(uint)n.value);
        if (n.op == Op.inv) return a.inv(l);
        auto r = factors(a.at(n.b),count,depth+1);
        return n.op == Op.add ? a.add(l,r) : a.mul(l,r);
    }

    bool parse(Term t, out Fraction f, uint depth = 0) {
        if (depth > 128) return false;
        ar.budget.spend();
        auto one = ar.constant(Number(1));
        if (a.isNumber(t)) {
            auto c = a.number(t);
            f = Fraction(ar.constant(c),one,c.re > Rational(0),c.re >= Rational(0));
            return true;
        }
        if (t == p || t == q) {
            Polynomial x;
            ar.put(x,[q.id,1].idup,Number(t == q ? 1 : -1));
            f = Fraction(t == q ? x : ar.add(one,x),one,t == p || strict,true);
            return true;
        }
        auto n = a.view(t);
        Fraction l,r;
        if (!n.arity || !parse(a.at(n.a),l,depth+1)) return false;
        if (n.op == Op.inv) {
            f = Fraction(l.den,l.num,l.positive,true);
            return l.positive;
        }
        if (n.op == Op.pow) {
            auto k = cast(uint)n.value;
            f = Fraction(ar.power(l.num,k),ar.power(l.den,k),!k || l.positive,!(k & 1) || l.nonnegative);
            return true;
        }
        if ((n.op != Op.mul && n.op != Op.add) || !parse(a.at(n.b),r,depth+1)) return false;
        auto num = n.op == Op.mul ? ar.mul(l.num,r.num) :
            ar.add(ar.mul(l.num,r.den),ar.mul(l.den,r.num));
        // On a window containing zero, q = 0 is allowed. One strictly
        // positive term suffices for a sum of nonnegative terms, even
        // when the other terms vanish at that endpoint.
        bool positive = t == gap || (n.op == Op.mul ? l.positive && r.positive :
            l.positive && r.nonnegative || l.nonnegative && r.positive);
        f = Fraction(num,ar.mul(l.den,r.den),positive,positive || l.nonnegative && r.nonnegative);
        return true;
    }

    // The normalizer can test either the entire geometric evidence
    // or the polynomial remaining after cancelling the positive p.
    // Keep the original zero test unless it agrees as a polynomial.
    bool evidenceCut(Term predicate, bool negate, long count) {
        if (count <= 0 || count > 64 || predicate == Term.init) return false;
        auto n = a.view(predicate);
        if (negate) {
            if (n.op != Op.not_) return false;
            n = a.view(a.at(n.a));
        }
        if (n.op != Op.nonzero) return false;
        ar = new Arithmetic(a);
        try {
            Polynomial test;
            return ar.parse(a.at(n.a),test) && evidence(test,count,true);
        } catch (Limit e) {}
        return false;
    }

    // Translation changes the conditional mean but leaves the variance
    // invariant. The two corrections are the first and second logarithmic
    // derivatives of the finite geometric factor 1-q^count.
    bool matches(Term expression, long lo, long count, bool variance = false) {
        if (count > uint.max) return false;
        auto moment = variance ? a.div(q,a.pow(p,2)) : a.add(a.real_(lo),a.div(q,p));
        if (count) {
            auto power = a.pow(q,cast(uint)count);
            gap = a.sub(a.real_(1),power);
            auto coefficient = a.real_(count);
            if (variance) coefficient = a.pow(coefficient,2);
            moment = a.sub(moment,a.div(a.mul(coefficient,power),variance ? a.pow(gap,2) : gap));
        }
        ar = new Arithmetic(a);
        Fraction actual,expected;
        try {
            return parse(expression,actual) && parse(moment,expected) &&
                ar.mul(actual.num,expected.den) == ar.mul(expected.num,actual.den);
        } catch (Limit e) { return false; }
    }
}

// Read expressions on a constant outcome of a geometric sum. Keep the
// parameter-domain proof independent of the number and order of outputs.
private struct Point {
    Term[] coordinates; // may be reassociated to prove the denominators positive
    Term[] original;    // exact expression trees required by the terminal proof
    uint[] orders;
    bool vector, conditionalMean, conditionalVariance;
    enum Gate { unrestricted, closed, valid }
    Gate gate;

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

// A closed outer rate check lets the kernel reduce the positive-rate test
// to a pole test. Read this fact only at that gate. A score carries its
// original numerator and denominator for independent replay in Lean.
private struct Readout {
    Arena a;
    Term p;
    uint count;
    enum ns = "Distribution.GeoPoint.Readout.";

    string formula(Term t, ref uint fuel) {
        if (!fuel) return null;
        --fuel;
        if (t == p) return ".var";
        auto n = a.view(t);
        if (n.op == Op.realLit) return text("(.int (",n.value,"))");
        if (n.op != Op.pow && n.op != Op.add && n.op != Op.mul) return null;
        if (n.op != Op.pow && n.arity != 2) return null;
        auto x = formula(a.at(n.a),fuel);
        if (!x.length) return null;
        if (n.op == Op.pow) return n.value >= 0 && n.value <= 64 ? text("(.pow ",x," ",n.value,")") : null;
        auto y = formula(a.at(n.b),fuel);
        return y.length ? text(n.op == Op.add ? "(.add " : "(.mul ",x," ",y,")") : null;
    }

    string coordinate(Term t, uint order, string rate) {
        auto n = a.view(t);
        if (n.op != Op.mul || n.arity != 2) return null;
        bool flip = a.view(a.at(n.a)).op == Op.inv;
        auto inv = a.view(a.at(flip ? n.a : n.b));
        if (inv.op != Op.inv) return null;
        auto base = a.at(inv.a);
        long power = 1;
        if (a.view(base).op == Op.pow) {
            power = a.view(base).value;
            if (power < 2 || power > 8) return null;
            base = a.at(a.view(base).a);
        }
        uint fuel = 256;
        auto x = formula(a.at(flip ? n.b : n.a),fuel), y = formula(base,fuel);
        if (!x.length || !y.length) return null;
        auto gap = count ? a.sub(a.real_(1),a.pow(a.sub(a.real_(1),p),count)) : p;
        auto ar = new Arithmetic(a);
        Polynomial left, right;
        if (!ar.parse(gap,left) || !ar.parse(base,right) || left != right) return null;
        return text("(",ns,"fraction ",rate," ",count," ",order," ",x," ",y," ",
            power," ",flip," rfl rfl)");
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
        if (observation != Term.init)
            point.gate = observation == valid ? Point.Gate.valid : Point.Gate.closed;
        auto ratio = node(factor.b);
        bool pole = point.gate == Point.Gate.closed && constant(outer.a) == a.nonzero(p);
        if ((!pole && constant(outer.a) != valid) || constant(ratio.a) != q || !variable(ratio.b,0)) return false;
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
        auto moments = Moments(a,p,q,Term.init,lo != 0);
        moments.lower = lo;
        // Check a conjunction of facts true on the surviving interval,
        // or the dual disjunction of failure tests. For a shifted window
        // at least one failure test must actually reject p = 1.
        bool boundary;
        bool implied(Term test, bool negative, uint depth = 0) {
            if (test == Term.init || depth > 6) return false;
            auto reference = negative ? bad : ok;
            auto r = a.view(reference);
            if (test == reference || test.id == r.b) {
                boundary = true;
                return true;
            }
            if (test.id == r.a || test == (negative ? a.lt(one,p) : a.le(p,one))) return true;
            // In the retained parameter interval the geometric rate is
            // strictly positive. A guard can retain just the pole test
            // when the surrounding comparisons have been simplified.
            if (test == (negative ? a.not_(a.nonzero(p)) : a.nonzero(p))) return true;
            auto t = a.view(test);
            if (t.op == r.op)
                return implied(a.at(t.a),negative,depth+1) && implied(a.at(t.b),negative,depth+1);
            if (!moments.evidenceCut(test,negative,count)) return false;
            boundary = true;
            return true;
        }
        if (row.op != BoundOp.conditional || !implied(constant(row.a),true) ||
            (lo && !boundary) || !failure(row.b)) return false;
        if (pole) {
            // This proof replays a direct sum over the chosen prefix.
            // Do not transplant a nonzero test across a bind or assume
            // unverified continuation guards were discharged.
            if (bound || lo || count > 64 || constant(row.a) != bad || success(row.c) == absent)
                return false;
            auto retained = node(scale.b);
            if (count) {
                uint end;
                auto test = node(retained.a);
                if (!builtin(retained.a,Builtin.leN) || !variable(test.a,0) ||
                    !natural(test.b,end) || end != count-1 ||
                    node(retained.c).op != BoundOp.distributionZero) return false;
                retained = node(retained.b);
            }
            if (retained.op != BoundOp.conditional || retained.a != row.a ||
                retained.c != row.c) return false;
        }
        id = row.c;
        // A checked continuation can add another guard or test the
        // nonzero mass of an earlier guard. Follow only established facts.
        while (true) {
            auto n = node(id);
            if (n.op == BoundOp.guard && implied(constant(n.a),false)) {
                id = n.b;
                continue;
            }
            if (n.op != BoundOp.conditional || !failure(n.b)) break;
            if (implied(constant(n.a),true)) {
                id = n.c;
                continue;
            }
            if (!primitive(n.a,Op.not_)) break;
            auto nz = node(n.a).a;
            if (!primitive(nz,Op.nonzero)) return false;
            auto weight = node(nz).a;
            while (node(weight).op == BoundOp.guard && implied(constant(node(weight).a),false))
                weight = node(weight).b;
            auto c = constant(weight);
            if (c == Term.init || !a.isNumber(c) || a.number(c).zero) return false;
            id = n.c;
        }
        auto result = success(id);
        bool collect(uint expression) {
            auto value = constant(expression);
            if (value == Term.init || a.sort(value) != Sort.real_) return false;
            auto mask = a.view(value);
            if (mask.op == Op.mask) {
                if (pole) return false;
                if (!implied(a.at(mask.a),false) && a.at(mask.a) != valid) return false;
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

        if (pole) point.original = point.coordinates.dup;
        if (count > 0 && count <= 64) {
            moments.gap = a.sub(one,a.pow(q,cast(uint)count));
            moments.ar = new Arithmetic(a);
            try {
                foreach (ref v; point.coordinates) v = moments.factors(v,count);
            } catch (Limit e) { return false; }
        }
        if (pole) {
            foreach (v; point.coordinates) {
                if (moments.matches(v,lo,count)) point.orders ~= 1u;
                else if (moments.matches(v,lo,count,true)) point.orders ~= 2u;
                else point.orders ~= 0u;
            }
            return point.orders.length != 0;
        }
        if (!point.vector && moments.matches(point.coordinates[0],lo,count)) {
            point.conditionalMean = true;
            return true;
        }
        if (!point.vector && moments.matches(point.coordinates[0],lo,count,true)) {
            point.conditionalVariance = true;
            return true;
        }
        // A common terminal point may retain any tuple of defined
        // scores. The mass of the window is independent of those scores.
        if (count > uint.max) return false;
        auto gap = count ? a.sub(one,a.pow(q,cast(uint)count)) : Term.init;
        moments = Moments(a,p,q,gap,lo != 0,new Arithmetic(a));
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
Report geometricPoint(Arena a, FunctionResult result, string axis, FunctionSyntax syntax, bool normalize = true) {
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
    string read, unscaled;
    if (point.original.length) {
        auto e = Readout(a,parameter,cast(uint)count);
        if (point.vector) read = text("(",e.ns,"nil ",P,")");
        string[] proofs;
        foreach (i, order; point.orders) {
            // A deterministic score can occur next to any sampled statistic.
            // Certify polynomials directly instead of forcing a moment match.
            auto t = point.original[i];
            if (!order) {
                uint fuel = 256;
                auto f = e.formula(t,fuel);
                if (!f.length) return Report.init;
                proofs ~= text("(",e.ns,"polynomial ",P," ",f,")");
                terms ~= text("(",e.ns,"value ",P," ",f,")");
                values ~= point.coordinate(a,t,parameter,a.sub(a.real_(1),parameter),p,false);
                zeros ~= "0";
                continue;
            }
            string proof;
            try { proof = e.coordinate(t,order,P); } catch (Limit limit) { return Report.init; }
            if (!proof.length) return Report.init;
            proofs ~= proof;
            auto power = order == 1 ? "" : "^2";
            auto value = text(q,"/",p,power);
            if (count) value ~= text("-",order == 1 ? count : count*count,"·",q,"^",count,
                "/(1-",q,"^",count,")",power);
            values ~= value;
            terms ~= text("(",e.ns,"statistic ",P," ",count," ",order,")");
            zeros ~= "0";
        }
        x = values[0]; X = terms[0];
        foreach_reverse (proof; proofs)
            read = point.vector ? text("(",e.ns,"cons ",proof," ",read,")") : proof;
        unscaled = point.vector ? "![" ~ terms.join(", ") ~ "]" : X;
    } else if (point.conditionalVariance) {
        x = q ~ "/" ~ p ~ "^2";
        X = Q ~ " / " ~ P ~ "^2";
        if (count) {
            auto square = cast(ulong)count * count;
            x ~= text("-",square,"·",q,"^",count,"/(1-",q,"^",count,")^2");
            X ~= text(" - ",square," * ",Q,"^",count," / (1 - ",Q,"^",count,")^2");
        }
    } else if (!point.conditionalMean) {
        auto ratio = a.sub(a.real_(1),parameter);
        foreach (v; point.coordinates) {
            values ~= point.coordinate(a,v,parameter,ratio,p,false);
            terms ~= point.coordinate(a,v,parameter,ratio,P,true);
            zeros ~= "0";
        }
        x = values[0]; X = terms[0];
    }
    // In the raw observation the rejected part disappears and failures
    // survive only on parameter values admitted by the original gate.
    string z, Z, fault;
    if (!normalize) {
        if (lo) {
            z = text(q,"^",lo);
            Z = text(Q,"^",lo);
        }
        if (count) {
            z ~= (lo ? "·" : "") ~ text("(1-",q,"^",count,")");
            Z ~= (lo ? " * " : "") ~ text("(1 - ",Q,"^",count,")");
        }
        auto valid = "0 < " ~ P ~ " ∧ " ~ P ~ " ≤ 1";
        error = "[" ~ p ~ "≤0∨1<" ~ p ~ "]";
        fault = "if " ~ valid ~ " then 0 else 1";
        if (point.gate == Point.Gate.closed) {
            error = "[" ~ p ~ "=0]";
            fault = "if 0 ≤ " ~ P ~ " ∧ " ~ P ~ " ≤ 1 then " ~ fault ~ " else 0";
        } else if (point.gate == Point.Gate.valid) {
            error = "0";
            fault = "0";
        }
    }
    auto weight = z.length ? z ~ "·" : "";
    auto scale = normalize ? "" : (Z.length ? "(" ~ Z ~ ")" : "1") ~ " •ᵐ ";
    string averageOf(string expr, bool lean = false) {
        if (!z.length) return expr;
        return (lean ? "(" ~ Z ~ ") * " : weight) ~ "(" ~ expr ~ ")";
    }
    auto display = "if " ~ ok ~ " then " ~ weight ~ "δ(" ~ x ~ ")[@axis@] else 0";
    auto literal = "if " ~ good ~ " then some (" ~ scale ~ "δᵐ (" ~ X ~ ")) else Distribution.zeroValue";
    auto mean = "if " ~ ok ~ " then " ~ averageOf(x) ~ " else 0";
    auto law = Collected(display,"ℝ",literal,"1","fun x : ℝ => x",mean,error,"[" ~ ok ~ "]");
    if (point.vector) {
        auto names = axis.split(",");
        string[] factors;
        if (names.length == values.length) {
            foreach (i,v; values) factors ~= "δ(" ~ v ~ ")[" ~ names[i] ~ "]";
        } else factors ~= "δ(" ~ values.join(",") ~ ")[@axis@]";
        law.display = "if " ~ ok ~ " then " ~ weight ~ factors.join("·") ~ " else 0";
        law.leanType = text("(Fin ",terms.length," → ℝ)");
        X = "![" ~ terms.join(", ") ~ "]";
        law.literal = "if " ~ good ~ " then some (" ~ scale ~ "δᵐ (" ~ X ~ ")) else Distribution.zeroValue";
        if (z.length) {
            foreach (ref v; values) v = averageOf(v);
            foreach (ref t; terms) t = averageOf(t,true);
            X = "![" ~ terms.join(", ") ~ "]";
        }
        law.mean = "if " ~ ok ~ " then (" ~ values.join(",") ~ ") else (" ~ zeros.join(",") ~ ")";
        law.score = "fun x => x";
        law.componentMeans = terms;
    }
    auto tactic = text("qsym_geo_point ",P," ",lo," ",count);
    auto average = (point.vector ? "" : "intro h\n  ") ~ "refine ((reported γ ξ ρ).2.1 h).mean _ _ ?_\n" ~
        "  unfold displayed average\n  unfold errorProbability at h\n" ~
        "  split_ifs at * <;> first | rfl | norm_num at h";
    if (!normalize) average =
        "refine ((reported γ ξ ρ).2.1 _).trans ?_\n  unfold displayed average\n  split <;> rfl";
    auto relation = normalize ? "GeoPoint.Observed" : "GeoPoint.Raw";
    auto report = Report(law,relation ~ " (errorProbability ξ)",tactic,average,true);
    report.meanFromLaw = report.symbolicLaw = true;
    report.leanError = normalize ? "if " ~ good ~ " then 0 else 1" : fault;
    report.leanMean = "if " ~ good ~ " then " ~ (point.vector ? X : averageOf(X,true)) ~ " else 0";
    if (read.length) {
        import qsym.report : ObservedTerms;
        enum ns = Readout.ns;
        auto proof = text("(",ns,normalize ? "report " : "raw ",P," ",count," ",read,")");
        auto rule = normalize ? "mean" : "rawMean";
        auto args = unscaled;
        if (!normalize) {
            auto mass = text("(",ns,"mass ",P," ",count,")");
            auto integral = point.vector ? text("(fun i => ",mass," * (",unscaled,") i)") :
                text(mass," * ",unscaled);
            args = mass ~ " " ~ args;
            report.leanMean = "if " ~ good ~ " then " ~ integral ~ " else 0";
        }
        auto expectation = text("(",ns,rule,point.vector ? "s" : ""," (p := ",P,") ",args,
            " (reported γ ξ ρ))");
        report.tactic = report.meanTactic = null;
        report.terms = new ObservedTerms(proof,expectation,"(reported γ ξ ρ).2.2");
        report.terms.program = true;
    }
    return report;
}
