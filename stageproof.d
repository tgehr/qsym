module qsym.stageproof;

import qsym.binding : BoundOp;
import qsym.ir : Op, Term, Builtin, Rational, Sort;
import qsym.rowkernel : Coordinate, Fraction;
import qsym.randomwalkchecked : Walk;
import qsym.report : Report, ObservedTerms;
import std.conv : text;

@safe:

private enum ns = "Distribution.IndependentProduct.StagedRow.";

package string stageProof(Walk w, Term count, string n, bool marked, bool continuous = false) {
    auto literal = w.a.isNumber(count);
    if (!literal && w.a.view(count).op != Op.variable) return null;
    auto fuel = literal ? "(fuel := some (" ~ n ~ "+1)) (n := " ~ n ~ ") rfl" :
        "(n := " ~ n ~ ") (" ~ ns ~ "successor " ~ n ~ ")";
    if (literal && marked)
        fuel = text("(fuel := some ",w.a.number(count).re + Rational(1),") (n := ",n,") rfl");
    return ns ~ (marked ? "markedEvidence " : "plainEvidence ") ~
        ns ~ (continuous ? "realExtends " : "boolExtends ") ~ fuel;
}

package void finishStage(ref Report r, string read, string kernel, bool normalize,
        string score = null, string integral = null, string source = null) {
    auto evidence = "(" ~ read ~ " (" ~ ns ~ kernel ~ "))";
    if (source.length) {
        auto term = "((answer γ).evalDirect ξ ρ)";
        evidence = "(" ~ evidence ~ ".atSource " ~ term ~ " (show " ~ term ~ " = " ~ source ~ " from rfl))";
    }
    r.terms = new ObservedTerms;
    r.terms.law = evidence ~ (normalize ? ".normalized" : ".raw");
    r.terms.failure = evidence ~ (normalize ? ".error" : ".rawError");
    r.tactic = r.meanTactic = null;
    if (integral.length) {
        r.law.score = score;
        r.terms.mean = "fun i => " ~ evidence ~ (normalize ? ".mean (" : ".integral (") ~ integral ~ ")";
    }
}

private enum ip = "Distribution.IndependentProduct.";

// Keep the source arithmetic of the callback separate from its simplified
// rendering. The Lean reader interprets these trees under the prefix bound.
private struct Indices {
    Coordinate c;
    alias c this;

    Term arg(Term t, Builtin code) {
        if (t != Term.init) {
            auto x = a.view(t);
            if (x.op == Op.builtin && x.value == code) return a.at(x.a);
        }
        return Term.init;
    }
    string naturalAt(Term t) {
        if (!fuel || t == Term.init || a.sort(t) != Sort.natural) return null;
        --fuel;
        if (t == index) return ".position";
        // An offset equal to a concrete size is still a constant in
        // affine identities such as (i+k) - i = k.
        if (a.isNumber(t)) return text("(.constant ",a.number(t).re,")");
        if (t == count) return ".size";
        auto x = a.view(t);
        if (x.op != Op.builtin || x.arity != 2) return null;
        auto l = a.at(x.a), r = a.at(x.b);
        auto left = naturalAt(l), right = naturalAt(r);
        if (!left.length || !right.length) return null;
        if (x.value == Builtin.addN) return text("(.plus ",left," ",right,")");
        if (x.value == Builtin.subN) {
            Fraction difference;
            if (!number(t,difference)) return null;
            return text("(.minus ",left," ",right,")");
        }
        if (x.value == Builtin.mulN) {
            if (a.isNumber(l)) return text("(.left ",a.number(l).re," ",right,")");
            if (a.isNumber(r)) return text("(.right ",left," ",a.number(r).re,")");
        }
        return null;
    }
    string natQ(Term t) {
        return naturalAt(arg(arg(t,Builtin.castZQ),Builtin.castNZ));
    }
    string endpt(Term t) {
        if (t == Term.init) return null;
        if (a.view(t).op == Op.realLit)
            return text("(.integer (",a.view(t).value,"))");
        auto v = natQ(arg(t,Builtin.castQR));
        return v.length ? text("(.natural ",v,")") : null;
    }
    string width(uint body, Term[] env, out uint mask) {
        mask = body;
        while (builtin(mask,Builtin.castQR) || builtin(mask,Builtin.castZQ) || builtin(mask,Builtin.castNZ))
            mask = node(mask).a;
        if (!primitive(mask,Op.mask)) return null;
        auto v = read(node(mask).b,env);
        if (v == Term.init) return null;
        if (a.sort(v) == Sort.natural && a.isNumber(v) && a.number(v).re.one) return ".one";
        if (a.sort(v) != Sort.rational) return null;
        if (a.isNumber(v)) {
            auto q = a.number(v).re;
            if (q <= Rational(0) || !(Rational(1)/q).integral) return null;
            return text("(.rational (",q,") ",Rational(1)/q,")");
        }
        auto x = natQ(arg(v,Builtin.invQ));
        return x.length ? "(.inverse " ~ x ~ ")" : null;
    }

    string testAt(uint id, Term[] locals) {
        if (node(id).op == BoundOp.defined) {
            auto x = naturalAt(read(node(id).a,locals));
            return x.length ? "(.present " ~ x ~ ")" : null;
        }
        auto t = read(id,locals);
        if (t == Term.init) return null;
        auto u = a.view(t);
        if (u.op != Op.builtin || !u.arity) return null;
        auto x = naturalAt(a.at(u.a));
        if (!x.length) return null;
        // In the position guard the bound really is the size. This
        // is the one place a literal may be read as the size by rfl.
        if (u.value == Builtin.leN && a.at(u.b) == count && a.at(u.a) == index)
            return "(.le .position .size)";
        if (!test(t)) return null;
        if (u.value == Builtin.nonzeroN) return "(.nonzero " ~ x ~ ")";
        if (u.value != Builtin.leN) return null;
        auto y = naturalAt(a.at(u.b));
        return y.length ? text("(.le ",x," ",y,")") : null;
    }

    string checks(ref uint id, Term[] locals) {
        if (!fuel) return null;
        --fuel;
        auto t = node(id);
        bool guarded = t.op == BoundOp.guard;
        if (!guarded && (t.op != BoundOp.conditional || !failure(t.c))) return ".done";
        auto condition = testAt(t.a,locals);
        if (!condition.length) return null;
        id = t.b;
        auto more = checks(id,locals);
        return more.length ? text(guarded ? "(.guard " : "(.assert ",condition," ",more,")") : null;
    }

    bool ratioOK(Term numerator, Term denominator, bool consecutive = false) {
        Fraction x, y, diff;
        if (!number(numerator,x) || !number(denominator,y) || !x.bottom.unit || !y.bottom.unit ||
            !y.top.nonnegative(Rational(0),true) || !y.difference(x,diff)) return false;
        return consecutive ? diff.top.unit : diff.top.nonnegative(Rational(0));
    }

    bool minusTerm(Term other, Term base, Rational coefficient) {
        auto v = a.view(other);
        if (v.op != Op.builtin || v.value != Builtin.addQ || !a.isNumber(a.at(v.b)) ||
            !a.number(a.at(v.b)).re.one || arg(a.at(v.a),Builtin.mulQ) == Term.init) return false;
        auto z = a.view(a.at(v.a));
        return z.b == base.id && a.isNumber(a.at(z.a)) && a.number(a.at(z.a)).re == -coefficient;
    }

    // Match the continuation as well as the binding. Two occurrences of
    // the same value under different checks need not describe the same law.
    bool pair(uint id, out uint q, out uint p) {
        auto x = node(id);
        if (x.op != BoundOp.distributionAdd) return false;
        auto l = node(x.a), h = node(x.b);
        if (l.op != BoundOp.distributionScale || h.op != BoundOp.distributionScale ||
            !boolean(success(l.b),false) || !boolean(success(h.b),true)) return false;
        q = l.a; p = h.a;
        return true;
    }

    bool complement(uint q, uint p) {
        auto x = node(q), y = node(x.b);
        return primitive(q,Op.add) && realLiteral(x.a,1) && primitive(x.b,Op.mul) &&
            realLiteral(y.a,-1) && y.b == p;
    }

    bool continuation(uint id, bool asReal) {
        auto t = node(id);
        if (t.op != BoundOp.conditional || !failure(t.c) || !primitive(t.a,Op.and_)) return false;
        auto test = node(t.a), lo = node(test.a), hi = node(test.b);
        if (!variable(lo.b,0) || hi.a != lo.b) return false;
        uint q, p;
        if (!pair(t.b,q,p) || !complement(q,p)) return false;
        if (asReal) return primitive(test.a,Op.le) && primitive(test.b,Op.le) &&
            realLiteral(lo.a,0) && realLiteral(hi.b,1) && p == lo.b;
        return builtin(test.a,Builtin.leQ) && builtin(test.b,Builtin.leQ) &&
            scalar(lo.a,Op.numberLit,Sort.rational) && scalar(hi.b,Op.numberLit,Sort.rational) &&
            a.number(a.at(node(lo.a).data)).re.zero && a.number(a.at(node(hi.b).data)).re.one &&
            builtin(p,Builtin.castQR) && node(p).a == lo.b;
    }

    void weights(ref Report r, string N, bool normalize, string stage, string proof, string prob, string source = null) {
        auto p = "(" ~ ns ~ prob ~ ")";
        r.law.literal = text(ip,"independent ",N," (",ip,"coins ",p,") ",ip,"row");
        r.leanMean = p;
        finishStage(r,stage,proof,normalize,ip ~ "indicatorAt",ip ~ "coordinate " ~ N ~ " " ~ p ~ " i",source);
    }

    // A checked let can bind the probability before the two weights are
    // exposed. Preserve the domain checks and prove the guard at every i.
    bool chance(ref Report r, uint draw, Term[] locals, string N, bool normalize, string stage) {
        uint rhs, body;
        auto bound = checkedBind(draw,rhs,body);
        if (!bound) rhs = draw;
        auto conditions = checks(rhs,locals);
        if (!conditions.length) return false;
        uint q, p;
        Term t;
        if (bound) {
            if (success(rhs) == absent) return false;
            t = read(success(rhs),locals);
            if (t == Term.init || !continuation(body,a.sort(t) == Sort.real_)) return false;
            if (a.sort(t) == Sort.real_) {
                auto m = a.view(t);
                if (m.op != Op.mul) return false;
                auto l = natQ(arg(a.at(m.a),Builtin.castQR));
                auto h = natQ(arg(arg(a.at(m.b),Builtin.castQR),Builtin.invQ));
                if (!l.length || !h.length || !ratioOK(arg(a.at(m.a),Builtin.castQR),
                    arg(arg(a.at(m.b),Builtin.castQR),Builtin.invQ))) return false;
                weights(r,N,normalize,stage,text("realFactors ",N," ",conditions," ",l," ",h," rfl"),
                    text("Ratio.real ⟨",l,", ",h,", false⟩ ",N));
                return true;
            }
        } else {
            if (!pair(rhs,q,p) || !builtin(p,Builtin.castQR)) return false;
            t = read(node(p).a,locals);
        }
        if (t == Term.init || a.sort(t) != Sort.rational) return false;
        auto u = a.view(t);
        bool reverse;
        if (u.op == Op.builtin && u.value == Builtin.addQ) {
            auto one = a.at(u.b), minus = a.at(u.a);
            if (!a.isNumber(one) || !a.number(one).re.one || arg(minus,Builtin.mulQ) == Term.init) return false;
            auto factor = a.at(a.view(minus).a);
            if (!a.isNumber(factor) || a.number(factor).re != Rational(-1)) return false;
            u = a.view(a.at(a.view(minus).b));
            reverse = true;
        }
        if (u.op != Op.builtin || u.value != Builtin.mulQ) return false;
        auto l = a.at(u.a), h = a.at(u.b);
        auto x = natQ(l), y = natQ(arg(h,Builtin.invQ));
        if (!bound && !reverse && builtin(q,Builtin.castQR)) {
            auto other = read(node(q).a,locals);
            if (other == Term.init) return false;
            if (a.isNumber(h) && a.isNumber(count) && x == ".position") {
                auto coeff = a.number(h).re;
                if (coeff < Rational(0) || coeff*a.number(count).re > Rational(1)) return false;
                if (!minusTerm(other,l,coeff)) return false;
                auto args = text(N," ",conditions," (",coeff,")");
                // State the callback equality separately. Unfolding both
                // measures eagerly is particularly costly at literal fuel.
                auto source = text(ns,"marked (some ",a.number(count).re + Rational(1),") ",N,
                    " ",ns,"writeBool (",ns,"checkedMultiply ",args,")");
                weights(r,N,normalize,stage,"coefficientFactors " ~ args ~ " rfl (of_decide_eq_true rfl)",
                    text("coefficient (",coeff,")"),source);
                return true;
            }
            if (a.isNumber(l) && arg(h,Builtin.powQN) != Term.init && a.at(a.view(h).b) == index &&
                conditions == ".done") {
                auto b = a.at(a.view(h).a);
                if (!a.isNumber(b)) return false;
                auto ca = a.number(l).re, cb = a.number(b).re;
                if (ca < Rational(0) || ca > Rational(1) || cb < Rational(0) || cb > Rational(1)) return false;
                if (!minusTerm(other,h,ca)) return false;
                auto args = text(" (",ca,") (",cb,")");
                weights(r,N,normalize,stage,text("powerFactors ",N,args," (of_decide_eq_true rfl)"),"series" ~ args);
                return true;
            }
            if (other != h || !x.length || !y.length || !ratioOK(l,arg(h,Builtin.invQ),true)) return false;
            weights(r,N,normalize,stage,text("adjacentFactors ",N," ",conditions," ",x," ",y," rfl"),
                text("Ratio.real ⟨",x,", ",y,", false⟩ ",N));
            return true;
        }
        if (!x.length || !y.length || !bound && !complement(q,p) || !ratioOK(l,arg(h,Builtin.invQ))) return false;
        auto ratio = text("⟨",x,", ",y,", ",reverse,"⟩");
        if (locals[0] != index) {
            if (!bound || conditions != "(.assert (.nonzero .size) .done)" ||
                x != naturalAt(locals[0]) || y != ".size") return false;
            weights(r,N,normalize,stage,text("offsetFactors ",N," ",x," ",reverse," rfl"),
                "Ratio.real " ~ ratio ~ " " ~ N);
            return true;
        }
        auto proof = text(bound ? "ratioFactors " : "directFactors ",N," ",conditions," ",ratio," rfl");
        weights(r,N,normalize,stage,proof,"Ratio.real " ~ ratio ~ " " ~ N);
        return true;
    }

    bool uniform(ref Report r, uint draw, Term[] locals, string N, bool marked, bool normalize, string stage) {
        if (marked) {
            if (node(draw).op != BoundOp.distributionBind) return false;
            draw = node(draw).a;
        }
        auto density = node(draw);
        if (density.op != BoundOp.distributionWeight) return false;
        auto env = [Term.init] ~ locals;
        uint mask;
        auto height = width(inside(density.a,BoundOp.lambda),env,mask);
        if (!height.length) return false;
        auto limits = node(node(mask).a);
        if (!variable(node(limits.a).b,0) || !variable(node(limits.b).a,0)) return false;
        auto lo = endpt(read(node(limits.a).a,env));
        auto hi = endpt(read(node(limits.b).b,env));
        if (!lo.length || !hi.length) return false;
        string fn(string e) { return "(" ~ ns ~ "Endpt.value " ~ e ~ " " ~ N ~ " i)"; }
        auto args = text(N," ",lo," ",hi," ",height," rfl");
        auto kernel = "uniformFactors " ~ args;
        if (marked) kernel = "Factors.marked (" ~ ns ~ kernel ~ ")";
        r.law.literal = text(ip,"independent ",N," (fun i : ℕ => ",ip,
            "realFactor (Distribution.Uniform.pdf ",fn(lo)," ",fn(hi),")) ",ip,"realRow");
        r.leanMean = "(fun i : ℕ => (" ~ fn(lo) ~ " + " ~ fn(hi) ~ ") / 2)";
        finishStage(r,stage,kernel,normalize,ip ~ "realAt",ns ~ "intervalMoment " ~ args ~ " i");
        return true;
    }
}

package void stagedKernel(ref Report r, Coordinate c, uint draw, Term[] locals,
        string n, string N, string index, bool checked, bool normalize) {
    auto w = c.w;
    auto continuous = r.law.leanType == ip ~ "RealRow";
    auto stage = stageProof(w,c.count,N,checked,continuous);
    if (!stage.length || locals.length != 1) return;
    auto read = Indices(c);
    // The reflected checks prove their inequalities for every length.
    // Do not use a tighter, literal-only bound when selecting a proof.
    read.c.bound = Rational(0);
    if (locals[0] != c.index && (continuous || !checked)) return;
    if (!continuous && checked) {
        read.chance(r,draw,locals,N,normalize,stage);
    } else if (!checked && continuous && !r.rowLength.length) {
        import qsym.rowdensityproof : densityProof;
        auto rd = densityProof(w.a,w.b,draw,N);
        if (rd.proof.length) {
            r.law.literal = text(ip,"independent ",N," ",rd.kernel," ",ip,"realRow");
            r.indexedMean(n,N,index,rd.average,rd.leanMean);
            finishStage(r,stage,rd.proof,normalize,ip ~ "realAt",rd.integral);
        }
    } else if (continuous && r.rowLength.length) {
        read.uniform(r,draw,locals,N,checked,normalize,stage);
    }
}
