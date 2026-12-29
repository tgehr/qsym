/// Normalize positive quadratic-exponential scores under their own binders.
/// The real evaluator discharges point observations and any Jacobians first.
/// No assumption is made about how a score arose in the source.
module qsym.quadraticscores;
import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Rational, Session, Sort, Term;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.randomwalkchecked : Walk;
import qsym.realterm : Closed, Polynomial, RealForm, RealTerms, rationalForm;
import qsym.report : ObservedTerms, Report;
import qsym.simplify : simplify;
import qsym.spec : Parameter;
import qsym.text : Syntax;
import qsym.types : TypeId, TypeKind;
import qsym.uniformreport : Interval, interval;
import std.array : join, split;
import std.conv : text;

@safe:
private enum ns = "Distribution.QuadraticScores.";
private alias Q = Rational;
private string list(string[] xs) { return "[" ~ xs.join(", ") ~ "]"; }

private struct Axis {
    string name, definition, axis, evidence, positive;
    string head, middle, close;
    Term density, mean;
    bool scored;
}

private struct Product {
    Walk walk;
    alias walk this;
    Arena s;
    Axis[] draws;
    string[] names;
    uint[] columns;
    bool checked;

    // Rebuild the exact same coefficients in the display arena. Any free
    // variable, even under a root or an exponential, declines the factorization.
    private Term closed(RealTerms* r, Polynomial p, ref uint fuel) {
        if (!p.known || !fuel) return Term.init;
        --fuel;
        auto value = s.real_(0);
        foreach (part; p.parts) {
            auto x = s.real_(part.factor);
            foreach (m; part.monomial) {
                auto u = r.atoms[m.variable/2];
                Term y;
                if (u.expression == "Real.pi") y = s.call(Builtin.pi,[]);
                else if (u.name == "Real.sqrt" || u.name == "Real.exp") {
                    auto t = closed(r,u.argument.poly,fuel);
                    if (t == Term.init) return Term.init;
                    y = s.call(u.name == "Real.sqrt" ? Builtin.sqrtR : Builtin.expR,[t]);
                } else return Term.init;
                if (m.exponent > 64) return Term.init;
                if (m.exponent != 1) y = s.pow(y,m.exponent);
                x = s.mul(x,m.variable & 1 ? s.inv(y) : y);
            }
            value = s.add(value,x);
        }
        return value;
    }

    // Extract k exp(c+b x-a x²) from a product of exponential atoms.
    // Powers of an atom are repeated in the exponent, never split into
    // independent samples. The original product and its normal form are
    // equated by the same polynomial reflection as ordinary numeric terms.
    private bool complete(ref Axis d, RealTerms* r, OpenValue prior, RealForm likelihood) {
        auto w = RealTerms.multiplied(prior.form,likelihood);
        if (!w.monomial) return false;
        auto part = w.poly.parts[0];
        auto k = rationalForm(part.factor);
        RealForm[] arguments;
        foreach (m; part.monomial) {
            auto i = m.variable/2;
            auto t = r.atomForm(i);
            if (m.exponent > 64) return false;
            if (r.atoms[i].name == "Real.exp" && !(m.variable & 1)) {
                foreach (_; 0 .. m.exponent) arguments ~= r.atoms[i].argument;
            } else {
                if (m.variable & 1) t = r.inverted(t);
                if (m.exponent > 1) t = RealTerms.raised(t,m.exponent);
                k = RealTerms.multiplied(k,t);
            }
        }
        if (!arguments.length || arguments.length > 64) return false;
        auto rhs = k;
        auto exponent = rationalForm(Q(0));
        auto gather = text("(",ns,"beginExp ",k.expression,")");
        foreach (t; arguments) {
            rhs = RealTerms.multiplied(rhs,r.apply_("Real.exp",t));
            exponent = RealTerms.added(exponent,t);
            gather = text("(",ns,"gather ",t.expression," ",gather,")");
        }
        if (!exponent.poly.known || !rhs.poly.known || rhs.poly != w.poly) return false;
        Polynomial[3] parts;
        foreach (ref p; parts) p.known = true;
        foreach (mon; exponent.poly.parts) {
            uint power;
            Polynomial.Power[] rest;
            foreach (m; mon.monomial) {
                if (m.variable/2 != draws.length) rest ~= m;
                else if (m.variable & 1 || m.exponent > 2) return false;
                else power = m.exponent;
            }
            parts[power] = parts[power].plus(Polynomial([Polynomial.Part(rest,mon.factor)],true));
        }
        auto c = r.summed(parts[0]), b1 = r.summed(parts[1]), a2 = r.summed(parts[2].scaled(Q(-1)));
        uint fuel = 256;
        if (closed(r,k.poly,fuel) == Term.init || closed(r,c.poly,fuel) == Term.init) return false;
        auto slope = closed(r,b1.poly,fuel), curve = closed(r,a2.poly,fuel);
        if (slope == Term.init || curve == Term.init) return false;
        auto hk = Closed.positive(k.expression), ha = Closed.positive(a2.expression);
        if (!hk.length || !ha.length) return false;
        auto x = r.atomForm(draws.length);
        auto target = RealTerms.subtracted(RealTerms.added(c,RealTerms.multiplied(b1,x)),
            RealTerms.multiplied(a2,RealTerms.raised(x,2)));
        if (!target.poly.known || exponent.poly != target.poly) return false;
        auto eq = text("((Eq.trans ",r.equal(w,rhs)," ",gather,"))");
        auto proof = text("(",ns,"density ",prior.proof," ",eq," ",r.equal(exponent,target),")");
        auto q = text("bell",draws.length);
        d.definition = text("def ",q," : ",ns,"Bell := ⟨",k.expression,", ",c.expression,", ",
            b1.expression,", ",a2.expression,", ",hk,", ",ha,"⟩");
        d.axis = q ~ ".axis";
        d.positive = q ~ ".pos";
        d.evidence = q ~ ".mass";
        d.head = text("(",ns,"fit ",q," ");
        d.middle = text(" (fun ",d.name," => ",likelihood.expression,")\n    (fun ",d.name," => ",
            proof,")\n    (fun ",d.name," => ");
        auto width = s.mul(s.real_(2),curve);
        d.mean = s.div(slope,width);
        auto u = s.variable(Sort.real_,cast(uint)draws.length);
        d.density = s.mul(s.call(Builtin.sqrtR,[s.div(curve,s.call(Builtin.pi,[]))]),
            s.call(Builtin.expR,[s.neg(s.mul(curve,s.pow(s.sub(u,d.mean),2)))]));
        return true;
    }

    private bool readAxis(ref uint id) {
        auto draw = node(id), w = node(draw.a);
        if (draw.op != BoundOp.distributionBind || w.op != BoundOp.distributionWeight ||
            node(w.b).op != BoundOp.distributionLebesgue || node(w.a).op != BoundOp.lambda ||
            node(draw.b).op != BoundOp.lambda) return false;
        auto weight = node(w.a).a;
        Axis d;
        d.name = text("v",draws.length);
        id = node(draw.b).a;
        Interval box;
        if (interval(a,b,draw.a,box)) {
            auto hp = OpenEvaluation(a,b,new RealTerms,names).uniform(weight,box.lo,box.hi);
            auto h = box.ordered;
            if (!hp.length || !h.length) return false;
            d.axis = text("interval",draws.length);
            d.definition = text("def ",d.axis," : ",ns,"Axis := ",ns,"box",box.arguments," ",h);
            d.head = text("(",ns,"through ",d.axis," ");
            d.middle = text(" ",hp," (fun ",d.name," => ");
            d.mean = s.real_((box.hi+box.lo)/Q(2));
            auto u = s.variable(Sort.real_,cast(uint)draws.length);
            d.density = s.mask(s.and_(s.le(s.real_(box.lo),u),s.le(u,s.real_(box.hi))),s.real_(box.width.inverse));
        } else {
            auto r = new RealTerms;
            auto e = OpenEvaluation(a,b,r,names ~ d.name);
            e.functions = true;
            auto prior = e.term(weight);
            if (prior.kind != OpenValue.Kind.real_ || !prior.plain) return false;
            string before, after;
            RealForm[] factors;
            while (true) {
                auto n = node(id);
                if (checked && n.op == BoundOp.distributionAdd) {
                    auto zero = node(n.a);
                    if (zero.op != BoundOp.distributionScale ||
                        node(inside(zero.b,BoundOp.distributionDirac)).op != BoundOp.distributionZero) return false;
                    auto coeff = node(zero.a);
                    if (coeff.op != BoundOp.scalar || !a.isNumber(a.at(coeff.data)) ||
                        !a.number(a.at(coeff.data)).re.zero) return false;
                    auto z = e.term(zero.a);
                    if (z.kind != OpenValue.Kind.real_ || !z.plain) return false;
                    before ~= text("(",ns,"skip ",z.proof," rfl ");
                } else if (n.op == BoundOp.distributionScale) {
                    auto v = e.term(n.a);
                    if (v.kind != OpenValue.Kind.real_ || !v.plain || factors.length == 32) return false;
                    before ~= text("(",ns,"score ",v.proof," ");
                    factors ~= v.form;
                } else break;
                id = n.b;
                after ~= ")";
            }
            d.scored = factors.length != 0;
            auto likelihood = rationalForm(Q(1));
            foreach_reverse (f; factors) likelihood = RealTerms.multiplied(f,likelihood);
            if (!complete(d,r,prior,likelihood)) return false;
            d.middle ~= before ~ "(" ~ ns ~ "start ";
            d.close = ")" ~ after;
        }
        d.close ~= "))";
        names ~= d.name;
        draws ~= d;
        return true;
    }

    bool read(uint id, uint n) {
        bool scored;
        foreach (_; 0 .. n) {
            if (!readAxis(id)) return false;
            scored |= draws[$-1].scored;
        }
        if (!scored) return false;
        id = inside(id,BoundOp.distributionDirac);
        if (checked) id = inside(id,BoundOp.distributionDirac);
        if (n == 1) {
            columns = [0u];
            return variable(id,0);
        }
        auto used = new bool[n];
        foreach (_; 0 .. n) {
            auto entry = node(id), x = node(entry.a);
            if (entry.op != BoundOp.vectorCons || x.op != BoundOp.variable || x.data >= n || used[x.data]) return false;
            used[x.data] = true;
            columns ~= n-1-x.data;
            id = entry.b;
        }
        return node(id).op == BoundOp.vectorNil;
    }

    bool display(ref Collected law, string[] axes) {
        string[] measures, means;
        Parameter[] params;
        auto names_ = new string[axes.length];
        foreach (i,j; columns) names_[j] = axes[i];
        auto density = s.real_(1);
        foreach (i,d; draws) {
            density = s.mul(density,d.density);
            params ~= Parameter(names_[i],Sort.real_);
            measures ~= "λ[" ~ names_[i] ~ "]";
        }
        auto p = simplify(s,density);
        if (p.exhausted) return false;
        law.display = "(" ~ Syntax(params).format(s,p.output) ~ ")·" ~ measures.join("·");
        foreach (j; columns) {
            auto m = simplify(s,draws[j].mean);
            if (m.exhausted) return false;
            means ~= Syntax(params).format(s,m.output);
        }
        law.mean = columns.length == 1 ? means[0] : "(" ~ means.join(",") ~ ")";
        law.error = "0";
        law.mass = "1";
        return true;
    }

    void certify(ref Report report) {
        auto t = new ObservedTerms;
        auto row = columns.length != 1;
        string[] values, averages;
        string point = "rfl";
        if (row) {
            point = "Known.nil";
            foreach (i; columns) point = "(Known.cons rfl " ~ point ~ ")";
        }
        if (checked) point = "(Known.dirac " ~ point ~ ")";
        auto read = text("(",ns,"point (Known.dirac ",point,"))");
        foreach (j; columns) {
            values ~= names[j];
            averages ~= draws[j].axis ~ ".avg";
        }
        auto literal = row ? "!" ~ list(values) : values[0];
        string model = text("(some (Distribution.Presentation.dirac ",literal,"))");
        string unit = "rfl", z = "1", positive = "one_pos";
        foreach_reverse (d; draws) {
            model = text("(",ns,"sample ",d.axis," (fun ",d.name," => ",model,"))");
            unit = text("(",ns,"unit ",d.axis," (fun ",d.name," => ",unit,"))");
            read = text(d.head,positive,d.middle,read,d.close);
            if (d.evidence.length) {
                z = text("(",d.evidence," * ",z,")");
                positive = text("(mul_pos ",d.positive," ",positive,")");
            }
        }
        string lets;
        foreach (d; draws) {
            t.definitions ~= "\nnoncomputable " ~ d.definition ~ "\n";
            lets ~= "let " ~ d.definition[4..$] ~ "\n  ";
        }
        auto ty = report.law.leanType;
        report.law.literal = lets ~ model;
        report.leanMean = lets ~ (row ? "!" ~ list(averages) : averages[0]);
        t.averageType = ty;
        t.definitions ~= text("\nnoncomputable def posteriorLaw : Option (Distribution.D ",ty,") :=\n  ",model,
            "\ntheorem posteriorMass : Distribution.massValue posteriorLaw = some 1 :=\n  ",unit,"\n");
        t.claim = text(ns,"Read ",checked ? "(some .zero) Distribution.Presentation.dirac" : "none id",
            " @answer@ posteriorLaw ",z);
        t.evaluation = read;
        auto ev = "(evaluated γ ξ ρ)";
        t.law = text("(",ns,checked ? "marked " : "normalized ",ev," ",positive," posteriorMass)");
        auto h = checked ? text("(",ns,"success ",ev,")") : ev;
        auto source = checked ? "(Distribution.bindValue @d@ (some some))" : "@d@";
        string[] claims, proofs;
        foreach (i,j; columns) {
            auto f = row ? text("(fun z : ",ty," => z ",i,")") : "id";
            string proof = "rfl";
            foreach_reverse (k,d; draws) {
                auto op = k == j ? "coordinate " ~ d.axis :
                    text("constant ",d.axis," ",k < j ? averages[i] : names[j]);
                proof = text("(",ns,op," (fun ",d.name," => ",proof,"))");
            }
            auto mean = row ? text("(@mean@ ",i,")") : "@mean@";
            claims ~= text("Distribution.ConditionalMean ",source," ",f," ",mean);
            proofs ~= text("(",ns,"mean (f := ",f,") ",h," ",positive," posteriorMass ",proof,")");
        }
        t.meanClaim = claims.join(" ∧\n    ");
        t.mean = row ? "⟨" ~ proofs.join(",\n  ") ~ "⟩" : proofs[0];
        report.terms = t;
    }
}

package Report quadraticScores(Arena a, FunctionResult result, bool checked, string axis) {
    auto b = result.bindings;
    if (b is null || !b.integrateContinuous() || result.exhausted || result.scalarOnly || result.lowered)
        return Report.init;
    auto ty = outcomeType(result,checked);
    if (ty == TypeId.init) return Report.init;
    auto t = b.typePool.view(ty);
    bool scalar = t.kind == TypeKind.real_;
    if (!scalar && (t.kind != TypeKind.vector || !t.dimension.constant || t.length < 2 || t.length > 16 ||
        b.typePool.view(t.fields[0]).kind != TypeKind.real_)) return Report.init;
    auto axes = axis.split(",");
    if (axes.length != (scalar ? 1 : t.length)) return Report.init;
    auto session = Session.open();
    auto p = Product(Walk(a,b),session.arena);
    p.checked = checked;
    if (!p.read(result.reduction.output.id,cast(uint)axes.length)) return Report.init;
    auto law = Collected(null,scalar ? "ℝ" : text("(Fin ",t.length," → ℝ)"));
    if (!p.display(law,axes)) return Report.init;
    auto report = Report(law,"Normalized",null,null,true);
    p.certify(report);
    return report;
}
