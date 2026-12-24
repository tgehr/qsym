module qsym.sweepreport;

import qsym.binding : Bindings, BoundOp;
import qsym.collected : Points, outcomeType;
import qsym.cutproof : TestedDraw, drawWeight, numbers;
import qsym.drawdata : Definitions, DrawData;
import qsym.functional : FunctionResult;
import qsym.intervalsweep : IntervalSweep;
import qsym.ir : Arena, Rational, Sort;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.orbit : Reader;
import qsym.partitionreport : Partition, divide;
import qsym.realterm : RealTerms, rationalForm;
import qsym.report : ObservedTerms, Report;
import qsym.uniformreport : interval, Interval;
import std.algorithm : max, min;
import std.array : join;

@safe:

private enum sweepNames = "Distribution.Uniform.Sweep.";

/// A sum with constant weights of programs that draw one uniform number: its
/// parts, with the original weights. In particular, filtering different
/// fractions of two intervals must change their posterior odds.
private struct Parts {
    Arena a;
    Bindings b;
    bool marks;  // results stand under a second Dirac measure, and a failure has none
    bool points; // admit points and failures
    IntervalSweep density;
    Rational mass, failure, moment;
    Rational[] places, masses; // of points in ascending order
    uint budget = 128;

    // Data of the type `Blend`, and the proof that the program is this.
    static struct Term { string data, proof; bool known() const { return proof.length != 0; } }

    private bool atom(Rational p, Rational y) {
        if (!points) return false;
        mass = mass+p;
        moment = moment+p*y;
        if (p.zero) return true;
        size_t i;
        while (i < places.length && places[i] < y) ++i;
        if (i < places.length && places[i] == y) masses[i] = masses[i]+p;
        else {
            places = places[0 .. i] ~ y ~ places[i .. $];
            masses = masses[0 .. i] ~ p ~ masses[i .. $];
        }
        return places.length <= 64;
    }
    private void strip(Rational p, Interval w, bool left = true, bool right = true) {
        mass = mass+p;
        moment = moment+p*(w.lo+w.hi)/Rational(2);
        density.add(w.lo,w.hi,p/w.width,left,right);
    }

    // Draws that return points which are affine in one of them.
    private Term draws(uint id, Rational factor) {
        auto e = OpenEvaluation(a,b,new RealTerms,null);
        auto p = e.program(id,marks);
        if (!p.known || e.constants.length || marks && !p.data.returns || p.data.leaves.length > 64) return Term.init;
        foreach (l; p.data.leaves) {
            foreach (s; l.slopes) if (!s.zero) return Term.init;
            if (l.boxes.length > 1 || l.weight < Rational(0) || !l.boxes.length && !points) return Term.init;
        }
        foreach (l; p.data.leaves) {
            if (l.boxes.length) strip(factor*l.weight,Interval(l.boxes[0].lo+l.constant,l.boxes[0].hi+l.constant));
            else if (!atom(factor*l.weight,l.constant)) return Term.init;
        }
        return Term("(.draws " ~ p.data.term ~ ")",p.proof);
    }

    // A draw that is tested. The parts are those between the numbers where
    // the tests change.
    private Term image(uint id, Rational factor) {
        Interval box;
        auto n = b.node(b.at(id));
        if (n.op != BoundOp.distributionBind || !interval(a,b,n.a,box)) return Term.init;
        auto k = b.node(b.at(n.b));
        if (k.op != BoundOp.lambda) return Term.init;
        auto path = Partition(Reader(a,b),box,false,marks);
        auto ends = divide(path,k.a);
        if (!ends.length) return Term.init;
        bool owned;
        foreach (i; 1 .. ends.length) {
            auto l = ends[i-1], r = ends[i];
            Rational offset, slope;
            bool reject;
            path.failed = false;
            if (!path.read(k.a,(l+r)/Rational(2),offset,slope,reject,false)) return Term.init;
            auto rate = path.rate, p = factor*rate*(r-l)/box.width;
            if (reject || path.failed) {
                if (!reject) {
                    if (!points) return Term.init;
                    failure = failure+p;
                    mass = mass+p;
                }
                owned = false;
                continue;
            }
            if (path.squared || rate < Rational(0)) return Term.init;
            if (slope.zero) {
                if (!atom(p,offset)) return Term.init;
                owned = false;
                continue;
            }
            // The open interval suffices for the integration. Evaluate the
            // actual branch at each end as well, to display the correct
            // endpoint convention, counting each preimage only once.
            bool included(Rational t) {
                Rational c,d;
                bool skip;
                path.failed = false;
                return path.read(k.a,t,d,c,skip,false) && !skip && !path.failed && !path.squared &&
                    path.rate == rate && d == offset && c == slope;
            }
            bool left = !owned && included(l);
            owned = included(r);
            auto u = offset+slope*l, v = offset+slope*r;
            strip(p,Interval(min(u,v),max(u,v)),u<v ? left : owned,u<v ? owned : left);
        }
        auto tested = TestedDraw.read(a,b,n.b,false,marks,true);
        auto weight = drawWeight(a,b,n.a,box);
        if (!tested.known || !weight.length) return Term.init;
        return Term("(.image " ~ tested.data ~ " " ~ box.range ~ " " ~ numbers(ends) ~ ")",
            "(Known.bind" ~ (marks ? "Law" : "Real") ~ " (Known.density " ~ weight ~ ")\n      " ~ tested.proof ~ ")");
    }

    Term visit(uint id, Rational factor) {
        if (!budget || factor.words > 64) return Term.init;
        --budget;
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.distributionAdd) {
            auto l = visit(n.a,factor), r = l.known ? visit(n.b,factor) : l;
            return !r.known ? r : Term("(.add " ~ l.data ~ " " ~ r.data ~ ")","(congrArg₂ Distribution.addValue " ~ l.proof ~ " " ~ r.proof ~ ")");
        }
        if (n.op == BoundOp.distributionScale) {
            auto e = OpenEvaluation(a,b,new RealTerms,null);
            auto w = e.term(n.a);
            if (w.kind != OpenValue.Kind.real_ || !w.plain || !w.form.number || w.form.value < Rational(0)) return Term.init;
            auto form = rationalForm(w.form.value);
            auto p = visit(n.b,factor*form.value);
            return !p.known ? p : Term("(.scale " ~ form.term ~ " " ~ p.data ~ ")","(congrArg₂ Distribution.scaleValue " ~ e.shown(w,form) ~ " " ~ p.proof ~ ")");
        }
        auto before = this;
        auto p = draws(id,factor);
        if (p.known) return p;
        before.budget = budget;
        this = before;
        return image(id,factor);
    }
}

/// The law of such a sum is a step function, beside points if `points` admits
/// them. Several uniform parts that meet are joined, whatever the program.
package Report sweepReport(Arena a, FunctionResult result, bool markers, bool normalize, bool points = false) {
    auto b = result.bindings;
    if (b is null || !b.integrateContinuous() || outcomeType(result,markers) != b.scalarType(Sort.real_)) return Report.init;
    auto root = b.node(result.reduction.output);
    // A single draw has reports of its own, unless a choice follows it.
    if (root.op == BoundOp.distributionWeight) return Report.init;
    if (root.op != BoundOp.distributionAdd && !points) {
        if (root.op != BoundOp.distributionBind) return Report.init;
        auto e = OpenEvaluation(a,b,new RealTerms,null);
        auto p = e.program(result.reduction.output.id,markers);
        static uint draws(ref const DrawData d) {
            uint n = d.kind == DrawData.Kind.draw;
            foreach (ref x; d.parts) n += draws(x);
            return n;
        }
        if (!p.known || p.data.leaves.length < 2 || draws(p.data) != 1) return Report.init;
    }
    auto parts = Parts(a,b,markers,points);
    auto term = parts.visit(result.reduction.output.id,Rational(1));
    auto success = parts.mass-parts.failure;
    if (!term.known || parts.mass.words > 128 || parts.moment.words > 128 || success <= Rational(0)) return Report.init;
    auto factor = normalize ? parts.mass.inverse : Rational(1);
    parts.density.scale(factor);
    string pdf, expression, steps;
    if (parts.density.places.length) {
        pdf = parts.density.density("@axis@");
        if (!pdf.length || pdf == "0" || !parts.density.steps(expression,steps)) return Report.init;
    }

    auto error = factor*parts.failure, mean = parts.moment/(normalize ? success : Rational(1));
    Points shown;
    string[] atoms;
    string literal;
    foreach_reverse (i, y; parts.places) {
        auto p = factor*parts.masses[i];
        auto one = "(Distribution.Uniform.Partition.atom (" ~ p.toString ~ ") (" ~ y.toString ~ "))";
        literal = literal.length ? "(.add " ~ one ~ " " ~ literal ~ ")" : one;
    }
    foreach (i, y; parts.places) {
        auto p = factor*parts.masses[i];
        shown.add("(" ~ y.toString ~ ")","(" ~ y.toString ~ ")",p);
        atoms ~= "(" ~ rationalForm(p).term ~ ", " ~ rationalForm(y).term ~ ")";
    }
    auto law = shown.render("ℝ",factor*parts.mass,error,false);
    if (pdf.length) {
        literal = !atoms.length ? "Distribution.Convolution.law (fun x : ℝ => " ~ expression ~ ")" :
            "some (.add (.density (fun x : ℝ => some (" ~ expression ~ ")) some) " ~ literal ~ ")";
        law.display = pdf ~ "·λ[@axis@]";
        foreach (atom; law.atoms) law.display ~= "+" ~ atom ~ "[@axis@]";
        // A mixture with points admits neither a pure PMF nor a pure PDF.
        if (!atoms.length) law.density = pdf;
        law.factors = law.values = law.atoms = null;
    } else literal = "some " ~ literal;
    law.literal = literal;
    law.mass = parts.mass.toString;
    law.successMass = success.toString;
    law.error = error.toString;
    law.score = "fun x => (x : ℝ)";
    law.mean = mean.toString;

    Definitions definitions;
    auto blend = definitions.add("blend",sweepNames ~ "Blend",term.data);
    auto density = pdf.length ? "(some " ~ definitions.add("steps","RealTerm.Piece",steps) ~ ")" : "none";
    auto rule = "(" ~ sweepNames ~ (markers ? "marked_" : "");
    auto terms = new ObservedTerms(rule ~ (normalize ? "report " : "raw ") ~ blend ~ " " ~ numbers(parts.density.places) ~ " " ~ density ~ " [" ~ atoms.join(", ") ~ "]" ~
        (markers ? " " ~ rationalForm(error).term : "") ~ " rfl)",rule ~ (normalize ? "mean " : "moment ") ~ blend ~ " " ~ rationalForm(mean).term ~ " rfl)");
    terms.definitions = definitions.code;
    terms.value = blend ~ (markers ? ".markedRun" : ".run");
    terms.evaluation = "Known.same " ~ term.proof ~ " rfl";
    auto report = Report(law,(markers ? "Marked" : "") ~ (normalize ? "BoundedNormalized" : "BoundedEq"),null,null,pdf.length != 0);
    report.terms = terms;
    return report;
}

@system unittest {
    import qsym.ir : Session;
    import qsym.functional : FunctionSyntax;
    auto session = Session.open(), a = session.arena;
    enum unit = "weightD(λ(t:ℝ).[0≤t∧t≤1]*(1:ℝ),lebesgueD())";
    Report law(string term, bool normalize = true, bool points = false, bool marks = false) {
        FunctionSyntax syntax;
        return sweepReport(a,syntax.run(a,term),marks,normalize,points);
    }
    string draw(string body) { return "bindD(" ~ unit ~ ",λ(z:ℝ)." ~ body ~ ")"; }
    string choice(string x, string y) { return draw("addD(scaleD(1/4,δ(" ~ x ~ ")),scaleD(1/4,δ(" ~ y ~ ")))"); }
    auto same = law(choice("z","1-z"));
    assert(same.measure("x") == "[0≤x∧x≤1]·λ[x]",same.measure("x"));
    auto raw = law(choice("z","z+1"),false);
    assert(raw.measure("x") == "1/4·([0≤x∧x≤2]+[x=1])·λ[x]",raw.measure("x"));
    assert(raw.law.mass == "1/2" && raw.law.mean == "1/2");
    assert(!law(choice("z","z*z")).available);
    assert(!law(choice("z","(1:ℝ)")).available);
    assert(!law(choice("z","1/z")).available);
    // Rejections count before the normalization.
    auto halves = "addD(scaleD(1/4," ~ draw("if z<1/2 then δ(z) else zeroD(ℝ)") ~ "),scaleD(3/4," ~ draw("δ(z+1)") ~ "))";
    auto filtered = law(halves);
    assert(filtered.measure("x") == "(2/7·[0≤x∧x<1/2]+6/7·[1≤x∧x≤2])·λ[x]",filtered.measure("x"));
    assert(filtered.law.mass == "7/8" && filtered.law.mean == "37/28",filtered.law.mean);
    // One draw alone has other reports.
    assert(!law(draw("δ(z+1)")).available && !law(draw("if z<1/2 then δ(z) else δ(3-z)")).available);
    // Points beside a step function.
    auto beside = "addD(scaleD(1/3," ~ draw("if z<1/2 then δ(z) else δ((3:ℝ))") ~ "),scaleD(2/3,δ((3:ℝ))))";
    assert(!law(beside).available);
    auto points = law(beside,true,true);
    assert(points.measure("x") == "1/3·[0≤x∧x<1/2]·λ[x]+5/6·δ(3)[x]",points.measure("x"));
    assert(!points.law.density.length && points.law.mean == "61/24",points.law.mean);
    auto alone = law("addD(scaleD(1/3," ~ draw("if z<1/2 then δ((1:ℝ)) else δ((3:ℝ))") ~ "),scaleD(2/3,δ((3:ℝ))))",true,true);
    assert(alone.measure("x") == "1/6·δ(1)[x]+5/6·δ(3)[x]",alone.measure("x"));
    // A failure for some of the draws.
    auto marked = law(draw("if z<1/4 then δ(zeroD(ℝ)) else δ(δ(2*z))"),true,true,true);
    assert(marked.measure("x") == "1/2·[1/2≤x∧x≤2]·λ[x]",marked.measure("x"));
    assert(marked.law.error == "1/4" && marked.law.successMass == "3/4" && marked.law.mean == "5/4");
}
