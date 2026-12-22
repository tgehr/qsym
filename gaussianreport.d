module qsym.gaussianreport;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort;
import qsym.types : TypeKind;
import qsym.orbit : Reader;

@safe:

struct GaussianReport {
    Collected law;
    string tactic;
    string relation = "BoundedEq";
}

package struct Gaussian {
    Rational mean, variance;
}

/// Check a positive scalar monomial by its square q · π^k. This makes the
/// check independent of rationalization and extraction of square factors.
package bool square(Arena a, uint id, out Rational q, out int k, ref uint budget,
                    bool underRoot = false) {
    bool negative;
    return signedSquare(a,id,q,k,budget,underRoot,negative,false);
}

private bool signedSquare(Arena a, uint id, out Rational q, out int k, ref uint budget,
                          bool underRoot, ref bool negative, bool allow) {
    if (!budget) return false;
    --budget;
    auto t = a.at(id), n = a.view(t);
    if (n.sort != Sort.real_) return false;
    if (a.isNumber(t)) {
        auto x = a.number(t).re;
        if (x.zero || x.words > 32) return false;
        if (x < Rational(0)) {
            if (!allow || underRoot) return false;
            negative = !negative;
        }
        q = underRoot ? x : x*x;
        return true;
    }
    if (n.op == Op.builtin && n.value == Builtin.pi) {
        k = underRoot ? 1 : 2;
        q = Rational(1);
        return true;
    }
    if (!underRoot && n.op == Op.builtin && n.value == Builtin.sqrtR)
        return square(a,n.a,q,k,budget,true);
    if (n.op != Op.inv && n.op != Op.mul) return false;
    if (!signedSquare(a,n.a,q,k,budget,underRoot,negative,allow)) return false;
    if (n.op == Op.inv) {
        q = q.inverse;
        k = -k;
        return true;
    }
    Rational r;
    int j;
    if (!signedSquare(a,n.b,r,j,budget,underRoot,negative,allow)) return false;
    q = q*r;
    k += j;
    return q.words <= 64;
}

package bool kernel(Form = Reader.Affine)(Arena a, Bindings b, BoundNode exponential, out Gaussian g,
                    uint dimensions = 1, Form* center = null, uint delegate(uint) @safe coordinate = null) {
    BoundNode node(uint i) { return b.node(b.at(i)); }
    bool primitive(BoundNode n, Op op) {
        if (n.op != BoundOp.primitive) return false;
        auto v = a.view(a.at(n.data));
        return v.op == op && v.sort == Sort.real_;
    }
    bool split(BoundNode n, Op op, out BoundNode scalar, out BoundNode other) {
        if (!primitive(n,op)) return false;
        scalar = node(n.a);
        other = node(n.b);
        if (other.op == BoundOp.scalar) {
            scalar = other;
            other = node(n.a);
        }
        return scalar.op == BoundOp.scalar && other.op != BoundOp.scalar;
    }
    bool literal(BoundNode scalar, out Rational x) {
        auto t = a.at(scalar.data);
        Number c;
        if (a.sort(t) != Sort.real_ || !b.literalNumber(t,c)) return false;
        x = c.re;
        return x.words <= 32;
    }

    // qsym may leave rational factors outside the scalar subterm.
    Rational q = Rational(1);
    int k;
    uint budget = 32;
    while (primitive(exponential,Op.mul)) {
        BoundNode factor, rest;
        if (!split(exponential,Op.mul,factor,rest)) return false;
        Rational r;
        int j;
        if (!square(a,factor.data,r,j,budget)) return false;
        q = q*r;
        k += j;
        exponential = rest;
    }
    if (!primitive(exponential,Op.builtin) || a.view(a.at(exponential.data)).value != Builtin.expR)
        return false;

    // Read c·(a·x+b)^2 through any chain of rational products and
    // translations. In particular this covers the inverse affine map in a
    // change of variables and the reflection x ↦ n−x in a likelihood.
    auto power = node(exponential.a);
    auto c = Rational(1);
    while (primitive(power,Op.mul)) {
        BoundNode scalar, rest;
        Rational r;
        if (!budget || !split(power,Op.mul,scalar,rest) || !literal(scalar,r)) return false;
        --budget;
        c = c*r;
        power = rest;
    }
    if (c >= Rational(0) || !primitive(power,Op.pow) || a.view(a.at(power.data)).value != 2)
        return false;
    // The current axis is the first variable. The mean can also read
    // earlier draws through an affine expression.
    Form phase;
    auto reader = Reader(a,b);
    if (!dimensions || !reader.affine(power.a,dimensions,phase,false,coordinate)) return false;
    auto slope = phase.slope[0];
    if (slope.zero) return false;
    c = c*slope*slope;
    g.mean = -phase.offset / slope;
    if (center !is null) {
        center.offset = g.mean;
        // The Gaussian's own coordinate is eliminated here.
        static if (is(Form == Reader.AffineForm!0)) center.slope = new Rational[dimensions-1];
        foreach (i; 1..dimensions) center.slope[i-1] = -phase.slope[i] / slope;
    }
    g.variance = Rational(-1) / (Rational(2)*c);

    // Do not silently normalize an arbitrary scaled or signed density.
    return k == -1 && q == -c;
}

package bool weight(Arena a, Bindings b, BoundNode d, out Gaussian g) {
    BoundNode node(uint i) { return b.node(b.at(i)); }
    return d.op == BoundOp.distributionWeight && node(d.b).op == BoundOp.distributionLebesgue &&
        node(d.a).op == BoundOp.lambda && kernel(a,b,node(node(d.a).a),g);
}

private bool draw(Arena a, Bindings b, ref uint id, out Gaussian g) {
    BoundNode node(uint i) { return b.node(b.at(i)); }
    auto bind = node(id);
    if (bind.op != BoundOp.distributionBind || node(bind.b).op != BoundOp.lambda ||
        !weight(a,b,node(bind.a),g)) return false;
    id = node(bind.b).a;
    return true;
}

/// A sum can be reassociated or reordered, but every draw must occur exactly
/// once. A strictness guard may only test the definedness of sampled values.
package bool returnsSum(Arena a, Bindings b, uint id, uint count = 2, bool checked = false) {
    if (count < 2) return false;
    BoundNode node(uint i) { return b.node(b.at(i)); }
    auto n = node(id);
    if (n.op == BoundOp.guard) {
        bool[uint] checkedGuards;
        uint[] guards = [n.a];
        while (guards.length) {
            auto i = guards[$-1];
            guards.length--;
            if (i in checkedGuards) continue;
            checkedGuards[i] = true;
            auto g = node(i);
            if (g.op == BoundOp.defined && node(g.a).op == BoundOp.variable && node(g.a).data < count)
                continue;
            if (g.op != BoundOp.primitive || a.view(a.at(g.data)).op != Op.and_) return false;
            guards ~= [g.a,g.b];
        }
        n = node(n.b);
    }
    if (checked && n.op == BoundOp.distributionDirac) n = node(n.a);
    if (n.op != BoundOp.distributionDirac) return false;
    auto seen = new bool[count];
    uint remaining = count;
    uint[] pending = [n.a];
    while (pending.length) {
        auto t = node(pending[$-1]);
        pending.length--;
        if (t.op == BoundOp.variable && t.data < count) {
            if (seen[t.data]) return false;
            seen[t.data] = true;
            --remaining;
        } else {
            if (t.op != BoundOp.primitive || a.view(a.at(t.data)).op != Op.add) return false;
            pending ~= [t.a,t.b];
        }
    }
    return !remaining;
}

package string density(Rational mean, Rational variance, string z = "@axis@",
                       string scale = "", string weight = "") {
    if (!mean.zero)
        z = "(" ~ z ~ (mean < Rational(0) ? "+" ~ (-mean).toString : "-" ~ mean.toString) ~ ")";
    auto width = Rational(2)*variance;
    string factor = width.one ? "" : width.toString ~ "·";
    string coefficient = width.one ? "-" : "-" ~ width.inverse.toString ~ "·";
    return "(" ~ (scale.length ? scale ~ "·" : "") ~ "sqrt(" ~ factor ~ "π)⁻¹·" ~
        (weight.length ? weight ~ "·" : "") ~ "exp(" ~ coefficient ~ z ~ "^2))";
}

/// Terminal bounded-measurable observation. Keep the original presentation
/// intact for partial tests and further bindings. The Lean tactic proves both
/// kernels equal to their claimed densities before applying convolution.
GaussianReport gaussianReport(Arena a, FunctionResult result) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted)
        return GaussianReport.init;
    auto d = result.reduction.output;
    auto ty = b.typePool.view(b.type(d));
    if (b.context(d) != b.empty() || ty.kind != TypeKind.distribution ||
        b.typePool.view(ty.fields[0]).kind != TypeKind.real_) return GaussianReport.init;
    string pair(Rational m, Rational v) { return " (" ~ m.toString ~ ") (" ~ v.toString ~ ")"; }
    Collected report(Rational m, Rational v, string mass = "1") {
        auto pdf = density(m,v);
        auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",
            "Distribution.Convolution.law (Distribution.Gaussian.pdf" ~ pair(m,v) ~ ")",
            mass,"fun x => (x : ℝ)",m.toString,"0",mass);
        law.density = pdf;
        return law;
    }

    auto id = d.id;
    Gaussian x, y;
    if (weight(a,b,b.node(d),x))
        return GaussianReport(report(x.mean,x.variance),"qsym_gauss_draw (" ~ x.variance.toString ~ ")");
    if (!draw(a,b,id,x)) return GaussianReport.init;
    auto step = b.node(b.at(id));
    auto left = pair(x.mean,x.variance);
    if (step.op == BoundOp.distributionScale) {
        auto point = b.node(b.at(step.b));
        if (point.op != BoundOp.distributionDirac) return GaussianReport.init;
        auto value = b.node(b.at(point.a));
        if (!kernel(a,b,b.node(b.at(step.a)),y)) return GaussianReport.init;
        auto width = x.variance + y.variance;
        auto mean = (x.mean*y.variance + y.mean*x.variance) / width;
        auto variance = x.variance*y.variance / width;
        auto evidence = "Distribution.Gaussian.pdf" ~ pair(x.mean,width) ~ " (" ~ y.mean.toString ~ ")";
        auto args = left ~ pair(y.mean,y.variance);
        if (value.op == BoundOp.variable && value.data == 0)
            return GaussianReport(report(mean,variance,evidence),"qsym_gauss_posterior" ~ args,"Normalized");

        // Project the posterior through the terminal affine map. Even a
        // constant observation needs the proof of positive evidence.
        Rational slope, offset;
        if (!Reader(a,b).linear(point.a,offset,slope)) {
            // Closed first moments may still contain cancelling square
            // roots and powers of pi. Accept only exact rational values.
            import qsym.budget : Budget, Limit;
            import qsym.elementary : Elementary;
            int power;
            bool negative;
            Rational q;
            uint budget = 64;
            if (value.op != BoundOp.scalar || !signedSquare(a,value.data,q,power,budget,false,negative,true) || power)
                return GaussianReport.init;
            try {
                if (!(new Elementary(a,new Budget(100_000,8,64))).root(q,2,offset))
                    return GaussianReport.init;
            } catch (Limit) { return GaussianReport.init; }
            if (negative) offset = -offset;
        }
        mean = slope*mean + offset;
        variance = slope*slope*variance;
        auto tactic = "qsym_gauss_project" ~ args ~ pair(slope,offset) ~ pair(mean,variance);
        if (!slope.zero) return GaussianReport(report(mean,variance,evidence),tactic,"Normalized");
        auto atom = Collected("δ(" ~ offset.toString ~ ")[@axis@]","ℝ",
            "some (Distribution.Presentation.dirac (" ~ offset.toString ~ " : ℝ))",
            evidence,"fun x => (x : ℝ)",offset.toString,"0",evidence);
        return GaussianReport(atom,tactic,"Normalized");
    }
    if (!draw(a,b,id,y) || !returnsSum(a,b,id)) return GaussianReport.init;
    return GaussianReport(report(x.mean + y.mean,x.variance + y.variance),
        "qsym_gauss" ~ left ~ pair(y.mean,y.variance));
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    GaussianReport sum(string left, string right, string output = "x+y") {
        FunctionSyntax syntax;
        auto source = "bindD(weightD(λ(t:ℝ)." ~ left ~ ",lebesgueD()),λ(x:ℝ)." ~
            "bindD(weightD(λ(t:ℝ)." ~ right ~ ",lebesgueD()),λ(y:ℝ).δ(" ~ output ~ ")))";
        return gaussianReport(a,syntax.run(a,source));
    }
    enum first = "exp(-(t-1)^2/4)/sqrt(4*π)";
    enum second = "exp(-(t-2)^2/6)/sqrt(6*π)";
    auto law = sum(first,second);
    assert(law.law.display == "(sqrt(10·π)⁻¹·exp(-1/10·(@axis@-3)^2))·λ[@axis@]");
    assert(law.law.literal == "Distribution.Convolution.law (Distribution.Gaussian.pdf (3) (5))");
    assert(law.law.mean == "3" && law.law.successMass == "1");
    assert(law.tactic == "qsym_gauss (1) (2) (2) (3)");
    assert(sum(first,second,"y+x").law.display == law.law.display);
    auto fractional = sum("exp(-(t+2)^2)/sqrt(π)", "exp(-(t-1/3)^2/3)/sqrt(3*π)");
    assert(fractional.law.display == "(sqrt(4·π)⁻¹·exp(-1/4·(@axis@+5/3)^2))·λ[@axis@]");
    assert(fractional.tactic == "qsym_gauss (-2) (1/2) (1/3) (3/2)");
    enum standard = "exp(-t^2/2)/sqrt(2*π)";
    assert(sum(standard,standard).law.display == "(sqrt(4·π)⁻¹·exp(-1/4·@axis@^2))·λ[@axis@]");

    // Dependence, a different output map and invalid weights must all fail closed.
    assert(!sum(first,"exp(-(t-x)^2/6)/sqrt(6*π)").tactic.length);
    assert(!sum(first,second,"x+x").tactic.length);
    assert(!sum(first,second,"x*y").tactic.length);
    assert(!sum(first,"exp(-(t-2)^2/6)/sqrt(2*π)").tactic.length);
    assert(!sum(first,"-" ~ second).tactic.length);
    assert(!sum(first,"exp(t^2/2)/sqrt(2*π)").tactic.length);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    GaussianReport check(string term) {
        FunctionSyntax syntax;
        return gaussianReport(a,syntax.run(a,term));
    }
    enum prior = "weightD(λ(t:ℝ).exp(-(t-1)^2/4)/sqrt(4*π),lebesgueD())";
    assert(check(prior).tactic == "qsym_gauss_draw (2)");
    auto shifted = check("bindD(" ~ prior ~ ",λ(x:ℝ).δ(2*x+3))");
    assert(shifted.law.literal == "Distribution.Convolution.law (Distribution.Gaussian.pdf (5) (8))");
    assert(shifted.law.mean == "5" && shifted.law.mass == "1");
    enum sample = "bindD(" ~ prior ~ ",λ(x:ℝ).scaleD(exp(-(4-x)^2/6)/sqrt(6*π),";
    auto posterior = check(sample ~ "δ(x)))");
    assert(posterior.relation == "Normalized");
    assert(posterior.law.literal ==
        "Distribution.Convolution.law (Distribution.Gaussian.pdf (11/5) (6/5))");
    assert(posterior.law.mean == "11/5");
    assert(posterior.law.mass == "Distribution.Gaussian.pdf (1) (5) (4)");
    assert(posterior.tactic == "qsym_gauss_posterior (1) (2) (4) (3)");
    auto projected = check(sample ~ "δ(3-2*x)))");
    assert(projected.law.mean == "-7/5" && projected.law.mass == posterior.law.mass);
    assert(projected.law.literal == "Distribution.Convolution.law (Distribution.Gaussian.pdf (-7/5) (24/5))");
    auto constant = check(sample ~ "δ((-2:ℝ))))");
    assert(constant.law.display == "δ(-2)[@axis@]" && constant.law.mass == posterior.law.mass);
    assert(!check(sample ~ "δ(sqrt(2))))").tactic.length);
    assert(!check(sample ~ "δ(x^2)))").tactic.length);
    assert(!check("weightD(λ(t:ℝ).exp(-t^2)/sqrt(2*π),lebesgueD())").tactic.length);
}

/// An unbounded end has no value. The source and target intervals keep
/// the exact ownership of each cut, including after reversing the axis.
private struct Cut {
    Rational value;
    bool closed, present;
    Cut image(Rational a, Rational b) {
        return present ? Cut(a*value+b,closed,true) : Cut.init;
    }
}

private struct Cell {
    Cut lo, hi;

    string lean() {
        string arg(Cut c) { return " (" ~ c.value.toString ~ ")"; }
        if (!lo.present) return hi.present ?
            "(Set.Ii" ~ (hi.closed ? "c" : "o") ~ arg(hi) ~ ")" : "Set.univ";
        if (!hi.present) return "(Set.I" ~ (lo.closed ? "c" : "o") ~ "i" ~ arg(lo) ~ ")";
        return "(Set.I" ~ (lo.closed ? "c" : "o") ~ (hi.closed ? "c" : "o") ~
            arg(lo) ~ arg(hi) ~ ")";
    }

    string support() {
        auto left = lo.present ? lo.value.toString ~ (lo.closed ? "≤" : "<") : "";
        auto right = hi.present ? (hi.closed ? "≤" : "<") ~ hi.value.toString : "";
        return left ~ "@axis@" ~ right;
    }

    bool before(Cell other) {
        if (!hi.present || !other.lo.present) return false;
        return hi.value < other.lo.value ||
            hi.value == other.lo.value && !(hi.closed && other.lo.closed);
    }

    Cell image(Rational a, Rational b) {
        auto l = lo.image(a,b), r = hi.image(a,b);
        return a < Rational(0) ? Cell(r,l) : Cell(l,r);
    }
}

/// Partition a Gaussian source, not the output. Images of separate
/// cells may overlap, or even contract to the same point. A nonlinear
/// or partial map must not discard a branch, even on a null set.
package auto gaussianPartition(Arena a, FunctionResult result, bool markers) {
    import qsym.report : Report;
    import qsym.collected : outcomeType;
    import std.array : join;
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted ||
        !b.integrateContinuous() || outcomeType(result,markers) != b.scalarType(Sort.real_))
        return Report.init;
    auto d = result.reduction.output;
    uint id = d.id;
    Gaussian g;
    auto reader = Reader(a,b);
    if (b.context(d) != b.empty() || !draw(a,b,id,g)) return Report.init;
    enum prefix = "Distribution.Gaussian.Partition.";
    string arg(Rational x) { return " (" ~ x.toString ~ ")"; }
    auto params = arg(g.mean) ~ arg(g.variance);
    string[] steps = ["qsym_gauss_partition" ~ params], terms;
    struct Image {
        Cell cell;
        Rational mean, variance;
    }
    Image[] images;
    uint budget = 64;

    // On a constant branch the image is an atom. Use its actual input
    // probability, not the width of the interval or a density value.
    string cdf(Rational x) {
        if (x == g.mean) return "1/2";
        return prefix ~ "cdf" ~ params ~ arg(x);
    }
    string mass(Cell s) {
        if (!s.lo.present) return cdf(s.hi.value);
        if (!s.hi.present && s.lo.value == g.mean) return "1/2";
        auto top = s.hi.present ? cdf(s.hi.value) : "1";
        return top ~ "-" ~ cdf(s.lo.value);
    }
    string displayMass(Cell s) {
        import qsym.budget : Budget, Limit;
        import qsym.elementary : Elementary;
        auto width = Rational(2)*g.variance;
        Rational root;
        try {
            if (!(new Elementary(a,new Budget(100_000,8,64))).root(width,2,root))
                root = Rational(0);
        } catch (Limit) { root = Rational(0); }
        string weight;
        void add(Cut c, bool lower) {
            if (!c.present) {
                weight ~= (weight.length ? "+" : "") ~ "1/2";
                return;
            }
            auto z = c.value-g.mean;
            if (lower) z = -z;
            if (z.zero) return;
            if (z < Rational(0)) {
                weight ~= "-";
                z = -z;
            } else if (weight.length) weight ~= "+";
            auto t = root.zero ? z.toString ~ "/sqrt(" ~ width.toString ~ ")" : (z/root).toString;
            weight ~= "1/2·erf(" ~ t ~ ")";
        }
        add(s.lo,true);
        add(s.hi,false);
        return weight == "1/2" ? weight : "(" ~ weight ~ ")";
    }

    string visit(uint i, Cell s, uint points) {
        if (!budget) return null;
        --budget;
        auto n = reader.node(i);
        if (n.op == BoundOp.distributionDirac && points)
            return visit(n.a,s,points-1);
        if (n.op == BoundOp.conditional) {
            auto p = reader.node(n.a);
            bool neg;
            while (p.op == BoundOp.primitive && a.view(a.at(p.data)).op == Op.not_) {
                if (!budget) return null;
                --budget;
                p = reader.node(p.a);
                neg = !neg;
            }
            if (p.op != BoundOp.primitive) return null;
            auto op = a.view(a.at(p.data)).op;
            Rational r,t,u,v;
            if ((op != Op.lt && op != Op.le) || !reader.linear(p.a,r,u) ||
                !reader.linear(p.b,t,v) || u == v) return null;
            auto x = (t-r)/(u-v);
            if (x.words > 64) return null;
            bool below = (u > v) != neg;
            bool closed = (op == Op.le) != neg;
            auto yes = Cut(x,closed,true), no = Cut(x,!closed,true);
            auto test = below ? Cell(Cut.init,yes) : Cell(yes,Cut.init);
            steps ~= "apply " ~ prefix ~ "divide " ~ test.lean;
            if (s.lo.present && x <= s.lo.value || s.hi.present && x >= s.hi.value)
                return null;
            auto l = visit(n.b,below ? Cell(s.lo,yes) : Cell(yes,s.hi),points);
            auto h = visit(n.c,below ? Cell(no,s.hi) : Cell(s.lo,no),points);
            if (!l.length || !h.length) return null;
            return "(.add " ~ l ~ " " ~ h ~ ")";
        }
        Rational offset,slope;
        if (points || (!s.lo.present && !s.hi.present) || !reader.linear(i,offset,slope))
            return null;
        if (slope.zero) {
            terms ~= displayMass(s) ~ "·δ(" ~ offset.toString ~ ")[@axis@]";
            steps ~= "qsym_gauss_atom " ~ s.lean;
            return "(.scale (" ~ mass(s) ~ ") (.dirac" ~ arg(offset) ~ "))";
        }
        auto target = s.image(slope,offset);
        auto center = slope*g.mean+offset, variance = slope*slope*g.variance;
        steps ~= "qsym_gauss_affine" ~ arg(slope) ~ arg(offset);
        images ~= Image(target,center,variance);
        return "(" ~ prefix ~ "restricted" ~ arg(center) ~ arg(variance) ~ " " ~ target.lean ~ ")";
    }
    auto proof = visit(id,Cell.init,markers ? 2 : 1);
    if (!proof.length) return Report.init;
    // Only combine indicators when the images are disjoint. A fold
    // generally contributes two preimages throughout the overlap.
    import std.algorithm : all, sort;
    foreach (i,image; images) {
        if (image.variance.zero) continue;
        Cell[] cells = [image.cell];
        foreach (ref other; images[i+1..$]) {
            if (image.mean != other.mean || image.variance != other.variance ||
                !cells.all!(c => c.before(other.cell) || other.cell.before(c))) continue;
            cells ~= other.cell;
            other.variance = Rational(0);
        }
        cells.sort!((x,y) => x.before(y));
        string[] tests;
        foreach (c; cells) tests ~= c.support;
        terms ~= "([" ~ tests.join("∨") ~ "]·" ~ density(image.mean,image.variance) ~ ")·λ[@axis@]";
    }
    auto law = Collected(terms.join("+"),"ℝ","some " ~ proof,"1",null,null,"0","1");
    return Report(law,markers ? "MarkedBoundedNormalized" : "BoundedNormalized",
        steps.join("\n  "),null,true);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    import std.string : indexOf;
    auto session = Session.open(), a = session.arena;
    auto image(string body) {
        FunctionSyntax syntax;
        auto law = "weightD(λ(t:ℝ).exp(-(t-1)^2/4)/sqrt(4*π),lebesgueD())";
        return gaussianPartition(a,syntax.run(a,"bindD(" ~ law ~ ",λ(x:ℝ)." ~ body ~ ")"),false);
    }
    auto clip = image("if -1<x then if x<4 then δ(3:ℝ) else δ(x) else δ(x)");
    assert(clip.law.display == "(1/2·erf(1)+1/2·erf(3/2))·δ(3)[@axis@]+" ~
        "([@axis@≤-1∨4≤@axis@]·(sqrt(4·π)⁻¹·exp(-1/4·(@axis@-1)^2)))·λ[@axis@]");
    auto fold = image("if x<1 then δ(2-x) else δ(x)");
    assert(fold.law.display.indexOf("[1<@axis@]") >= 0);
    assert(fold.law.display.indexOf("[1≤@axis@]") >= 0);
    auto reflected = image("if 2*x≤3 then δ(2*x+1) else δ(2-3*x)");
    assert(reflected.law.display.indexOf("[@axis@≤4]") >= 0);
    assert(reflected.law.display.indexOf("[@axis@<-5/2]") >= 0);
    assert(!image("if x<1 then δ(x*x) else δ(x)").law.literal.length);
}

/// Read the operation independently of the laws of the two operands.
/// A checked selector must both compare the two distinct coordinates
/// and return one in each branch. The choice at equality is immaterial.
package bool orderSelector(Reader reader, uint id, uint continuation, out bool upper) {
    bool packed = continuation != uint.max;
    if (packed) {
        auto k = reader.node(id);
        if (k.op != BoundOp.distributionDirac) return false;
        auto pair = reader.node(k.a);
        if (pair.op != BoundOp.vectorCons || !reader.local(pair.a,1)) return false;
        auto rest = reader.node(pair.b);
        if (rest.op != BoundOp.vectorCons || !reader.local(rest.a,0) ||
            reader.node(rest.b).op != BoundOp.vectorNil) return false;
        id = continuation;
    }
    int coordinate(uint index) {
        auto n = reader.node(index);
        if (!packed) return reader.local(index,1) ? 0 : reader.local(index,0) ? 1 : -1;
        Rational i;
        if (n.op != BoundOp.get || !reader.local(n.a) || !reader.constant(n.b,i)) return -1;
        return i.zero ? 0 : i.one ? 1 : -1;
    }
    return selects(reader,id,&coordinate,upper);
}

package bool selects(Reader reader, uint id, scope int delegate(uint) @safe coordinate,
                     out bool upper) {
    auto k = reader.node(id);
    bool point = k.op == BoundOp.distributionDirac;
    if (point) k = reader.node(k.a);
    if (k.op != BoundOp.conditional) return false;
    auto test = reader.node(k.a);
    if (test.op != BoundOp.primitive) return false;
    auto op = reader.a.view(reader.a.at(test.data)).op;
    if (op != Op.lt && op != Op.le) return false;
    auto l = coordinate(test.a), r = coordinate(test.b);
    if (l < 0 || r < 0 || l == r) return false;
    int branch(uint i) {
        if (point) return coordinate(i);
        auto n = reader.node(i);
        return n.op == BoundOp.distributionDirac ? coordinate(n.a) : -1;
    }
    auto u = branch(k.b), v = branch(k.c);
    if (u < 0 || v < 0 || u == v) return false;
    upper = u == r;
    return true;
}

/// A comparison between independent draws selects an order statistic.
/// The two coordinates can be used directly or carried in an intervening
/// vector. Independence is checked on the densities before the selection.
package auto gaussianOrder(Arena a, FunctionResult result) {
    import qsym.report : Report;
    import qsym.collected : outcomeType;
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted ||
        !b.integrateContinuous() || outcomeType(result,false) != b.scalarType(Sort.real_))
        return Report.init;
    auto d = result.reduction.output;
    if (b.context(d) != b.empty()) return Report.init;
    auto reader = Reader(a,b);
    auto root = reader.node(d.id);
    if (root.op != BoundOp.distributionBind || reader.node(root.b).op != BoundOp.lambda)
        return Report.init;
    bool packed = reader.node(root.a).op == BoundOp.distributionBind;
    auto id = packed ? root.a : d.id;
    Gaussian p,q;
    if (!draw(a,b,id,p) || !draw(a,b,id,q)) return Report.init;
    bool upper;
    if (!orderSelector(reader,id,packed ? reader.node(root.b).a : uint.max,upper)) return Report.init;
    string args(Gaussian g) {
        return " (" ~ g.mean.toString ~ ") (" ~ g.variance.toString ~ ")";
    }
    string chance(Gaussian g) {
        auto width = Rational(2)*g.variance;
        string x = "@axis@";
        if (!g.mean.zero)
            x = "(" ~ x ~ (g.mean < Rational(0) ? "+" ~ (-g.mean).toString : "-" ~ g.mean.toString) ~ ")";
        if (!width.one) x ~= "/sqrt(" ~ width.toString ~ ")";
        return "(1/2" ~ (upper ? "+" : "-") ~ "1/2·erf(" ~ x ~ "))";
    }
    auto params = (upper ? "true" : "false") ~ args(p) ~ args(q);
    auto pdf = chance(q) ~ "·" ~ density(p.mean,p.variance);
    if (p.mean == q.mean && p.variance == q.variance) pdf = "2·" ~ pdf;
    else pdf ~= "+" ~ chance(p) ~ "·" ~ density(q.mean,q.variance);
    auto law = Collected("(" ~ pdf ~ ")·λ[@axis@]","ℝ",
        "Distribution.Convolution.law (Distribution.Gaussian.Order.density " ~ params ~ ")",
        "1",null,null,"0","1");
    law.density = "(" ~ pdf ~ ")";
    // Relative to X, the selected draw adds the positive or negative
    // part of Y-X. Its variance is the sum, even for unequal variances.
    auto variance = p.variance+q.variance;
    auto half = variance/Rational(2);
    auto radical = "sqrt(" ~ (half.one ? "" : half.toString ~ "·") ~ "π⁻¹)";
    auto difference = q.mean-p.mean;
    auto tactic = "qsym_gauss_order " ~ params;
    law.score = "fun x => (x : ℝ)";
    string certificate;
    if (difference.zero) {
        law.mean = (p.mean.zero ? (upper ? "" : "-") : p.mean.toString ~ (upper ? "+" : "-")) ~ radical;
        certificate = "(" ~ p.mean.toString ~ ")" ~ (upper ? "+" : "-") ~
            "Real.sqrt ((" ~ half.toString ~ ") / Real.pi)";
    } else {
        auto width = Rational(2)*variance;
        auto weight = (difference*difference/width).toString;
        auto magnitude = difference < Rational(0) ? -difference : difference;
        auto t = magnitude.toString ~ (width.one ? "" : "/sqrt(" ~ width.toString ~ ")");
        auto chanceTerm = (magnitude.one ? "" : magnitude.toString ~ "·") ~
            "(1/2" ~ (difference < Rational(0) ? "-" : "+") ~ "1/2·erf(" ~ t ~ "))";
        auto baseline = upper ? p.mean : q.mean;
        bool plus = upper == (difference > Rational(0));
        law.mean = (baseline.zero ? (plus ? "" : "-") : baseline.toString ~ (plus ? "+" : "-")) ~
            chanceTerm ~ (upper ? "+" : "-") ~ radical ~ "·exp(-" ~ weight ~ ")";
        certificate = "(" ~ p.mean.toString ~ ") + Distribution.Gaussian.Order.gainMean " ~
            (upper ? "true" : "false") ~ " ((" ~ q.mean.toString ~ ")-(" ~ p.mean.toString ~
            ")) ((" ~ p.variance.toString ~ ")+(" ~ q.variance.toString ~ "))";
    }
    auto report = Report(law,"BoundedNormalized",tactic,tactic,true);
    report.leanMean = certificate;
    return report;
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    auto selection(string result, string center = "0") {
        FunctionSyntax syntax;
        auto draw = "weightD(λ(t:ℝ).exp(-t^2/2)/sqrt(2*π),lebesgueD())";
        auto shifted = "weightD(λ(t:ℝ).exp(-(t-" ~ center ~ ")^2/2)/sqrt(2*π),lebesgueD())";
        return gaussianOrder(a,syntax.run(a,"bindD(" ~ draw ~ ",λ(x:ℝ).bindD(" ~ shifted ~
            ",λ(y:ℝ)." ~ result ~ "))"));
    }
    auto upper = selection("if x<y then δ(y) else δ(x)");
    assert(upper.law.display == "(2·(1/2+1/2·erf(@axis@/sqrt(2)))·" ~
        "(sqrt(2·π)⁻¹·exp(-1/2·@axis@^2)))·λ[@axis@]");
    assert(upper.law.mean == "sqrt(π⁻¹)" && upper.meanTactic == upper.tactic);
    auto lower = selection("if y≤x then δ(y) else δ(x)","1");
    assert(lower.tactic == "qsym_gauss_order false (0) (1) (1) (1)");
    assert(lower.law.mean == "1-(1/2+1/2·erf(1/sqrt(4)))-sqrt(π⁻¹)·exp(-1/4)");
    assert(!selection("if x<y then δ(y) else δ(x)","x").law.literal.length);
    assert(!selection("if x<y then δ(y) else δ(x+1)").law.literal.length);
}

private bool rankPrimitive(Arena a, BoundNode n, Op op, Builtin code = Builtin.invalid) {
    if (n.op != BoundOp.primitive) return false;
    auto t = a.view(a.at(n.data));
    return t.op == op && (op != Op.builtin || t.value == code);
}

/// Read the rate from both normalizer and exponent. The one-sided law
/// requires an exact support test, the two-sided law a centered absolute value.
package bool exponentialDensity(Arena a, Bindings b, BoundNode source,
                                out Rational m, out Rational rate, out bool bilateral) {
    auto r = Reader(a,b);
    BoundNode node(uint i) { return r.node(i); }
    bool split(BoundNode n, out Rational c, out BoundNode rest) {
        if (!rankPrimitive(a,n,Op.mul)) return false;
        if (r.constant(n.a,c)) rest = node(n.b);
        else if (r.constant(n.b,c)) rest = node(n.a);
        else return false;
        return true;
    }
    if (source.op != BoundOp.distributionWeight ||
        node(source.b).op != BoundOp.distributionLebesgue ||
        node(source.a).op != BoundOp.lambda) return false;
    auto density = node(node(source.a).a);
    bilateral = !rankPrimitive(a,density,Op.mask);
    if (!bilateral) {
        auto test = node(density.a);
        Rational lower;
        if (!rankPrimitive(a,test,Op.le) || !r.constant(test.a,lower) || !lower.zero || !r.local(test.b))
            return false;
        density = node(density.b);
    }
    Rational height, slope;
    BoundNode exponential;
    if (!split(density,height,exponential)) {
        height = Rational(1);
        exponential = density;
    }
    if (height <= Rational(0) || !rankPrimitive(a,exponential,Op.builtin,Builtin.expR)) return false;
    if (!bilateral) {
        rate = height;
        return r.linear(exponential.a,m,slope) && m.zero && slope == -rate;
    }
    rate = height*Rational(2);
    Rational scale;
    BoundNode abs;
    if (!split(node(exponential.a),scale,abs) || scale != -rate || !rankPrimitive(a,abs,Op.abs) ||
        !r.linear(abs.a,m,slope) || slope != Rational(1)) return false;
    m = -m;
    return true;
}

/// Peel the neutral success/error mixture around a marked, normalized
/// draw. The matching Lean report must discharge each wrapper.
package BoundNode markedSample(Reader r, uint id) {
    BoundNode node(uint i) { return r.node(i); }
    bool constant(uint i, Rational q) {
        Rational c;
        return r.constant(i,c) && q == c;
    }
    // A sample of a normalized inferred distribution can retain explicit
    // success/failure weights. Never drop an arbitrary zero-scaled term:
    // its argument might be undefined.
    auto draw = node(id);
    if (draw.op == BoundOp.distributionAdd) {
        auto fail = node(draw.b);
        if (fail.op != BoundOp.distributionScale || !constant(fail.a,Rational(0)) ||
            node(fail.b).op != BoundOp.distributionDirac ||
            node(node(fail.b).a).op != BoundOp.distributionZero) return BoundNode.init;
        draw = node(draw.a);
    }
    while (draw.op == BoundOp.distributionScale && constant(draw.a,Rational(1)))
        draw = node(draw.b);
    return draw;
}

/// The rank of a draw in its own continuous distribution is uniform.
/// Match both the source density and its normalized primitive. The one-sided and two-sided
/// exponential families and the Gaussian case share the change of variables and mass obligations.
package auto continuousRank(Arena a, FunctionResult result, bool markers) {
    import qsym.report : Report;
    import qsym.collected : outcomeType;
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted ||
        !b.integrateContinuous() || outcomeType(result,markers) != b.scalarType(Sort.real_))
        return Report.init;
    auto d = result.reduction.output;
    if (b.context(d) != b.empty()) return Report.init;
    auto r = Reader(a,b);
    BoundNode node(uint i) { return r.node(i); }
    bool constant(uint i, Rational q) {
        Rational c;
        return r.constant(i,c) && q == c;
    }
    bool primitive(BoundNode n, Op op, Builtin code = Builtin.invalid) {
        return rankPrimitive(a,n,op,code);
    }
    auto draw = markers ? markedSample(r,d.id) : node(d.id);
    if (draw.op != BoundOp.distributionBind || node(draw.b).op != BoundOp.lambda)
        return Report.init;
    auto point = node(node(draw.b).a);
    if (markers && point.op == BoundOp.distributionDirac) point = node(point.a);
    if (point.op != BoundOp.distributionDirac) return Report.init;
    auto source = node(draw.a);
    auto half = Rational(1)/Rational(2);
    bool gaussianRank(uint id, Gaussian g, out bool upper) {
        auto image = node(id);
        if (!primitive(image,Op.mul)) return false;
        auto error = constant(image.a,half) ? node(image.b) : node(image.a);
        if (!(constant(image.a,half) || constant(image.b,half)) ||
            !primitive(error,Op.builtin,Builtin.erfcR)) return false;
        // Factor off any square-root monomials before comparing the affine
        // phase to -(x-m)/√(2v). The check is exact even if √(2v) is irrational.
        Rational factor = Rational(1), offset, slope;
        int pi;
        uint arg = error.a, budget = 32;
        while (!r.linear(arg,offset,slope)) {
            auto n = node(arg);
            if (!primitive(n,Op.mul)) return false;
            auto c = node(n.a);
            arg = n.b;
            if (c.op != BoundOp.scalar) { c = node(n.b); arg = n.a; }
            Rational q;
            int k;
            if (c.op != BoundOp.scalar || !square(a,c.data,q,k,budget)) return false;
            factor = factor*q;
            pi += k;
        }
        upper = slope > Rational(0);
        return !pi && offset == -slope*g.mean &&
            factor*slope*slope*g.variance == half;
    }
    // Compare linear combinations of 1, exp(a·(x-m)), exp(-a·(x-m))
    // on either side of m and at m itself. At the seam both exponentials
    // equal one. Every mask must be constant on the chosen cell.
    bool exponentialRank(uint id, Rational m, Rational rate, bool bilateral, out bool upper) {
        struct Terms { Rational base, up, down; }
        uint budget = 192;
        bool read(uint i, int side, out Terms terms) {
            if (!budget) return false;
            --budget;
            if (r.constant(i,terms.base)) return true;
            auto n = node(i);
            if (primitive(n,Op.builtin,Builtin.castQR) || primitive(n,Op.builtin,Builtin.castZQ) ||
                primitive(n,Op.builtin,Builtin.castNZ)) return read(n.a,side,terms);
            if (primitive(n,Op.mask)) {
                auto test = node(n.a);
                bool strict = primitive(test,Op.lt);
                if (!strict && !primitive(test,Op.le)) return false;
                auto direction = side;
                if (r.local(test.b) && constant(test.a,m)) direction = -side;
                else if (!r.local(test.a) || !constant(test.b,m)) return false;
                if (!read(n.b,side,terms)) return false;
                if (direction > 0 || (strict && side == 0)) terms = Terms.init;
                return true;
            }
            if (primitive(n,Op.builtin,Builtin.expR)) {
                Rational offset, slope;
                if (!r.linear(n.a,offset,slope) || offset != -m*slope) return false;
                if (slope == rate) terms.up = Rational(1);
                else if (slope == -rate) terms.down = Rational(1);
                else return false;
                return true;
            }
            Terms rhs;
            if (primitive(n,Op.add)) {
                if (!read(n.a,side,terms) || !read(n.b,side,rhs)) return false;
                terms = Terms(terms.base+rhs.base, terms.up+rhs.up, terms.down+rhs.down);
            } else {
                Rational c;
                if (!primitive(n,Op.mul)) return false;
                if (r.constant(n.a,c)) {
                    if (!read(n.b,side,rhs)) return false;
                } else if (!r.constant(n.b,c) || !read(n.a,side,rhs)) return false;
                terms = Terms(c*rhs.base, c*rhs.up, c*rhs.down);
            }
            return terms.base.words <= 128 && terms.up.words <= 128 && terms.down.words <= 128;
        }
        Terms l,t,h;
        auto left = bilateral ? half : Rational(0);
        if (!read(id,-1,l) || !read(id,0,t) || !read(id,1,h)) return false;
        upper = h.base.zero;
        auto sign = Rational(upper ? -1 : 1), offset = Rational(upper ? 1 : 0);
        return l.base == offset && l.up == sign*left && l.down.zero &&
            t.base+t.up+t.down == offset+sign*left &&
            h.base == offset+sign && h.up.zero && h.down == sign*(left-Rational(1));
    }
    string tactic;
    Gaussian g;
    Rational m, rate;
    bool bilateral, upper;
    string direction() { return upper ? "_side true " : " "; }
    if (weight(a,b,source,g) && gaussianRank(point.a,g,upper))
        tactic = "qsym_rank_gaussian" ~ direction() ~ "(" ~ g.mean.toString ~ ") (" ~ g.variance.toString ~ ")";
    else if (exponentialDensity(a,b,source,m,rate,bilateral) &&
        exponentialRank(point.a,m,rate,bilateral,upper))
        tactic = (bilateral ? "qsym_rank_laplace" ~ direction() ~ "(" ~ m.toString ~ ") " :
            "qsym_rank_exponential" ~ direction()) ~ "(" ~ rate.toString ~ ")";
    else return Report.init;
    auto law = Collected("[0≤@axis@∧@axis@≤1]·λ[@axis@]","ℝ",
        "Distribution.Convolution.law (Distribution.Uniform.pdf 0 1)","1",null,null,"0","1");
    return Report(law,markers ? "MarkedBoundedNormalized" : "BoundedNormalized",tactic,null,true);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    auto image(string density, string cdf) {
        FunctionSyntax syntax;
        auto law = "weightD(λ(t:ℝ)." ~ density ~ ",lebesgueD())";
        auto result = syntax.run(a,"bindD(" ~ law ~ ",λ(x:ℝ).δ(" ~ cdf ~ "))");
        return continuousRank(a,result,false);
    }
    enum normal = "exp(-(t-1)^2/4)/sqrt(4*π)";
    assert(image(normal,"erfc((1-x)/2)/2").law.literal.length);
    assert(image(normal,"erfc((x-1)/2)/2").law.literal.length);
    assert(!image(normal,"erfc((1-x)/3)/2").law.literal.length);
    assert(!image(normal,"erfc(-x/2)/2").law.literal.length);
    assert(!image(normal,"erfc((1-x)/2)").law.literal.length);
    assert(!image("exp(-(t-1)^2/4)","erfc((1-x)/2)/2").law.literal.length);
    enum exponential = "[0≤t]*(2*exp(-2*t))";
    assert(image(exponential,"[0≤x]*(1-exp(-2*x))").law.literal.length);
    assert(image(exponential,"[0≤x]*exp(-2*x)+[x<0]*1").law.literal.length);
    assert(!image(exponential,"[0≤x]*(1-exp(-x))").law.literal.length);
    assert(!image("2*exp(-2*t)","[0≤x]*(1-exp(-2*x))").law.literal.length);
    enum bilateral = "exp(-abs(t-3)/2)/4";
    enum lower = "[x<3]*exp((x-3)/2)/2";
    enum upper = "[3≤x]*(1-exp((3-x)/2)/2)";
    assert(image(bilateral,lower ~ "+" ~ upper).law.literal.length);
    assert(!image(bilateral,"[x≤3]*exp((x-3)/2)/2+" ~ upper).law.literal.length);
    assert(!image(bilateral,lower ~ "+[3≤x]*(1-exp(3-x)/2)").law.literal.length);
}
