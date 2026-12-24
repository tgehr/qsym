module qsym.cutproof;

import qsym.binding : Bindings, BoundOp, BoundTerm;
import qsym.evaluation : Evaluation;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.product : ProductPrinter;
import qsym.realterm : RealTerms, rationalForm;
import qsym.report : ObservedTerms;
import qsym.types : TypeKind;
import qsym.uniformreport : Interval;
import std.array : join;
import std.conv : text;

@safe:

package enum cutNames = "Distribution.Uniform.Cuts.";

/// A program that tests a real variable and returns a point, perhaps with a
/// rate, or nothing: its term of the type `Image`, and the proof that it is
/// this for every value of the variable. The coordinates of a discrete point
/// are truth values and integers, from which `pack` makes the point. With
/// `marks` every point stands under a second Dirac measure, and a failure has
/// none. With `partial` the points are data of the type `Option Piece`, also
/// without marks.
struct TestedDraw {
    string data, proof, pack;
    bool known() const { return proof.length != 0; }

    static TestedDraw read(Arena a, Bindings b, uint kernel, bool discrete, bool marks, bool partial = false) {
        auto k = b.node(b.at(kernel));
        if (k.op != BoundOp.lambda) return TestedDraw.init;
        auto e = OpenEvaluation(a,b,new RealTerms,["x"]);
        string pack;
        static struct Part { string data, proof; }
        // The coordinates of a point, with the way to write it from their numbers.
        Part whole(uint id) {
            auto n = b.node(b.at(id));
            Number q;
            if (n.op == BoundOp.scalar && b.literalNumber(a.at(n.data),q) && q.im.zero && q.re.integral)
                return Part("(.number (" ~ q.re.toString ~ "))",Evaluation(a,b,e.reals).term(id).proof);
            if (n.op != BoundOp.primitive) return Part.init;
            auto op = a.view(a.at(n.data));
            if (op.op != Op.builtin) return Part.init;
            switch (op.value) {
                case Builtin.addZ, Builtin.mulZ:
                    auto l = whole(n.a), r = l.proof.length ? whole(n.b) : l;
                    auto sum = op.value == Builtin.addZ;
                    return !r.proof.length ? r : Part((sum ? "(.add " : "(.mul ") ~ l.data ~ " " ~ r.data ~ ")",
                        "(Known.apply₂ Functions." ~ (sum ? "addZ " : "mulZ ") ~ l.proof ~ " " ~ r.proof ~ " True.intro)");
                case Builtin.floorR, Builtin.ceilR:
                    auto x = e.term(n.a);
                    auto floor = op.value == Builtin.floorR;
                    return x.kind != OpenValue.Kind.real_ || !x.plain ? Part.init : Part((floor ? "(.floor " : "(.ceil ") ~ x.form.term ~ ")",
                        "(Known.apply Functions." ~ (floor ? "floorR " : "ceilR ") ~ x.proof ~ " True.intro)");
                default: return Part.init;
            }
        }
        string[] digits;
        Part coordinates(uint id) {
            auto n = b.node(b.at(id));
            if (n.op == BoundOp.vectorNil) return Part("![]","Known.nil");
            if (n.op == BoundOp.pair || n.op == BoundOp.vectorCons) {
                auto l = coordinates(n.a), r = l.proof.length ? coordinates(n.b) : l;
                if (!r.proof.length) return r;
                if (n.op == BoundOp.pair) return Part("(" ~ l.data ~ ", " ~ r.data ~ ")","(Known.pair " ~ l.proof ~ " " ~ r.proof ~ ")");
                return Part("![" ~ l.data ~ (r.data == "![]" ? "" : ", ") ~ r.data["![".length .. $],"(Known.cons " ~ l.proof ~ " " ~ r.proof ~ ")");
            }
            Sort s;
            if (!b.typePool.scalarSort(b.type(b.at(id)),s)) return Part.init;
            auto place = text("(v ",digits.length,").");
            if (s == Sort.integer) {
                auto z = whole(id);
                digits ~= "(.whole " ~ z.data ~ ")";
                return Part(place ~ "2",z.proof);
            }
            auto p = s == Sort.boolean ? e.term(id) : OpenValue.init;
            digits ~= "(.bit " ~ p.data ~ ")";
            return Part(place ~ "1",p.kind == OpenValue.Kind.truth ? p.proof : null);
        }
        Part point(uint id) {
            auto n = b.node(b.at(id));
            if (n.op != BoundOp.distributionDirac) return Part.init;
            if (marks) {
                n = b.node(b.at(n.a));
                if (n.op == BoundOp.distributionZero) return Part("none","(Known.dirac (rfl : Distribution.zeroValue = some .zero))");
                if (n.op != BoundOp.distributionDirac) return Part.init;
            }
            Part x;
            if (discrete) {
                digits = null;
                x = coordinates(n.a);
                pack = x.data;
                x.data = "[" ~ digits.join(", ") ~ "]";
                if (marks) x.data = "(some " ~ x.data ~ ")";
            } else {
                auto v = e.term(n.a);
                if (v.kind != OpenValue.Kind.real_) return Part.init;
                x = Part(partial ? "(some " ~ v.piece ~ ")" : v.piece,v.proof);
            }
            if (!x.proof.length) return x;
            x.proof = "(Known.dirac " ~ x.proof ~ ")";
            if (marks) x.proof = "(Known.dirac " ~ x.proof ~ ")";
            return x;
        }
        uint budget = 256;
        Part image(uint id) {
            if (!budget) return Part.init;
            --budget;
            auto n = b.node(b.at(id));
            switch (n.op) {
                case BoundOp.distributionZero: return Part(".reject","rfl");
                case BoundOp.distributionDirac:
                    auto x = point(id);
                    return !x.proof.length ? x : Part("(.point " ~ x.data ~ ")",x.proof);
                case BoundOp.distributionScale:
                    auto r = e.term(n.a);
                    auto x = r.kind == OpenValue.Kind.real_ ? point(n.b) : Part.init;
                    return !x.proof.length ? x : Part("(.weighted " ~ r.piece ~ " " ~ x.data ~ ")",
                        "(congrArg₂ Distribution.scaleValue " ~ r.proof ~ " " ~ x.proof ~ ")");
                case BoundOp.conditional:
                    auto p = e.term(n.a);
                    if (p.kind != OpenValue.Kind.truth) return Part.init;
                    auto x = image(n.b), y = x.proof.length ? image(n.c) : x;
                    return !y.proof.length ? y : Part("(.choose " ~ p.data ~ " " ~ x.data ~ " " ~ y.data ~ ")",
                        "(Known.selected " ~ p.proof ~ " " ~ x.proof ~ " " ~ y.proof ~ ")");
                default: return Part.init;
            }
        }
        auto x = image(k.a);
        // The draw is the only number that the program reads.
        if (!x.proof.length || e.reals.atoms.length != 1) return TestedDraw.init;
        if (discrete) {
            auto type = b.typePool.view(b.typePool.view(b.type(b.at(kernel))).fields[1]).fields[0];
            if (marks) type = b.typePool.view(type).fields[0];
            auto carrier = ProductPrinter(a,b).carrier(type);
            if (!carrier.length || !pack.length) return TestedDraw.init;
            pack = "(fun v => (" ~ pack ~ " : " ~ carrier ~ "))";
        }
        return TestedDraw(x.data,"(fun x => " ~ x.proof ~ ")",pack);
    }
}

/// `∀ x, w x = some (pdf lo hi x)` for the weight of a uniform draw.
string drawWeight(Arena a, Bindings b, uint draw, Interval box) {
    return OpenEvaluation(a,b,new RealTerms,null).uniform(b.node(b.at(b.node(b.at(draw)).a)).a,box.lo,box.hi);
}

/// The terms on a marked sample hold also where it stands behind scales by one
/// and beside a failure of weight zero, as `markedSample` allows it.
void neutral(Arena a, Bindings b, uint id, ObservedTerms* terms) {
    enum ns = "Distribution.NullRows.", agree = "(" ~ ns ~ "Agree.";
    string visit(uint id) {
        auto n = b.node(b.at(id));
        auto weight = (uint id) => Evaluation(a,b,new RealTerms).term(id).proof;
        if (n.op == BoundOp.distributionAdd) return agree ~ "silent " ~ weight(b.node(b.at(n.b)).a) ~ " " ~ visit(n.a) ~ ")";
        if (n.op == BoundOp.distributionScale) return agree ~ "whole " ~ weight(n.a) ~ " " ~ visit(n.b) ~ ")";
        return agree ~ "exact " ~ terms.evaluation ~ ")";
    }
    terms.evaluation = visit(id);
    terms.claim = ns ~ "Agree " ~ ns ~ "markers @answer@ " ~ terms.value;
    terms.value = null;
    terms.law = "((evaluated γ ξ ρ).normalized " ~ terms.law ~ ")";
    if (terms.mean.length) terms.mean = "(" ~ ns ~ "mean (evaluated γ ξ ρ).successes " ~ terms.mean ~ ")";
}

/// Numbers in ascending order as a list of rational numbers.
string numbers(const Rational[] cuts) {
    string[] s;
    foreach (q; cuts) s ~= "(" ~ q.toString ~ ")";
    return "[" ~ s.join(", ") ~ "]";
}

/// The points of a finite image with their masses, one after the other, as a
/// program and as data. The proof says that the program evaluates to them.
struct FiniteImage {
    private Arena a;
    private Bindings b;
    private bool marks;
    private BoundTerm outcomes; // a term of the type of the points, or nothing
    private BoundTerm[] points;
    private Rational[] masses;
    string[] entries;

    this(Arena a, Bindings b, bool marks) { this.a = a; this.b = b; this.marks = marks; }

    void reject() { entries ~= "none"; }
    /// A point of a certain mass. With marks a failure has none.
    void add(Rational mass, BoundTerm point) { add(mass,point,point == BoundTerm.init ? null : readings(point)); }
    /// The same with the readings of its coordinates.
    void add(Rational mass, BoundTerm point, string[] values) {
        auto x = point == BoundTerm.init ? "none" : (marks ? "some " : "") ~ "[" ~ values.join(", ") ~ "]";
        entries ~= "some (" ~ rationalForm(mass).term ~ ", " ~ x ~ ")";
        points ~= point;
        masses ~= mass;
    }
    private string[] readings(BoundTerm t) {
        auto n = b.node(t);
        if (n.op == BoundOp.pair || n.op == BoundOp.vectorCons) return readings(b.at(n.a)) ~ readings(b.at(n.b));
        if (n.op != BoundOp.scalar) return null;
        auto v = a.view(a.at(n.data));
        if (v.op == Op.boolLit) return [v.value ? "(true, 0)" : "(false, 0)"];
        Number q;
        return b.literalNumber(a.at(n.data),q) ? ["(false, " ~ q.re.toString ~ ")"] : null;
    }

    private BoundTerm marked(BoundTerm point, BoundTerm zero) {
        auto ctx = b.empty();
        if (point == BoundTerm.init) return b.distribution(ctx,BoundOp.distributionDirac,[zero]);
        auto x = b.distribution(ctx,BoundOp.distributionDirac,[point]);
        return marks ? b.distribution(ctx,BoundOp.distributionDirac,[x]) : x;
    }
    /// The program, where the law has the type `type`.
    BoundTerm program(Type)(Type type) {
        auto ctx = b.empty(), outcome = b.typePool.view(type).fields[0];
        auto all = b.distribution(ctx,BoundOp.distributionZero,[],outcome);
        auto zero = marks ? b.distribution(ctx,BoundOp.distributionZero,[],b.typePool.view(outcome).fields[0]) : BoundTerm.init;
        foreach_reverse (i, p; points) all = b.distribution(ctx,BoundOp.distributionAdd,[b.distribution(ctx,BoundOp.distributionScale,
            [b.scalar(ctx,a.number(Number(masses[i]),Sort.real_)),marked(p,zero)]),all]);
        return all;
    }
    string proof() {
        auto e = Evaluation(a,b,new RealTerms);
        string value(BoundTerm t) {
            auto n = b.node(t);
            if (n.op == BoundOp.pair || n.op == BoundOp.vectorCons)
                return "(Known." ~ (n.op == BoundOp.pair ? "pair " : "cons ") ~ value(b.at(n.a)) ~ " " ~ value(b.at(n.b)) ~ ")";
            return e.term(t.id).proof;
        }
        string all = "rfl";
        foreach_reverse (i, p; points) {
            auto x = p == BoundTerm.init ? "(rfl : Distribution.zeroValue = some .zero)" : value(p);
            if (marks && p != BoundTerm.init) x = "(Known.dirac " ~ x ~ ")";
            auto mass = e.scalar(a.number(Number(masses[i]),Sort.real_));
            all = "(congrArg₂ Distribution.addValue (congrArg₂ Distribution.scaleValue " ~ mass.proof ~ " (congrArg Distribution.diracValue " ~ x ~ ")) " ~ all ~ ")";
        }
        return all;
    }
}
