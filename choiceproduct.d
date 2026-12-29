module qsym.choiceproduct;

import qsym.binding : Bindings, BoundOp, BoundNode, BoundTerm;
import qsym.collected : Collected, scalarCarrier;
import qsym.evaluation : Evaluation, Evaluated;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Number, Op, Rational, Sort;
import qsym.product : Marginal, productCarrier, renderProduct;
import qsym.productmean : describeMoments;
import qsym.realterm : RealForm, RealTerms, Closed, grouped, rationalForm;
import qsym.report : Report, ObservedTerms;
import qsym.types : TypeKind, TypeId;
import std.array : split;
import std.conv : text;

@safe:

/// A cheap prefilter for trying the compact observation. A source can
/// contain more binds than the reported joint, including inside a score.
/// Four binary choices reach the 16-point threshold of factoredProduct.
package bool mayFactor(Bindings b, BoundTerm root) {
    auto p = b.typePool, ty = p.view(b.type(root));
    if (ty.kind != TypeKind.distribution) return false;
    auto t = p.view(ty.fields[0]);
    if (t.kind == TypeKind.vector ? !t.dimension.constant || t.length < 4 :
        t.kind != TypeKind.tuple || t.fields.length < 4) return false;
    auto n = b.node(root);
    uint choices;
    // Look through an independent draw's deterministic postprocessing.
    // Whether it actually has finite support, and whether the fields use
    // independent draws, is checked separately on the reduced term.
    bool choice(uint id) {
        foreach (_; 0 .. 8) {
            auto x = b.node(b.at(id));
            if (x.op == BoundOp.distributionAdd) return true;
            if (x.op == BoundOp.distributionBind) id = x.a;
            else if (x.op == BoundOp.distributionScale) id = x.b;
            else return false;
        }
        return false;
    }
    // Follow the spine, including ordinary bindings of local values.
    foreach (_; 0 .. 128) {
        if (n.op == BoundOp.distributionScale) {
            n = b.node(b.at(n.b));
            continue;
        }
        if (n.op != BoundOp.distributionBind && n.op != BoundOp.apply) return false;
        bool bind = n.op == BoundOp.distributionBind;
        auto k = b.node(b.at(bind ? n.b : n.a));
        if (k.op != BoundOp.lambda) return false;
        if (bind && choice(n.a) && ++choices >= 4) return true;
        n = b.node(b.at(k.a));
    }
    return false;
}

package bool productAvailable(Arena a, Bindings b, BoundTerm t) {
    auto parser = Parser(a,b);
    return parser.read(t);
}

package Report choiceProduct(Arena a, FunctionResult r, string axis, bool normalize) {
    if (r.bindings is null || r.lowered || r.scalarOnly || r.exhausted) return Report.init;
    auto parser = Parser(a,r.bindings);
    return parser.read(r.reduction.output) ? parser.report(axis,normalize) : Report.init;
}

private enum ns = "Distribution.ChoiceProduct.";
private enum absent = size_t.max;

private struct Atom {
    string literal, proof;
    RealForm mass, moment;
    string momentProof;
}

private struct Draw {
    string name, carrier, score, base;
    Atom data;
    Marginal marginal;
    bool used;
}

/// Read a spine of finite sources in the empty variable environment.
/// Only the final tuple may mention those sources. Every draw is named
/// by at most one marginal, preventing a shared draw from being counted
/// twice. A bijection with the input order is unnecessary.
private struct Parser {
    Arena a;
    Bindings b;
    TypeId ty;
    Draw[] draws;
    size_t[] origins;
    Marginal[] axes;
    Rational[] means;
    string[] terminal;
    Evaluated point;
    RealForm evidence;
    string prefix, suffix, units, stats;
    uint budget = 2048;
    RealTerms* reals;

    BoundNode node(uint i) { return b.node(b.at(i)); }

    // A closed scalar and its real-valued projection.
    bool scalar(uint id, out Evaluated v, out RealForm score) {
        auto n = node(id);
        if (n.op != BoundOp.scalar) return false;
        auto t = a.at(n.data);
        Number q;
        if (a.view(t).op == Op.boolLit)
            score = rationalForm(Rational(a.view(t).value));
        else {
            if (!b.literalNumber(t,q) || !q.im.zero || q.words > 32) return false;
            auto s = a.sort(t);
            if (s == Sort.real_) score = rationalForm(q.re);
            else {
                auto tag = s == Sort.natural ? "nat" : s == Sort.integer ? "int" : s == Sort.rational ? "rat" : "";
                if (!tag.length) return false;
                score = RealForm.numeral("",text("(.",tag," (",q.re,"))"),q.re);
            }
        }
        v = Evaluation(a,b,reals).scalar(t);
        return v.known;
    }

    // Build the displayed finite source, its mass and one-coordinate
    // integral from the same tree, preserving scales and duplicate atoms.
    Atom finite(ref Draw draw, uint id, Rational weight, uint depth = 0) {
        if (!budget || depth > 64 || weight.words > 64) return Atom.init;
        --budget;
        auto n = node(id);
        if (n.op == BoundOp.distributionAdd) {
            auto x = finite(draw,n.a,weight,depth+1);
            auto y = finite(draw,n.b,weight,depth+1);
            if (!x.proof.length || !y.proof.length) return Atom.init;
            return Atom(text("(Distribution.addValue ",x.literal," ",y.literal,")"),
                text("(",ns,"add ",x.proof," ",y.proof,")"),
                RealTerms.added(x.mass,y.mass),RealTerms.added(x.moment,y.moment),
                text("(",ns,"Moment.add ",x.momentProof," ",y.momentProof,")"));
        }
        if (n.op != BoundOp.distributionDirac && n.op != BoundOp.distributionScale) return Atom.init;
        Evaluated x;
        RealForm score;
        if (!scalar(n.a,x,score)) return Atom.init;
        auto value = grouped(x.value);
        if (n.op == BoundOp.distributionScale) {
            if (!x.isReal || score.value < Rational(0)) return Atom.init;
            auto y = finite(draw,n.b,weight*score.value,depth+1);
            if (!y.proof.length) return Atom.init;
            return Atom(text("(Distribution.scaleValue (some ",value,") ",y.literal,")"),
                text("(",ns,"scale ",value," ",x.proof," ",y.proof,")"),
                RealTerms.multiplied(score,y.mass),RealTerms.multiplied(score,y.moment),
                text("(",ns,"Moment.scale ",value," ",y.momentProof,")"));
        }
        auto key = score.value.toString;
        if (key !in draw.marginal.weights) draw.marginal.values ~= key;
        draw.marginal.weights[key] = draw.marginal.weights.get(key,Rational(0)) + weight;
        auto typed = text("(",x.value," : ",draw.carrier,")");
        return Atom(text("(Distribution.diracValue (some ",typed,"))"),
            text("(",ns,"point ",typed," ",x.proof,")"),rationalForm(Rational(1)),score,
            text("(",ns,"Moment.atom (x := ",typed,") (f := ",draw.score,") ","(",draw.score," ",typed,") rfl)"));
    }

    bool read(BoundTerm root) {
        if (b is null || root == BoundTerm.init) return false;
        auto p = b.typePool;
        auto t = p.view(b.type(root));
        if (t.kind != TypeKind.distribution) return false;
        ty = t.fields[0];
        if (p.view(ty).kind != TypeKind.tuple && p.view(ty).kind != TypeKind.vector) return false;
        auto n = b.node(root);
        reals = new RealTerms;
        RealForm[] weights;
        string[string] known;
        while (n.op == BoundOp.distributionBind || n.op == BoundOp.distributionScale) {
            if (n.op == BoundOp.distributionScale) {
                Evaluated x;
                RealForm v;
                if (weights.length >= 32 || !scalar(n.a,x,v) || !x.isReal || v.value <= Rational(0)) return false;
                weights ~= v;
                prefix ~= text("(",ns,"likelihood ",grouped(x.value)," ",x.proof," ");
                suffix ~= ")";
                n = node(n.b);
                continue;
            }
            auto lambda = node(n.b);
            if (draws.length == 32 || lambda.op != BoundOp.lambda) return false;
            auto d = p.view(b.type(b.at(n.a)));
            if (d.kind != TypeKind.distribution) return false;
            Draw x;
            auto kind = p.view(d.fields[0]).kind;
            x.carrier = scalarCarrier(kind);
            if (!x.carrier.length) return false;
            x.score = text("(fun t : ",x.carrier," => ",kind == TypeKind.boolean ?
                           "if t then (1:ℝ) else 0" : "(t:ℝ)",")");
            x.name = text("t",draws.length);
            x.data = finite(x,n.a,Rational(1));
            if (!x.data.proof.length || !x.data.mass.value.one || x.data.moment.value.words > 64) return false;
            if (auto name = x.data.proof in known) x.base = *name;
            else {
                // Reuse the evaluation and the mass calculation for repeated
                // laws, both within the joint and across all projections.
                x.base = text("draw",known.length);
                known[x.data.proof] = x.base;
                units ~= text("let ",x.base," := ",ns,"Factor.unit ",x.data.proof," ",
                              reals.equal(x.data.mass,rationalForm(Rational(1))),";\n    ");
                stats ~= text("let ",x.base,"C := ",ns,"Factor.constantValue ",x.base,";\n    ",
                              "let ",x.base,"M := ",ns,"Moment.change ",x.data.momentProof," ",
                              reals.equal(x.data.moment,rationalForm(x.data.moment.value)),";\n    ");
            }
            prefix ~= text("(",ns,"sample ",x.base,"\n    (fun ",x.name," => ");
            suffix ~= "))";
            draws ~= x;
            n = node(lambda.a);
        }
        if (draws.length < 4 || n.op != BoundOp.distributionDirac) return false;
        evidence = rationalForm(Rational(1));
        foreach_reverse (w; weights) {
            evidence = RealTerms.multiplied(w,evidence);
            if (evidence.value.words > 64) return false;
        }
        auto tuple = node(n.a);
        while (tuple.op == BoundOp.pair || tuple.op == BoundOp.vectorCons) {
            if (axes.length == 64) return false;
            auto item = node(tuple.a);
            if (item.op == BoundOp.variable) {
                if (item.data >= draws.length) return false;
                auto i = draws.length-1-item.data;
                auto d = &draws[i];
                if (d.used) return false;
                d.used = true;
                origins ~= i;
                axes ~= d.marginal;
                means ~= d.data.moment.value;
                terminal ~= "rfl";
            } else {
                Evaluated x;
                RealForm score;
                if (!scalar(tuple.a,x,score)) return false;
                auto key = score.value.toString;
                axes ~= Marginal([key],[key:Rational(1)]);
                origins ~= absent;
                means ~= score.value;
                terminal ~= reals.equal(score,rationalForm(score.value));
            }
            tuple = node(tuple.b);
        }
        if (tuple.op != BoundOp.vectorNil || !axes.length) return false;
        auto eval = Evaluation(a,b,reals);
        eval.variable = (uint k) {
            if (k >= draws.length) return Evaluated.init;
            auto name = draws[$-1-k].name;
            return Evaluated(name,text("(rfl : some ",name," = some ",name,")"));
        };
        point = eval.term(n.a);
        return point.known;
    }

    string integral(size_t axis) {
        string proof = text("(",ns,"Moment.atom _ ",terminal[axis],")");
        foreach_reverse (i, d; draws) {
            auto h = i == origins[axis] ?
                text("select ",d.score," ",d.base,"M") : text("ignore ",d.base,"C");
            proof = text("(",ns,h," (fun ",d.name," => ",proof,"))");
        }
        return proof;
    }

    Report report(string axis, bool normalize) {
        auto carrier = productCarrier(a,b,ty);
        if (!carrier.length) return Report.init;
        auto names = axis.split(",");
        if (names.length != axes.length) return Report.init;
        auto scale = normalize ? Rational(1) : evidence.value;
        auto mass = rationalForm(evidence.value);
        auto positive = Closed.positive(mass.expression);
        if (!positive.length) return Report.init;
        string q = text("(Distribution.diracValue (some (",point.value," : ",carrier,")))");
        foreach_reverse (d; draws)
            q = text("(Distribution.bindValue ",d.data.literal," (some fun ",d.name," =>\n    ",q,"))");
        auto shown = normalize ? q : text("(Distribution.scaleValue (some ",mass.expression,") ",q,")");
        auto law = Collected(renderProduct(axes,names,scale),carrier,shown,evidence.value.toString,
                             null,null,"0",evidence.value.toString);
        law.latticePMF = renderProduct(axes,names,scale,true);
        describeMoments(law,b.typePool,ty,Rational(1)/scale,means);
        if (law.componentMeans.length != axes.length) return Report.init;
        auto r = Report(law,normalize ? "Normalized" : "TotalEq");
        r.lowerRay.display = renderProduct(axes,names,scale,false,true);
        auto t = new ObservedTerms;
        r.terms = t;
        t.claim = text(ns,"Read @answer@ ",q," ",mass.expression);
        t.evaluation = text("(",units,ns,"Read.change ",prefix,"(",ns,"terminal (",point.value," : ",
                            carrier,") ",point.proof,")",suffix," ",reals.equal(evidence,mass),")");
        enum h = "(evaluated γ ξ ρ)";
        t.law = text("(",ns,normalize ? "Read.normalized " : "Read.raw ",h,
                     normalize ? " " ~ positive : "",")");
        if (!normalize)
            t.failure = text("(Distribution.Reported.wholeMass (",ns,"Read.mass ",h,") (le_of_lt ",positive,"))");
        string meansProof = "(fun i => i.elim0)";
        foreach_reverse (i,m; means) {
            auto moment = integral(i);
            auto part = normalize ?
                text("(",ns,"Read.mean ",h," ",positive," ",moment,")") :
                text("(",ns,"Read.rawMoment ",h," (v := ",rationalForm(m).expression,") ",moment," ",
                     reals.equal(RealTerms.multiplied(mass,rationalForm(m)),rationalForm(m*scale)),")");
            meansProof = text("(Fin.cases ",part,"\n      ",meansProof,")");
        }
        t.mean = text("(",units,stats,meansProof,")");
        return r;
    }
}
