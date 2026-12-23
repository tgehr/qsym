module qsym.mixedsection;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, weight;
import qsym.ir : Arena, Builtin, Op, Rational, Session, Sort, Term;
import qsym.orbit : Reader;
import qsym.report : Report;
import qsym.simplify : simplify;
import qsym.spec : Parameter;
import qsym.text : Syntax;
import qsym.uniformreport : Interval, interval;
import std.array : join;
import std.conv : text;

@safe:

private enum ns = "Distribution.Mixed.Section.";

/// An affine face in (uniform, Gaussian) coordinates, with the designated
/// half-plane on the negative side. Keep strictness through complementation.
private struct Linear {
    Rational x, y, k;

    void negate() { x = -x; y = -y; k = -k; }

    string at(string u, string v) const {
        return text("(",x,")*",u," + (",y,")*",v," + (",k,")");
    }

    bool small() const { return x.words <= 32 && y.words <= 32 && k.words <= 32; }
}

private struct Face {
    Linear f;
    bool closed;

    string op() const { return closed ? " ≤ " : " < "; }
    void complement() { closed = !closed; f.negate(); }
}

private struct Edge {
    Term value;
    string lean;
}

private struct Sections {
    Reader r;
    Interval box;
    Gaussian normal;
    bool reversed;
    Arena a;
    Term z;
    uint budget = 63;
    string[] steps, terms;

    bool linear(uint id, out Linear result) {
        Reader.AffineForm!0 p;
        if (!r.affine(id,2,p)) return false;
        result = Linear(p.slope[reversed ? 0 : 1],p.slope[reversed ? 1 : 0],p.offset);
        return result.small;
    }

    bool face(uint id, out Face g) {
        auto n = r.node(id);
        bool neg;
        while (n.op == BoundOp.primitive && r.a.view(r.a.at(n.data)).op == Op.not_) {
            if (!budget) return false;
            --budget;
            n = r.node(n.a);
            neg = !neg;
        }
        if (n.op != BoundOp.primitive) return false;
        auto op = r.a.view(r.a.at(n.data)).op;
        if (op != Op.lt && op != Op.le) return false;
        Linear b;
        if (!linear(n.a,g.f) || !linear(n.b,b)) return false;
        g.f.x = g.f.x-b.x;
        g.f.y = g.f.y-b.y;
        g.f.k = g.f.k-b.k;
        g.closed = op == Op.le;
        if (neg) g.complement();
        return g.f.small;
    }

    /// Substitute y=(z-c*x-h)/e. Each face either clips one endpoint
    /// or keeps/removes the entire section as a function of z.
    bool clip(Face g, Linear map, ref Edge lo, ref Edge hi, ref string proof) {
        auto v = g.f.y/map.y;
        auto u = g.f.x-v*map.x;
        auto w = g.f.k-v*map.k;
        if (u.words > 96 || v.words > 96 || w.words > 96) return false;
        if (u.zero) {
            auto pred = text("(",v,")*z + (",w,")",g.op,"0");
            auto t = a.add(a.mul(a.real_(v),z),a.real_(w));
            auto test = g.closed ? a.le(t,a.real_(0)) : a.lt(t,a.real_(0));
            hi = Edge(a.add(lo.value,a.mask(test,a.sub(hi.value,lo.value))),
                text("(if ",pred," then ",hi.lean," else ",lo.lean,")"));
            proof = text("(",ns,"unchanged ",proof," (",pred,") (by qsym_section_cut))");
            return true;
        }
        auto s = -v/u, t = -w/u;
        if (s.words > 96 || t.words > 96) return false;
        auto term = a.add(a.mul(a.real_(s),z),a.real_(t));
        auto lean = text("((",s,")*z + (",t,"))");
        auto cut = Edge(a.call(Builtin.minR,[hi.value,a.call(Builtin.maxR,[lo.value,term])]),
            text("(min ",hi.lean," (max ",lo.lean," ",lean,"))"));
        auto below = u > Rational(0);
        if (below) hi = cut; else lo = cut;
        proof = text("(",ns,below ? "upper " : "lower ",lean," ",proof," (by qsym_section_cut))");
        return true;
    }

    string display(Linear map, Edge lo, Edge hi) {
        auto m = map.y*normal.mean+map.k;
        auto w = a.real_(Rational(2)*map.y*map.y*normal.variance);
        Term pdf;
        if (map.x.zero) {
            auto bell = a.call(Builtin.expR,[a.div(a.neg(a.pow(a.sub(z,a.real_(m)),2)),w)]);
            auto root = a.call(Builtin.sqrtR,[a.mul(w,a.call(Builtin.pi,[]))]);
            pdf = a.div(a.mul(a.sub(hi.value,lo.value),bell),a.mul(a.real_(box.width),root));
        } else {
            auto root = a.call(Builtin.sqrtR,[w]);
            auto scale = (Rational(2)*box.width*map.x).inverse;
            Term primitive(Edge edge, Rational c) {
                auto x = a.add(a.mul(a.real_(map.x),edge.value),a.sub(a.real_(m),z));
                return a.mul(a.real_(c),a.call(Builtin.erfR,[a.div(x,root)]));
            }
            pdf = a.add(primitive(hi,scale),primitive(lo,-scale));
        }
        auto simple = simplify(a,pdf);
        if (simple.exhausted) return null;
        auto syntax = Syntax([Parameter("@axis@",Sort.real_)]);
        return "(" ~ syntax.format(a,simple.output) ~ ")·λ[@axis@]";
    }

    string visit(uint id, Face[] path, bool point = false) {
        if (!budget || path.length > 8) return null;
        --budget;
        auto n = r.node(id);
        if (!point && n.op == BoundOp.distributionDirac) return visit(n.a,path,true);
        if (n.op == BoundOp.conditional) {
            Face g;
            if (!face(n.a,g)) return null;
            // Canonical orientation keeps complementary spellings in the same order.
            bool swap = (g.f.x.zero ? g.f.y : g.f.x) > Rational(0);
            if (swap) g.complement();
            steps ~= text("apply Distribution.Plane.divide {w | ",g.f.at("w.1","w.2"),g.op,"0} (by qsym_section_measurable)");
            auto yes = visit(swap ? n.c : n.b,path ~ g,point);
            if (!yes.length) return null;
            g.complement();
            auto no = visit(swap ? n.b : n.c,path ~ g,point);
            if (!no.length) return null;
            return text("(.add ",yes," ",no,")");
        }
        Linear map;
        if (!point || !linear(id,map) || map.y.zero) return null;
        auto lo = Edge(a.real_(box.lo),text("(",box.lo,")"));
        auto hi = Edge(a.real_(box.hi),text("(",box.hi,")"));
        string proof = text("(",ns,"whole (by norm_num))");
        foreach (g; path) if (!clip(g,map,lo,hi,proof)) return null;
        auto density = display(map,lo,hi);
        if (!density.length) return null;
        terms ~= density;
        steps ~= text("apply ",ns,"image (",map.x,") (",map.y,") (",map.k,
            ") (by norm_num) (by norm_num) (by qsym_section_measurable)");
        steps ~= "· intro z; exact " ~ proof;
        steps ~= "· qsym_section_point";
        return text("(.density (fun z => some (",ns,"slice",box.arguments," (",map.x,") ((",
            map.y,")*(",normal.mean,")+(",map.k,")) ((",map.y,")^2*(",normal.variance,
            ")) (fun z => ",lo.lean,") (fun z => ",hi.lean,") z)) some)");
    }
}

package Report mixedSection(Arena a, FunctionResult result, bool normalize) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted ||
        !b.integrateContinuous() || outcomeType(result,false) != b.scalarType(Sort.real_))
        return Report.init;
    auto p = Sections(Reader(a,b));
    auto d = p.r.node(result.reduction.output.id);
    if (d.op != BoundOp.distributionBind || p.r.node(d.b).op != BoundOp.lambda) return Report.init;
    auto h = p.r.node(p.r.node(d.b).a);
    if (h.op != BoundOp.distributionBind || p.r.node(h.b).op != BoundOp.lambda) return Report.init;
    p.reversed = !interval(a,b,d.a,p.box);
    if (p.reversed && !interval(a,b,h.a,p.box) ||
        !weight(a,b,p.r.node(p.reversed ? d.a : h.a),p.normal)) return Report.init;
    auto session = Session.open();
    p.a = session.arena;
    p.z = p.a.variable(Sort.real_,0);
    p.steps ~= text("qsym_section",p.box.arguments," (",p.normal.mean,") (",p.normal.variance,")");
    auto proof = p.visit(p.r.node(h.b).a,null);
    if (!proof.length) return Report.init;
    auto law = Collected(p.terms.join("+"),"ℝ","some "~proof,"1",null,null,"0","1");
    return Report(law,normalize ? "BoundedNormalized" : "BoundedEq",p.steps.join("\n  "),null,true);
}
