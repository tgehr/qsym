/// Candidate clipping profiles for affine sections of a uniform and a
/// Gaussian. This pass proposes a readable expression only. The ordinary
/// cell proof checks it against the original program, including normalization.
module qsym.sectionprofile;

import qsym.binding : BoundOp;
import qsym.clipprofile : Profile;
import qsym.realdata : Data;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, weight;
import qsym.ir : Arena, Builtin, Op, Rational, Session, Sort, Term;
import qsym.orbit : Reader;
import qsym.simplify : simplify;
import qsym.spec : Parameter;
import qsym.text : Syntax;
import qsym.uniformreport : Interval, interval;
import std.array : join;

@safe:

/// An affine face in (uniform, Gaussian) coordinates, with the designated
/// half-plane on the negative side. Keep strictness through complementation.
private struct Linear {
    Rational x, y, k;

    void negate() { x = -x; y = -y; k = -k; }

    bool small() const { return x.words <= 32 && y.words <= 32 && k.words <= 32; }
}

private struct Face {
    Linear f;
    bool closed;

    void complement() { closed = !closed; f.negate(); }
}

private struct Edge {
    Term value;
    Data expression;
}

private struct Sections {
    Reader r;
    Interval box;
    Gaussian normal;
    bool reversed;
    Arena a;
    Term z;
    uint budget = 63;
    string[] terms;
    Profile profile;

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
    bool clip(Face g, Linear map, ref Edge lo, ref Edge hi) {
        auto v = g.f.y/map.y;
        auto u = g.f.x-v*map.x;
        auto w = g.f.k-v*map.k;
        if (u.words > 96 || v.words > 96 || w.words > 96) return false;
        if (u.zero) {
            auto t = a.add(a.mul(a.real_(v),z),a.real_(w));
            auto test = g.closed ? a.le(t,a.real_(0)) : a.lt(t,a.real_(0));
            hi = Edge(a.add(lo.value,a.mask(test,a.sub(hi.value,lo.value))),
                Data.of(".choose",Data.of(g.closed ? ".le" : ".lt",
                    Data.number(v).times(Data.atom(0)).plus(Data.number(w)),Data(".zero")),hi.expression,lo.expression));
            return true;
        }
        auto s = -v/u, t = -w/u;
        if (s.words > 96 || t.words > 96) return false;
        auto term = a.add(a.mul(a.real_(s),z),a.real_(t));
        auto cut = Edge(a.call(Builtin.minR,[hi.value,a.call(Builtin.maxR,[lo.value,term])]),
            Data.of(".upper",hi.expression,Data.of(".lower",lo.expression,
                Data.of(".plain",Data.number(s).times(Data.atom(0)).plus(Data.number(t))))));
        auto below = u > Rational(0);
        if (below) hi = cut; else lo = cut;
        return true;
    }

    string display(Linear map, Edge lo, Edge hi) {
        auto m = map.y*normal.mean+map.k;
        auto variance = Rational(2)*map.y*map.y*normal.variance;
        auto w = a.real_(variance);
        // The two primitive evaluations have the same integrand and
        // opposite weights. For a constant section use length times
        // the bell instead of introducing a division by its slope.
        auto edge = Data.atom(1), shifted = Data.atom(0).minus(Data.number(m));
        auto width = Data.number(variance);
        Data fn(string name, Data t) { return Data.of(".fn",Data(name),t); }
        Data body;
        if (map.x.zero) {
            auto square = Data.of(".pow",shifted,Data("2"));
            auto bell = fn(".exp",Data.number(-variance.inverse).times(square));
            auto root = fn(".sqrt",width.times(fn(".pi",Data(".zero"))));
            body = edge.times(bell).over(Data.number(box.width).times(root));
        } else {
            auto arg = Data.number(map.x).times(edge).minus(shifted).over(fn(".sqrt",width));
            body = Data.number((Rational(2)*box.width*map.x).inverse).times(fn(".erf",arg));
        }
        profile.add(body,hi.expression);
        profile.add(body.negated,lo.expression);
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

    bool visit(uint id, Face[] path, bool point = false) {
        if (!budget || path.length > 8) return false;
        --budget;
        auto n = r.node(id);
        if (!point && n.op == BoundOp.distributionDirac) return visit(n.a,path,true);
        if (n.op == BoundOp.conditional) {
            Face g;
            if (!face(n.a,g)) return false;
            // Canonical orientation keeps complementary spellings in the same order.
            bool swap = (g.f.x.zero ? g.f.y : g.f.x) > Rational(0);
            if (swap) g.complement();
            auto yes = visit(swap ? n.c : n.b,path ~ g,point);
            if (!yes) return false;
            g.complement();
            return visit(swap ? n.b : n.c,path ~ g,point);
        }
        Linear map;
        if (!point || !linear(id,map) || map.y.zero) return false;
        auto lo = Edge(a.real_(box.lo),Data.of(".plain",Data.number(box.lo)));
        auto hi = Edge(a.real_(box.hi),Data.of(".plain",Data.number(box.hi)));
        foreach (g; path) if (!clip(g,map,lo,hi)) return false;
        auto density = display(map,lo,hi);
        if (!density.length) return false;
        terms ~= density;
        return profile.fuel != 0;
    }
}

package Profile clippedSections(Arena a, FunctionResult result) {
    auto b = result.bindings;
    auto p = Sections(Reader(a,b));
    auto d = p.r.node(result.reduction.output.id);
    if (d.op != BoundOp.distributionBind || p.r.node(d.b).op != BoundOp.lambda) return Profile.init;
    auto h = p.r.node(p.r.node(d.b).a);
    if (h.op != BoundOp.distributionBind || p.r.node(h.b).op != BoundOp.lambda) return Profile.init;
    p.reversed = !interval(a,b,d.a,p.box);
    if (p.reversed && !interval(a,b,h.a,p.box) ||
        !weight(a,b,p.r.node(p.reversed ? d.a : h.a),p.normal)) return Profile.init;
    auto session = Session.open();
    p.a = session.arena;
    p.z = p.a.variable(Sort.real_,0);
    if (!p.visit(p.r.node(h.b).a,null) || p.terms.length < 2) return Profile.init;
    p.profile.display = p.terms.join("+");
    return p.profile;
}
