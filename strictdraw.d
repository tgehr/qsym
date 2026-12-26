module qsym.strictdraw;

import qsym.binding : BoundOp;
import qsym.ir : Op, Term, Rational;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.randomwalkchecked : Walk;
import qsym.realterm : RealForm, RealTerms, rationalForm;

@safe:

// Operations may already have been folded into the scalar arena. Keep a
// reference to the original operands, since the evidence must describe the
// actual evaluation, including every partial inverse and domain check.
private struct Part {
    uint id = uint.max;
    bool scalar;
    bool known() const { return id != uint.max; }
}

private struct Reading {
    Walk w;
    alias w this;
    OpenEvaluation e;
    RealForm lo, hi, width, reverse;
    enum ns = "Distribution.Parametric.";

    Part at(uint id) {
        if (id == absent) return Part.init;
        auto n = node(id);
        return n.op == BoundOp.scalar ? Part(n.data,true) : Part(id);
    }
    bool isOp(Part p, Op op) {
        return p.known && (p.scalar ? a.view(a.at(p.id)).op == op : primitive(p.id,op));
    }
    Part arg(Part p, bool second = false) {
        if (!p.known) return Part.init;
        if (p.scalar) {
            auto v = a.view(a.at(p.id));
            return Part(second ? v.b : v.a,true);
        }
        auto n = node(p.id);
        return at(second ? n.b : n.a);
    }
    OpenValue evaluate(Part p) {
        if (!p.known) return OpenValue.init;
        auto x = p.scalar ? e.scalar(a.at(p.id)) : e.term(p.id);
        return x.kind == OpenValue.Kind.real_ && x.plain ? x : OpenValue.init;
    }
    string value(Part p, RealForm goal) {
        auto x = evaluate(p);
        if (!x.known || !x.form.poly.known || !goal.poly.known ||
            x.form.poly.parts != goal.poly.parts) return null;
        return e.shown(x,goal);
    }
    // Establish a Boolean disjunction from a true suffix. Even an
    // irrelevant prefix must be defined, since evaluation is left to right.
    string positive(Part p, uint depth = 0) {
        if (depth > 32) return null;
        if (isOp(p,Op.nonzero)) {
            auto h = value(arg(p),width);
            if (h.length) return "(" ~ ns ~ "widthNZ h " ~ h ~ ")";
            h = value(arg(p),reverse);
            if (h.length) return "(" ~ ns ~ "widthNZRev h " ~ h ~ ")";
        }
        if (isOp(p,Op.lt)) {
            auto l = value(arg(p),lo), u = value(arg(p,true),hi);
            if (l.length && u.length) return "(" ~ ns ~ "strictHolds h " ~ l ~ " " ~ u ~ ")";
        }
        if (isOp(p,Op.or_)) {
            auto q = arg(p), h = positive(arg(p,true),depth+1);
            if (!h.length) return null;
            if (isOp(q,Op.nonzero)) {
                auto x = evaluate(arg(q));
                if (x.known) return "(" ~ ns ~ "orNZ " ~ x.proof ~ " " ~ h ~ ")";
            }
            if (isOp(q,Op.lt)) {
                auto x = evaluate(arg(q)), y = evaluate(arg(q,true));
                if (x.known && y.known)
                    return "(" ~ ns ~ "orLT " ~ x.proof ~ " " ~ y.proof ~ " " ~ h ~ ")";
            }
        }
        return null;
    }
    string reciprocal(Part p) {
        if (isOp(p,Op.inv)) {
            auto h = value(arg(p),width);
            if (h.length) return "(" ~ ns ~ "strictInv h " ~ h ~ ")";
        }
        if (isOp(p,Op.mul) && isOp(arg(p,true),Op.inv)) {
            auto c = value(arg(p),rationalForm(Rational(-1)));
            auto y = value(arg(arg(p,true)),reverse);
            if (c.length && y.length) return "(" ~ ns ~ "strictNegInv h " ~ c ~ " " ~ y ~ ")";
        }
        return null;
    }
    // Peel the support once. The endpoints must be scalar terms in the
    // external environment. Neither may read the coordinate being sampled.
    struct Interval { Part left, right, height, guard; }
    bool interval(uint id, out Interval box) {
        auto d = node(id);
        if (d.op != BoundOp.distributionWeight || node(d.b).op != BoundOp.distributionLebesgue)
            return false;
        auto body = inside(d.a,BoundOp.lambda);
        if (node(body).op == BoundOp.guard) {
            box.guard = at(node(body).a);
            if (!box.guard.known) return false;
            body = node(body).b;
        }
        if (!primitive(body,Op.mask)) return false;
        auto mask = node(body);
        if (!primitive(mask.a,Op.and_)) return false;
        auto bounds = node(mask.a);
        if (!primitive(bounds.a,Op.le) || !primitive(bounds.b,Op.le)) return false;
        auto l = node(bounds.a), r = node(bounds.b);
        if (!variable(l.b,0) || !variable(r.a,0)) return false;
        box.left = at(l.a);
        box.right = at(r.b);
        box.height = at(mask.b);
        return box.left.scalar && box.right.scalar;
    }
    string density(Interval box, string hl, string hr) {
        e.variables ~= e.realVariable("x");
        auto guard = box.guard.known ? positive(box.guard) : null;
        if (box.guard.known && !guard.length) return null;
        auto hk = reciprocal(box.height);
        if (!hk.length) return null;
        auto result = "(" ~ ns ~ "strictPdf x " ~ hl ~ " " ~ hr ~ " " ~ hk ~ ")";
        return guard.length ? "(" ~ ns ~ "strictGuard " ~ guard ~ " " ~ result ~ ")" : result;
    }
}

package struct StrictDraw {
    Term lower, upper;
    string proof, lo, hi;
}

/// Recover the endpoints from the interval itself. Moving the same summand across the inequality, or exchanging
/// the two branches, should not affect the law. The equality branch may
/// be any measure, because the width test makes it unreachable.
package StrictDraw strictDraw(Walk w, uint root) {
    auto c = w.node(root);
    if (c.op != BoundOp.conditional) return StrictDraw.init;
    auto flip = w.failure(c.b);
    if (!flip && !w.failure(c.c)) return StrictDraw.init;
    auto b = w.node(flip ? c.c : c.b);
    if (b.op != BoundOp.distributionBind ||
        !w.variable(w.success(w.inside(b.b,BoundOp.lambda)),0)) return StrictDraw.init;
    auto s = w.node(b.a);
    if (s.op != BoundOp.conditional) return StrictDraw.init;

    auto r = Reading(w,OpenEvaluation(w.a,w.b,new RealTerms,null));
    auto t = r.at(c.a);
    if (!r.isOp(t,flip ? Op.le : Op.lt) || !r.isOp(r.at(s.a),Op.not_)) return StrictDraw.init;
    Reading.Interval box;
    if (!r.interval(s.c,box)) return StrictDraw.init;
    auto lo = r.evaluate(box.left), hi = r.evaluate(box.right);
    if (!lo.known || !hi.known || !lo.form.poly.known || !hi.form.poly.known)
        return StrictDraw.init;
    r.lo = lo.form;
    r.hi = hi.form;
    r.width = RealTerms.subtracted(r.hi,r.lo);
    r.reverse = RealTerms.subtracted(r.lo,r.hi);
    auto x = r.evaluate(r.arg(t)), y = r.evaluate(r.arg(t,true));
    if (!x.known || !y.known) return StrictDraw.init;
    auto delta = flip ? RealTerms.subtracted(x.form,y.form) : RealTerms.subtracted(y.form,x.form);
    if (!delta.poly.known || !r.width.poly.known || delta.poly.parts != r.width.poly.parts)
        return StrictDraw.init;
    auto he = r.positive(r.arg(r.at(s.a)));
    if (!he.length) return StrictDraw.init;
    // Freeze the parameter-only proof before adding the draw to the environment.
    auto endpoints = " (" ~ r.lo.expression ~ ") (" ~ r.hi.expression ~ ")";
    auto test = r.ns ~ (flip ? "reverseLE" : "strictLT") ~ endpoints ~ " " ~ x.proof ~
        " " ~ y.proof ~ " " ~ r.e.reals.equal(delta,r.width);
    auto hw = r.density(box,lo.proof,hi.proof);
    if (!hw.length) return StrictDraw.init;
    auto lemma = flip ? "reverseUniform" : "strictUniform";
    auto proof = "(" ~ r.ns ~ lemma ~ endpoints ~ " (" ~ test ~ ")\n        (fun h => " ~
        r.ns ~ "strictNot " ~ he ~ ")\n        (fun h x => " ~ hw ~ "))";
    return StrictDraw(w.a.at(box.left.id),w.a.at(box.right.id),proof,r.lo.expression,r.hi.expression);
}
