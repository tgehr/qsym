module qsym.affinekernel;

import qsym.binding : BoundOp;
import qsym.ir : Builtin, Op, Rational, Sort;
import qsym.orbit : Reader;
@safe:

private struct Line {
    Rational a, b;
    Rational at(Rational x) { return a*x+b; }
    Line plus(Line y) { return Line(a+y.a,b+y.b); }
    bool times(Line y, out Line z) {
        if (!a.zero && !y.a.zero) return false;
        z = Line(a*y.b+b*y.a,b*y.b);
        return z.small;
    }
    bool small() { return a.words + b.words <= 128; }
    bool zero() { return a.zero && b.zero; }
}

private struct Value {
    enum Kind { number, truth, law }
    Kind kind;
    Line number;
    bool truth;
    Atom[] atoms;
    bool literal;
    static Value flag(bool t) { return Value(Kind.truth,Line.init,t); }
    static Value scalar(Line x) { return Value(Kind.number,x); }
    static Value law(Atom[] items = null) { return Value(Kind.law,Line.init,false,items); }
}
private struct Atom {
    Line weight;
    Value payload;
}

// A finite kernel may branch, bind another finite law, discard paths or
// produce explicit error markers. Evaluate it over a *cell* of the source
// coordinate. Split at undecided tests, including a separate evaluation
// exactly at the boundary. Zero weights never justify skipping a binder.
private struct Cell {
    bool lower, upper;
    Rational lo, hi;
    bool point;
    Line success, failure;
    bool same(Line x, Line y) { return point ? x.at(lo) == y.at(lo) : x == y; }
}
private struct Cells {
    Reader r;
    uint fuel = 4096;
    bool split;
    Rational cut;
    Cell cell;
    Cell[] rows;
    Line image;
    bool hasImage;

    bool compare(Line x, Op op, out Value v) {
        auto s = x.b;
        if (cell.point) s = x.at(cell.lo);
        else if (!x.a.zero) {
            cut = -x.b/x.a;
            if (cell.lower && cut <= cell.lo) s = x.a;
            else if (cell.upper && cell.hi <= cut) s = -x.a;
            else { split = true; return false; }
        }
        v = Value.flag(op == Op.nonzero ? !s.zero : op == Op.lt ? s < Rational(0) : s <= Rational(0));
        return true;
    }

    bool eval(uint i, Value[] env, out Value v, uint depth = 0) {
        if (i == uint.max || !fuel || depth > 80) return false;
        --fuel;
        alias K = Value.Kind;
        auto n = r.node(i);
        Value x, y;
        bool arg(uint j, out Value e) { return eval(j,env,e,depth+1); }
        switch (n.op) {
        case BoundOp.variable:
            if (n.data >= env.length) return false;
            v = env[$-1-n.data];
            return true;
        case BoundOp.scalar:
            auto literal = r.a.view(r.a.at(n.data));
            if (literal.op == Op.boolLit) v = Value.flag(literal.value != 0);
            else if (literal.sort == Sort.complex || !r.constant(i,v.number.b)) return false;
            return true;
        case BoundOp.defined:
            if (!arg(n.a,x)) return false;
            v = Value.flag(true);
            return true;
        case BoundOp.holds:
            return arg(n.a,v) && v.kind == K.truth;
        case BoundOp.guard:
            return arg(n.a,x) && x.kind == K.truth && x.truth && arg(n.b,v);
        case BoundOp.conditional:
            return arg(n.a,x) && x.kind == K.truth && arg(x.truth ? n.b : n.c,v);
        case BoundOp.primitive:
            auto expr = r.a.view(r.a.at(n.data));
            auto op = expr.op;
            if (!arg(n.a,x)) return false;
            if (op == Op.mask) {
                if (x.kind != K.truth) return false;
                if (x.truth) return arg(n.b,v);
                v = Value.scalar(Line.init);
                return true;
            }
            if (op == Op.inv) {
                // Inverting a nonzero constant on this cell keeps the
                // result affine. Never divide by a vanishing mass.
                if (x.kind != K.number || !x.number.a.zero || x.number.b.zero) return false;
                v = Value.scalar(Line(Rational(0),x.number.b.inverse));
                return true;
            }
            if (op == Op.builtin) {
                auto code = cast(Builtin)expr.value;
                if (code < Builtin.castNZ || code > Builtin.castQR || x.kind != K.number) return false;
                v = x;
                return true;
            }
            if (op == Op.not_) { v = Value.flag(!x.truth); return x.kind == K.truth; }
            if (op == Op.nonzero) return x.kind == K.number && compare(x.number,op,v);
            if (op != Op.and_ && op != Op.or_ && op != Op.lt && op != Op.le && op != Op.add && op != Op.mul)
                return false;
            if (!arg(n.b,y)) return false;
            if (op == Op.and_ || op == Op.or_) {
                v = Value.flag(op == Op.and_ ? x.truth && y.truth : x.truth || y.truth);
                return x.kind == K.truth && y.kind == K.truth;
            }
            if (x.kind != K.number || y.kind != K.number) return false;
            if (op == Op.mul) return x.number.times(y.number,v.number);
            if (op == Op.add) { v = Value.scalar(x.number.plus(y.number)); return v.number.small; }
            return compare(Line(x.number.a-y.number.a,x.number.b-y.number.b),op,v);
        case BoundOp.distributionZero:
            v = Value.law();
            v.literal = true;
            return true;
        case BoundOp.distributionDirac:
            if (!arg(n.a,x)) return false;
            v = Value.law([Atom(Line(Rational(0),Rational(1)),x)]);
            v.literal = true;
            return true;
        case BoundOp.distributionMass:
            if (!arg(n.a,x) || x.kind != K.law) return false;
            foreach (a; x.atoms) v.number = v.number.plus(a.weight);
            return v.number.small;
        case BoundOp.distributionAdd:
            if (!arg(n.a,x) || !arg(n.b,y) || x.kind != K.law || y.kind != K.law) return false;
            if (x.atoms.length+y.atoms.length > 64) return false;
            v = Value.law(x.atoms ~ y.atoms);
            return true;
        case BoundOp.distributionWeight:
            // Reuse the finite support, evaluating each score at its
            // original (possibly distribution-valued) argument.
            if (r.node(n.a).op != BoundOp.lambda || !arg(n.b,x) || x.kind != K.law) return false;
            v = Value.law(x.atoms.dup);
            foreach (ref a; v.atoms) {
                Line w;
                if (!eval(r.node(n.a).a,env ~ a.payload,y,depth+1) ||
                    y.kind != K.number || !a.weight.times(y.number,w)) return false;
                a.weight = w;
            }
            return true;
        case BoundOp.distributionScale:
            if (!arg(n.a,x) || !arg(n.b,y) || x.kind != K.number || y.kind != K.law) return false;
            v = Value.law(y.atoms.dup);
            foreach (ref a; v.atoms) {
                Line w;
                if (!x.number.times(a.weight,w)) return false;
                a.weight = w;
            }
            return true;
        case BoundOp.distributionBind:
            if (!arg(n.a,x) || x.kind != K.law || r.node(n.b).op != BoundOp.lambda) return false;
            v = Value.law();
            foreach (a; x.atoms) {
                if (!eval(r.node(n.b).a,env ~ a.payload,y,depth+1) || y.kind != K.law ||
                    v.atoms.length+y.atoms.length > 64) return false;
                foreach (b; y.atoms) {
                    Line w;
                    if (!a.weight.times(b.weight,w)) return false;
                    v.atoms ~= Atom(w,b.payload);
                }
            }
            return true;
        default: return false;
        }
    }

    bool visit(uint id, Cell c, uint depth = 0) {
        if (depth > 12 || rows.length > 24) return false;
        cell = c;
        split = false;
        auto coord = Line(Rational(1));
        Value result;
        if (!eval(id,[Value.scalar(coord)],result)) {
            if (!split) return false;
            auto x = cut;
            return visit(id,Cell(c.lower,true,c.lo,x),depth+1) &&
                visit(id,Cell(true,true,x,x,true),depth+1) &&
                visit(id,Cell(true,c.upper,x,c.hi),depth+1);
        }
        alias K = Value.Kind;
        if (result.kind != K.law) return false;
        foreach (a; result.atoms) {
            if (a.payload.kind != K.law || !a.payload.literal) return false;
            auto d = a.payload.atoms;
            if (!d.length) c.failure = c.failure.plus(a.weight);
            else if (d.length == 1 && d[0].weight.a.zero && d[0].weight.b.one &&
                     d[0].payload.kind == K.number) {
                auto y = d[0].payload.number;
                if (hasImage && y != image) return false;
                image = y;
                hasImage = true;
                c.success = c.success.plus(a.weight);
            } else return false;
        }
        rows ~= c;
        return true;
    }
}

/// Classify the continuation of a real binder independently of the source
/// distribution. Use the common affine return as a coordinate. Between
/// lo and hi the success weight in that coordinate is slope*x + offset.
/// Below and above the band the only possible returns
/// are errors, with respective constant weights left and right. Other
/// paths were discarded. Distinguish strict endpoints for the proof.
package struct AffineBand {
    Rational lo, hi;
    private Line likelihood;
    Rational scale, shift;
    Rational slope() { return likelihood.a; }
    Rational offset() { return likelihood.b; }
    Rational at(Rational x) { return likelihood.at(x); }
    Rational left, right;
    bool closedLo, closedHi;
    bool read(Reader reader, uint body) {
        auto cells = Cells(reader);
        if (!cells.visit(body,Cell.init)) return false;
        auto rows = cells.rows;
        auto begin = rows.length, end = rows.length;
        foreach (i,c; rows) if (!c.point && !c.success.zero) {
            if (begin == rows.length) begin = i;
            end = i;
        }
        if (!begin || end+1 >= rows.length) return false;
        lo = rows[begin].lo; hi = rows[end].hi;
        likelihood = rows[begin].success;
        if (likelihood.at(lo) < Rational(0) || likelihood.at(hi) < Rational(0)) return false;
        left = rows[0].failure.b;
        right = rows[$-1].failure.b;
        if (left < Rational(0) || right < Rational(0)) return false;
        closedLo = rows[begin-1].same(rows[begin-1].success,likelihood);
        closedHi = rows[end+1].same(rows[end+1].success,likelihood);
        foreach (i,c; rows) {
            bool pass = i >= begin-closedLo && i <= end+closedHi;
            auto fail = i < begin-1 ? left : i > end+1 ? right : Rational(0);
            if (!c.same(c.success,pass ? likelihood : Line.init) ||
                !c.same(c.failure,Line(Rational(0),fail))) return false;
        }
        // Re-express the likelihood along y = scale*x+shift. A
        // decreasing image exchanges the two failure regions too.
        scale = cells.image.a;
        shift = cells.image.b;
        if (scale.zero || !cells.image.small) return false;
        lo = cells.image.at(lo);
        hi = cells.image.at(hi);
        likelihood.a = likelihood.a/scale;
        likelihood.b = likelihood.b-likelihood.a*shift;
        if (!likelihood.small || lo.words + hi.words > 256) return false;
        if (scale < Rational(0)) {
            import std.algorithm : swap;
            swap(lo,hi);
            swap(left,right);
            swap(closedLo,closedHi);
        }
        return true;
    }
}
