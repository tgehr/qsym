module qsym.bernstein;

import qsym.binding : Bindings, BoundOp;
import qsym.ir : Arena, Builtin, Op, Rational;
import qsym.orbit : Reader;

@safe:

private enum Band { below, unit, above }

private struct Chart {
    Reader reader;
    Band band;
    uint fuel = 2048;

    // On the positive half-line every positive power preserves both
    // comparisons with 0 and 1. Do not evaluate it at negative inputs.
    bool power(uint id, out Rational p) {
        if (reader.local(id)) { p = Rational(1); return true; }
        auto n = reader.node(id);
        if (band == Band.below || n.op != BoundOp.primitive || n.a == uint.max || !reader.local(n.a)) return false;
        auto op = reader.a.view(reader.a.at(n.data));
        if (op.op != Op.builtin) return false;
        if (op.value == Builtin.sqrtR) p = Rational(1)/Rational(2);
        else if (op.value != Builtin.powerR || !reader.constant(n.b,p)) return false;
        return p > Rational(0) && p.words <= 32;
    }

    bool test(uint id, uint depth, out bool result) {
        if (!fuel || depth > 96) return false;
        --fuel;
        auto n = reader.node(id);
        if (n.op != BoundOp.primitive) return false;
        auto op = reader.a.view(reader.a.at(n.data)).op;
        if (op == Op.and_ || op == Op.or_) {
            bool left, right;
            if (!test(n.a,depth+1,left) || !test(n.b,depth+1,right)) return false;
            result = op == Op.and_ ? left && right : left || right;
            return true;
        }
        if (op != Op.le && op != Op.lt) return false;
        Rational p, c;
        if (power(n.a,p) && reader.constant(n.b,c)) {
            if (op == Op.le && c.one) result = band != Band.above;
            else if (op == Op.lt && c.zero) result = band == Band.below;
            else return false;
        } else if (reader.constant(n.a,c) && power(n.b,p)) {
            if (op == Op.le && c.zero) result = band != Band.below;
            else if (op == Op.lt && c.one) result = band == Band.above;
            else return false;
        } else return false;
        return true;
    }

    bool complement(uint id) {
        auto n = reader.node(id);
        if (n.op != BoundOp.primitive || reader.a.view(reader.a.at(n.data)).op != Op.add) return false;
        Rational u, v;
        foreach (swap; [false,true]) {
            if (!reader.constant(swap ? n.a : n.b,u) || !u.one) continue;
            auto m = reader.node(swap ? n.b : n.a);
            if (m.op != BoundOp.primitive || reader.a.view(reader.a.at(m.data)).op != Op.mul) continue;
            if ((reader.local(m.a) && reader.constant(m.b,v) ||
                 reader.local(m.b) && reader.constant(m.a,v)) && v == Rational(-1)) return true;
        }
        return false;
    }
}

// A row of the integrand is c x^r (1-x)^s, optionally multiplied by
// one component of an arbitrary score. Keep both bases factored.
private struct Row {
    uint point = uint.max;
    uint r, s;
    Rational c = Rational(1);
}

private struct Sum {
    Chart chart;
    uint work = 1024;

    bool terms(uint id, uint depth, out Row[] rows) {
        if (!chart.fuel || depth > 96) return false;
        --chart.fuel;
        auto reader = chart.reader;
        auto n = reader.node(id);
        Rational c;
        if (reader.constant(id,c)) {
            if (c.words > 32) return false;
            if (!c.zero) rows = [Row(uint.max,0,0,c)];
            return true;
        }
        if (n.op == BoundOp.variable) {
            rows = [n.data ? Row(n.data) : Row(uint.max,1)];
            return true;
        }
        if (n.op != BoundOp.primitive) return false;
        auto op = reader.a.view(reader.a.at(n.data));
        if (chart.complement(id)) { rows = [Row(uint.max,0,1)]; return true; }
        if (op.op == Op.pow && op.value >= 1 && op.value <= 32) {
            auto p = cast(uint)op.value;
            if (reader.local(n.a)) rows = [Row(uint.max,p)];
            else if (chart.complement(n.a)) rows = [Row(uint.max,0,p)];
            else return false;
            return true;
        }
        if (op.op == Op.builtin && (op.value == Builtin.castNZ || op.value == Builtin.castZQ ||
            op.value == Builtin.castQR)) return terms(n.a,depth+1,rows);
        if (op.op == Op.mask) {
            bool active;
            return chart.test(n.a,depth+1,active) && (!active || terms(n.b,depth+1,rows));
        }
        if (op.op != Op.mul && op.op != Op.add) return false;
        // Products are strict, including when one operand vanishes.
        Row[] left, right;
        if (!terms(n.a,depth+1,left) || !terms(n.b,depth+1,right)) return false;
        if (op.op == Op.add) {
            if (left.length + right.length > 128) return false;
            rows = left ~ right;
        } else foreach (x; left) foreach (y; right) {
            if (!work || rows.length >= 128 || x.point != uint.max && y.point != uint.max)
                return false;
            --work;
            auto row = Row(x.point != uint.max ? x.point : y.point,x.r+y.r,x.s+y.s,x.c*y.c);
            if (row.r > 32 || row.s > 32 || row.c.words > 32) return false;
            rows ~= row;
        }
        return true;
    }
}

/// Integrate a linear combination of tests on a unit interval in one
/// traversal per band. The Lean witness compares the original integrand
/// with the resulting polynomial at every point, including the endpoints.
package bool bernstein(Arena a, Bindings b, uint id, string[] arguments,
                       out Rational[] weights, out string witness) {
    import std.conv : text;
    import std.string : join;
    auto reader = Reader(a,b);
    auto m = reader.node(id);
    while (m.op == BoundOp.primitive && a.view(a.at(m.data)).op == Op.add) {
        Rational z;
        if (reader.constant(m.b,z) && z.zero) m = reader.node(m.a);
        else if (reader.constant(m.a,z) && z.zero) m = reader.node(m.b);
        else return false;
    }
    if (m.op != BoundOp.distributionMass) return false;
    auto w = reader.node(m.a);
    if (w.op != BoundOp.distributionWeight || reader.node(w.b).op != BoundOp.distributionLebesgue ||
        reader.node(w.a).op != BoundOp.lambda) return false;
    Row[] rows;
    foreach (band; [Band.below,Band.above,Band.unit]) {
        auto sum = Sum(Chart(reader,band));
        if (!sum.terms(reader.node(w.a).a,0,rows) || band != Band.unit && rows.length) return false;
    }
    if (!rows.length) return false;
    weights = new Rational[arguments.length];
    string[] terms;
    foreach (row; rows) {
        if (!row.point || row.point > arguments.length) return false;
        auto i = arguments.length-row.point;
        auto c = row.c / Rational(row.r+1);
        foreach (j; 1..row.s+1) c = c * Rational(j) / Rational(row.r+1+j);
        weights[i] = weights[i]+c;
        if (weights[i].words > 512) return false;
        auto v = arguments[i];
        if (!row.c.one) v = text("(",row.c.toString,") * ",v);
        terms ~= text("(",v,", ",row.r,", ",row.s,")");
    }
    foreach (weight; weights) if (weight < Rational(0)) return false;
    witness = "[" ~ terms.join(", ") ~ "]";
    return true;
}
