module qsym.powerweight;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.finite : scoreQuery;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational, Sort;
import qsym.orbit : Reader;
import qsym.report : Report;
import qsym.scoreprobe : ObservationProbe;
import std.conv : text;
import std.string : replace;

@safe:

/// Read the integrand of a reduced arbitrary test. A surviving term is
/// c x^r (1-x)^s, optionally times a single test at x^p. The exponents
/// are inferred separately, without inspecting the generating program.
private struct Term {
    enum Kind { zero, weight, score, failure }
    Kind kind;
    Rational r, p;
    Rational c = Rational(1);
    uint s;
}

package enum Band { below, unit, above }

package struct Chart {
    Reader reader;
    Band band;
    uint fuel = 2048;
    alias Kind = Term.Kind;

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

    bool read(uint id, uint depth, out Term t) {
        if (!fuel || depth > 96) return false;
        --fuel;
        auto n = reader.node(id);
        if (n.op == BoundOp.apply && reader.local(n.a,1)) {
            auto a = reader.node(n.b);
            if (a.op == BoundOp.distributionZero) t.kind = Kind.failure;
            else if (a.op == BoundOp.distributionDirac && power(a.a,t.p)) t.kind = Kind.score;
            else return false;
            return true;
        }
        Rational c;
        if (reader.constant(id,c)) {
            if (c > Rational(0)) { t.kind = Kind.weight; t.c = c; }
            return c >= Rational(0) && c.words <= 32;
        }
        if (power(id,t.r)) { t.kind = Kind.weight; return true; }
        if (n.op != BoundOp.primitive) return false;
        auto op = reader.a.view(reader.a.at(n.data));
        if (op.op == Op.pow && op.value >= 1 && op.value <= 32) {
            if (reader.local(n.a)) t.r = Rational(op.value);
            else if (complement(n.a)) t.s = cast(uint)op.value;
            else return false;
            t.kind = Kind.weight;
            return true;
        }
        if (complement(id)) { t.kind = Kind.weight; t.s = 1; return true; }
        if (op.op == Op.builtin && (op.value == Builtin.castNZ || op.value == Builtin.castZQ ||
                op.value == Builtin.castQR)) return read(n.a,depth+1,t);
        if (op.op == Op.mask) {
            bool active;
            return test(n.a,depth+1,active) && (!active || read(n.b,depth+1,t));
        }
        if (op.op != Op.mul && op.op != Op.add) return false;
        // Products are strict. Even a zero density cannot justify
        // ignoring an undefined factor outside the unit interval.
        Term a, b;
        if (!read(n.a,depth+1,a) || !read(n.b,depth+1,b)) return false;
        if (op.op == Op.add) {
            if (a.kind != Kind.zero && b.kind != Kind.zero) return false;
            t = a.kind == Kind.zero ? b : a;
        } else if (a.kind != Kind.zero && b.kind != Kind.zero) {
            if (a.kind != Kind.weight && b.kind != Kind.weight) return false;
            t = a.kind == Kind.weight ? b : a;
            t.r = a.r+b.r;
            t.s = a.s+b.s;
            t.c = a.c*b.c;
            if (t.r.words > 32 || t.c.words > 32 || t.s > 32) return false;
        }
        return true;
    }
}

// Endpoint atoms introduced while splitting a density can have coefficient
// zero. Discard them only for tests known total at the displayed points.
private bool endpoint(Reader reader, uint id) {
    bool zero;
    foreach (_; 0..16) {
        auto n = reader.node(id);
        Rational t;
        if (n.op == BoundOp.apply && reader.local(n.a)) {
            auto point = reader.node(n.b);
            return zero && point.op == BoundOp.distributionDirac && reader.constant(point.a,t);
        }
        if (n.op != BoundOp.primitive || reader.a.view(reader.a.at(n.data)).op != Op.mul)
            return false;
        if (reader.constant(n.a,t)) id = n.b;
        else if (reader.constant(n.b,t)) id = n.a;
        else return false;
        zero |= t.zero;
    }
    return false;
}

package Report powerWeight(Arena a, FunctionResult result, bool markers, bool normalize) {
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted ||
        !b.integrateContinuous() || outcomeType(result,markers) != b.scalarType(Sort.real_) ||
        b.context(result.reduction.output) != b.empty()) return Report.init;
    auto source = result.reduction.output;
    auto reader = Reader(a,b);
    bool flatInput;
    if (!markers) {
        // A successful projection tests the same outer law. Leave the
        // flattening bind in the certificate and probe its input.
        auto bind = b.node(source);
        // Flattening can distribute over added endpoint atoms. In that
        // case certify the original outer law before this distribution.
        if (bind.op == BoundOp.distributionAdd && result.reduction.input.id != uint.max) {
            flatInput = true;
            bind = b.node(result.reduction.input);
        }
        if (bind.op != BoundOp.distributionBind || reader.node(bind.b).op != BoundOp.lambda ||
            !reader.local(reader.node(bind.b).a) ||
            b.type(b.at(bind.a)) != b.typePool.distribution(b.type(source))) return Report.init;
        source = b.at(bind.a);
    }
    // Avoid a second, potentially expensive probe when there is no
    // nonlinear coordinate or likelihood to transport.
    bool[uint] seen;
    uint fuel = 1024;
    bool candidate(uint id, uint depth) {
        if (!fuel || depth > 96 || id in seen) return false;
        --fuel;
        seen[id] = true;
        auto n = reader.node(id);
        if (n.op == BoundOp.primitive) {
            auto op = a.view(a.at(n.data));
            if (op.op == Op.pow || op.op == Op.builtin && (op.value == Builtin.powerR || op.value == Builtin.sqrtR))
                return true;
        }
        foreach (child; [n.a,n.b,n.c])
            if (child != uint.max && candidate(child,depth+1)) return true;
        return false;
    }
    if (!candidate(source.id,0) || b.containsFixed(source.id)) return Report.init;
    auto trace = b.normalize(b.lambda(scoreQuery(b,source)),4096,true);
    if (trace.exhausted) return Report.init;
    auto fn = b.node(trace.output);
    if (fn.op != BoundOp.lambda) return Report.init;
    auto mass = reader.node(fn.a);
    bool endpoints;
    while (mass.op == BoundOp.primitive && a.view(a.at(mass.data)).op == Op.add) {
        endpoints = true;
        if (endpoint(reader,mass.b)) mass = reader.node(mass.a);
        else if (endpoint(reader,mass.a)) mass = reader.node(mass.b);
        else return Report.init;
    }
    if (mass.op != BoundOp.distributionMass) return Report.init;
    auto w = reader.node(mass.a);
    if (w.op != BoundOp.distributionWeight || reader.node(w.b).op != BoundOp.distributionLebesgue ||
        reader.node(w.a).op != BoundOp.lambda) return Report.init;
    auto body = reader.node(w.a).a;
    Term row;
    foreach (band; [Band.below,Band.above,Band.unit]) {
        auto chart = Chart(reader,band);
        if (!chart.read(body,0,row) ||
            row.kind != (band == Band.unit ? Term.Kind.score : Term.Kind.zero)) return Report.init;
    }
    auto p = row.p, r = row.r, one = Rational(1);
    auto z = row.c / (r+one);
    string value, formula, proof;
    string lower = "0≤";
    if (row.s || !row.c.one || endpoints) {
        if (!p.one || !r.small || r.integer < 0 || r.integer > 32) return Report.init;
        foreach (i; 1..row.s+1)
            z = z * Rational(i) / (r+one+Rational(i));
        string[] factors;
        if (!row.c.one) factors ~= row.c.toString;
        if (!r.zero) factors ~= "@axis@" ~ (r.one ? "" : "^" ~ r.toString);
        if (row.s) factors ~= "(-@axis@+1)" ~ (row.s == 1 ? "" : text("^",row.s));
        if (!factors.length) return Report.init;
        import std.array : join;
        value = factors.join("·");
        auto args = text(" (",row.c,") (",r,") (",row.s,")");
        formula = "polynomial" ~ args;
        proof = text("qsym_weighted_poly",args," (",z,") probeProof");
    } else {
        if (p.one && r.zero) return Report.init;
        auto k = (r+one)/p-one;
        if (k <= Rational(0)) lower = "0<";
        auto power = k.one ? "" : "^" ~ (k.integral ? k.toString : text("(",k,")"));
        auto factor = p.one ? "" : p.inverse.toString ~ "·";
        value = k.zero ? p.inverse.toString : text(factor,"@axis@",power);
        formula = text("density (",p,") (",k,")");
        proof = text("qsym_weighted_power (",p,") (",r,") (",k,") (",z,") probeProof");
    }
    auto scale = !normalize || z.one ? "" : z.inverse.toString ~ "·";
    auto pdf = text(scale,"([",lower,"@axis@∧@axis@≤1]·(",value,"))");
    auto literal = text("Distribution.Convolution.law (Distribution.PowerWeight.",formula,")");
    if (normalize) literal = text("Distribution.scaleValue (some ((",z," : ℝ)⁻¹)) (",literal,")");
    auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",literal,z.toString,null,null,"0",z.toString);
    law.density = pdf;
    auto report = Report(law,normalize ? "Normalized" : "TotalEq",proof,null,true);
    report.probe = new ObservationProbe(trace);
    report.probe.flatInput = flatInput;
    if (!normalize) report.successView = "Λ(t:ℝ). " ~ law.display.replace("@axis@","t");
    return report;
}
