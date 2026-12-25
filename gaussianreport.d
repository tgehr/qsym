module qsym.gaussianreport;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort;
import qsym.types : TypeKind;
import qsym.orbit : Reader;

@safe:

package struct Gaussian {
    Rational mean, variance;
}

/// Check a positive scalar monomial by its square q · π^k. This makes the
/// check independent of rationalization and extraction of square factors.
package bool square(Arena a, uint id, out Rational q, out int k, ref uint budget,
                    bool underRoot = false) {
    if (!budget) return false;
    --budget;
    auto t = a.at(id), n = a.view(t);
    if (n.sort != Sort.real_) return false;
    if (a.isNumber(t)) {
        auto x = a.number(t).re;
        if (x <= Rational(0) || x.words > 32) return false;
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
    if (!square(a,n.a,q,k,budget,underRoot)) return false;
    if (n.op == Op.inv) {
        q = q.inverse;
        k = -k;
        return true;
    }
    Rational r;
    int j;
    if (!square(a,n.b,r,j,budget,underRoot)) return false;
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
