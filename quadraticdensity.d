module qsym.quadraticdensity;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.collected : Collected, checkedCollected, collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, BigInt, Builtin, Number, Op, Rational, Sort;
import qsym.report : Report;

@safe:

// A polynomial of degree at most two times a common power of π.
// Keep the factor even when the scalar simplifier distributed it.
private struct Poly {
    Rational[3] coeff;
    BigInt power;

    bool constant() const { return coeff[1].zero && coeff[2].zero; }

    bool combine(Op op, Poly r) {
        if (op == Op.add) {
            if (power != r.power) return false;
            foreach (i, ref c; coeff) c = c+r.coeff[i];
            return true;
        }
        if (op != Op.mul) return false;
        Poly p;
        p.power = power+r.power;
        foreach (i,c; coeff) if (!c.zero)
            foreach (j,d; r.coeff) if (!d.zero) {
                if (i+j >= coeff.length) return false;
                p.coeff[i+j] = p.coeff[i+j]+c*d;
            }
        this = p;
        return true;
    }
}

private struct Reader {
    Arena a;
    Bindings b;
    Poly[uint] bound, closed;

    bool read(uint id, out Poly p, bool scalar = false) {
        Op op;
        uint x, y;
        if (scalar) {
            if (auto t = id in closed) { p = *t; return true; }
            auto term = a.at(id), v = a.view(term);
            Number n;
            if (v.sort != Sort.real_) return false;
            if (b.literalNumber(term,n)) {
                p.coeff[0] = n.re;
                return true;
            }
            if (v.op == Op.builtin && v.value == Builtin.pi) {
                p.coeff[0] = Rational(1);
                p.power = 1;
                return true;
            }
            if (v.op == Op.pow && v.value != 2) return false;
            op = v.op;
            x = v.a;
            y = v.b;
        } else {
            if (auto t = id in bound) { p = *t; return true; }
            auto n = b.node(b.at(id));
            if (n.op == BoundOp.scalar) return read(n.data,p,true);
            if (n.op == BoundOp.variable && n.data == 0) {
                p.coeff[1] = Rational(1);
                return true;
            }
            if (n.op != BoundOp.primitive) return false;
            auto v = a.view(a.at(n.data));
            if (v.sort != Sort.real_ || v.op == Op.pow && v.value != 2) return false;
            op = v.op;
            x = n.a;
            y = n.b;
        }
        if (op != Op.add && op != Op.mul && op != Op.pow && op != Op.inv) return false;
        if (!read(x,p,scalar)) return false;
        if (op == Op.inv) {
            if (!p.constant || p.coeff[0].zero) return false;
            p.power = -p.power;
            p.coeff[0] = p.coeff[0].inverse;
        } else if (op == Op.pow) {
            if (!p.combine(Op.mul,p)) return false;
        } else {
            Poly q;
            if (!read(y,q,scalar) || !p.combine(op,q)) return false;
        }
        if (scalar) closed[id] = p;
        else bound[id] = p;
        return true;
    }
}

/// Recognize a normalized reciprocal quadratic by completing the square.
/// For c/(π·(Ax²+Bx+C)) the scale must equal c/A, not just its
/// absolute value. A misplaced factor, pole or signed weight is rejected.
Report quadraticDensity(Arena a, FunctionResult result, bool markers) {
    import std.conv : text;
    auto b = result.bindings;
    if (b is null || result.scalarOnly || result.lowered || result.exhausted ||
        !b.integrateContinuous() || outcomeType(result,markers) != b.scalarType(Sort.real_))
        return Report.init;
    BoundNode node(uint i) { return b.node(b.at(i)); }
    auto source = result.reduction.output;
    string proof = "qsym_gauss_eval\n  ";
    bool empty(uint i) {
        auto part = result;
        part.reduction.output = b.at(i);
        auto law = markers ? checkedCollected(a,part,false) : collected(a,part,false);
        return law.literal.length && law.mass == "0";
    }
    auto n = b.node(source);
    while (n.op == BoundOp.distributionAdd) {
        if (empty(n.a)) {
            proof ~= "refine Distribution.add_null_left (by qsym_collect) ?_\n  ";
            n = node(n.b);
        } else if (empty(n.b)) {
            proof ~= "refine Distribution.add_null_right ?_ (by qsym_collect)\n  ";
            n = node(n.a);
        } else return Report.init;
    }
    if (markers) {
        if (n.op != BoundOp.distributionBind || node(n.b).op != BoundOp.lambda) return Report.init;
        auto body = node(node(n.b).a);
        foreach (_; 0..2) {
            if (body.op != BoundOp.distributionDirac) return Report.init;
            body = node(body.a);
        }
        if (body.op != BoundOp.variable || body.data != 0) return Report.init;
        n = node(n.a);
    }
    if (n.op != BoundOp.distributionWeight || node(n.b).op != BoundOp.distributionLebesgue ||
        node(n.a).op != BoundOp.lambda) return Report.init;
    auto reader = Reader(a,b);
    Poly num, den;
    num.coeff[0] = Rational(1);
    n = node(node(n.a).a);
    while (n.op == BoundOp.primitive && a.view(a.at(n.data)).op == Op.mul) {
        bool left = node(n.a).op == BoundOp.scalar;
        Poly factor;
        if (!reader.read(left ? n.a : n.b,factor) || !factor.constant ||
            !num.combine(Op.mul,factor)) return Report.init;
        n = node(left ? n.b : n.a);
    }
    if (n.op != BoundOp.primitive || a.view(a.at(n.data)).op != Op.inv ||
        !reader.read(n.a,den) || den.power != num.power+1) return Report.init;
    auto lead = den.coeff[2];
    if (lead.zero) return Report.init;
    auto scale = num.coeff[0]/lead;
    auto location = -den.coeff[1]/(Rational(2)*lead);
    if (scale <= Rational(0) || den.coeff[0]/lead != location*location + scale*scale)
        return Report.init;
    string x = location.zero ? "@axis@" : text("(@axis@", location < Rational(0) ?
        "+" ~ (-location).toString : "-" ~ location.toString, ")");
    auto pdf = text("(", scale.one ? "" : scale.toString ~ "·", "(",x,"^2+",scale*scale,")⁻¹·π⁻¹)");
    auto args = text(" (",location,") (",scale,")");
    auto literal = "Distribution.Convolution.law (Distribution.Cauchy.pdf" ~ args ~ ")";
    auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",literal,"1",null,null,"0","1");
    law.density = pdf;
    auto pi = den.power == 0 ? "" : den.power == 1 ? " * Real.pi" :
        text(" * Real.pi ^ (",den.power," : ℤ)");
    proof ~= text("qsym_quadratic",args," (",lead,pi,")");
    auto mass = (markers ? "unfold errorProbability\n  rw [Distribution.Marks.mass]\n  " : "") ~
        "apply Distribution.Cauchy.mass_one <;> norm_num";
    return Report(law,"TotalEq",proof,null,true,mass);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report readDensity(string weight) {
        FunctionSyntax syntax;
        return quadraticDensity(a,syntax.run(a,"weightD(λ(x:ℝ)." ~ weight ~ ",lebesgueD())"),false);
    }
    auto standard = readDensity("⅟(π*(1+x^2))");
    assert(standard.law.density == "((@axis@^2+1)⁻¹·π⁻¹)");
    assert(!standard.law.mean.length);
    auto shifted = readDensity("2*⅟(π*(x^2+2*x+5))");
    assert(shifted.law.density == "(2·((@axis@+1)^2+4)⁻¹·π⁻¹)");
    assert(!readDensity("2*⅟(π*(1+x^2))").law.literal.length);
    assert(!readDensity("⅟(π*(x^2-1))").law.literal.length);
    assert(!readDensity("⅟(1+x^2)").law.literal.length);
}
