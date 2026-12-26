module qsym.symmetricmoment;

import qsym.binding : Bindings, BoundTerm, BoundNode, BoundOp;
import qsym.ir : Arena, Node, Op, Sort, Builtin, Rational;
import qsym.realterm : Polynomial, RealTerms, RealForm;
import std.conv : text;
import std.string : replace;

@safe:

// A mass quotient whose numerator differs from the denominator by an
// affine function. Look at the scalar observations after integration of
// any nuisance variables. No reference to the source of the observations
// or to the packing of the returned values is needed.
package BoundTerm symmetricMoment(Bindings b, Arena a, BoundTerm input, out string proof) {
    auto op = b.node(input);
    if (op.op != BoundOp.primitive || a.view(a.at(op.data)).op != Op.mul ||
        b.type(input) != b.scalarType(Sort.real_)) return BoundTerm.init;
    foreach (flip; [false,true]) {
        auto numerator = flip ? op.b : op.a;
        auto inv = b.node(b.at(flip ? op.a : op.b));
        if (inv.op != BoundOp.primitive || a.view(a.at(inv.data)).op != Op.inv ||
            b.node(b.at(inv.a)).op != BoundOp.distributionMass ||
            b.node(b.at(numerator)).op != BoundOp.distributionMass) continue;
        Reader reader;
        reader.b = b;
        reader.a = a;
        Rational answer;
        if (reader.quotient(numerator,inv.a,flip,answer,proof))
            return b.scalar(b.context(input),a.real_(answer));
    }
    return BoundTerm.init;
}

private:
alias plus = RealTerms.added;
alias times = RealTerms.multiplied;
alias power = RealTerms.raised;
alias minus = RealTerms.subtracted;
enum ns = "Distribution.SymmetricIntegral.";
enum form = ns ~ "Form.";
enum yes = "(of_decide_eq_true rfl)";

// Keep the casts in the scalar evaluator. In particular, an integer
// literal in Expr and a rational that happens to be whole are different.
RealForm literal(Rational v, bool integer = false) {
    auto raw = integer ? "(" ~ v.toString ~ " : ℤ)" : "(" ~ v.toString ~ " : ℚ)";
    return RealForm.numeral("(" ~ raw ~ " : ℝ)",(integer ? "(.int " : "(.rat ") ~ raw ~ ")",v);
}
string positive(Rational v, bool integer = false) {
    auto sort = integer ? "int_pos" : "rat_pos";
    return "(" ~ form ~ sort ~ " (" ~ v.toString ~ ") " ~ yes ~ ")";
}

struct Piece {
    string syntax;
    RealForm value;
    string sign;
    // No occurrence of either variable, even before cancellation.
    bool constant;
}

struct Layer {
    string frame;
    Piece inner;
    RealForm product;
}

struct Axis {
    RealForm center, rate, density;
}

struct Reader {
    Bindings b;
    Arena a;
    RealTerms terms;
    Axis[2] axes;
    Piece[size_t] scores;
    uint visits;

    BoundNode node(uint i) { return b.node(b.at(i)); }
    bool mul(BoundNode n) { return n.op == BoundOp.primitive && a.view(a.at(n.data)).op == Op.mul; }

    static string same(string list, RealForm l, RealForm r) {
        return "(RealTerm.equal " ~ list ~ " " ~ l.term ~ " " ~ r.term ~ " rfl)";
    }

    // A Gaussian factor may be expanded. Recover the center and check
    // all three coefficients, including the constant term.
    Piece gaussian(Piece p) {
        auto poly = p.value.poly;
        if (!poly.known) return Piece.init;
        size_t axis = poly.reads(0) ? 0 : 1;
        Rational[3] c;
        foreach (part; poly.parts) {
            auto m = part.monomial;
            if (!m.length) c[0] = part.factor;
            else if (m.length == 1 && m[0].variable == 2*axis && m[0].exponent <= 2)
                c[m[0].exponent] = part.factor;
            else return Piece.init;
        }
        if (c[2] >= Rational(0)) return Piece.init;
        auto m = -c[1]/(Rational(2)*c[2]);
        if (c[0] != c[2]*m*m) return Piece.init;
        auto u = literal(m), r = literal(-c[2]), x = terms.atomForm(axis);
        auto exponent = times(RealTerms.negated(r),power(minus(x,u),2));
        auto bell = "(" ~ ns ~ "bell " ~ u.expression ~ " " ~ r.expression ~ " " ~ x.expression ~ ")";
        auto sign = "(Real.exp_pos " ~ exponent.expression ~ ")";
        auto val = terms.atom(bell,bell,sign);
        if (axes[axis].density.term.length && axes[axis].density.term != val.term) return Piece.init;
        axes[axis] = Axis(u,r,val);
        auto f = text("(",form,"gaussian ",axis == 0," ",u.expression," ",r.expression," ",p.syntax,
                      " (fun x y => ",same(terms.list,p.value,exponent),"))");
        return Piece(f,val,sign);
    }

    Piece combine(Node op, Piece l, Piece r) {
        if (op.op == Op.realLit || op.op == Op.numberLit) {
            auto q = a.number(op).re;
            auto v = literal(q,op.op == Op.realLit);
            return Piece("(" ~ form ~ "lit " ~ v.expression ~ ")",v,
                v.positive ? positive(q,op.op == Op.realLit) : null,true);
        }
        if (op.op == Op.builtin && op.value == Builtin.pi)
            return Piece("(" ~ form ~ "lit Real.pi)",terms.atom("pi","Real.pi","Real.pi_pos"),"Real.pi_pos",true);
        if (!l.syntax.length || op.arity == 2 && !r.syntax.length) return Piece.init;
        if (op.op == Op.mul || op.op == Op.add) {
            bool product = op.op == Op.mul;
            auto name = product ? "mul" : "add";
            auto value = product ? times(l.value,r.value) : plus(l.value,r.value);
            if (!value.poly.known || value.poly.parts.length > 64) return Piece.init;
            auto sign = l.sign.length && r.sign.length ? "(" ~ name ~ "_pos " ~ l.sign ~ " " ~ r.sign ~ ")" : null;
            return Piece("(" ~ form ~ name ~ " " ~ l.syntax ~ " " ~ r.syntax ~ ")",value,sign,l.constant && r.constant);
        }
        if (op.op == Op.pow && op.value >= 1 && op.value <= 8) {
            auto n = cast(uint)op.value;
            auto value = power(l.value,n);
            if (!value.poly.known || value.poly.parts.length > 64) return Piece.init;
            return Piece(text("(",form,"pow ",l.syntax," ",n,")"),value,
                l.sign.length ? text("(pow_pos ",l.sign," ",n,")") : null,l.constant);
        }
        if (op.op == Op.inv || op.op == Op.builtin && op.value == Builtin.sqrtR) {
            if (!l.constant || !l.sign.length) return Piece.init;
            bool inv = op.op == Op.inv;
            auto expr = (inv ? "(Inv.inv " : "(Real.sqrt ") ~ l.value.expression ~ ")";
            auto sign = (inv ? "(inv_pos.mpr " : "(Real.sqrt_pos.2 ") ~ l.sign ~ ")";
            auto code = "(" ~ form ~ (inv ? "inv " : "sqrt ") ~ l.syntax ~ " (fun _ _ => " ~ l.sign ~ "))";
            return Piece(code,terms.atom(expr,expr,sign),sign,true);
        }
        if (op.op != Op.builtin) return Piece.init;
        if (op.value == Builtin.expR && !l.constant) return gaussian(l);
        if (op.value == Builtin.erfcR || op.value == Builtin.expR) {
            bool score = op.value == Builtin.erfcR;
            auto f = score ? "Functions.erfcR.value" : "Real.exp";
            auto expr = "(" ~ f ~ " " ~ l.value.expression ~ ")";
            auto sign = (score ? "(FunctionOrder.erfc_pos " : "(Real.exp_pos ") ~ l.value.expression ~ ")";
            auto value = terms.atom(expr,expr,sign);
            if (!l.constant) scores[value.poly.parts[0].monomial[0].variable/2] = l;
            return Piece("(" ~ form ~ (score ? "erfc " : "exp ") ~ l.syntax ~ ")",value,sign,l.constant);
        }
        return Piece.init;
    }

    Piece read(uint id, bool outer, bool scalar = false, uint depth = 0) {
        if (depth > 48 || ++visits > 384) return Piece.init;
        auto n = scalar ? BoundNode.init : node(id);
        if (!scalar && n.op == BoundOp.scalar) return read(n.data,outer,true,depth+1);
        if (!scalar && n.op == BoundOp.variable && n.data <= (outer ? 0 : 1)) {
            auto x = outer || n.data == 1;
            return Piece(form ~ (x ? "x" : "y"),terms.atomForm(x ? 0 : 1));
        }
        if (!scalar && n.op != BoundOp.primitive) return Piece.init;
        auto t = a.at(scalar ? id : n.data);
        auto op = a.view(t);
        if (op.sort != Sort.real_ || op.op == Op.variable) return Piece.init;
        // The binary view of a scalar region follows Region.fold, including
        // the even and odd cases of Positive.repeat for a repeated atom.
        Piece l,r;
        if (op.arity) l = read(scalar ? op.a : n.a,outer,scalar,depth+1);
        if (op.arity == 2) r = read(scalar ? op.b : n.b,outer,scalar,depth+1);
        return combine(op,l,r);
    }

    uint body(uint id) {
        auto n = node(id);
        if (n.op != BoundOp.distributionMass) return uint.max;
        auto w = node(n.a);
        if (w.op != BoundOp.distributionWeight || node(w.b).op != BoundOp.distributionLebesgue ||
            node(w.a).op != BoundOp.lambda) return uint.max;
        return node(w.a).a;
    }

    bool frame(uint id, ref Layer layer, uint depth = 0) {
        auto inner = body(id);
        if (inner != uint.max) {
            layer.frame = ns ~ "Frame.hole";
            layer.inner = read(inner,false);
            layer.product = RealForm.numeral("1",".one",Rational(1));
            return layer.inner.syntax.length != 0;
        }
        auto n = node(id);
        if (!mul(n) || depth > 24) return false;
        foreach (left; [true,false]) {
            auto factor = read(left ? n.a : n.b,true);
            if (!factor.sign.length || !frame(left ? n.b : n.a,layer,depth+1)) continue;
            layer.frame = text("(",ns,"Frame.step ",left," ",factor.syntax," (fun x => ",factor.sign,") ",layer.frame,")");
            layer.product = times(factor.value,layer.product);
            return true;
        }
        return false;
    }

    bool layer(uint id, out Layer l) {
        auto top = body(id);
        if (top == uint.max || !frame(top,l)) return false;
        l.product = times(l.product,l.inner.value);
        return l.product.poly.known;
    }

    // Compute the action on the polynomial. Atoms other than the two
    // coordinates must be constants. Validate the same substitution in
    // the certificate using the expression before polynomial expansion.
    RealForm reflection(RealForm p) {
        RealForm[2] target;
        foreach (i; 0 .. 2) {
            auto twice = times(RealForm.numeral("2","(.nat 2)",Rational(2)),axes[i].center);
            target[i] = minus(twice,terms.atomForm(i));
        }
        auto r = Polynomial.number(Rational(0));
        foreach (part; p.poly.parts) {
            auto row = Polynomial.number(part.factor);
            foreach (m; part.monomial) {
                auto i = m.variable/2;
                if ((m.variable & 1) || m.exponent > 12 || i in scores ||
                    terms.atomForm(i).term == axes[0].density.term ||
                    terms.atomForm(i).term == axes[1].density.term) return RealForm.init;
                auto z = i < 2 ? target[i].poly : Polynomial.variable(m.variable);
                row = row.times(z.power(m.exponent));
            }
            r = r.plus(row);
        }
        auto code = p.term.replace("(.atom 0)",target[0].term).replace("(.atom 1)",target[1].term);
        RealForm result;
        result.term = code;
        result.poly = r;
        return result;
    }

    // Factor the entire denominator. Pair scores by reflection, without
    // requiring that either member of a pair be invariant individually.
    bool weight(RealForm denominator, out RealForm value, out string code) {
        if (!denominator.monomial) return false;
        auto row = denominator.poly.parts[0];
        if (row.factor <= Rational(0)) return false;
        auto centers = axes[0].center.expression ~ " " ~ axes[1].center.expression;
        value = literal(row.factor);
        code = "(" ~ ns ~ "Weight.scale " ~ centers ~ " " ~ value.expression ~ " " ~ positive(row.factor) ~ ")";
        void include(RealForm term, string evidence) {
            code = "(" ~ ns ~ "Weight.mul " ~ code ~ " " ~ evidence ~ ")";
            value = times(value,term);
        }
        size_t[] remaining;
        foreach (p; row.monomial) {
            auto i = p.variable/2;
            if (i < 2 || (p.variable & 1) || p.exponent > 16) return false;
            auto v = terms.atomForm(i);
            if (v.term == axes[0].density.term || v.term == axes[1].density.term) continue;
            foreach (_; 0 .. p.exponent) {
                if (i in scores) remaining ~= i;
                else {
                    if (!terms.atoms[i].sign.length) return false;
                    include(v,"(" ~ ns ~ "Weight.scale " ~ centers ~ " " ~ v.expression ~ " " ~ terms.atoms[i].sign ~ ")");
                }
            }
        }
        while (remaining.length) {
            auto i = remaining[$-1];
            remaining = remaining[0 .. $-1];
            auto s = scores[i], r = reflection(s.value);
            if (!r.poly.known) return false;
            size_t k;
            while (k < remaining.length && !r.poly.plus(scores[remaining[k]].value.poly,Rational(-1)).zero) ++k;
            if (k == remaining.length) return false;
            auto j = remaining[k], t = scores[j];
            remaining[k] = remaining[$-1];
            remaining = remaining[0 .. $-1];
            auto pair = "(" ~ form ~ "reflected " ~ centers ~ " " ~ s.syntax ~ " " ~ t.syntax ~
                " (fun x y => " ~ same(terms.list,r,t.value) ~ "))";
            include(times(terms.atomForm(i),terms.atomForm(j)),pair);
        }
        return true;
    }

    bool quotient(uint numerator, uint denominator, bool flip, out Rational answer, out string proof) {
        auto x = terms.atom("x","x",null), y = terms.atom("y","y",null);
        Layer top, bottom;
        if (!layer(denominator,bottom) || !layer(numerator,top)) return false;
        foreach (d; axes) if (!d.density.term.length) return false;
        RealForm w; string cert;
        if (!weight(bottom.product,w,cert)) return false;
        RealForm density(RealForm z) { return times(axes[0].density,times(axes[1].density,z)); }
        auto base = density(w);
        if (!base.poly.plus(bottom.product.poly,Rational(-1)).zero) return false;

        // Solve for an affine multiplier of the common monomial. Check
        // the full product identity before cancelling anything.
        auto coefficient = bottom.product.poly.parts[0].factor;
        Rational[3] cs;
        foreach (p; top.product.poly.parts) {
            size_t k = 2;
            if (p.monomial.length && p.monomial[0].variable < 4) k = p.monomial[0].variable/2;
            cs[k] = cs[k] + p.factor/coefficient;
        }
        auto u = literal(cs[0]), v = literal(cs[1]), c = literal(cs[2]);
        RealForm probe(RealForm l, RealForm r) { return plus(plus(times(u,l),times(v,r)),c); }
        auto moment = density(times(probe(x,y),w));
        if (!moment.poly.plus(top.product.poly,Rational(-1)).zero) return false;
        auto m = axes[0].center, n = axes[1].center, a0 = axes[0].rate, a1 = axes[1].rate;
        auto result = probe(m,n);
        answer = result.value;
        auto factors = top.frame ~ " " ~ top.inner.syntax ~ " " ~ bottom.frame ~ " " ~ bottom.inner.syntax;
        proof = text("(",ns,"quotient ",flip," ",m.expression," ",n.expression," ",a0.expression," ",a1.expression,
            " ",positive(a0.value)," ",positive(a1.value)," ",cert," ",u.expression," ",v.expression," ",c.expression,
            " ",factors," (fun x y => ",same(terms.list,top.product,moment),") (fun x y => ",
            same(terms.list,bottom.product,base),") ",literal(answer,answer.small).expression," ",
            same("[]",result,literal(answer,answer.small)),")");
        return true;
    }
}
