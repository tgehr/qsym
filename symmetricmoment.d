module qsym.symmetricmoment;

import qsym.binding : Bindings, BoundTerm, BoundNode, BoundOp;
import qsym.ir : Arena, Node, Op, Sort, Builtin, Rational;
import qsym.realterm : Polynomial, RealTerms, RealForm;
import std.conv : text;
import std.string : replace;

@safe:

// A mass quotient whose numerator differs from the denominator by a
// polynomial with a constant sum at reflected arguments. Inspect the
// scalar observations after integration of nuisance variables, independently
// of their source or how the returned values are packed.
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
    // Only constants and the two coordinates occur in this polynomial.
    bool phase = true;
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
    struct Score {
        Piece phase;
        bool exponential;
    }
    Score[size_t] scores;
    uint visits;
    string atoms; // Fixed once both observations have been read.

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
        return Piece(f,val,sign,false,false);
    }

    // Products of exponentials often arrive already fused. For a
    // concave quadratic in x and y the Schur complement gives a positive
    // rate for y that leaves a bounded residual. No division by a
    // variable is needed. The residual is still a score, subject to the
    // same bound and reflection checks as a separate factor.
    Piece envelope(Piece p) {
        auto poly = p.value.poly;
        if (!axes[0].density.term.length || !poly.known || !poly.reads(1)) return Piece.init;
        Rational a,b,c,d;
        foreach (row; poly.parts) {
            auto m = row.monomial;
            if (!m.length) continue;
            if (m.length == 1 && m[0].variable == 0) {
                if (m[0].exponent == 2) a = -row.factor;
                else if (m[0].exponent != 1) return Piece.init;
            } else if (m.length == 1 && m[0].variable == 2) {
                if (m[0].exponent == 2) b = -row.factor;
                else if (m[0].exponent == 1) d = row.factor;
                else return Piece.init;
            } else if (m.length == 2 && m[0] == Polynomial.Power(0,1) &&
                       m[1] == Polynomial.Power(2,1)) c = row.factor;
            else return Piece.init;
        }
        if (b <= Rational(0) || a < Rational(0) || a.zero && !c.zero) return Piece.init;
        auto rate = c.zero ? b : b - c*c/(Rational(4)*a);
        if (rate <= Rational(0)) return Piece.init;
        auto center = (d+c*axes[0].center.value)/(Rational(2)*b);
        auto u = literal(center), r = literal(rate), y = terms.atomForm(1);
        if (axes[1].density.term.length &&
            (axes[1].rate.value != rate || axes[1].center.value != center)) return Piece.init;
        auto bell = "(" ~ ns ~ "bell " ~ u.expression ~ " " ~ r.expression ~ " y)";
        auto exponent = times(RealTerms.negated(r),power(minus(y,u),2));
        auto val = terms.atom(bell,bell,"(Real.exp_pos " ~ exponent.expression ~ ")");
        auto rest = plus(p.value,times(r,power(plus(y,literal(-center)),2)));
        if (!bounded(rest.poly)) return Piece.init;
        auto syntax = text("(",form,"add ",p.syntax," (.mul (.lit ",r.expression,
            ") (.pow (.add .y (.lit ",literal(-center).expression,")) 2)))");
        auto residual = Piece(syntax,rest);
        auto ex = "(Real.exp " ~ rest.expression ~ ")";
        auto factor = terms.atom(ex,ex,"(Real.exp_pos " ~ rest.expression ~ ")");
        scores[factor.poly.parts[0].monomial[0].variable/2] = Score(residual,true);
        axes[1] = Axis(u,r,val);
        auto f = text("(",form,"splitExp false ",u.expression," ",r.expression," ",p.syntax,
            " ",syntax," (fun x y => ",same(terms.list,p.value,plus(exponent,rest)),"))");
        return Piece(f,times(val,factor),null,false,false);
    }

    // Small trees can represent enormous degrees or coefficients through
    // nested powers. Bound each intermediate polynomial before reusing it.
    static bool bounded(Polynomial p) {
        if (!p.known || p.parts.length > 64) return false;
        foreach (row; p.parts) {
            if (row.factor.words > 64) return false;
            foreach (m; row.monomial) if (m.exponent > 48) return false;
        }
        return true;
    }

    Piece combine(Node op, Piece l, Piece r) {
        if (op.op == Op.realLit || op.op == Op.numberLit) {
            auto q = a.number(op).re;
            if (q.words > 64) return Piece.init;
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
            if (!bounded(value.poly)) return Piece.init;
            auto sign = l.sign.length && r.sign.length ? "(" ~ name ~ "_pos " ~ l.sign ~ " " ~ r.sign ~ ")" : null;
            return Piece("(" ~ form ~ name ~ " " ~ l.syntax ~ " " ~ r.syntax ~ ")",value,sign,l.constant && r.constant,l.phase && r.phase);
        }
        if (op.op == Op.pow && op.value >= 1 && op.value <= 8) {
            auto n = cast(uint)op.value;
            auto value = power(l.value,n);
            if (!bounded(value.poly)) return Piece.init;
            return Piece(text("(",form,"pow ",l.syntax," ",n,")"),value,
                l.sign.length ? text("(pow_pos ",l.sign," ",n,")") : null,l.constant,l.phase);
        }
        if (op.op == Op.inv || op.op == Op.builtin && op.value == Builtin.sqrtR) {
            if (!l.constant || !l.sign.length) return Piece.init;
            bool inv = op.op == Op.inv;
            auto expr = (inv ? "(Inv.inv " : "(Real.sqrt ") ~ l.value.expression ~ ")";
            auto sign = (inv ? "(inv_pos.mpr " : "(Real.sqrt_pos.2 ") ~ l.sign ~ ")";
            auto code = "(" ~ form ~ (inv ? "inv " : "sqrt ") ~ l.syntax ~ " (fun _ _ => " ~ l.sign ~ "))";
            return Piece(code,terms.atom(expr,expr,sign),sign,true);
        }
        if (op.op != Op.builtin || !l.phase) return Piece.init;
        if (op.value == Builtin.expR && !l.constant) {
            auto axis = gaussian(l);
            if (axis.syntax.length) return axis;
            auto split = envelope(l);
            if (split.syntax.length) return split;
        }
        if (op.value == Builtin.erfcR || op.value == Builtin.expR) {
            bool score = op.value == Builtin.erfcR;
            auto f = score ? "Functions.erfcR.value" : "Real.exp";
            auto expr = "(" ~ f ~ " " ~ l.value.expression ~ ")";
            auto sign = (score ? "(FunctionOrder.erfc_pos " : "(Real.exp_pos ") ~ l.value.expression ~ ")";
            auto value = terms.atom(expr,expr,sign);
            if (!l.constant) scores[value.poly.parts[0].monomial[0].variable/2] = Score(l,!score);
            return Piece("(" ~ form ~ (score ? "erfc " : "exp ") ~ l.syntax ~ ")",value,sign,l.constant,l.constant);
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
            return bounded(layer.product.poly);
        }
        return false;
    }

    bool layer(uint id, out Layer l) {
        auto top = body(id);
        if (top == uint.max || !frame(top,l)) return false;
        l.product = times(l.product,l.inner.value);
        return bounded(l.product.poly);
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

    // Factor out the two bells. Build the positive, bounded remainder
    // and its reflection in parallel. Neither individual factors nor
    // individual summands need be invariant.
    bool weight(RealForm denominator, out RealForm value, out string code) {
        if (!denominator.poly.known || !denominator.poly.parts.length) return false;
        auto centers = axes[0].center.expression ~ " " ~ axes[1].center.expression;
        enum tag = ns ~ "Factor.";
        RealForm reflected;
        // Expansion can put one likelihood into several summands.
        struct Mirror { RealForm value; string proof; }
        Mirror[size_t] known;
        size_t size;
        foreach (row; denominator.poly.parts) {
            if (row.factor <= Rational(0)) return false;
            auto term = literal(row.factor), mirror = term;
            auto evidence = "(" ~ tag ~ "scale " ~ centers ~ " " ~ term.expression ~ " " ~ positive(row.factor) ~ ")";
            foreach (p; row.monomial) {
                auto i = p.variable/2;
                if (i < 2 || (p.variable & 1)) return false;
                auto v = terms.atomForm(i), image = v;
                if (v.term == axes[0].density.term || v.term == axes[1].density.term) continue;
                size += p.exponent;
                if (size > 48) return false;
                string proof;
                if (auto entry = i in known) {
                    image = entry.value;
                    proof = entry.proof;
                } else if (i in scores) {
                    auto score = scores[i], s = score.phase, r = reflection(s.value);
                    if (!r.poly.known) return false;
                    size_t j;
                    // Deterministic selection even for repeated copies of a score.
                    for (j = 2; j < terms.atoms.length; ++j)
                        if (j in scores && scores[j].exponential == score.exponential &&
                            r.poly.plus(scores[j].phase.value.poly,Rational(-1)).zero) break;
                    if (j == terms.atoms.length) return false;
                    auto t = scores[j].phase;
                    image = terms.atomForm(j);
                    proof = "(" ~ form ~ (score.exponential ? "reflectedExp " : "reflected ") ~
                        centers ~ " " ~ s.syntax ~ " " ~ t.syntax ~ " (fun x y => " ~ same(atoms,r,t.value) ~ ")";
                    if (score.exponential) {
                        Rational ceiling;
                        string upper;
                        if (!upperBound(s.value,ceiling,upper)) return false;
                        proof ~= " " ~ literal(ceiling).expression ~ " " ~ upper;
                    }
                    proof ~= ")";
                    known[i] = Mirror(image,proof);
                } else {
                    if (!terms.atoms[i].sign.length) return false;
                    proof = "(" ~ tag ~ "scale " ~ centers ~ " " ~ v.expression ~ " " ~ terms.atoms[i].sign ~ ")";
                }
                foreach (_; 0 .. p.exponent) {
                    term = times(term,v);
                    mirror = times(mirror,image);
                    evidence = "(" ~ tag ~ "mul " ~ evidence ~ " " ~ proof ~ ")";
                }
            }
            if (code.length) {
                term = plus(value,term);
                mirror = plus(reflected,mirror);
                evidence = "(" ~ tag ~ "add " ~ code ~ " " ~ evidence ~ ")";
            }
            value = term;
            reflected = mirror;
            code = evidence;
        }
        if (!value.poly.plus(reflected.poly,Rational(-1)).zero) return false;
        code = "(" ~ tag ~ "close " ~ code ~ " (fun x y => " ~ same(atoms,reflected,value) ~ "))";
        return true;
    }

    // Read polynomial responses from a coefficient of the likelihood.
    // All variables of the response precede the score and density atoms.
    // A candidate is accepted only after multiplying the whole law back.
    bool response(Polynomial top, Polynomial.Part pivot, out RealForm result, out string evidence) {
        enum tag = ns ~ "Probe.";
        foreach (part; top.parts) {
            auto m = part.monomial;
            size_t k;
            while (k < m.length && m[k].variable < 4) ++k;
            if (m[k .. $] != pivot.monomial) continue;
            auto v = literal(part.factor/pivot.factor);
            auto proof = "(" ~ tag ~ "lit " ~ v.expression ~ ")";
            foreach (h; m[0 .. k]) {
                if (h.variable % 2 || h.exponent > 12) return false;
                auto variable = terms.atomForm(h.variable/2);
                auto t = tag ~ variable.expression;
                if (h.exponent != 1) {
                    variable = power(variable,h.exponent);
                    t = text("(",tag,"pow ",t," ",h.exponent,")");
                }
                v = times(v,variable);
                proof = "(" ~ tag ~ "mul " ~ proof ~ " " ~ t ~ ")";
            }
            if (evidence.length) {
                v = plus(result,v);
                proof = "(" ~ tag ~ "add " ~ evidence ~ " " ~ proof ~ ")";
            }
            result = v;
            evidence = proof;
        }
        return evidence.length && result.poly.known;
    }

    // View the exponent as -a*z² + b*z + d, with z a power of one
    // coordinate. The coefficients b and d may depend on the other one.
    // Completing the square removes z, and leaves the same problem in
    // fewer variables. Check each identity before using its bound.
    bool upperBound(RealForm f, out Rational ceiling, out string proof, uint depth = 0) {
        auto poly = f.poly;
        if (!bounded(poly)) return false;
        if (f.number && f.expression == literal(f.value).expression) {
            ceiling = f.value;
            proof = "(fun _ _ => le_rfl)";
            return true;
        }
        if (!poly.reads(0) && !poly.reads(1)) {
            // Coordinate-free coefficients can still contain opaque
            // constants. A rational leading term alone is insufficient.
            if (poly.parts.length > 1 || poly.parts.length && poly.parts[0].monomial.length) return false;
            ceiling = poly.parts.length ? poly.parts[0].factor : Rational(0);
            proof = "(fun x y => le_of_eq " ~ same(atoms,f,literal(ceiling)) ~ ")";
            return true;
        }
        if (depth == 2) return false;
        bool materialize(Polynomial p, out RealForm value) {
            if (p.zero) {
                value = literal(Rational(0));
                return true;
            }
            string ignored;
            return bounded(p) && response(p,Polynomial.Part(null,Rational(1)),value,ignored);
        }
        foreach (axis; 0 .. 2) {
            uint degree;
            auto variable = axis*2;
            foreach (row; poly.parts) foreach (h; row.monomial)
                if (h.variable == variable && h.exponent > degree) degree = h.exponent;
            if (!degree || degree % 2 || degree > 12) continue;
            Rational a;
            auto linear = Polynomial.number(Rational(0));
            foreach (row; poly.parts) {
                auto m = row.monomial;
                if (m.length == 1 && m[0].variable == variable && m[0].exponent == degree)
                    a = -row.factor;
                foreach (i,h; m) if (h.variable == variable && h.exponent == degree/2) {
                    auto part = Polynomial.Part(m[0 .. i] ~ m[i+1 .. $],row.factor);
                    linear = linear.plus(Polynomial([part],true));
                }
            }
            if (a <= Rational(0)) continue;
            RealForm offset, g;
            if (!materialize(linear.scaled(-Rational(1)/(Rational(2)*a)),offset)) continue;
            auto p = plus(power(terms.atomForm(axis),degree/2),offset);
            auto term = times(RealTerms.negated(literal(a)),power(p,2));
            auto residual = poly.plus(term.poly,Rational(-1));
            if (!residual.known || residual.reads(axis) || !materialize(residual,g)) continue;
            string bound;
            if (!upperBound(g,ceiling,bound,depth+1)) continue;
            auto rhs = plus(g,term);
            if (!rhs.poly.plus(poly,Rational(-1)).zero) continue;
            proof = text("(",ns,"Factor.square_bound (fun x y => ",f.expression,") (fun x y => ",
                g.expression,") (fun x y => ",p.expression,") ",literal(ceiling).expression," ",
                literal(a).expression," ",positive(a)," ",bound," (fun x y => ",same(atoms,f,rhs),"))");
            return true;
        }
        return false;
    }

    bool quotient(uint numerator, uint denominator, bool flip, out Rational answer, out string proof) {
        auto x = terms.atom("x","x",null), y = terms.atom("y","y",null);
        Layer top, bottom;
        if (!layer(denominator,bottom) || !layer(numerator,top)) return false;
        foreach (d; axes) if (!d.density.term.length) return false;
        atoms = terms.list;
        RealForm w; string cert;
        if (!weight(bottom.product,w,cert)) return false;
        RealForm density(RealForm z) { return times(axes[0].density,times(axes[1].density,z)); }
        auto base = density(w);
        if (!base.poly.plus(bottom.product.poly,Rational(-1)).zero) return false;

        // Solve for an affine multiplier of the common monomial. Check
        // the full product identity before cancelling anything.
        auto pivot = bottom.product.poly.parts[0];
        Rational[3] cs;
        foreach (p; top.product.poly.parts) {
            size_t k = 2;
            if (p.monomial.length && p.monomial[0].variable < 4) k = p.monomial[0].variable/2;
            auto suffix = p.monomial[k == 2 ? 0 : 1 .. $];
            if (suffix == pivot.monomial) cs[k] = cs[k] + p.factor/pivot.factor;
        }
        auto u = literal(cs[0]), v = literal(cs[1]), c = literal(cs[2]);
        RealForm probe(RealForm l, RealForm r) { return plus(plus(times(u,l),times(v,r)),c); }
        auto moment = density(times(probe(x,y),w));
        auto m = axes[0].center, n = axes[1].center, a0 = axes[0].rate, a1 = axes[1].rate;
        string kind = "quotient", equation, argument;
        if (moment.poly.plus(top.product.poly,Rational(-1)).zero) {
            auto result = probe(m,n);
            answer = result.value;
            argument = u.expression ~ " " ~ v.expression ~ " " ~ c.expression;
            equation = same("[]",result,literal(answer,answer.small));
        } else {
            RealForm p;
            string evidence;
            if (!response(top.product.poly,pivot,p,evidence)) return false;
            moment = density(times(p,w));
            if (!moment.poly.plus(top.product.poly,Rational(-1)).zero) return false;
            auto reflected = reflection(p);
            if (!reflected.poly.known) return false;
            RealForm sum;
            sum.term = "(.add " ~ reflected.term ~ " " ~ p.term ~ ")";
            sum.poly = reflected.poly.plus(p.poly);
            if (!sum.poly.known || sum.poly.parts.length > 1) return false;
            if (sum.poly.parts.length) {
                if (sum.poly.parts[0].monomial.length) return false;
                answer = sum.poly.parts[0].factor/Rational(2);
            }
            kind = "polynomialQuotient";
            argument = "(fun x y => " ~ p.expression ~ ") " ~ evidence;
            auto twice = times(RealForm.numeral("2","(.nat 2)",Rational(2)),literal(answer,answer.small));
            equation = "(fun x y => " ~ same(atoms,sum,twice) ~ ")";
        }
        auto factors = top.frame ~ " " ~ top.inner.syntax ~ " " ~ bottom.frame ~ " " ~ bottom.inner.syntax;
        proof = text("(",ns,kind," ",flip," ",m.expression," ",n.expression," ",a0.expression," ",a1.expression,
            " ",positive(a0.value)," ",positive(a1.value)," ",cert," ",argument,
            " ",factors," (fun x y => ",same(atoms,top.product,moment),") (fun x y => ",
            same(atoms,bottom.product,base),") ",literal(answer,answer.small).expression," ",equation,")");
        return true;
    }
}
