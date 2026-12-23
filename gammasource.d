module qsym.gammasource;

import qsym.binding : BoundOp;
import qsym.ir : Builtin, Op, Rational;
import qsym.orbit : Reader;

@safe:

// Read a product on a ray or a unit interval. Keep its tree for proof
// replay, including the order of all factors independent of the axis.
package struct MomentSource {
    Reader reader;
    bool strict, unit;
    Rational q, r, rate, p;
    enum Kind { product, constant, left, right, decay }
    struct Factor {
        Kind kind;
        uint id, left, right;
        Rational exponent, coefficient;
        uint base, literal = uint.max;
        bool swap, inverse;
        enum Power { axis, natural, root, real_ }
        Power power;
    }
    Factor[] factors;

    private bool power(uint id, ref Factor f) {
        auto n = reader.node(id);
        if (n.op == BoundOp.primitive) {
            auto op = reader.a.view(reader.a.at(n.data));
            if (op.op == Op.inv) {
                if (!strict) return false;
                f.inverse = true;
                n = reader.node(id = n.a);
            }
        }
        auto one = Rational(1);
        f.exponent = one;
        f.base = id;
        if (n.op == BoundOp.primitive) {
            auto op = reader.a.view(reader.a.at(n.data));
            if (op.op == Op.pow) {
                if (op.value > 4096) return false;
                f.power = Factor.Power.natural;
                f.base = n.a;
                f.exponent = Rational(cast(long)op.value);
            } else if (op.op == Op.builtin && op.value == Builtin.sqrtR) {
                f.power = Factor.Power.root;
                f.base = n.a;
                f.exponent = one / Rational(2);
            } else if (op.op == Op.builtin && op.value == Builtin.powerR) {
                f.power = Factor.Power.real_;
                f.base = n.a;
                f.literal = n.b;
                if (!reader.constant(n.b,f.exponent) || f.exponent.words > 16 ||
                    (!strict && f.exponent < Rational(0))) return false;
            }
        }
        return reader.local(f.base) || unit;
    }

    private bool visit(uint id, uint depth) {
        if (depth > 32 || factors.length >= 96) return false;
        Factor f;
        f.id = id;
        auto n = reader.node(id);
        bool primitive = n.op == BoundOp.primitive;
        auto op = primitive ? reader.a.view(reader.a.at(n.data)).op : Op.init;
        if (!reader.b.depends(reader.b.at(id),0)) {
            f.kind = Kind.constant;
        } else if (primitive && op == Op.mul) {
            f.kind = Kind.product;
            if (!visit(n.a,depth+1)) return false;
            f.left = cast(uint)factors.length - 1;
            if (!visit(n.b,depth+1)) return false;
            f.right = cast(uint)factors.length - 1;
        } else if (!unit && primitive && op == Op.builtin &&
                reader.a.view(reader.a.at(n.data)).value == Builtin.expR) {
            auto arg = reader.node(n.a);
            if (arg.op != BoundOp.primitive || reader.a.view(reader.a.at(arg.data)).op != Op.mul)
                return false;
            f.kind = Kind.decay;
            f.swap = !reader.constant(arg.a,f.coefficient);
            if (f.swap && !reader.constant(arg.b,f.coefficient)) return false;
            if (f.coefficient.words > 16 || !power(f.swap ? arg.a : arg.b,f) || f.inverse ||
                f.exponent <= Rational(0) || (!p.zero && p != f.exponent)) return false;
            f.id = f.swap ? arg.b : arg.a;
            p = f.exponent;
            rate = rate + f.coefficient;
        } else {
            if (!power(id,f)) return false;
            f.kind = reader.local(f.base) ? Kind.left : Kind.right;
            auto e = f.inverse ? -f.exponent : f.exponent;
            if (f.kind == Kind.left) q = q + e;
            else r = r + e;
        }
        if (q.words + r.words + rate.words > 96) return false;
        factors ~= f;
        return true;
    }

    bool read(uint id) {
        if (unit) p = Rational(1);
        return visit(id,0) && q > Rational(-1) && r > Rational(-1) &&
            (unit ? !r.zero : rate < Rational(0));
    }
}
