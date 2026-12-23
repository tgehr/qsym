module qsym.rayexpansion;

import qsym.binding : BoundOp, BoundTerm, Scope;
import qsym.ir : Builtin, Op, Rational;
import qsym.orbit : Reader;
import std.conv : to;

@safe:

/// Expand a finite sum of c x^q exp(b x) on the *open* positive ray.
/// A second, conservative interpretation has to establish zero on each
/// remaining cell. A strict product by zero still requires its other factor.
package struct RayExpansion {
    Reader reader;
    Scope ctx;
    alias Proof = string delegate(BoundTerm,Rational) @safe;
    alias Gamma = BoundTerm delegate(Rational,out string) @safe;
    Proof literal;
    Gamma gamma;
    BoundTerm delegate(BoundTerm) @safe moveOut;
    string delegate(uint) @safe outside;

    private enum ns = "Distribution.StepSource.RayExpansion.";
    private enum moments = "Distribution.StepSource.Moments.";
    private enum Side { unknown, total, zero }
    private struct Tree {
        uint left = uint.max, right;
        Rational exponent, rate;
        BoundTerm coefficient;
        uint size = 1;
    }
    private struct Reading {
        uint tree;
        Side negative, origin;
        string proof;
    }
    private Tree[] terms;
    private uint budget = 128;

    private uint push(Tree t) {
        terms ~= t;
        return cast(uint)terms.length-1;
    }
    private BoundTerm number(Rational v) {
        return reader.b.scalar(ctx,reader.a.real_(v));
    }
    private BoundTerm product(BoundTerm x,BoundTerm y) {
        auto z = reader.a.real_(0);
        return reader.b.primitive(reader.a.mul(z,z,true),[x,y]);
    }
    private uint plus(uint l,uint r) {
        return push(Tree(l,r,Rational(0),Rational(0),BoundTerm.init,terms[l].size+terms[r].size));
    }
    // Use exactly the association of Sum.times and Sum.scale. The proof
    // checker sees the same products even when coefficients are partial.
    private uint times(uint l,uint r) {
        auto a = terms[l], b = terms[r];
        if (a.left != uint.max) return plus(times(a.left,r),times(a.right,r));
        if (b.left != uint.max) return plus(times(l,b.left),times(l,b.right));
        a.exponent = a.exponent+b.exponent;
        a.rate = a.rate+b.rate;
        a.coefficient = product(a.coefficient,b.coefficient);
        return push(a);
    }
    private static Side combine(Side l,Side r,bool mul) {
        if (l == Side.unknown || r == Side.unknown) return Side.unknown;
        if (mul ? l == Side.zero || r == Side.zero : l == Side.zero && r == Side.zero) return Side.zero;
        return Side.total;
    }
    private static string q(Rational r) {
        return "(("~to!string(r.numerator)~") / ("~to!string(r.denominator)~") : ℚ) ";
    }
    private string closed(Rational r) { return literal(number(r),r)~" "; }
    private string source(uint id,Rational v) {
        return literal(moveOut(reader.b.at(id)),v)~" ";
    }
    private bool isOp(uint id,Op op) {
        auto n=reader.node(id);
        return n.op==BoundOp.primitive && reader.a.view(reader.a.at(n.data)).op==op;
    }
    private bool visit(uint id,out Reading r) {
        if (!budget) return false;
        --budget;
        auto n=reader.node(id), a=reader.a, b=reader.b, z=a.real_(0), one=Rational(1);
        bool emit=literal !is null;
        Rational v;
        Tree t;
        if (reader.constant(id,v)) {
            if (v.words>16) return false;
            t.coefficient=number(v);
            r.negative=r.origin=Side.total;
            if (emit) {
                auto src=moveOut(b.at(id));
                r.proof=src==t.coefficient ? "number "~q(v)~closed(v) :
                    "coefficient "~q(v)~literal(src,v)~" "~closed(v);
            }
        } else if (n.op==BoundOp.scalar || n.op==BoundOp.variable && !reader.local(id)) {
            t.coefficient=moveOut(b.at(id));
            if (emit) r.proof="constant "~outside(id);
        } else if (n.op==BoundOp.guard || isOp(id,Op.mask)) {
            auto p=reader.node(n.a);
            bool nz=isOp(n.a,Op.nonzero), lt=isOp(n.a,Op.lt), guard=n.op==BoundOp.guard;
            if (guard && !lt) return false;
            if (nz ? !reader.local(p.a) :
                (!lt && !isOp(n.a,Op.le)) || !reader.local(p.b) || !reader.constant(p.a,v) || !v.zero)
                return false;
            if (!visit(n.b,r)) return false;
            if (!nz) r.negative=guard ? Side.unknown : Side.zero;
            if (lt || nz) r.origin=guard ? Side.unknown : Side.zero;
            if (emit) r.proof=(guard?"guarded ":nz?"nonzero ":lt?"positive ":"nonnegative ")~
                r.proof~(nz?"":source(p.a,v));
        } else if (isOp(id,Op.mul) || isOp(id,Op.add)) {
            Reading l,k;
            if (!visit(n.a,l) || !visit(n.b,k)) return false;
            bool mul=isOp(id,Op.mul);
            auto m=terms[l.tree].size, s=terms[k.tree].size;
            if ((mul ? m*s : m+s)>24) return false;
            r.tree=mul ? times(l.tree,k.tree) : plus(l.tree,k.tree);
            r.negative=combine(l.negative,k.negative,mul);
            r.origin=combine(l.origin,k.origin,mul);
            if (emit) r.proof=(mul?"mul ":"add ")~l.proof~k.proof;
        } else if (reader.local(id)) {
            t.exponent=one;
            t.coefficient=number(one);
            r.origin=Side.total;
            if (emit) r.proof="regular ("~moments~"axis false) "~closed(one);
        } else if (n.op==BoundOp.primitive) {
            auto op=a.view(a.at(n.data));
            bool builtin=op.op==Op.builtin;
            if (builtin && op.value==Builtin.expR && isOp(n.a,Op.mul)) {
                auto e=reader.node(n.a);
                bool swap=reader.local(e.a);
                if (!reader.local(swap?e.a:e.b) || !reader.constant(swap?e.b:e.a,v) || v.words>16)
                    return false;
                t.rate=v;
                t.coefficient=number(one);
                r.negative=r.origin=Side.total;
                if (emit) r.proof="decay "~q(v)~(swap?"true ":"false ")~source(swap?e.b:e.a,v)~closed(one);
            } else if (builtin && op.value==Builtin.sqrtR && reader.local(n.a)) {
                t.exponent=one/Rational(2);
                t.coefficient=number(one);
                r.origin=Side.total;
                if (emit) r.proof="regular ("~moments~"root false) "~closed(one);
            } else if (op.op==Op.inv || builtin && op.value==Builtin.sqrtR) {
                Reading l;
                if (!visit(n.a,l)) return false;
                t=terms[l.tree];
                if (t.left!=uint.max) return false;
                if (op.op==Op.inv) {
                    t.exponent= -t.exponent;
                    t.rate= -t.rate;
                    t.coefficient=b.primitive(a.inv(z),[t.coefficient]);
                    if (emit) r.proof="inv "~l.proof;
                } else {
                    if (!t.rate.zero) return false;
                    t.exponent=t.exponent/Rational(2);
                    t.coefficient=b.primitive(a.call(Builtin.sqrtR,[z]),[t.coefficient]);
                    if (emit) r.proof="root "~l.proof~"rfl";
                }
            } else if (reader.local(n.a) && (op.op==Op.pow || builtin && op.value==Builtin.powerR)) {
                t.coefficient=number(one);
                if (op.op==Op.pow) {
                    if (op.value>4096) return false;
                    t.exponent=Rational(cast(long)op.value);
                    r.origin=Side.total;
                    if (emit) r.proof="regular ("~moments~"natural false "~to!string(op.value)~") "~closed(one);
                } else {
                    if (!reader.constant(n.b,v) || v.words>16) return false;
                    t.exponent=v;
                    if (v>=Rational(0)) r.origin=Side.total;
                    if (emit) r.proof=(v<Rational(0)?"power ("~moments~"real true ":"regular ("~moments~"real false ")~q(v)~"rfl "~source(n.b,v)~") "~closed(one);
                }
            } else return false;
        } else return false;
        if (t.coefficient!=BoundTerm.init) r.tree=push(t);
        if (emit) r.proof="("~ns~r.proof~") ";
        return true;
    }

    private BoundTerm integrate(uint id,out string proof) {
        auto t=terms[id],a=reader.a,b=reader.b,z=a.real_(0);
        if (t.left!=uint.max) {
            string l,r;
            auto x=integrate(t.left,l), y=integrate(t.right,r);
            if (literal !is null) proof="("~ns~"combine "~l~r~") ";
            return b.primitive(a.add(z,z,true),[x,y]);
        }
        auto shape=t.exponent+Rational(1);
        auto power=b.primitive(a.call(Builtin.powerR,[z,z]),[number(-t.rate),number(-shape)]);
        string h;
        auto value=product(t.coefficient,product(power,gamma(shape,h)));
        if (literal !is null) proof="("~ns~"integrate "~q(t.exponent)~q(t.rate)~h~
            closed(-t.rate)~closed(-shape)~"rfl) ";
        return value;
    }
    private bool converges(uint id) {
        auto t=terms[id];
        if (t.left!=uint.max) return converges(t.left) && converges(t.right);
        return t.exponent.words+t.rate.words<=64 && t.exponent>Rational(-1) && t.rate<Rational(0);
    }
    BoundTerm read(uint body,out string proof) {
        Reading r;
        if (!visit(body,r) || r.negative!=Side.zero || r.origin==Side.unknown || !converges(r.tree))
            return BoundTerm.init;
        string h;
        auto result=integrate(r.tree,h);
        if (literal !is null) proof=ns~"mass "~r.proof~"rfl "~h;
        return result;
    }
}
