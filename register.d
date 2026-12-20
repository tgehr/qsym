module qsym.register;

import qsym.binding : Bindings;
import qsym.ir : Arena, Builtin, Op, Sort, Term;
import qsym.randomwalkchecked : Walk;
import std.conv : text;

@safe:

// Recognize exactly a positive integral monomial in one variable. The
// caller identifies that variable in its own binding context. Bound both
// repeated traversal of a shared product and the degree arithmetic.
package uint powerOf(Arena a, Bindings b, uint update, scope bool delegate(uint) @safe isSelf) {
    auto w = Walk(a,b);
    uint fuel = 256;
    uint degree(uint id) {
        if (!fuel || id == w.absent) return 0;
        --fuel;
        if (isSelf(id)) return 1;
        auto power = w.builtin(id,Builtin.powNN);
        if (!power && !w.builtin(id,Builtin.mulN)) return 0;
        auto t = w.node(id);
        auto x = degree(t.a);
        if (!x) return 0;
        uint k;
        if (power) return w.natural(t.b,k) && k <= uint.max/x ? x*k : 0;
        auto y = degree(t.b);
        return y && y <= uint.max-x ? x+y : 0;
    }
    return degree(update);
}

package Term powerOrbit(Arena a, Term initial, uint degree, Term index) {
    return a.call(Builtin.powNN,[initial,a.call(Builtin.powNN,[a.natural_(degree),index])]);
}

// A deterministic component of the state can be eliminated if every
// backedge induces the same recurrence. Its value is an ordinary scalar
// term in the visit count, independent of the use of the component.
package struct Register {
    enum Rule { unknown, additive, geometric, power }
    Rule rule;
    uint seed, step;
    bool bit;

    bool initial(Walk w, uint id) {
        if (w.natural(id,seed)) return true;
        if (!w.boolean(id,true) && !w.boolean(id,false)) return false;
        bit = true;
        seed = w.boolean(id,true);
        return true;
    }

    bool solve(Walk w, uint update, scope bool delegate(uint) @safe isSelf) {
        if (bit) {
            if (w.builtin(update,Builtin.nonzeroN)) update = w.node(update).a;
            else if (w.builtin(update,Builtin.nonzeroZ) && w.builtin(w.node(update).a,Builtin.castNZ))
                update = w.node(w.node(update).a).a;
            else return false;
        }
        bool self(uint id) {
            if (!bit) return isSelf(id);
            auto t = w.node(id);
            uint unit;
            return w.primitive(id,Op.mask) && w.natural(t.b,unit) && unit == 1 && isSelf(t.a);
        }
        auto k = powerOf(w.a,w.b,update,&self);
        auto op = Rule.power;
        if (!k) {
            if (bit) return false;
            if (w.builtin(update,Builtin.mulN)) op = Rule.geometric;
            else if (w.builtin(update,Builtin.addN)) op = Rule.additive;
            else return false;
            auto t = w.node(update);
            if (!isSelf(t.a)) { auto swap = t.a; t.a = t.b; t.b = swap; }
            if (!isSelf(t.a)) return false;
            if (op == Rule.additive && isSelf(t.b)) {
                op = Rule.geometric;
                k = 2;
            } else if (!w.natural(t.b,k) || !k) return false;
        }
        if (rule != Rule.unknown) return rule == op && step == k;
        rule = op;
        step = k;
        return true;
    }

    Term at(Arena a, Term i) const {
        if (bit) return a.boolean(seed != 0);
        auto base = a.natural_(seed);
        auto delta = a.natural_(step);
        final switch (rule) {
        case Rule.unknown: return Term.init;
        case Rule.power: return powerOrbit(a,base,step,i);
        case Rule.geometric: return a.call(Builtin.mulN,[base,a.call(Builtin.powNN,[delta,i])]);
        case Rule.additive: return a.call(Builtin.addN,[base,a.call(Builtin.mulN,[i,delta])]);
        }
    }

    // A use of the updated value denotes the next visit even if the
    // update was inlined. Preserve this identity without expanding powers.
    Term project(Walk w, uint id, Term index, scope bool delegate(uint) @safe isSelf) {
        if (isSelf(id)) return at(w.a,index);
        if (bit) {
            uint one;
            auto t = w.node(id);
            if (w.primitive(id,Op.mask) && w.natural(t.b,one) && one == 1 && isSelf(t.a))
                return w.a.natural_(seed);
        } else if (rule == Rule.power && powerOf(w.a,w.b,id,isSelf) == step)
            return at(w.a,w.a.call(Builtin.addN,[index,w.a.natural_(1)]));
        return Term.init;
    }

    string render(string i, bool lean) const {
        if (bit) return lean ? text(seed != 0) : text(seed);
        auto mul = lean ? " * " : "·";
        auto arg = lean ? i : "(" ~ i ~ ")";
        final switch (rule) {
        case Rule.unknown: return null;
        case Rule.power: return text(seed," ^ (",step," ^ ",arg,")");
        case Rule.geometric: return text(seed,mul,step,"^",arg);
        case Rule.additive: return text(seed,lean ? " + " : "+",arg,mul,step);
        }
    }
    string family() const {
        return text("(fun i : ℕ => ",render("i",true),")");
    }
}
