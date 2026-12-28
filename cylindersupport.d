/// Support inherited from a continuation. The active draw is atom zero.
module qsym.cylindersupport;

import qsym.cylinder : Cond, condition, ns;
import qsym.realdata : Data;
import std.array : replace;

@safe:

/// The term of a guard at the draw and a proof that the expression is
/// zero if that guard fails. The latter still reads the original variables.
private struct Guard {
    Data test;
    string proof;
}

private enum vanish = ns ~ "Vanish.";
private Guard[] under(Guard[] xs, string rule, bool binder = false) {
    foreach (ref x; xs) {
        auto reason = binder ? "(fun _ => " ~ x.proof ~ ")" : x.proof;
        x.proof = "(" ~ vanish ~ rule ~ " " ~ reason ~ ")";
    }
    return xs;
}

/// To bound a sum or both branches of a choice, the guard must apply to
/// both. A product, on the other hand, inherits guards from either side.
private Guard[] common(Guard[] xs, Guard[] ys, string rule) {
    Guard[] both;
    foreach (x; xs) foreach (y; ys) if (x.test == y.test) {
        both ~= Guard(x.test,"(" ~ vanish ~ rule ~ " " ~ x.proof ~ " " ~ y.proof ~ ")");
        break;
    }
    return both;
}

private Guard[] guards(Data c) {
    if (c.head == ".and")
        return under(guards(c.args[0]),"left") ~ under(guards(c.args[1]),"right");
    return [Guard(c,"@false@")];
}

private Guard[] weight(Data w) {
    auto a = w.args;
    switch (w.head) {
        case ns ~ "when": return under(guards(a[0]),"mask");
        case ".mask": return under(guards(a[0]),"mask") ~ under(weight(a[1]),"inside");
        case ".mul": return under(weight(a[0]),"first") ~ under(weight(a[1]),"second");
        case ".add": return common(weight(a[0]),weight(a[1]),"sum");
        default: return null;
    }
}

/// Project the guards across one draw. Keep those which do not use it,
/// and join bounds with a common middle term, as in a ≤ y < b. The new
/// guard a ≤ b need not be sharp since the old tests are still present.
private Guard[] across(Guard[] gs, string rule) {
    static Data outside(Data x) { return x.put(i => i ? Data.atom(i-1) : Data.init); }
    static string whenFalse(Guard g) {
        auto h = g.test.head == ".lt" ? "(" ~ vanish ~ "strict h)" : "h";
        return "(fun h => " ~ g.proof.replace("@false@",h) ~ ")";
    }
    Guard[] kept, left, right;
    foreach (g; gs) {
        auto c = g.test, test = outside(c);
        if (test.known) kept ~= Guard(test,g.proof);
        else if (c.head == ".le" || c.head == ".lt") {
            if (outside(c.args[0]).known) left ~= g;
            if (outside(c.args[1]).known) right ~= g;
        }
    }
    foreach (l; left) next: foreach (r; right) {
        auto a = l.test.args[0], b = l.test.args[1], c = r.test.args[1];
        if (b != r.test.args[0]) continue;
        auto test = Data.of(".le",outside(a),outside(c));
        foreach (g; kept) if (g.test == test) continue next;
        kept ~= Guard(test,"(" ~ vanish ~ rule ~ " " ~ a.toString ~ " " ~ b.toString ~ " " ~ c.toString ~
            " @false@ " ~ whenFalse(l) ~ " " ~ whenFalse(r) ~ ")");
    }
    return kept;
}

private Guard[] alternatives(Data a, Data b, string rule) {
    if (a.head != ".void" && b.head != ".void") return common(support(a),support(b),rule);
    bool first = a.head == ".void";
    auto gs = support(first ? b : a);
    foreach (ref g; gs) {
        auto empty = vanish ~ "empty";
        auto reasons = first ? empty ~ " " ~ g.proof : g.proof ~ " " ~ empty;
        g.proof = "(" ~ vanish ~ rule ~ " " ~ reasons ~ ")";
    }
    return gs;
}

private Guard[] support(Data e) {
    auto a = e.args;
    switch (e.head) {
        case ".draw":
            return under(across(weight(a[0]),"viaWeight"),"density hF rfl",true) ~
                under(across(support(a[1]),"viaBody"),"draw",true);
        case ".scale": return under(weight(a[0]),"weighted hF rfl") ~ under(support(a[1]),"scale");
        case ".add": return alternatives(a[0],a[1],"add");
        case ".choose":
            // An empty alternative is a defined zero, unlike an undefined
            // continuation. The other branch can supply additional guards.
            auto gs = alternatives(a[1],a[2],"choose");
            if (a[2].head == ".void") return under(guards(a[0]),"rejected") ~ gs;
            if (a[1].head == ".void") return under(guards(Data.of(".not",a[0])),"rejectedNot") ~ gs;
            return gs;
        default: return null;
    }
}

/// Only insert missing bounds. The original weight, including any signed
/// or piecewise factors, remains inside and is integrated as usual.
package bool confine(string term, bool lower, bool upper, out Data test, out string proof) {
    // The compactness proof for the continuation checks both branches,
    // including those whose results contribute no leaves.
    import std.algorithm.searching : canFind;
    if (term.canFind(".undefined")) return false;
    Guard[] used;
    foreach (g; support(Data.read(term))) {
        Cond c;
        if (!condition(g.test,c)) continue;
        if (!lower && c.ended(false)) lower = true;
        else if (!upper && c.ended(true)) upper = true;
        else continue;
        used ~= g;
        if (lower && upper) {
            test = used[0].test;
            proof = used[0].proof.replace("@false@","hz");
            if (used.length == 2) {
                test = Data.of(".and",test,g.test);
                proof = "(" ~ vanish ~ "both hz (fun hz => " ~ proof ~ ") (fun hz => " ~ g.proof.replace("@false@","hz") ~ "))";
            }
            return true;
        }
    }
    return false;
}

unittest {
    Data c;
    string h;
    enum bounds = "(.and (.le .zero (.atom 0)) (.le (.atom 0) .one))";
    enum w = "(.mask " ~ bounds ~ " (.term .one))";
    enum point = "(.point [] [(.atom 0)])";
    enum bounded = "(.scale " ~ w ~ " " ~ point ~ ")";
    assert(confine(bounded,false,false,c,h));
    assert(!confine("(.add " ~ bounded ~ " " ~ point ~ ")",false,false,c,h));
    assert(!confine("(.draw " ~ w ~ " " ~ point ~ ")",false,false,c,h));
    assert(!confine("(.scale " ~ w ~ " (.choose " ~ bounds ~ " " ~ point ~ " .undefined))",false,false,c,h));
}
