/// Proof terms in which a part that occurs more than once has a name. This
/// makes them shorter, and Lean checks the part once. The time to parse a
/// declaration grows faster than its length.
module qsym.sharedproof;

import std.algorithm.searching : canFind, findSplit, startsWith;
import std.array : appender, split;
import std.conv : text;
import std.string : indexOf;

@safe:

/// The proof with `have` in front for such parts. They are applications of
/// lemmas whose arguments say what is proved, and they do not depend on
/// variables of functions inside of the proof. A lemma about a value that
/// does not matter, as `mask_false _ h`, does not say which value it is.
package string withNames(string proof, string name = "e") {
    enum least = 60; // bytes

    // The groups in brackets, with numbers for those inside of them, and the
    // variables of functions that are free there.
    static struct Group { string[] parts; size_t[] inner; string[] free; size_t length, uses, named; bool open; }
    Group[] all;
    size_t[string] known;
    string[] variables = bound(proof);
    size_t at;
    // From behind the bracket to the one that closes it, or to the end.
    size_t group() {
        Group g;
        auto from = at;
        for (;; ++at) {
            if (at < proof.length && proof[at] != '(' && proof[at] != ')') continue;
            g.parts ~= proof[from .. at];
            if (at == proof.length || proof[at] == ')') break;
            ++at;
            g.inner ~= group();
            from = at+1;
        }
        string key;
        string[] own;
        g.open = g.parts[0].startsWith("Known.") && g.parts[0].findSplit(" ")[2].startsWith("_ ");
        foreach (i, p; g.parts) {
            auto x = i ? &all[g.inner[i-1]] : null;
            key ~= i ? text("(",g.inner[i-1],")",p) : p;
            g.length += p.length+(i ? x.length+2 : 0);
            if (i && x.open) g.open = true;
            foreach (w; words(p) ~ (i ? x.free : null)) if (variables.canFind(w) && !g.free.canFind(w)) g.free ~= w;
            own ~= bound(p);
        }
        if (auto i = key in known) return *i;
        string[] free;
        foreach (w; g.free) if (!own.canFind(w)) free ~= w;
        g.free = free;
        foreach (i; g.inner) ++all[i].uses;
        all ~= g;
        return known[key] = all.length-1;
    }
    auto root = group();
    string[] lines;
    string written(size_t i) {
        auto g = &all[i];
        if (g.named) return text(name,g.named);
        auto s = appender!string;
        foreach (k, p; g.parts) {
            if (k) s ~= written(g.inner[k-1]);
            s ~= p;
        }
        if (i == root) return s.data;
        auto t = "(" ~ s.data ~ ")";
        if (g.uses < 2 || g.free.length || g.open || g.length < least || !g.parts[0].startsWith("Known.reads_") && !g.parts[0].startsWith("Known.entry ")) return t;
        lines ~= t;
        g.named = lines.length;
        return text(name,lines.length);
    }
    auto body_ = written(root);
    string s;
    foreach (i, l; lines) s ~= text("have ",name,i+1," := ",l,";\n        ");
    return s ~ body_;
}

// The variables of functions in a text.
private string[] bound(string s) {
    string[] xs;
    for (;;) {
        auto i = s.indexOf("fun ");
        if (i < 0) return xs;
        s = s[i+4 .. $];
        auto end = s.indexOf("=>");
        if (end < 0) return xs;
        auto names = s[0 .. end], type = names.indexOf(':');
        foreach (x; (type < 0 ? names : names[0 .. type]).split) if (x != "_") xs ~= x;
        s = s[end .. $];
    }
}
// The names in a text.
private string[] words(string s) {
    static bool letter(char c) { return c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9' || c == '_' || c == '.' || c == '\'' || c >= 0x80; }
    string[] xs;
    size_t from;
    foreach (i, c; s ~ " ") if (!letter(c)) {
        if (i > from) xs ~= s[from .. i];
        from = i+1;
    }
    return xs;
}

unittest {
    enum entry = "(Known.entry (rfl : some ![(j + 1), y] = some ![(j + 1), y]) i rfl)", sum = "(Known.reads_addN " ~ entry ~ " " ~ entry ~ ")";
    assert(withNames("f " ~ entry) == "f " ~ entry);
    assert(withNames("f " ~ sum ~ " " ~ sum) == "have e1 := " ~ entry ~ ";\n        have e2 := (Known.reads_addN e1 e1);\n        f e2 e2");
    // What depends on a variable inside, short parts and others stay where they are.
    assert(withNames("f (fun y => g " ~ sum ~ " " ~ sum ~ ")") == "f (fun y => g " ~ sum ~ " " ~ sum ~ ")");
    assert(withNames("f (fun x => g " ~ entry ~ " " ~ entry ~ ")") == "have e1 := " ~ entry ~ ";\n        f (fun x => g e1 e1)");
    assert(withNames("f (Known.reads_int x) (Known.reads_int x)") == "f (Known.reads_int x) (Known.reads_int x)");
    enum open = "(Known.reads_value (Known.mask_false _ (Known.zeroZ entry (RealTerm.equal [] .zero .zero rfl))) Nat.cast_zero)";
    assert(withNames("f " ~ open ~ " " ~ open) == "f " ~ open ~ " " ~ open);
    enum closed = "(Known.reads_value entry (Nat.cast_add.trans (congrArg₂ (fun p q : ℝ => p + q) rfl rfl)))";
    assert(withNames("f " ~ closed ~ " " ~ closed) == "have e1 := " ~ closed ~ ";\n        f e1 e1");
}
