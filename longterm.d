/// Long declarations in certificates, written so that Lean reads them fast.
///
/// Lean's parser remembers the terms that it has read in a command, and copies
/// this memory when it adds one. So its time grows with the square of the
/// length: it needed 90 s for a proof of 130 kB. A term behind `open … in` is
/// read with a memory of its own, and then 0.2 s are enough for this proof.
module qsym.longterm;

import std.algorithm.searching : any, canFind, endsWith, startsWith;
import std.algorithm.sorting : sort;
import std.array : appender;
import std.string : indexOf, stripLeft;

@safe:

private enum longCommand = 4096, longPart = 1500; // bytes
private enum opened = "open QSym in ";

/// The commands of this code. They start lines with this indentation, and one
/// that is read with `… in` belongs to the next.
package string[] commands(string code, size_t indentation = 0) {
    string[] all;
    size_t from;
    foreach (at; 1 .. code.length+1) {
        if (at < code.length) {
            if (code[at-1] != '\n') continue;
            size_t n;
            while (at+n < code.length && code[at+n] == ' ') ++n;
            if (n != indentation || at+n == code.length || code[at+n] == '\n' || code[from .. at-1].endsWith(" in")) continue;
        }
        all ~= code[from .. at];
        from = at;
    }
    return all;
}

/// The same commands. Long declarations have such parts, which are applications.
package string inParts(string code, size_t indentation = 0) {
    enum group = "qsym_declarations\n";
    static bool declares(string c) {
        c = c.stripLeft;
        auto line = c.indexOf('\n');
        if (line > 0 && c[0 .. line].endsWith(" in")) return declares(c[line .. $]);
        return ["abbrev ","def ","noncomputable ","private ","theorem "].any!(x => c.startsWith(x));
    }
    auto all = appender!string;
    foreach (c; commands(code,indentation)) {
        if (c.length < longCommand) all ~= c;
        else if (c.startsWith(group)) { all ~= group; all ~= inParts(c[group.length .. $],2); }
        else all ~= declares(c) && !tactics(c) ? parts(c) : c;
    }
    return all.data;
}

private immutable keywords = ["by","do","exists","forall","from","fun","have","haveI","if","let","letI","match","nomatch","open","set_option","show","suffices"];
private bool letter(char c) { return c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9' || c == '_' || c == '.' || c == '\'' || c >= 0x80; }

// Tactics can depend on the columns, and this moves the rest of a line.
private bool tactics(string s) {
    for (size_t i;;) {
        auto k = s[i .. $].indexOf("by");
        if (k < 0) return false;
        i += k+2;
        if (i == s.length || !letter(s[i])) if (i == 2 || !letter(s[i-3])) return true;
    }
}

private string parts(string s) {
    // A group in brackets, with its bytes that are not in a part inside of it.
    static struct Group { size_t start, own; bool application; }
    Group[] groups;
    size_t[] starts;
    // The bytes of a bracket at this place, or 0.
    size_t bracket(size_t i, string ascii, char last) {
        if (ascii.canFind(s[i])) return 1;
        return s[i] == '\xE2' && i+2 < s.length && s[i+1] == '\x9F' && s[i+2] == last ? 3 : 0; // ⟨ and ⟩
    }
    // `f …` or `.f …`
    bool applies(size_t i) {
        auto from = i;
        while (i < s.length && letter(s[i])) ++i;
        auto word = s[from .. i];
        return word.length && !(word[0] >= '0' && word[0] <= '9') && word[0] < 0x80 && i < s.length && s[i] == ' ' && !keywords.canFind(word);
    }
    for (size_t i; i < s.length;) {
        if (auto n = bracket(i,"([{",'\xA8')) {
            groups ~= Group(i,0,s[i] == '(' && applies(i+1));
            i += n;
        } else if (auto n = bracket(i,")]}",'\xA9')) {
            if (!groups.length) return s;
            auto g = groups[$-1];
            groups.length--;
            i += n;
            if (g.application && g.own > longPart) {
                starts ~= g.start+1;
                g.own = opened.length;
            }
            if (groups.length) groups[$-1].own += g.own+2*n;
        } else {
            if (groups.length) {
                ++groups[$-1].own;
                if (",:;|".canFind(s[i])) groups[$-1].application = false;
            }
            ++i;
        }
    }
    if (groups.length) return s;
    sort(starts);
    auto all = appender!string;
    size_t from;
    foreach (at; starts) {
        all ~= s[from .. at];
        all ~= opened;
        from = at;
    }
    all ~= s[from .. $];
    return all.data;
}

unittest {
    import std.algorithm.searching : count;
    import std.array : replace, replicate;
    // An application in an application, and so on.
    string nested(string head, size_t n) { return ("(" ~ head ~ " x ").replicate(n) ~ "x" ~ ")".replicate(n); }
    auto proof = nested("Known.reads",1000), code = "theorem a : p :=\n  " ~ proof ~ "\ntheorem b : p := x\n", all = inParts(code);
    assert(all.replace(opened,"") == code);
    assert(all.count(opened) == proof.length/longPart);
    // Constructors are applied, too. A function, a tuple and an argument with a name stay as they are.
    assert(inParts("open A in\nnoncomputable def a : p := " ~ nested(".app",1000) ~ "\n").canFind("(open QSym in .app "));
    foreach (head; ["fun","2.5","A.f, ","f x : A.p","x :="]) {
        auto s = "def a : p := " ~ nested(head,1000) ~ "\n";
        assert(inParts(s) == s);
    }
    assert(inParts("def a : p := " ~ nested("fun y => A.f ⟨x, (A.f y)⟩",1000) ~ "\n").indexOf(opened) < 0);
    assert(inParts("def a : p := " ~ nested("A.f ⟨x, (y : A)⟩",1000) ~ "\n").canFind(opened));
    // Short commands, tactics, and what is not a term.
    foreach (s; ["theorem a : p :=\n  " ~ nested("Known.reads",20) ~ "\n","theorem a : p := by\n  exact " ~ proof ~ "\n","theorem a : p := " ~ proof[1 .. $] ~ "\n"])
        assert(inParts(s) == s);
    assert(!tactics("theorem byte : rugby.by_cases a_by"));
    assert(commands("open A in\ndef a : p :=\n  x\n\n#check a\n") == ["open A in\ndef a : p :=\n  x\n\n","#check a\n"]);
    // Other commands can have names in brackets. There are groups of declarations.
    auto names = "export A " ~ proof ~ "\n", grouped = "qsym_declarations\n  " ~ names ~ "  " ~ code[0 .. $-1].replace("\n","\n  ") ~ "\n";
    assert(inParts(names) == names);
    assert(inParts(grouped).replace(opened,"") == grouped);
    assert(inParts(grouped).startsWith("qsym_declarations\n  " ~ names) && inParts(grouped).canFind(opened));
}
