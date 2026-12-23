module qsym.leantext;

import std.algorithm.searching : canFind, startsWith;
import std.array : join;
import std.ascii : isDigit;
import std.exception : enforce;
import std.uni : isAlpha, isWhite;
import std.utf : decode;

@safe:

/// The terms of Lean that reports show: numerals, arithmetic, applications,
/// tuples, rows and presentations of finite laws. A report composes them as
/// text. Its proof reads them back, so that both are about the same term.
struct LeanTerm {
    enum Kind {
        number, name, apply, typed, tuple, row,
        neg, inv, add, sub, mul, div, pow,
        dirac, scale, sum // of measures
    }
    Kind kind;
    string text;  // the whole term, with its parentheses
    string token; // a numeral, a name, or the type of a typed term
    LeanTerm[] args;

    /// Equal terms up to spaces, parentheses and types of numerals.
    string key() const {
        string[] parts;
        foreach (ref a; args) parts ~= a.key;
        with (Kind) final switch (kind) {
            case number, name: return token;
            case typed: return parts[0];
            case apply: return "(" ~ parts.join(" ") ~ ")";
            case tuple: return "(" ~ parts.join(",") ~ ")";
            case row: return "[" ~ parts.join(",") ~ "]";
            case neg: return "(-" ~ parts[0] ~ ")";
            case inv: return parts[0] ~ "⁻¹";
            case dirac: return "(δ " ~ parts[0] ~ ")";
            case add: return "(" ~ parts.join("+") ~ ")";
            case sub: return "(" ~ parts.join("-") ~ ")";
            case mul: return "(" ~ parts.join("*") ~ ")";
            case div: return "(" ~ parts.join("/") ~ ")";
            case pow: return "(" ~ parts.join("^") ~ ")";
            case scale: return "(" ~ parts.join("•") ~ ")";
            case sum: return "(" ~ parts.join("⊕") ~ ")";
        }
    }
}

/// Read a complete term. Whatever is no term of the kinds above is an error.
LeanTerm readLean(string source) {
    auto reader = Reader(source);
    auto term = reader.term(0);
    reader.space();
    enforce(reader.at == source.length,"unread Lean text: " ~ source[reader.at .. $]);
    return term;
}

private struct Reader {
    string source;
    size_t at, end; // and where the last token ended
    uint depth;

    void space() {
        while (at < source.length) {
            size_t next = at;
            if (!isWhite(decode(source,next))) return;
            at = next;
        }
    }
    bool looking(string token) {
        space();
        return source[at .. $].startsWith(token);
    }
    bool accept(string token) {
        if (!looking(token)) return false;
        end = at += token.length;
        return true;
    }
    void expect(string token) {
        enforce(accept(token),"expected " ~ token ~ " in Lean text: " ~ source[at .. $]);
    }

    private static struct Operator {
        string token;
        LeanTerm.Kind kind;
        int left, right; // binding strength on the two sides
    }
    // The longer tokens stand first.
    private static immutable Operator[] operators = [
        Operator("+ᵐ",LeanTerm.Kind.sum,65,66), Operator("•ᵐ",LeanTerm.Kind.scale,71,70),
        Operator("+",LeanTerm.Kind.add,65,66), Operator("-",LeanTerm.Kind.sub,65,66),
        Operator("*",LeanTerm.Kind.mul,70,71), Operator("/",LeanTerm.Kind.div,70,71),
        Operator("^",LeanTerm.Kind.pow,76,75)];

    LeanTerm term(int strength) {
        enforce(++depth < 512,"Lean text is nested too deeply");
        scope(exit) --depth;
        space();
        auto start = at;
        int own = 1024; // the strength of the term that has been read
        LeanTerm left;
        LeanTerm made(LeanTerm.Kind kind, LeanTerm[] args) {
            return LeanTerm(kind,source[start .. end],null,args);
        }
        if (accept("δᵐ")) { left = made(LeanTerm.Kind.dirac,[term(80)]); own = 80; }
        else if (accept("-")) { left = made(LeanTerm.Kind.neg,[term(75)]); own = 75; }
        else left = application(own);
        for (bool more = true; more;) {
            more = false;
            foreach (op; operators) if (looking(op.token)) {
                // The strength of the whole: a power and a scaling associate to the right.
                auto level = op.left < op.right ? op.left : op.right;
                if (level < strength || own < op.left) return left;
                accept(op.token);
                left = made(op.kind,[left,term(op.right)]);
                own = level;
                more = true;
                break;
            }
        }
        return left;
    }

    private bool startsArgument() {
        space();
        if (at == source.length) return false;
        size_t next = at;
        auto c = decode(source,next);
        if (c == '(' || c == '⟨' || isAlpha(c) && c != 'δ' || c < 128 && isDigit(cast(char)c)) return !looking("fun ");
        return c == '.' && next < source.length && isAlpha(source[next]) || source[at .. $].startsWith("![");
    }

    LeanTerm application(out int own) {
        space();
        auto start = at;
        auto head = postfix();
        LeanTerm[] parts = [head];
        own = 1024;
        while (startsArgument()) parts ~= postfix();
        if (parts.length == 1) return head;
        own = 1022;
        return LeanTerm(LeanTerm.Kind.apply,source[start .. end],null,parts);
    }

    // Lean gives ⁻¹ the greatest strength: f x⁻¹ is f (x⁻¹).
    LeanTerm postfix() {
        space();
        auto start = at;
        auto x = primary();
        while (accept("⁻¹")) x = LeanTerm(LeanTerm.Kind.inv,source[start .. end],null,[x]);
        return x;
    }

    private LeanTerm[] items(string close) {
        LeanTerm[] list;
        if (accept(close)) return list;
        do list ~= term(0); while (accept(","));
        expect(close);
        return list;
    }

    // The text up to the closing parenthesis, which is read as well.
    private string closing() {
        auto start = at;
        for (uint open = 1;; ++at) {
            enforce(at < source.length,"unterminated Lean text");
            if (source[at] == '(') ++open;
            else if (source[at] == ')' && !--open) break;
        }
        end = ++at;
        return source[start .. at-1];
    }

    LeanTerm primary() {
        space();
        enforce(at < source.length,"unexpected end of Lean text");
        auto start = at;
        if (accept("![")) {
            auto list = items("]");
            return LeanTerm(LeanTerm.Kind.row,source[start .. end],null,list);
        }
        if (accept("(")) {
            if (accept(")")) return LeanTerm(LeanTerm.Kind.tuple,source[start .. end]);
            if (looking("fun ")) { // a function is known by its text
                closing();
                return LeanTerm(LeanTerm.Kind.name,source[start .. end],source[start .. end]);
            }
            auto x = term(0);
            if (accept(":")) {
                space();
                auto type = closing();
                return LeanTerm(LeanTerm.Kind.typed,source[start .. end],type,[x]);
            }
            if (accept(",")) {
                LeanTerm[] list = [x];
                list ~= items(")");
                return LeanTerm(LeanTerm.Kind.tuple,source[start .. end],null,list);
            }
            expect(")");
            x.text = source[start .. end]; // with its parentheses
            return x;
        }
        if (isDigit(source[at])) {
            while (at < source.length && isDigit(source[at])) ++at;
            end = at;
            return LeanTerm(LeanTerm.Kind.number,source[start .. end],source[start .. end]);
        }
        for (;;) {
            size_t next = at;
            if (at == source.length) break;
            auto c = decode(source,next);
            if (!(isAlpha(c) || c == '_' || c == '.' || c == '\'' || c >= '₀' && c <= '₉' ||
                  at > start && c < 128 && isDigit(cast(char)c))) break;
            at = next;
        }
        enforce(at > start,"unsupported Lean text: " ~ source[start .. $]);
        end = at;
        return LeanTerm(LeanTerm.Kind.name,source[start .. end],source[start .. end]);
    }
}

unittest {
    import std.exception : assertThrown;
    string key(string s) { return readLean(s).key; }
    assert(key("(1/3) •ᵐ δᵐ (0) +ᵐ (2/3) •ᵐ δᵐ (3)") == "(((1/3)•(δ 0))⊕((2/3)•(δ 3)))");
    assert(key("-1/2") == "((-1)/2)");
    assert(key("-x^2") == "(-(x^2))");
    assert(key("a-b-c") == "((a-b)-c)");
    assert(key("2^3^4") == "(2^(3^4))");
    assert(key("(Real.sqrt (((2 : ℝ) * Real.pi)))⁻¹ * Real.exp (-1)") == "((Real.sqrt (2*Real.pi))⁻¹*(Real.exp (-1)))");
    assert(key("f x⁻¹") == "(f x⁻¹)");
    assert(key("(true, (-3, ![1/3]))") == "(true,((-3),[(1/3)]))");
    assert(key("()") == "()" && key("![]") == "[]");
    assert(key("δᵐ (δᵐ .zero)") == "(δ (δ .zero))");
    assert(key("(ξ.natural 0) + (1)") == "((ξ.natural 0)+1)");
    assert(readLean("(Real.exp (-3))").text == "(Real.exp (-3))");
    assert(readLean("δᵐ (fun _ => some (δᵐ (2)))").args[0].token == "(fun _ => some (δᵐ (2)))");
    assertThrown(readLean("fun x => x"));
    assertThrown(readLean("(1"));
    assertThrown(readLean("1 2)"));
}
