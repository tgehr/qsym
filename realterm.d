module qsym.realterm;

import qsym.ir : Rational;
import qsym.leantext : LeanTerm, readLean;
import std.array : join;
import std.conv : text, to;
import std.exception : enforce;
import std.string : strip;

@safe:

/// A real expression of Lean, and the same as data of `RealTerm`. Over the
/// atoms the data denote the expression as it is written, by definition.
struct RealForm {
    string expression, term;
    bool number;    // with the value `value`
    Rational value;
    bool positive;  // by its form and the signs of the atoms
}

/// The numeral, quotient or negative that a rational number is shown as.
RealForm rationalForm(Rational q) {
    static string whole(string digits) {
        return digits == "0" ? ".zero" : digits == "1" ? ".one" : "(.nat " ~ digits ~ ")";
    }
    auto n = q.numerator;
    auto top = n < 0 ? "(.neg " ~ whole(to!string(-n)) ~ ")" : whole(to!string(n));
    auto term = q.integral ? top : "(.div " ~ top ~ " " ~ whole(to!string(q.denominator)) ~ ")";
    return RealForm("(" ~ q.toString ~ ")",term,true,q,q > Rational(0));
}

/// An expression that can stand as an operand or as an argument.
string grouped(string expression) {
    bool plain = true, closed = expression.length && expression[0] == '(';
    uint open;
    foreach (i,c; expression) {
        if (c == '(') ++open;
        else if (c == ')' && !--open && i+1 < expression.length) closed = false;
        if (c == ' ' || c == '-' || c == '(') plain = false;
    }
    return plain || closed ? expression : "(" ~ expression ~ ")";
}

/// The atoms of real expressions: everything that is no arithmetic. Equal
/// atoms have one index, also where their arguments are written differently.
struct RealTerms {
    static struct Atom {
        string expression, sign; // a proof that it is positive, or nothing
        RealForm argument;       // of a function
    }
    Atom[] atoms;
    private size_t[string] indices;

    /// Read an expression as it is shown.
    RealForm read(string source) { return read(readLean(source)); }

    RealForm read(LeanTerm t) {
        with (LeanTerm.Kind) switch (t.kind) {
            case number:
                auto q = rationalForm(Rational(t.token));
                q.expression = t.text;
                return q;
            case typed:
                auto type = t.token.strip;
                if (type == "ℝ") {
                    auto x = t.args[0].kind == typed ? cast_(t.args[0]) : read(t.args[0]);
                    x.expression = t.text;
                    return x;
                }
                return cast_(t);
            case neg: return shown(negated(read(t.args[0])),t);
            case inv: return shown(inverted(read(t.args[0])),t);
            case add: return shown(added(read(t.args[0]),read(t.args[1])),t);
            case sub: return shown(subtracted(read(t.args[0]),read(t.args[1])),t);
            case mul: return shown(multiplied(read(t.args[0]),read(t.args[1])),t);
            case div: return shown(divided(read(t.args[0]),read(t.args[1])),t);
            case pow:
                if (t.args[1].kind == number) return shown(raised(read(t.args[0]),to!uint(t.args[1].token)),t);
                break;
            case name:
                return atom(t.token,t.text,t.token == "Real.pi" ? "Real.pi_pos" : null);
            case apply:
                if (t.args.length == 2 && t.args[0].kind == name && known(t.args[0].token))
                    return shown(apply_(t.args[0].token,read(t.args[1]),t.text),t);
                break;
            default: enforce(false,"no real expression: " ~ t.text);
        }
        return atom(t.key,t.text,null);
    }

    private static RealForm shown(RealForm x, ref LeanTerm t) {
        x.expression = t.text;
        return x;
    }

    // The embedding of a literal of an exact sort.
    private RealForm cast_(LeanTerm t) {
        auto type = t.token.strip;
        RealTerms closed;
        auto x = closed.read(t.args[0]);
        if (closed.atoms.length || !x.number) return atom(t.key,t.text,null);
        auto sort = type == "ℕ" ? "nat" : type == "ℤ" ? "int" : "rat";
        enforce(sort != "rat" || type == "ℚ","no exact number: " ~ t.text);
        return RealForm(t.text,"(." ~ sort ~ " (" ~ x.value.toString ~ "))",true,x.value,x.value > Rational(0));
    }

    private static bool known(string f) { return f == "Real.exp" || f == "Real.sqrt" || f == "Real.log"; }

    /// An elementary function of an expression. An atom keeps the argument
    /// that it was met with first.
    RealForm apply_(string f, RealForm x, string expression = null) {
        auto key = f ~ " " ~ (x.number ? x.value.toString : x.term);
        if (key !in indices) {
            string sign;
            if (f == "Real.exp") sign = "(Real.exp_pos _)";
            else if (f == "Real.sqrt" && x.positive) sign = "(Real.sqrt_pos.2 " ~ positive(x) ~ ")";
            atom(key,expression.length ? expression : "(" ~ f ~ " " ~ grouped(x.expression) ~ ")",sign);
            atoms[$-1].argument = x;
        }
        return at(indices[key]);
    }

    RealForm atom(string key, string expression, string sign) {
        if (key !in indices) {
            indices[key] = atoms.length;
            atoms ~= Atom(expression,sign);
        }
        return at(indices[key]);
    }

    /// The argument of an atom that is a function of one.
    RealForm argument(RealForm atom) const {
        foreach (i, ref x; atoms) if (atom.term == text("(.atom ",i,")")) return x.argument;
        assert(0);
    }

    private RealForm at(size_t i) {
        return RealForm(atoms[i].expression,text("(.atom ",i,")"),false,Rational.init,atoms[i].sign.length != 0);
    }

    static RealForm added(RealForm x, RealForm y) {
        return combine("add"," + ",x,y,x.number && y.number ? x.value + y.value : Rational.init,x.positive && y.positive);
    }
    static RealForm subtracted(RealForm x, RealForm y) {
        return combine("sub"," - ",x,y,x.number && y.number ? x.value - y.value : Rational.init,false);
    }
    static RealForm multiplied(RealForm x, RealForm y) {
        return combine("mul"," * ",x,y,x.number && y.number ? x.value * y.value : Rational.init,x.positive && y.positive);
    }
    static RealForm divided(RealForm x, RealForm y) {
        enforce(!y.number || !y.value.zero,"division by zero");
        return combine("div"," / ",x,y,x.number && y.number ? x.value / y.value : Rational.init,x.positive && y.positive);
    }
    private static RealForm combine(string name, string op, RealForm x, RealForm y, Rational q, bool positive) {
        return RealForm("(" ~ grouped(x.expression) ~ op ~ grouped(y.expression) ~ ")","(." ~ name ~ " " ~ x.term ~ " " ~ y.term ~ ")",
                        x.number && y.number,q,positive);
    }
    static RealForm negated(RealForm x) {
        return RealForm("(-" ~ grouped(x.expression) ~ ")","(.neg " ~ x.term ~ ")",x.number,-x.value);
    }
    static RealForm inverted(RealForm x) {
        enforce(!x.number || !x.value.zero,"division by zero");
        return RealForm(grouped(x.expression) ~ "⁻¹","(.inv " ~ x.term ~ ")",x.number,x.number ? x.value.inverse : Rational.init,x.positive);
    }
    static RealForm raised(RealForm x, uint n) {
        auto q = Rational(1);
        if (x.number) foreach (_; 0 .. n) q = q * x.value;
        return RealForm(text("(",grouped(x.expression)," ^ ",n,")"),text("(.pow ",x.term," ",n,")"),x.number,q,x.positive);
    }

    /// The atoms as a list of reals.
    string list() const {
        string[] e;
        foreach (ref a; atoms) e ~= a.expression;
        return "[" ~ e.join(", ") ~ "]";
    }

    /// A proof that an expression is positive, which its form shows.
    string positive(RealForm x) const {
        enforce(x.positive,"an expression that is positive by its form: " ~ x.expression);
        string[] known;
        string proof = "trivial";
        foreach (ref a; atoms) known ~= a.sign.length ? "true" : "false";
        foreach_reverse (ref a; atoms) if (a.sign.length) proof = "⟨" ~ a.sign ~ ", " ~ proof ~ "⟩";
        return "(RealTerm.positive " ~ list() ~ " [" ~ known.join(", ") ~ "] " ~ proof ~ " " ~ x.term ~ " rfl)";
    }

    /// A proof that two forms of a value are equal.
    string equal(RealForm x, RealForm y) const {
        return "(RealTerm.equal " ~ list() ~ " " ~ x.term ~ " " ~ y.term ~ " rfl)";
    }
}

/// Proofs about closed real expressions as they are shown, by computation on
/// their data. Nothing is returned where the forms do not decide the claim.
struct Closed {
    static string positive(string x) {
        RealTerms reals;
        auto v = reals.read(x);
        return v.positive ? reals.positive(v) : null;
    }
    static string nonnegative(string x) {
        RealTerms reals;
        auto v = reals.read(x);
        return v.positive ? "(le_of_lt " ~ reals.positive(v) ~ ")" : v.number && v.value.zero ? atMost("0",x) : null;
    }
    static string equal(string x, string y) {
        RealTerms reals;
        auto v = reals.read(x), w = reals.read(y);
        return reals.equal(v,w);
    }
    static string less(string x, string y) { return ordered(x,y,true); }
    static string atMost(string x, string y) { return ordered(x,y,false); }
    static string differ(string x, string y) {
        RealTerms reals;
        auto v = reals.read(x), w = reals.read(y);
        return v.number && w.number && v.value != w.value ? "(RealTerm.differ [] " ~ v.term ~ " " ~ w.term ~ " rfl)" : null;
    }
    private static string ordered(string x, string y, bool strict) {
        RealTerms reals;
        auto v = reals.read(x), w = reals.read(y);
        if (!v.number || !w.number || !(v.value < w.value || !strict && v.value == w.value)) return null;
        return "(RealTerm." ~ (strict ? "less" : "atMost") ~ " [] " ~ v.term ~ " " ~ w.term ~ " rfl)";
    }
}

unittest {
    RealTerms reals;
    auto x = reals.read("(1/3)");
    assert(x.term == "(.div .one (.nat 3))" && x.number && x.value.toString == "1/3" && x.positive);
    assert(rationalForm(Rational(-1)/Rational(2)).term == "(.div (.neg .one) (.nat 2))");
    assert(reals.read("-1/2").term == "(.div (.neg .one) (.nat 2))");
    auto e = reals.read("(Real.sqrt (((2 : ℝ) * Real.pi)))⁻¹ * Real.exp (-1/2)");
    assert(e.term == "(.mul (.inv (.atom 1)) (.atom 2))" && e.positive && !e.number);
    assert(reals.list == "[Real.pi, (Real.sqrt (((2 : ℝ) * Real.pi))), Real.exp (-1/2)]");
    // One atom for equal arguments.
    assert(reals.read("Real.exp (-(1/2))").term == "(.atom 2)");
    assert(!reals.read("1 - Real.exp (-1)").positive);
    assert(reals.read("((3 : ℤ) : ℝ)").term == "(.int (3))");
    assert(reals.read("(x : ℝ) + 1").term == "(.add (.atom 4) .one)");
    assert(grouped("f x") == "(f x)" && grouped("(f x)⁻¹") == "((f x)⁻¹)" && grouped("(a+b)") == "(a+b)" && grouped("-1") == "(-1)");
}
