module qsym.machineproof;

import qsym.automaton : Automaton, MachineLaw, machineLaw, exactMachineLength;
import qsym.number : Rational;
import std.conv : text, to;
import std.string : join, replace;

@safe:

private enum ns = "Distribution.Automaton.";
private enum product = "Distribution.IndependentProduct.";

// The matrix lemmas take natural weights. Keep their casts explicit,
// including at zero and one where a real numeral has a different definition.
private string leanReal(string n) {
    return "((" ~ n ~ " : ℕ) : ℝ)";
}

private string ratio(string num, string den) {
    return "(" ~ leanReal(num) ~ " / " ~ leanReal(den) ~ ")";
}

/// The same probability expression and replay are used by the table
/// command and by observations on a composed product and search kernel.
package struct MachineCertificate {
    string definitions, word, q, p, sum, event, term, value, miss;
    /// That `miss` is the rest of one.
    string complement;

    string displayed() const {
        return "(some (" ~ product ~ "two (" ~ miss ~ ") (" ~ value ~ ") false true))";
    }

    string proof() const {
        return definitions ~ "have result := " ~ term;
    }
}

private string vector(string[] fields) {
    return "![" ~ fields.join(", ") ~ "]";
}

/// N is the length in Lean. Only literal lengths are candidates for exact
/// evaluation. The symbolic certificate also checks every entry of M.
package MachineCertificate machineCertificate(Automaton machine, Rational p, string N,
        string pattern, bool substring, bool concrete, bool standalone = false) {
    MachineCertificate c;
    auto n = machine.next.length, start = machine.start.to!string;
    auto state = text("Fin ",n);
    string[] zero, one, accepting, bits;
    foreach (i,row; machine.next) {
        zero ~= row[0].to!string;
        one ~= row[1].to!string;
        accepting ~= machine.accepting[i] ? "true" : "false";
    }
    foreach (b; pattern) bits ~= b == '1' ? "true" : "false";
    c.word = "[" ~ bits.join(", ") ~ "]";
    auto step = "fun i b => (if b then " ~ vector(one) ~ " else " ~ vector(zero) ~ ") i";
    auto accept = vector(accepting);
    auto stepType = state ~ " → Bool → " ~ state, acceptType = state ~ " → Bool";
    if (standalone || !substring)
        c.definitions = "let step : " ~ stepType ~ " := " ~ step ~ "\n  " ~
            "let accept : " ~ acceptType ~ " := " ~ accept ~ "\n  ";
    // In a composed proof the names refer to local lets. Feed the closed
    // tables to the verifier so Lean can reduce natural arithmetic directly.
    auto tables = standalone ? "step accept" :
        "(" ~ step ~ " : " ~ stepType ~ ") (" ~ accept ~ " : " ~ acceptType ~ ")";
    auto a = (p.denominator - p.numerator).to!string;
    auto b = p.numerator.to!string, den = p.denominator.to!string;
    c.q = ratio(a,den);
    c.p = ratio(b,den);
    auto args = N ~ " " ~ c.q ~ " " ~ c.p ~ " " ~ tables ~ " " ~ start;
    auto nums = N ~ " " ~ a ~ " " ~ b ~ " " ~ den ~ " " ~ tables ~ " " ~ start;
    c.sum = "(" ~ ns ~ "ratio_sum " ~ a ~ " " ~ b ~ " " ~ den ~ " rfl)";
    string law;
    if (substring) {
        c.event = "(" ~ ns ~ "contains " ~ c.word ~ ")";
        law = ns ~ "substring_law " ~ args ~ " " ~ c.word ~
            " (fun s => " ~ c.word ~ ".take s.val) " ~ c.sum ~ " (of_decide_eq_true rfl)";
    } else {
        c.event = "(fun xs => accept (xs.foldl step " ~ start ~ "))";
        law = ns ~ "law " ~ args ~ " " ~ c.sum;
    }
    auto weights = machineLaw(machine,[Rational(1)-p,p]);
    string verification;
    if (concrete && exactMachineLength(n,p,N.to!ulong)) {
        auto r = weights.probability(N.to!ulong);
        auto num = r.numerator.to!string, total = r.denominator.to!string;
        auto other = (r.denominator-r.numerator).to!string;
        c.value = ratio(num,total);
        c.miss = ratio(other,total);
        verification = ns ~ "probability_eq " ~ nums ~ " " ~ num ~ " " ~ total ~ " rfl";
        c.complement = "(" ~ ns ~ "one_sub_ratio " ~ num ~ " " ~ total ~ " " ~ other ~ " rfl)";
    } else {
        string[] rows, indicator;
        foreach (i,row; weights.matrix) {
            string[] entries;
            foreach (v; row) entries ~= v.to!string;
            rows ~= vector(entries);
            indicator ~= machine.accepting[i] ? "1" : "0";
        }
        auto matrix = "(Matrix.of " ~ vector(rows) ~ " : Matrix (" ~ state ~ ") (" ~ state ~ ") ℕ)";
        c.value = "(((" ~ matrix ~ " ^ " ~ N ~ ").mulVec " ~ vector(indicator) ~
            " " ~ start ~ " : ℕ) : ℝ) / " ~ leanReal(den) ~ "^" ~ N;
        c.miss = "1 - " ~ c.value;
        verification = ns ~ "probability_matrix " ~ nums ~ " " ~ matrix ~ " " ~
            vector(indicator) ~ " (of_decide_eq_true rfl)";
        c.complement = "rfl";
    }
    c.term = ns ~ "report_probability\n    (" ~ law ~ ")\n    (" ~ verification ~ ")\n    " ~ c.complement;
    return c;
}

string machineProof(Automaton machine, Rational p, string length, string pattern, bool substring) {
    auto c = machineCertificate(machine,p,length,pattern,substring,length != "n",true);
    auto header = "import QSym.AutomatonPower\n\nnamespace QSym.MachineQuery\n" ~
        "set_option maxHeartbeats 4000000\nset_option maxRecDepth 4096\n\n";
    auto definitions = c.definitions.replace("let ", "def ").replace("\n  ","\n");
    auto source = product ~ "product " ~ length ~ " " ~ c.q ~ " " ~ c.p ~ " false true " ~ c.event;
    return header ~ definitions ~ "\ntheorem reported" ~ (length == "n" ? " (n : ℕ)" : "") ~ " :\n" ~
        "    Distribution.TotalEq (" ~ source ~ ")\n      " ~ c.displayed ~ " :=\n  " ~
        c.term ~ "\n#qsym_check_axioms reported\n\nend QSym.MachineQuery\n";
}
