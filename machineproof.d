module qsym.machineproof;

import qsym.automaton : Automaton, MachineLaw, machineLaw, exactMachineLength;
import qsym.number : Rational;
import std.conv : text, to;
import std.string : join, replace;

@safe:

private enum ns = "Distribution.Automaton.";
private enum product = "Distribution.IndependentProduct.";
private enum casts = "simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using ";

/// The same probability expression and replay are used by the table
/// command and by observations on a composed product and search kernel.
package struct MachineCertificate {
    string definitions, word, q, p, event, check, value, miss, showMiss;

    string displayed() const {
        return "(some (" ~ product ~ "two (" ~ miss ~ ") (" ~ value ~ ") false true))";
    }

    string proof() const {
        return definitions ~ check ~ "\n  rw [weight" ~ (showMiss.length ? ", complement" : "") ~ "] at result";
    }
}

private string vector(string[] fields) {
    return "![" ~ fields.join(", ") ~ "]";
}

/// N is the length in Lean. Only literal lengths are candidates for exact
/// evaluation. The symbolic certificate also checks every entry of M.
package MachineCertificate machineCertificate(Automaton machine, Rational p, string N,
        string pattern, bool substring, bool concrete) {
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
    c.definitions = "let step : " ~ state ~ " → Bool → " ~ state ~ " := fun i b =>\n" ~
        "    (if b then " ~ vector(one) ~ " else " ~ vector(zero) ~ ") i\n" ~
        "  let accept : " ~ state ~ " → Bool := " ~ vector(accepting) ~ "\n  ";
    auto a = (p.denominator - p.numerator).to!string;
    auto b = p.numerator.to!string, den = p.denominator.to!string;
    c.q = "(" ~ a ~ "/" ~ den ~ ")";
    c.p = "(" ~ b ~ "/" ~ den ~ ")";
    auto args = N ~ " " ~ c.q ~ " " ~ c.p ~ " step accept " ~ start;
    auto nums = N ~ " " ~ a ~ " " ~ b ~ " " ~ den ~ " step accept " ~ start;
    string law;
    if (substring) {
        c.event = "(" ~ ns ~ "contains " ~ c.word ~ ")";
        law = ns ~ "substring_law " ~ args ~ " " ~ c.word ~
            " (fun s => " ~ c.word ~ ".take s.val) (by norm_num) (by decide)";
    } else {
        c.event = "(fun xs => accept (xs.foldl step " ~ start ~ "))";
        law = ns ~ "law " ~ args ~ " (by norm_num)";
    }
    auto weights = machineLaw(machine,[Rational(1)-p,p]);
    c.check = "have result := " ~ law ~ "\n  ";
    string verification;
    if (concrete && exactMachineLength(n,p,N.to!ulong)) {
        auto r = weights.probability(N.to!ulong);
        auto num = r.numerator.to!string, total = r.denominator.to!string;
        auto other = (r.denominator-r.numerator).to!string;
        c.value = "(" ~ num ~ " : ℝ)/" ~ total;
        c.miss = "(" ~ other ~ " : ℝ)/" ~ total;
        verification = ns ~ "probability_eq " ~ nums ~ " " ~ num ~ " " ~ total ~ " (by decide +kernel)";
        c.showMiss = "\n  have complement : 1 - " ~ c.value ~ " = " ~ c.miss ~ " := by\n    " ~
            casts ~ ns ~ "one_sub_ratio " ~ num ~ " " ~ total ~ " " ~ other ~ " (by decide +kernel)";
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
            " " ~ start ~ " : ℕ) : ℝ) / (" ~ den ~ " : ℝ)^" ~ N;
        c.miss = "1 - " ~ c.value;
        verification = ns ~ "probability_matrix " ~ nums ~ " " ~ matrix ~ " " ~
            vector(indicator) ~ " (by decide +kernel)";
    }
    c.check ~= "have weight : " ~ ns ~ "probability " ~ args ~ " = " ~ c.value ~
        " := by\n    " ~ casts ~ verification ~ c.showMiss;
    return c;
}

string machineProof(Automaton machine, Rational p, string length, string pattern, bool substring) {
    auto c = machineCertificate(machine,p,length,pattern,substring,length != "n");
    auto header = "import QSym.AutomatonPower\n\nnamespace QSym.MachineQuery\n" ~
        "set_option maxHeartbeats 4000000\nset_option maxRecDepth 4096\n\n";
    auto definitions = c.definitions.replace("let ", "def ").replace("\n  ","\n");
    auto source = product ~ "product " ~ length ~ " " ~ c.q ~ " " ~ c.p ~ " false true " ~ c.event;
    return header ~ definitions ~ "\ntheorem reported" ~ (length == "n" ? " (n : ℕ)" : "") ~ " :\n" ~
        "    Distribution.TotalEq (" ~ source ~ ")\n      " ~ c.displayed ~ " := by\n  " ~
        c.check ~ "\n  rw [weight" ~ (c.showMiss.length ? ", complement" : "") ~ "] at result\n" ~
        "  exact result\n#qsym_check_axioms reported\n\nend QSym.MachineQuery\n";
}
