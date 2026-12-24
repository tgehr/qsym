module qsym.radicals;

import qsym.ir : Rational;
import qsym.realterm : RealForm, RealTerms, rationalForm;
import std.array : join;
import std.bigint : BigInt;
import std.conv : text;

@safe:

/// The atoms of real expressions, written with roots of prime numbers, the
/// root of π and one exponential. Modulo the squares of these roots, products
/// of radicals and of exponentials have one normal form.
///
/// The arguments of the lemmas `…_radical` and `…_ratio` are `arguments`,
/// in this order: the atoms, the new ones, the expressions of the atoms, the
/// relations, the equations of the atoms, and the proofs of the relations.
struct Radicals {
    string arguments;
    private RealTerms basis;
    private string[] relations, known;

    static Radicals of(ref RealTerms reals) {
        Radicals r;
        // One exponential, of which all others are powers: the exponents
        // are multiples of their greatest common divisor.
        Rational unit;
        foreach (ref a; reals.atoms) if (a.name == "Real.exp" && a.argument.number) unit = common(unit,a.argument.value);
        if (unit.zero) unit = Rational(1);
        string[] terms, equations;
        foreach (ref a; reals.atoms) {
            string equation = "rfl";
            auto t = r.written(a,unit,equation);
            terms ~= t.term;
            equations ~= equation;
        }
        string list = r.basis.list, all = "rfl", proofs = "trivial";
        foreach_reverse (e; equations) all = "(congrArg₂ List.cons " ~ e ~ " " ~ all ~ ")";
        foreach_reverse (p; r.known) proofs = "⟨" ~ p ~ ", " ~ proofs ~ "⟩";
        import std.string : replace;
        foreach (i, ref x; r.signs) all = all.replace(text("@sign",i,"@"),r.basis.positive(x));
        all = all.replace("@basis@",list).replace("@relations@","[" ~ r.relations.join(", ") ~ "]").replace("@known@",proofs);
        r.arguments = reals.list ~ " " ~ list ~ " [" ~ terms.join(", ") ~ "] [" ~ r.relations.join(", ") ~ "] " ~ all ~ " " ~ proofs;
        return r;
    }

    private static Rational common(Rational a, Rational b) {
        auto unit = a.denominator*b.denominator, x = a.numerator*b.denominator, y = b.numerator*a.denominator;
        if (x < 0) x = -x;
        if (y < 0) y = -y;
        while (y != 0) { auto t = x % y; x = y; y = t; }
        return Rational(x,unit);
    }

    private RealForm atom(string key, string expression, string sign, string relation, string proof) {
        auto n = basis.atoms.length;
        auto x = basis.atom(key,expression,sign);
        if (basis.atoms.length > n) {
            relations ~= relation;
            known ~= proof;
        }
        return x;
    }
    private RealForm rootOf(BigInt p) {
        auto n = text(p);
        return atom("√" ~ n,"(Real.sqrt ((" ~ n ~ " : ℕ) : ℝ))","(Real.sqrt_pos.2 (RealTerm.less [] .zero (.nat " ~ n ~ ") rfl))",
            "(.square ((" ~ n ~ " : ℕ) : ℚ))","(RealTerm.square_root " ~ n ~ " (of_decide_eq_true rfl))");
    }
    private RealForm rootOfPi() {
        return atom("√π","(Real.sqrt Real.pi)","(Real.sqrt_pos.2 Real.pi_pos)",".unit","(RealTerm.unit_of_pos (Real.sqrt_pos.2 Real.pi_pos))");
    }

    private RealForm written(ref RealTerms.Atom a, Rational unit, ref string equation) {
        if (a.expression == "Real.pi") {
            equation = "RealTerm.pi_square";
            return basis.multiplied(rootOfPi,rootOfPi);
        }
        if (a.name == "Real.exp" && a.argument.number) {
            auto u = rationalForm(unit);
            auto n = (a.argument.value/unit).numerator;
            bool down = n < 0;
            if (down) n = -n;
            if (n < 1 << 30) {
                auto e = atom("exp","(Real.exp " ~ u.expression ~ ")","(Real.exp_pos _)",".unit","(RealTerm.unit_of_pos (Real.exp_pos _))");
                auto power = basis.raised(e,cast(uint)n.toLong);
                equation = "(RealTerm." ~ (down ? "exp_down " : "exp_up ") ~ a.argument.term ~ " " ~ u.term ~ " " ~ text(n) ~ " rfl)";
                return down ? basis.inverted(power) : power;
            }
        }
        if (a.name == "Real.sqrt") {
            auto s = root(a,equation);
            if (s.term.length) return s;
        }
        bool some = a.sign.length != 0;
        return atom(a.expression,a.expression,a.sign,some ? ".unit" : ".free",some ? "(RealTerm.unit_of_pos " ~ a.sign ~ ")" : "trivial");
    }

    // The root of a number times a power of π, as a product of roots.
    private RealForm root(ref RealTerms.Atom a, ref string equation) {
        RealTerms own;
        auto r = own.read(a.argument.expression);
        if (!r.monomial) return RealForm.init;
        auto factor = r.poly.parts[0].factor;
        if (factor <= Rational(0) || own.atoms.length > 1 || own.atoms.length && own.atoms[0].expression != "Real.pi")
            return RealForm.init;
        // √(m/n) = √(m·n)/n, and a prime number in m·n leaves the root in pairs.
        auto square = factor.numerator*factor.denominator, outside = BigInt(1);
        BigInt[] primes;
        for (BigInt p = 2; p*p <= square && p < 4096; p += p == 2 ? 1 : 2) {
            uint count;
            while (square % p == 0) { square /= p; ++count; }
            foreach (_; 0 .. count/2) outside *= p;
            if (count & 1) primes ~= p;
        }
        if (square != 1) primes ~= square; // a prime number, unless it is large
        auto x = rationalForm(Rational(outside,factor.denominator));
        foreach (p; primes) x = basis.multiplied(x,rootOf(p));
        foreach (p; r.poly.parts[0].monomial) {
            auto power = basis.raised(rootOfPi,p.exponent);
            x = basis.multiplied(x,p.variable & 1 ? basis.inverted(power) : power);
        }
        string terms, equations = "rfl";
        if (own.atoms.length) {
            terms = basis.multiplied(rootOfPi,rootOfPi).term;
            equations = "(congrArg₂ List.cons RealTerm.pi_square rfl)";
        }
        signs ~= x;
        equation = text("(RealTerm.root_written @basis@ ",own.list," [",terms,"] @relations@ ",equations," @known@ ",r.term," ",x.term,
            " (le_of_lt @sign",signs.length-1,"@) rfl)");
        return x;
    }
    private RealForm[] signs; // of the roots, in the order of their equations
}
