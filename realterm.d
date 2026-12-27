module qsym.realterm;

import qsym.ir : Rational;
import qsym.leantext : LeanTerm, readLean;
import std.array : join;
import std.bigint : BigInt;
import std.conv : text, to;
import std.exception : enforce;
import std.string : strip;

@safe:

/// A polynomial with rational coefficients, in the normal form of
/// `RealTerm.Poly`: an atom has an even variable, and its inverse the odd one
/// behind it. A product of the two is no number, as the atom may be zero.
struct Polynomial {
    static struct Power { size_t variable; uint exponent; }
    static struct Part { Power[] monomial; Rational factor; }
    Part[] parts; // in the order of their monomials, without zeros
    bool known;   // unless it was too large

    private enum limit = 4096;

    static Polynomial number(Rational q) { return q.zero ? Polynomial(null,true) : Polynomial([Part(null,q)],true); }
    static Polynomial variable(size_t v) { return Polynomial([Part([Power(v,1)],Rational(1))],true); }

    private static int compare(const Power[] x, const Power[] y) {
        foreach (i; 0 .. x.length < y.length ? x.length : y.length) {
            if (x[i].variable != y[i].variable) return x[i].variable < y[i].variable ? -1 : 1;
            if (x[i].exponent != y[i].exponent) return x[i].exponent < y[i].exponent ? -1 : 1;
        }
        return x.length < y.length ? -1 : x.length > y.length;
    }
    private static Power[] product(Power[] x, Power[] y) {
        Power[] z;
        while (x.length && y.length) {
            if (x[0].variable == y[0].variable) {
                z ~= Power(x[0].variable,x[0].exponent+y[0].exponent);
                x = x[1 .. $];
                y = y[1 .. $];
            } else if (x[0].variable < y[0].variable) { z ~= x[0]; x = x[1 .. $]; }
            else { z ~= y[0]; y = y[1 .. $]; }
        }
        return z ~ x ~ y;
    }

    Polynomial plus(Polynomial other, Rational q = Rational(1)) {
        if (!known || !other.known || parts.length + other.parts.length > limit) return Polynomial.init;
        if (q.zero) return this;
        Part[] z;
        size_t i, j;
        while (i < parts.length || j < other.parts.length) {
            auto c = i == parts.length ? 1 : j == other.parts.length ? -1 : compare(parts[i].monomial,other.parts[j].monomial);
            if (c < 0) z ~= parts[i++];
            else if (c > 0) z ~= Part(other.parts[j].monomial,q*other.parts[j++].factor);
            else {
                auto sum = parts[i].factor + q*other.parts[j++].factor;
                if (!sum.zero) z ~= Part(parts[i].monomial,sum);
                ++i;
            }
        }
        return Polynomial(z,true);
    }
    Polynomial times(Polynomial other) {
        if (!known || !other.known || parts.length*other.parts.length > limit) return Polynomial.init;
        auto z = Polynomial(null,true);
        foreach (x; parts) {
            Part[] row;
            foreach (y; other.parts) row ~= Part(product(x.monomial,y.monomial),x.factor*y.factor);
            // A common factor keeps the order unless it changes a power.
            import std.algorithm.sorting : isSorted, sort;
            alias before = (p,q) => compare(p.monomial,q.monomial) < 0;
            if (!row.isSorted!before) (() @trusted => row.sort!before)();
            z = z.plus(Polynomial(row,true));
        }
        return z;
    }
    Polynomial scaled(Rational q) { return number(Rational(0)).plus(this,q); }
    Polynomial power(uint n) {
        auto z = number(Rational(1));
        // The exponents of an exponential can be large.
        if (known && n && parts.length == 1 && parts[0].factor.one) {
            Power[] m;
            foreach (p; parts[0].monomial) {
                if (p.exponent > uint.max/n) return Polynomial.init;
                m ~= Power(p.variable,p.exponent*n);
            }
            return Polynomial([Part(m,Rational(1))],true);
        }
        foreach (_; 0 .. n) { z = z.times(this); if (!z.known) break; }
        return z;
    }
    /// The inverse of a single product.
    Polynomial inverse() {
        if (!known || parts.length != 1) return Polynomial.init;
        Power[] m;
        foreach (p; parts[0].monomial) m = product(m,[Power(p.variable^1,p.exponent)]);
        return Polynomial([Part(m,parts[0].factor.inverse)],true);
    }

    bool zero() const { return known && !parts.length; }
    /// The coefficients of a·x + b in one atom.
    bool affine(size_t atom, out Rational a, out Rational b) const {
        if (!known) return false;
        a = b = Rational(0);
        foreach (p; parts) {
            if (!p.monomial.length) b = p.factor;
            else if (p.monomial.length == 1 && p.monomial[0] == Power(2*atom,1)) a = p.factor;
            else return false;
        }
        return true;
    }
    /// The atoms that occur in it.
    bool reads(size_t atom) const {
        foreach (p; parts) foreach (m; p.monomial) if (m.variable/2 == atom) return true;
        return false;
    }
    string key() const {
        string s;
        foreach (p; parts) {
            s ~= " " ~ p.factor.toString;
            foreach (m; p.monomial) s ~= text("*",m.variable,"^",m.exponent);
        }
        return s;
    }
}

/// A real expression of Lean, and the same as data of `RealTerm`. Over the
/// atoms the data denote the expression as it is written, by definition.
struct RealForm {
    string expression, term;
    bool number;    // with the value `value`
    Rational value;
    bool positive;  // by its form and the signs of the atoms
    Polynomial poly;
    bool affine;    // as it is written: a product has a factor without atoms

    static RealForm numeral(string expression, string term, Rational q) {
        return RealForm(expression,term,true,q,q > Rational(0),Polynomial.number(q),true);
    }
    private bool constant() const { return affine && (!poly.parts.length || poly.parts.length == 1 && !poly.parts[0].monomial.length); }
    /// Whether it is this number, however it is written.
    bool becomes(out Rational q) const {
        if (number) { q = value; return true; }
        if (!poly.known || poly.parts.length > 1 || poly.parts.length && poly.parts[0].monomial.length) return false;
        if (poly.parts.length) q = poly.parts[0].factor;
        return true;
    }
    /// A number that is not zero, or a product of such with atoms and their
    /// inverses. The data can divide by these only.
    bool monomial() const { return poly.known && poly.parts.length == 1; }
}

/// The numeral, quotient or negative that a rational number is shown as.
RealForm rationalForm(Rational q) {
    static string whole(string digits) {
        return digits == "0" ? ".zero" : digits == "1" ? ".one" : "(.nat " ~ digits ~ ")";
    }
    auto n = q.numerator;
    auto top = n < 0 ? "(.neg " ~ whole(to!string(-n)) ~ ")" : whole(to!string(n));
    auto term = q.integral ? top : "(.div " ~ top ~ " " ~ whole(to!string(q.denominator)) ~ ")";
    return RealForm.numeral("(" ~ q.toString ~ ")",term,q);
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
        string least;            // or a proof that it is not negative
        string name;             // of a function, with its argument
        RealForm argument;
        string index;            // the natural variable that it depends on
        Rational exponent;       // of a root
    }
    Atom[] atoms;
    private size_t[string] indices;
    /// Tell atoms apart by the way in which their arguments are written, so
    /// that the data denote every expression as it is read.
    bool verbatim;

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
                // Its parentheses do not make another name of it.
                return atom(t.token,t.token,t.token == "Real.pi" ? "Real.pi_pos" : null);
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
        // A variable that is known already.
        if (t.args[0].kind == LeanTerm.Kind.name) if (auto i = "((" ~ t.args[0].token ~ " : " ~ type ~ ") : ℝ)" in indices) return at(*i);
        RealTerms closed;
        auto x = closed.read(t.args[0]);
        if (closed.atoms.length || !x.number) return atom(t.key,t.text,null);
        auto sort = type == "ℕ" ? "nat" : type == "ℤ" ? "int" : "rat";
        enforce(sort != "rat" || type == "ℚ","no exact number: " ~ t.text);
        return RealForm.numeral(t.text,sort == "nat" ? "(.nat " ~ x.value.toString ~ ")" : "(." ~ sort ~ " (" ~ x.value.toString ~ "))",x.value);
    }

    private static bool known(string f) {
        import qsym.realdata : isFunction;
        return isFunction(f);
    }

    /// An elementary function of an expression. An atom keeps the argument
    /// that it was met with first.
    RealForm apply_(string f, RealForm x, string expression = null) {
        auto key = f ~ written(x);
        if (key !in indices) {
            string sign;
            if (f == "Real.exp") sign = "(Real.exp_pos _)";
            else if (f == "Real.sqrt" && x.positive) sign = "(Real.sqrt_pos.2 " ~ only(x).positive(x) ~ ")";
            atom(key,expression.length ? expression : "(" ~ f ~ " " ~ grouped(x.expression) ~ ")",sign);
            atoms[$-1].name = f;
            atoms[$-1].argument = x;
        }
        return at(indices[key]);
    }
    // The same for equal polynomials, whatever their form.
    private string written(RealForm x) const { return x.poly.known && !verbatim ? x.poly.key : " " ~ x.term; }

    RealForm atom(string key, string expression, string sign, string least = null) {
        if (key !in indices) {
            indices[key] = atoms.length;
            atoms ~= Atom(expression,sign,least);
        }
        return at(indices[key]);
    }

    private RealForm named(string key, string expression, string sign, string least, string name, RealForm argument, string index = null) {
        auto known = key in indices;
        auto x = atom(key,expression,sign,least);
        if (!known) {
            atoms[$-1].name = name;
            atoms[$-1].argument = argument;
            atoms[$-1].index = index;
        }
        return x;
    }

    /// Functions of a natural variable: the number that it embeds into, a
    /// power with it as the exponent, its factorial, a binomial of the column
    /// k, and a rising factorial of r over its factorial.
    RealForm index(string i) {
        auto e = "((" ~ i ~ " : ℕ) : ℝ)";
        return named(e,e,null,"(Nat.cast_nonneg " ~ i ~ ")","index",RealForm.init,i);
    }
    RealForm power(RealForm q, string i) {
        auto known = only(q), least = q.positive ? null : known.ordered(rationalForm(Rational(0)),q,false);
        return named("power" ~ written(q) ~ " " ~ i,"(" ~ grouped(q.expression) ~ " ^ " ~ i ~ ")",q.positive ? "(pow_pos " ~ known.positive(q) ~ " " ~ i ~ ")" : null,
            least.length ? "(pow_nonneg " ~ least ~ " " ~ i ~ ")" : null,"power",q,i);
    }
    RealForm factorial(string i) {
        auto e = "((" ~ i ~ ".factorial : ℕ) : ℝ)";
        return named(e,e,"(Nat.cast_pos.2 (Nat.factorial_pos " ~ i ~ "))",null,"factorial",RealForm.init,i);
    }
    RealForm choose(string i, uint k) {
        auto e = text("(((",i,"+",k,").choose ",k," : ℕ) : ℝ)");
        return named(e,e,text("(Nat.cast_pos.2 (Nat.choose_pos (Nat.le_add_left ",k," ",i,")))"),null,"choose",rationalForm(Rational(k)),i);
    }
    /// The same for any two numbers as they are written.
    RealForm binomial(string n, string k) {
        auto e = "((Nat.choose " ~ n ~ " " ~ k ~ " : ℕ) : ℝ)";
        return named(e,e,null,"(Nat.cast_nonneg _)","binomial",RealForm.init,k);
    }
    RealForm rising(string i, Rational r) {
        auto e = "(Distribution.Rising.coeff (" ~ r.toString ~ ") " ~ i ~ ")";
        return named(e,e,null,null,"rising",rationalForm(r),i);
    }
    /// A power of a positive number with a rational exponent.
    RealForm root(Rational x, Rational e) {
        auto base = rationalForm(x);
        auto y = named("root " ~ x.toString ~ " " ~ e.toString,"((" ~ x.toString ~ " : ℝ) ^ (" ~ e.toString ~ " : ℝ))",
            "(Real.rpow_pos_of_pos " ~ positive(base) ~ " _)",null,"root",base);
        at(y).exponent = e;
        return y;
    }
    /// The atom that a form is.
    ref Atom at(RealForm atom) { return atoms[place(atom)]; }
    private size_t place(RealForm atom) const {
        assert(atom.poly.parts.length == 1 && atom.poly.parts[0].monomial.length == 1);
        return atom.poly.parts[0].monomial[0].variable/2;
    }

    /// The same atoms, to add others to them.
    RealTerms dup() {
        auto x = this;
        x.atoms = atoms.dup;
        x.indices = indices.dup;
        return x;
    }

    /// Forget the atoms behind the first ones, which were met under a variable
    /// that is not in scope any more.
    void forget(size_t first) {
        if (atoms.length <= first) return;
        atoms = atoms[0 .. first].dup;
        foreach (key; indices.keys) if (indices[key] >= first) indices.remove(key);
    }

    // What is known of the atoms that this reads, without the others. Those can
    // belong to a scope that ends, and the sign of an atom stays.
    private RealTerms only(RealForm x) {
        import std.array : split;
        import std.conv : parse;
        RealTerms y;
        foreach (part; x.term.split("(.atom ")[1 .. $]) {
            auto i = parse!size_t(part);
            while (y.atoms.length <= i) y.atoms ~= Atom("0");
            y.atoms[i] = atoms[i];
        }
        return y;
    }

    /// The argument of an atom that is a function of one.
    RealForm argument(RealForm atom) { return atoms[place(atom)].argument; }

    RealForm atomForm(size_t i) { return at(i); }
    private RealForm at(size_t i) {
        return RealForm(atoms[i].expression,text("(.atom ",i,")"),false,Rational.init,atoms[i].sign.length != 0,Polynomial.variable(2*i),true);
    }

    /// An affine expression as a sum over the atoms, also where products
    /// cancel in it. Of any other expression nothing is returned.
    RealForm summed(RealForm x) {
        if (!x.poly.known) return RealForm.init;
        foreach (p; x.poly.parts) {
            auto m = p.monomial;
            if (m.length > 1 || m.length && (m[0].exponent != 1 || m[0].variable & 1)) return RealForm.init;
        }
        return summed(x.poly);
    }
    /// A sum of products of powers of the atoms.
    RealForm summed(Polynomial x) {
        RealForm sum;
        foreach (p; x.parts) {
            auto part = p.factor.one && p.monomial.length ? RealForm.init : rationalForm(p.factor);
            foreach (m; p.monomial) {
                auto y = at(m.variable/2);
                if (m.exponent != 1) y = raised(y,cast(uint)m.exponent);
                if (m.variable & 1) y = inverted(y);
                part = part.term.length ? multiplied(part,y) : y;
            }
            sum = sum.term.length ? added(sum,part) : part;
        }
        return sum.term.length ? sum : rationalForm(Rational(0));
    }

    static RealForm added(RealForm x, RealForm y) {
        return combine("add"," + ",x,y,x.number && y.number ? x.value + y.value : Rational.init,x.positive && y.positive,x.poly.plus(y.poly),x.affine && y.affine);
    }
    static RealForm subtracted(RealForm x, RealForm y) {
        return combine("sub"," - ",x,y,x.number && y.number ? x.value - y.value : Rational.init,false,x.poly.plus(y.poly,Rational(-1)),x.affine && y.affine);
    }
    static RealForm multiplied(RealForm x, RealForm y) {
        return combine("mul"," * ",x,y,x.number && y.number ? x.value * y.value : Rational.init,x.positive && y.positive,x.poly.times(y.poly),
                       x.affine && y.affine && (x.constant || y.constant));
    }
    RealForm divided(RealForm x, RealForm y) {
        enforce(!y.number || !y.value.zero,"division by zero");
        auto z = combine("div"," / ",x,y,x.number && y.number ? x.value / y.value : Rational.init,x.positive && y.positive,x.poly.times(y.poly.inverse),
                         x.affine && y.constant);
        if (!y.monomial) {
            // The data have a product with the atom for the inverse.
            auto product = multiplied(x,inverted(y));
            z.term = product.term;
            z.poly = product.poly;
            z.affine = product.affine;
        }
        return z;
    }
    private static RealForm combine(string name, string op, RealForm x, RealForm y, Rational q, bool positive, Polynomial poly, bool affine) {
        return RealForm("(" ~ grouped(x.expression) ~ op ~ grouped(y.expression) ~ ")","(." ~ name ~ " " ~ x.term ~ " " ~ y.term ~ ")",
                        x.number && y.number,q,positive,poly,affine);
    }
    static RealForm negated(RealForm x) {
        return RealForm("(-" ~ grouped(x.expression) ~ ")","(.neg " ~ x.term ~ ")",x.number,-x.value,false,x.poly.scaled(Rational(-1)),x.affine);
    }
    RealForm inverted(RealForm x) {
        enforce(!x.number || !x.value.zero,"division by zero");
        auto inverse = grouped(x.expression) ~ "⁻¹";
        // Polynomial comparison can divide only by numbers and products of
        // atoms. Treat a shared inverse of another expression as one atom.
        // Its evaluator still proves the operand nonzero before using
        // Known.inv.
        if (!x.monomial) {
            auto sign = only(x).above(x);
            return named("inv" ~ written(x),inverse,sign.length ? "(inv_pos.mpr " ~ sign ~ ")" : null,null,"inverse",x);
        }
        return RealForm(inverse,"(.inv " ~ x.term ~ ")",x.number,x.number ? x.value.inverse : Rational.init,x.positive,x.poly.inverse,x.constant);
    }
    static RealForm raised(RealForm x, uint n) {
        auto q = Rational(1);
        if (x.number) foreach (_; 0 .. n) q = q * x.value;
        return RealForm(text("(",grouped(x.expression)," ^ ",n,")"),text("(.pow ",x.term," ",n,")"),x.number,q,x.positive,x.poly.power(n),x.constant);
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

    /// The same where the signs of the atoms show it, or nothing.
    string above(RealForm x) const { return x.positive ? positive(x) : ordered(rationalForm(Rational(0)),x,true); }

    string positiveIfKnown(RealForm x) const {
        bool zero;
        return sign(x,zero);
    }

    /// Try the signs first, then summation by parts for signed exponentials.
    /// In decreasing order of exponents each prefix weight multiplies a
    /// difference of adjacent exponentials. The last multiplies the least
    /// exponential itself. The kernel checks the resulting polynomial identity.
    private string sign(RealForm x, out bool zero) const {
        import std.algorithm.sorting : sort;
        if (x.positive) return positive(x);
        zero = x.poly.zero;
        if (x.number) return x.value > Rational(0) ? "(RealTerm.less [] .zero " ~ x.term ~ " rfl)" : null;
        // The summands w exp(q), or w itself (written with basis .one).
        static struct Exponential {
            Rational exponent, weight;
            string basis, argument;
        }
        Exponential[] terms;
        foreach (p; x.poly.parts) {
            auto m = p.monomial;
            if (!m.length) { terms ~= Exponential(Rational(0),p.factor,".one",".zero"); continue; }
            if (m.length > 1 || m[0].exponent != 1 || m[0].variable % 2) return null;
            auto e = atoms[m[0].variable/2];
            if (e.name != "Real.exp" || !e.argument.number) return null;
            terms ~= Exponential(e.argument.value,p.factor,text("(.atom ",m[0].variable/2,")"),e.argument.term);
        }
        terms.sort!((a,b) => a.exponent > b.exponent);
        Rational weight;
        string sum, proof;
        foreach (i,e; terms) {
            weight = weight + e.weight;
            bool last = i+1 == terms.length;
            if (weight.zero) continue;
            if (weight < Rational(0)) return null;
            auto basis = e.basis;
            string positiveBasis = basis == ".one" ? "one_pos" : "(Real.exp_pos _)";
            if (!last) {
                auto next = terms[i+1];
                if (e.exponent == next.exponent) return null;
                auto order = basis == ".one" ? "Real.exp_lt_one_iff" :
                    next.basis == ".one" ? "Real.one_lt_exp_iff" : "Real.exp_lt_exp";
                basis = "(.sub " ~ basis ~ " " ~ next.basis ~ ")";
                positiveBasis = "(sub_pos.mpr (" ~ order ~ ".mpr (RealTerm.less [] " ~ next.argument ~ " " ~ e.argument ~ " rfl)))";
            }
            auto w = rationalForm(weight).term;
            auto term = "(.mul " ~ w ~ " " ~ basis ~ ")";
            auto part = "(mul_pos (RealTerm.positive [] [] trivial " ~ w ~ " rfl) " ~ positiveBasis ~ ")";
            sum = sum.length ? "(.add " ~ sum ~ " " ~ term ~ ")" : term;
            proof = proof.length ? "(add_pos " ~ proof ~ " " ~ part ~ ")" : part;
        }
        return !sum.length ? null : "(RealTerm.positive_of_equal " ~ list() ~ " " ~ x.term ~ " " ~ sum ~ " rfl " ~ proof ~ ")";
    }

    /// Compare linear combinations by the sign of their difference. Exact
    /// cancellation gives equality even if the terms are written differently.
    string ordered(RealForm x, RealForm y, bool strict) const {
        if (x.term == y.term) return strict ? null : "le_rfl";
        if (x.number && y.number) {
            if (x.value > y.value || strict && x.value == y.value) return null;
            return "(RealTerm." ~ (strict ? "less" : "atMost") ~ " [] " ~ x.term ~ " " ~ y.term ~ " rfl)";
        }
        bool zero;
        auto h = sign(subtracted(y,x),zero);
        if (zero && !strict) return "(le_of_eq " ~ equal(x,y) ~ ")";
        if (!h.length) {
            h = bySigns(x,y,strict);
            return h.length ? h : byBounds(x,y,strict);
        }
        auto lt = "(sub_pos.mp " ~ h ~ ")";
        return strict ? lt : "(le_of_lt " ~ lt ~ ")";
    }

    // The difference is a sum of products of atoms that are not negative.
    private string bySigns(RealForm x, RealForm y, bool strict) const {
        auto d = subtracted(y,x).poly;
        if (!d.known) return null;
        bool some = !strict;
        foreach (p; d.parts) {
            bool positive = true;
            foreach (m; p.monomial) {
                auto a = atoms[m.variable/2];
                if (!a.sign.length) positive = false;
                if (!a.sign.length && !a.least.length && m.exponent % 2) return null;
            }
            if (p.factor < Rational(0)) return null;
            some |= positive;
        }
        if (!some) return null;
        string[] signs;
        string proof = "trivial";
        foreach (ref a; atoms) signs ~= a.sign.length ? ".pos" : a.least.length ? ".nonneg" : ".free";
        foreach_reverse (ref a; atoms) if (a.sign.length || a.least.length) proof = "⟨" ~ (a.sign.length ? a.sign : a.least) ~ ", " ~ proof ~ "⟩";
        return "(RealTerm." ~ (strict ? "apart" : "ordered") ~ " " ~ list() ~ " [" ~ signs.join(", ") ~ "] " ~ proof ~ " " ~ x.term ~ " " ~ y.term ~ " rfl)";
    }

    // Rational bounds of the roots and of π in the difference, which become
    // closer until they decide its sign.
    private string byBounds(RealForm x, RealForm y, bool strict) const {
        auto d = subtracted(y,x).poly;
        for (uint bits = 4; bits <= 256; bits *= 2) {
            Bounds b;
            if (!bounded(d,bits,b)) return null;
            if (!b.known || b.lower <= Rational(0)) continue;
            auto lt = within(b,x.term,y.term);
            return strict ? lt : "(le_of_lt " ~ lt ~ ")";
        }
        return null;
    }
    private static struct Bounds {
        Rational lower, upper;
        bool known;         // or a later attempt can find them
        string atoms, proof; // of the atoms that were used
    }
    private string within(Bounds b, string x, string y) const {
        return "(RealTerm.bounded " ~ list() ~ " [" ~ b.atoms ~ "] " ~ b.proof ~ " " ~ x ~ " " ~ y ~ " rfl)";
    }
    // Nothing is found if there are other atoms.
    private bool bounded(const Polynomial x, uint bits, out Bounds result) const {
        if (!x.known) return false;
        auto used = new Bounds[atoms.length];
        foreach (p; x.parts) foreach (m; p.monomial) {
            if (m.exponent > 16) return false;
            if (!used[m.variable/2].known && !boundedAtom(atoms[m.variable/2],bits,used[m.variable/2])) return false;
        }
        result.known = true;
        foreach (p; x.parts) {
            Rational least = p.factor, greatest = p.factor;
            bool down = p.factor < Rational(0);
            foreach (m; p.monomial) {
                auto b = used[m.variable/2];
                bool inverse = (m.variable & 1) != 0;
                // The inverse of a positive bound is one of the inverse.
                if (!b.known || b.lower < Rational(0) || inverse && b.lower.zero) { result.known = false; return true; }
                auto lo = inverse ? b.upper.inverse : b.lower, hi = inverse ? b.lower.inverse : b.upper;
                foreach (_; 0 .. m.exponent) { least = least*(down ? hi : lo); greatest = greatest*(down ? lo : hi); }
            }
            result.lower = result.lower+least;
            result.upper = result.upper+greatest;
        }
        string[] all;
        result.proof = "trivial";
        foreach (b; used) all ~= b.known ? "some (" ~ b.lower.toString ~ "," ~ b.upper.toString ~ ")" : "none";
        foreach_reverse (b; used) if (b.known) result.proof = "⟨" ~ b.proof ~ ", " ~ result.proof ~ "⟩";
        result.atoms = all.join(", ");
        return true;
    }
    private bool boundedAtom(const Atom a, uint bits, out Bounds b) const {
        static string rational(Rational q) { return "(" ~ q.toString ~ ")"; }
        auto scale = BigInt(1) << bits;
        if (a.expression == "Real.pi") {
            auto digits = BigInt("314159265358979323846"), one = BigInt("100000000000000000000");
            b.lower = Rational(digits*scale/one,scale);
            b.upper = Rational((digits+1)*scale/one+1,scale);
            b.known = true;
            b.proof = "RealTerm.pi_within " ~ rational(b.lower) ~ " " ~ rational(b.upper) ~ " rfl";
            return true;
        }
        if (a.name != "Real.sqrt") return false;
        Bounds x;
        string below, above;
        if (a.argument.number) {
            x.lower = x.upper = a.argument.value;
            x.known = true;
            auto q = "(.rat " ~ rational(x.lower) ~ ")";
            below = "(RealTerm.atMost [] " ~ q ~ " " ~ a.argument.term ~ " rfl)";
            above = "(RealTerm.atMost [] " ~ a.argument.term ~ " " ~ q ~ " rfl)";
        } else {
            if (!bounded(a.argument.poly,bits,x)) return false;
            // Strict bounds outside of these.
            auto step = Rational(BigInt(1),scale);
            x.lower = x.lower-step;
            x.upper = x.upper+step;
            below = "(le_of_lt " ~ within(x,"(.rat " ~ rational(x.lower) ~ ")",a.argument.term) ~ ")";
            above = "(le_of_lt " ~ within(x,a.argument.term,"(.rat " ~ rational(x.upper) ~ ")") ~ ")";
        }
        if (!x.known || x.lower < Rational(0)) return true;
        // Neighbouring multiples of 2^-bits, unless the root is one of them.
        static BigInt root(Rational q, BigInt scale) {
            auto size = q.numerator*scale*scale, low = BigInt(0), high = size+1;
            while (high-low > 1) {
                auto n = (low+high) >> 1;
                if (n*n*q.denominator <= size) low = n; else high = n;
            }
            return low;
        }
        auto low = root(x.lower,scale), high = root(x.upper,scale);
        if (Rational(high*high,scale*scale) != x.upper) ++high;
        b = Bounds(Rational(low,scale),Rational(high,scale),true);
        b.proof = "RealTerm.root_within " ~ rational(x.lower) ~ " " ~ rational(x.upper) ~ " " ~ rational(b.lower) ~ " " ~ rational(b.upper) ~
            " rfl " ~ below ~ " " ~ above;
        return true;
    }

    /// A proof that two forms of a value are equal.
    string equal(RealForm x, RealForm y) const {
        return "(RealTerm.equal " ~ list() ~ " " ~ x.term ~ " " ~ y.term ~ " rfl)";
    }
}

/// Proofs about closed real expressions as they are shown, by computation on
/// their data. Nothing is returned where the forms do not decide the claim.
struct Closed {
    static string positive(string x) { return positive(readLean(x)); }

    // Strict positivity composes across independently proved factors.
    private static string positive(LeanTerm t) {
        RealTerms reals;
        auto x = reals.read(t);
        auto proof = reals.positiveIfKnown(x);
        if (!proof.length) proof = reals.above(x);
        if (proof.length) return proof;
        alias K = LeanTerm.Kind;
        if (t.kind != K.mul && t.kind != K.add) return null;
        auto left = positive(t.args[0]), right = positive(t.args[1]);
        return left.length && right.length ? "(" ~ (t.kind == K.mul ? "mul_pos " : "add_pos ") ~ left ~ " " ~ right ~ ")" : null;
    }
    static string nonnegative(string x) {
        RealTerms reals;
        auto v = reals.read(x);
        auto proof = reals.positiveIfKnown(v);
        return proof.length ? "(le_of_lt " ~ proof ~ ")" : reals.ordered(rationalForm(Rational(0)),v,false);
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
        return reals.ordered(v,w,strict);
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
    // The inverse of a sum is an atom, that of a product is not.
    RealTerms inverses;
    assert(inverses.read("(2 * Real.pi)⁻¹").term == "(.inv (.mul (.nat 2) (.atom 0)))");
    assert(inverses.read("(1 + Real.pi)⁻¹").term == "(.atom 1)" && inverses.read("Real.pi / (1 + Real.pi)").term == "(.mul (.atom 0) (.atom 1))");
    assert(inverses.read("(Real.pi + 1)⁻¹").term == "(.atom 1)");
    assert(!reals.read("1 - Real.exp (-1)").positive);
    assert(Closed.positive("1 - Real.exp (-1)").length);
    assert(Closed.positive("3 * (Real.exp (-2) - Real.exp (-4)) / 7").length);
    assert(Closed.positive("Real.exp 2 - Real.exp 1 / 2 - 1/2").length);
    assert(Closed.positive("Real.exp 1 - 1").length);
    assert(!Closed.positive("Real.exp (1/3) - Real.exp (2/6)").length);
    assert(!Closed.positive("1 - Real.exp 1").length);
    assert(!Closed.positive("Real.exp 1 - 2 * Real.exp (3/4)").length);
    assert(Closed.atMost("Real.exp (-2) + 1","1 + Real.exp (-2)").length);
    assert(Closed.less("Real.exp (-2) + 1","1 + Real.exp (-1)").length);
    assert(reals.read("((3 : ℤ) : ℝ)").term == "(.int (3))");
    RealTerms variables;
    assert(variables.read("(x : ℝ) + 1").term == "(.add (.atom 0) .one)");
    assert(variables.read("x + x").term == "(.add (.atom 0) (.atom 0))");
    // Equal arguments are recognized by their polynomials.
    assert(variables.read("Real.exp (-(x - 1)^2)").term == variables.read("Real.exp (2*x - 1 - x^2)").term);
    assert(variables.read("x * x⁻¹").poly.key == " 1*0^1*1^1" && variables.read("(x + 1)*(x - 1) + 1").poly.key == " 1*0^2");
    assert(variables.read("(1 - 3) * x / 2 + 1").affine && !variables.read("x * x - x * x").affine && !variables.read("x⁻¹").affine);
    assert(variables.summed(variables.read("x * x + 1 - (x * x - 3 * x)")).expression == "((1) + ((3) * x))");
    assert(variables.summed(variables.read("x * x - x * x")).term == ".zero" && !variables.summed(variables.read("x * x")).term.length);
    assert(Closed.positive("(2 : ℝ) - (1 : ℝ) * Real.sqrt (3)").length);
    assert(!Closed.positive("(2 : ℝ) - (1 : ℝ) * Real.sqrt (4)").length);
    // Bounds of the roots decide sums of several of them.
    assert(Closed.less("Real.sqrt 2 + Real.sqrt 3","Real.sqrt 10").length && !Closed.less("Real.sqrt 10","Real.sqrt 2 + Real.sqrt 3").length);
    assert(Closed.positive("3 - 2 * Real.sqrt 2 * Real.sqrt 5 / Real.sqrt 5").length && !Closed.positive("Real.sqrt 6 - Real.sqrt 2 * Real.sqrt 3").length);
    assert(Closed.positive("2 - 4 * Real.sqrt Real.pi + 2 * Real.pi").length && Closed.less("Real.sqrt (2 * Real.pi)","1 + Real.sqrt 5 / 2 * Real.sqrt 2").length);
    assert(!Closed.positive("Real.pi - 157 / 50 - Real.sqrt (1 / 390625)").length && Closed.positive("(Real.pi)⁻¹ - 7 / 22").length);
    assert(grouped("f x") == "(f x)" && grouped("(f x)⁻¹") == "((f x)⁻¹)" && grouped("(a+b)") == "(a+b)" && grouped("-1") == "(-1)");
}
