/// What a program draws for a place of a row, or beside rows, as a program of its
/// own (`Rows.Source`). It can depend on parameters and on the number of the
/// place, but not on anything else that is drawn. Its law is that of finitely
/// many results, or a density.
module qsym.drawn;

import qsym.binding : Bindings;
import qsym.cellproof : NumberProgram;
import qsym.choicereport : choiceOf;
import qsym.cylinder : Leaf, Node, Reading;
import qsym.densityreport : densityOf;
import qsym.drawdata : Definitions;
import qsym.functional : FunctionSyntax;
import qsym.ir : Arena, Builtin, Number, Rational, Sort, Term;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.parameters : Cases;
import qsym.product : ProductPrinter;
import qsym.report : Report;
import qsym.rowvalue : numericBits;
import qsym.sharedproof : withNames;
import qsym.spec : Parameter;
import qsym.types : TypeId, TypeKind;
import std.algorithm : all, canFind, endsWith, startsWith;
import std.array : join, replace;
import std.ascii : isAlphaNum, isDigit;
import std.conv : text, to;

@safe:

private alias Q = Rational;
private alias Kind = OpenValue.Kind;
private enum ns = "Distribution.Rows.";

package struct Drawn {
    Arena a;
    Bindings b;
    FunctionSyntax* syntax;
    TypeId type;
    string carrier;           // the type in Lean
    bool finite;              // There are finitely many values.
    NumberProgram program;
    Term[] numbers;           // that the program depends on
    Cases.Given[] given;      // what is known of these
    string making;            // the value of a label
    private OpenValue[string] values;
    OpenValue[] outcomes;     // the values of the labels
    private Reading reading;

    /// Something of this type.
    bool of(TypeId type) {
        this.type = type;
        finite = type != b.scalarType(Sort.real_);
        carrier = ProductPrinter(a,b).carrier(type);
        return carrier.length != 0;
    }

    /* The program. */

    /// How a program ends that fails.
    enum failed = "(.point [(false, 0), (false, 0)] [])";
    static Leaf lost() {
        Leaf l;
        l.label = ["(false, 0)","(false, 0)"];
        return l;
    }
    /// The program ends with this value. The proof is about a test of it.
    Node result(Reading* r, OpenValue v, string p) {
        Leaf l;
        if (!finite) {
            if (v.kind != Kind.real_) return Node.init;
            auto t = r.overDraws(v.form.term);
            if (!t.known) return Node.init;
            l.results = [t];
            l.numbers = [t.polynomial];
            return Node("(.point [] [" ~ t.toString ~ "])",p,[l]);
        }
        size_t i;
        while (i < outcomes.length && outcomes[i].value != v.value) ++i;
        if (i == outcomes.length) {
            if (!settled(r,v) || i == 64) return Node.init;
            outcomes ~= v;
        }
        l.label = [text("(true, ",i,")")];
        return Node(text("(.point [(true, ",i,")] [])"),p,[l]);
    }
    // The numbers in it over the parameters.
    private static bool settled(Reading* r, ref OpenValue x) {
        with (Kind) switch (x.kind) {
            case truth:
                auto t = r.overDraws(x.data);
                x.data = t.toString;
                return x.value.length && t.known && t.closed;
            case real_, exact:
                if (!x.plain) return false;
                auto t = r.overDraws(x.form.term);
                x.data = t.toString;
                return t.known && t.closed;
            case pair, row:
                x.parts = x.parts.dup;
                foreach (ref y; x.parts) if (!settled(r,y)) return false;
                return true;
            default: return false;
        }
    }
    /// This is all of the program, as it was read.
    bool read(Reading* r, Node x) {
        reading = *r;
        if (!NumberProgram.part(x,false,r.parameters,"-","-",program)) return false;
        program.parameters = r.parameters;
        foreach (y; r.parameters) numbers ~= named(r,y);
        if (finite) {
            string[] vs;
            foreach (i, v; outcomes) { vs ~= v.value; values[text("(true, ",i,")")] = v; }
            if (!vs.length) return false;
            making = text("(fun v => [",vs.join(", "),"].getD (v.getD 0 (false, 0)).2.toNat ",vs[0].canFind(' ') ? "(" ~ vs[0] ~ ")" : vs[0],")");
        } else program.everywhere = false;
        return true;
    }
    /// Every value is the number of its label.
    void numbered() {
        values = null;
        foreach (i, ref v; outcomes) {
            v = OpenEvaluation.literal(Q(cast(long)i),Sort.natural);
            values[text("(true, ",i,")")] = v;
        }
        type = b.scalarType(Sort.natural);
        carrier = "ℕ";
        making = "(fun v => (v.getD 0 (false, 0)).2.toNat)";
    }
    /// A proof that uses the numbers which the program depends on.
    static string over(Reading* r, string proof) {
        return (r.parameters.length ? "letI : RealTerm.Values := .of [" ~ r.parameters.join(", ") ~ "]\n        " : "") ~ proof;
    }
    /// The proof for a test of what is drawn, from the one that was read, where the function of the test is `tame`.
    static string tested(Reading* r, string proof) { return over(r,"(" ~ ns ~ "tested (" ~ proof ~ "))"); }
    enum tame = "(" ~ ns ~ "tamed tame)";

    /* The numbers that it depends on. */

    /// The variable for the number of a place in what is shown.
    Term index() { return a.variable(Sort.natural,cast(uint)syntax.scalar.variables.length); }
    /// An exponent that is a power itself: this is behind its base.
    enum power = " ^ j : ℕ)";
    private Term real_(Term t) {
        auto s = a.sort(t);
        if (s == Sort.natural) { t = a.call(Builtin.castNZ,[t]); s = Sort.integer; }
        if (s == Sort.integer) { t = a.call(Builtin.castZQ,[t]); s = Sort.rational; }
        return s == Sort.rational ? a.call(Builtin.castQR,[t]) : t;
    }
    /// One of the atoms, as it is shown.
    Term named(Reading* r, string expression) {
        if (auto t = expression in r.e.closedTerms) return real_(*t);
        if (expression.startsWith("(ξ.real ")) return a.variable(Sort.real_,expression["(ξ.real ".length .. $-1].to!uint);
        foreach (ref x; r.e.reals.atoms) if (x.expression == expression) {
            if (x.name == "index") return x.index == "j" ? real_(index) : Term.init;
            if (x.name != "power") return Term.init;
            auto exponent = index;
            if (x.index != "j") {
                if (!x.index.startsWith("(") || !x.index.endsWith(power)) return Term.init;
                exponent = a.call(Builtin.powNN,[a.number(Number(cast(long)x.index[1 .. $-power.length].to!uint),Sort.natural),index]);
            }
            auto q = x.argument.value;
            if (x.argument.number && q.integral && q > Q(0)) return real_(a.call(Builtin.powNN,[a.number(Number(q),Sort.natural),exponent]));
            auto below = x.argument.number ? a.real_(q) : named(r,x.argument.expression);
            return below == Term.init ? below : a.call(Builtin.powRN,[below,exponent]);
        }
        return Term.init;
    }

    /* Its law. */

    /// The law and the mean, and what a certificate says of them.
    static struct Law {
        Report report;
        string literal;  // the law in Lean, as a distribution
        string code;     // definitions and theorems
        string single;   // its only value, if there is one
        bool known() const { return literal.length != 0; }
    }
    /// The definitions of what the labels mean, and of the program with this name as something that is drawn.
    string[2] defined(string mark, bool place, string program_) const {
        auto args = " (ξ : Env)" ~ (place ? " (j : ℕ)" : ""), at = place ? "ξ j" : "ξ";
        return [finite ? "\nnoncomputable def making" ~ mark ~ args ~ " : Distribution.Cylinder.Label → " ~ carrier ~ " :=\n  " ~ making ~ "\n" : null,
            "\nnoncomputable def entry" ~ mark ~ args ~ " : " ~ ns ~ "Source " ~ carrier ~ " :=\n  " ~ entry(mark,place,program_)[1 .. $-1] ~ "\n"];
    }
    private string entry(string mark, bool place, string program_) const {
        return "(.of [" ~ program.parameters.join(", ") ~ "] " ~ program_ ~ " " ~ (finite ? "(fun v _ => making" ~ mark ~ (place ? " ξ j" : " ξ") ~ " v)" : "Distribution.Cylinder.number") ~ ")";
    }
    /// The names in the certificate end with `mark`. For a place of a row, there is a number `j`, with a condition. The law is for all functions, or only for bounded ones.
    Law law(string mark, string condition, const(Parameter)[] variables, bool all, bool normalize, bool mean, ref Definitions definitions) {
        Law l;
        auto place = condition.length != 0, args = " (ξ : Env)" ~ (place ? " (j : ℕ)" : ""), at = place ? "ξ j" : "ξ";
        auto p = program;
        string make;
        if (finite) {
            p.making = "(making" ~ mark ~ " " ~ at ~ ")";
            make = "(fun v _ => making" ~ mark ~ " " ~ at ~ " v)";
        } else make = "Distribution.Cylinder.number";
        auto tame = finite ? "(fun c u => " ~ ns ~ "tame_still (fun _ _ _ => rfl) _ u)" : ns ~ "tame_number", before = definitions.code.length;
        l.report = Cases.entry(a,b,p,numbers,variables,given,Cases.Entry(all,finite,make,tame),normalize,(NumberProgram q, ref e, ref shown) {
            foreach (x; q.leaves) if (x.label.length > 1) return Report.init; // a failure
            return finite ? choiceOf(a,b,q,values,reading,type,normalize,e,shown,true) : densityOf(a,b,q,normalize,e,shown);
        },carrier,definitions,mean);
        auto r = &l.report;
        if (!r.law.literal.length) return l;
        l.single = only(*r);
        l.literal = r.law.literal.startsWith("some (") && closes(r.law.literal["some ".length .. $]) ? r.law.literal["some (".length .. $-1] : "(" ~ r.law.literal ~ ").getD .zero";
        auto code = defined(mark,place,r.terms.value), entry = this.entry(mark,place,r.terms.value);
        l.code ~= code[0] ~ definitions.code[before .. $] ~ code[1];
        void say(string name, string claim, string what, string value, string proof) {
            l.code ~= "\ntheorem entry" ~ mark ~ name ~ args ~ condition ~ " :\n    " ~ claim.replace(entry,"(entry" ~ mark ~ " " ~ at ~ ")").replace(what,"(" ~ value ~ ")") ~ " :=\n  " ~ proof ~ "\n#qsym_check_axioms entry" ~ mark ~ name ~ "\n";
        }
        say("_law",r.terms.lawClaim,"(@law@)",l.literal,r.terms.law);
        if (mean && r.law.mean.length) say("_mean",r.terms.meanClaim,"(@mean@)",r.leanMean,r.terms.mean);
        return l;
    }
    package static bool closes(string s) {
        uint open;
        foreach (i, c; s) {
            if (c == '(' || c == '[') ++open;
            else if (c == ')' || c == ']') { if (!--open) return i+1 == s.length; }
        }
        return false;
    }
    // The only value, if there is one.
    private string only(ref const Report x) {
        if (x.cases.length != 1 || x.cases[0].condition.length) return null;
        auto r = &x.cases[0].report;
        if (r.law.atoms.length) {
            if (r.law.atoms.length > 1 || r.law.factors[0].length) return null;
            auto kind = b.typePool.view(type).kind, s = r.law.values[0];
            if (kind == TypeKind.boolean) return s == "(true)" ? "1" : s == "(false)" ? "0" : "[" ~ s[1 .. $-1] ~ "]";
            return kind == TypeKind.tuple || kind == TypeKind.vector ? numericBits(s) : s[1 .. $-1];
        }
        enum end = "[@axis@]";
        auto s = r.law.display;
        return s.startsWith("δ(") && s.endsWith(")" ~ end) && closes(s["δ".length .. $-end.length]) ? s["δ(".length .. $-(")" ~ end).length] : null;
    }
}

/// The same for a program that returns several values which do not depend on
/// each other, with a program for each of them. They stand in the order in
/// which they are drawn (`Source.and`).
package struct Several {
    Arena a;
    Bindings b;
    FunctionSyntax* syntax;
    Drawn[] parts;
    size_t[] order;      // Part `i` is the value `order[i]`.
    string proof;        // of a test of all values, where the function of the test is `tame`
    Node whole;          // the program, as it was read
    Reading* reading;    // what is known of numbers

    /// The program ends with these values, and there is a proof for a test of them, as Lean writes them together.
    alias End = Node delegate(Reading*, OpenValue[], scope string delegate(string) @safe) @safe;

    // What was seen of the programs in it, from where they begin. In a term there is a mark for the values.
    private static struct Visit { size_t count, depth; Leaf[] leaves; string term; }
    private static struct Found { string[] values; long[] deepest; } // the last of the draws that a value depends on
    private Found[] found;
    private Visit[] visits;
    private bool[] still; // The values do not depend on the draws.

    private static long deepest(Reading* r, OpenValue v) {
        with (Kind) switch (v.kind) {
            case real_, exact:
                if (!v.plain) return long.max;
                auto t = r.overDraws(v.form.term);
                if (!t.known) return long.max;
                foreach (i; 0 .. r.draws.length) if (!t.reads((j) => j != i)) return r.draws.length-1-i;
                return -1;
            case pair, row:
                long all = -1;
                foreach (x; v.parts) { auto y = deepest(r,x); if (y > all) all = y; }
                return all;
            default: return -1;
        }
    }
    // A value where the draws from this one on have the numbers from 0 on.
    private static string counted(string value, size_t from) {
        string x;
        for (size_t i; i < value.length;) {
            auto k = i;
            while (k < value.length && (isAlphaNum(value[k]) || value[k] == '_' || value[k] == '.' || value[k] >= 0x80)) ++k;
            auto word = value[i .. k];
            if (word.length > 1 && word[0] == 'x' && word[1 .. $].all!isDigit && word[1 .. $].to!size_t >= from) word = text("#",word[1 .. $].to!size_t-from);
            x ~= word;
            if (k < value.length) x ~= value[k++];
            i = k;
        }
        return x;
    }
    // Where a value is known, and does not depend on what follows. There are the
    // same programs everywhere for the values that are left.
    private size_t[][] cuts(size_t value, const size_t[] left, const size_t[] regions) {
        bool fixed(ref Visit x) {
            string first;
            bool any;
            foreach (l; x.leaves) {
                if (l.label.length != 1) continue; // a failure
                auto f = &found[l.label[0].to!size_t];
                if (f.deepest[value] >= cast(long)x.depth || any && f.values[value] != first) return false;
                any = true;
                first = f.values[value];
            }
            return any;
        }
        size_t[] all;
        foreach (region; regions) for (size_t k = region; k < region+visits[region].count;) {
            if (fixed(visits[k])) { all ~= k; k += visits[k].count; } else ++k;
        }
        if (!all.length) return null;
        // What stands in front of these programs can belong to the value.
        size_t[] behind(size_t from) {
            auto k = from;
            auto ks = [k];
            for (; visits[k].count > 1 && visits[k+1].count == visits[k].count-1; ++k) ks ~= k+1;
            return ks;
        }
        string shape(size_t k) {
            string x;
            auto t = visits[k].term;
            foreach (l; visits[k].leaves) if (l.label.length == 1) {
                string[] vs;
                foreach (i; left) vs ~= counted(found[l.label[0].to!size_t].values[i],visits[k].depth);
                t = t.replace("#" ~ l.label[0] ~ "#",vs.join(" "));
            }
            return t;
        }
        size_t[][] sets;
        next: foreach (k; behind(all[0])) {
            auto x = all.length > 1 ? shape(k) : null;
            auto set = [k];
            foreach (m; all[1 .. $]) {
                size_t same = size_t.max;
                foreach (l; behind(m)) if (shape(l) == x) { same = l; break; }
                if (same == size_t.max) continue next;
                set ~= same;
            }
            sets ~= set;
        }
        return sets;
    }

    private alias Enter = Reading* delegate() @safe;
    private alias Run = Node delegate(Reading*, End) @safe;
    private bool fresh(TypeId[] types) {
        parts.length = types.length;
        foreach (i, ref p; parts) {
            p = Drawn(a,b,syntax);
            if (!p.of(types[order[i]])) return false;
            if (still.length && still[order[i]]) p.finite = true;
        }
        return true;
    }
    /// Reads a program with values of these types. It is run with a new reading every time.
    bool read(TypeId[] types, scope Enter enter, scope Run run) {
        auto n = types.length;
        order.length = n;
        foreach (i, ref o; order) o = i;
        if (!fresh(types)) return false;
        if (n == 1 && parts[0].finite) return within(null,enter,run);
        // What the values depend on.
        auto r = enter();
        r.around = (scope Node delegate() @safe go) {
            auto k = visits.length;
            visits ~= Visit(0,r.draws.length);
            auto x = go();
            visits[k].count = visits.length-k;
            visits[k].leaves = x.leaves;
            visits[k].term = x.term;
            return x;
        };
        auto x = run(r,(Reading* r, OpenValue[] vs, scope string delegate(string) @safe) {
            Found f;
            foreach (v; vs) { f.values ~= v.value; f.deepest ~= deepest(r,v); }
            size_t i;
            while (i < found.length && found[i] != f) ++i;
            if (i == found.length) found ~= f;
            Leaf l;
            l.label = [text(i)];
            return Node("#" ~ l.label[0] ~ "#","-",[l]);
        });
        debug(cells) { import std.stdio : stderr; () @trusted { stderr.writeln("several: ",x.known," ",found); foreach (i, v; visits) stderr.writeln("  visit ",i," count ",v.count," depth ",v.depth," leaves ",v.leaves.length," ",v.term.length > 300 ? v.term[0 .. 300] : v.term); }(); }
        if (!x.known || !found.length) return false;
        foreach (i; 0 .. n) still ~= found.all!(f => f.deepest[i] < 0);
        // Those that are known first are drawn first.
        size_t inside(size_t i) {
            size_t s;
            foreach (set; cuts(i,null,[size_t(0)])) { foreach (k; set) s += visits[k].count; break; }
            return s;
        }
        if (n > 1) {
            size_t[] sizes;
            foreach (i; 0 .. n) sizes ~= inside(i);
            foreach (i; 1 .. n) for (auto j = i; j && sizes[order[j]] > sizes[order[j-1]]; --j) { auto o = order[j]; order[j] = order[j-1]; order[j-1] = o; }
        }
        uint fuel = 64;
        bool search(size_t[][] cut) {
            auto level = cut.length;
            if (level+1 == n) return fuel && fuel-- && fresh(types) && within(cut,enter,run);
            foreach (set; cuts(order[level],order[level+1 .. $],level ? cut[$-1] : [size_t(0)])) if (search(cut ~ set)) return true;
            return false;
        }
        return search(null);
    }
    // The programs, where the next values are drawn from these places on.
    private bool within(size_t[][] cut, scope Enter enter, scope Run run) {
        auto n = parts.length;
        auto r = reading = enter();
        auto programs = new Node[n];
        OpenValue[] now;
        size_t serial, level;
        auto tame = "tame"; // of the values from this one on
        string first(string x) { return level+1 < n ? "(" ~ ns ~ "both_tame " ~ x ~ ").2" : x; }
        string tested(string x) { return level+1 < n ? ns ~ "both_tested (" ~ ns ~ "tested (" ~ x ~ "))" : ns ~ "tested (" ~ x ~ ")"; }
        r.tame = "(" ~ ns ~ "tamed " ~ first(tame) ~ ")";
        Node around(scope Node delegate() @safe go) {
            auto k = serial;
            if (level+1 == n || !cut[level].canFind(k)) { ++serial; return go(); }
            // The next value is drawn from here on. Its program has no other variables.
            auto draws = r.draws, outside = r.outside, before = tame, function_ = r.tame;
            string v;
            foreach (l; visits[k].leaves) if (l.label.length == 1) { v = argument(found[l.label[0].to!size_t].values[order[level]]); break; }
            auto exists = "(" ~ ns ~ "both_tame " ~ before ~ ").1 " ~ v;
            r.outside += draws.length;
            r.draws = null;
            tame = "(" ~ exists ~ ").1";
            ++level;
            r.tame = "(" ~ ns ~ "tamed " ~ first(tame) ~ ")";
            auto x = around(go);
            auto p = x.known ? tested(x.proof) : null;
            --level;
            r.draws = draws;
            r.outside = outside;
            r.tame = function_;
            tame = before;
            if (!x.known) return x;
            auto known = &programs[level+1];
            if (known.known && known.term != x.term) return Node.init;
            *known = x;
            return parts[level].result(r,now[order[level]],"(" ~ ns ~ "valued (" ~ exists ~ ").2 (" ~ p ~ "))");
        }
        r.around = (scope Node delegate() @safe go) => around(go);
        programs[0] = run(r,(Reading* r, OpenValue[] vs, scope string delegate(string) @safe proof) {
            if (level+1 != n) return Node.init;
            now = vs;
            auto v = vs[order[$-1]].value;
            foreach_reverse (i; order[0 .. $-1]) v = "(" ~ vs[i].value ~ ", " ~ v ~ ")";
            return parts[$-1].result(r,vs[order[$-1]],proof(argument(v)));
        });
        whole = programs[0];
        debug(cells) { import std.stdio : stderr; () @trusted { stderr.writeln("within ",cut,": ",whole.known); foreach (p; programs) stderr.writeln("  program ",p.term); }(); }
        if (!whole.known) return false;
        proof = Drawn.over(r,"(" ~ tested(withNames(whole.proof)) ~ ")");
        foreach (i, ref p; parts) if (!programs[i].known || !p.read(r,programs[i])) return false;
        return true;
    }
    private alias argument = OpenEvaluation.argument;

    /* What Lean says of all of them. */

    /// How a part stands in what is drawn. This has the name `x`.
    string place(size_t i, string x = "x") const {
        foreach (_; 0 .. i) x ~= ".2";
        return i+1 < parts.length ? x ~ ".1" : x;
    }
    /// The place of a value.
    size_t part(size_t value) const { foreach (i, o; order) if (o == value) return i; assert(0); }
    string carrier() const { return joined(" ×",(size_t i) => parts[i].carrier); }
    string joined(string op, scope string delegate(size_t) @safe of) const {
        auto x = of(parts.length-1);
        foreach_reverse (i; 0 .. parts.length-1) x = "(" ~ of(i) ~ op ~ " " ~ x ~ ")";
        return x;
    }
}
