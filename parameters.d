/// Programs that read numbers which they do not draw. What is found for such a
/// program can depend on conditions on these parameters. So it has a report for
/// each case of them, and `CellCases.lean` puts these together. Conditions of the
/// program itself come first, and then the signs that a report needs. Where the
/// mass is zero, the law is the empty one. There can be no value at all. If
/// nothing is found in some of the cases, such as those with weights that are
/// negative, the report is on the parameters in all others.
module qsym.parameters;

import qsym.binding : Bindings;
import qsym.cellproof : Certificate, NumberProgram;
import qsym.drawdata : Definitions;
import qsym.evidence : Reasons, Stated, evident, zero;
import qsym.formalsum : Atom, Part, Power, Sum, Sums;
import qsym.ir : Arena, Rational, Sort, Term;
import qsym.realdata : Bound, Data, Fact, facts, isParameter, parameter, parameterIndex;
import qsym.regions : Region;
import qsym.report : ObservedTerms, Report;
import qsym.shownterm : Shown;
import qsym.spec : Parameter;
import std.algorithm : all, canFind, map;
import std.array : join, replace;
import std.conv : text, to;

@safe:

private alias Q = Rational;
private enum ns = "Distribution.Cells.", class_ = "RealTerm.Knowledge";
private enum answer = "((answer γ).evalDirect ξ ρ)", success = "(Distribution.bindValue " ~ answer ~ " (some some))";

/// A condition that holds in a case, or that fails. There is a reason for it,
/// unless the other case is considered, too. Or a parameter has one value,
/// which takes its place from there on.
private struct Known {
    Data condition;
    bool holds;
    string reason;
    string knowledge; // the definition of what is known with it
    size_t parameter;
    Data value;
}

/// `Cond.decided`: 1 or 0, or -1 if this is not evident.
private int decided(const Stated[] hs, Data c) {
    int both(int absorbing) {
        auto x = decided(hs,c.args[0]);
        if (x == absorbing) return x;
        auto y = decided(hs,c.args[1]);
        return y == absorbing || x >= 0 ? y : -1;
    }
    switch (c.head) {
        case ".truth": return c.args[0].head == "true";
        case ".le", ".lt":
            auto strict = c.head == ".lt";
            if (evident(hs,c.args[1].minus(c.args[0]),strict ? Bound.above : Bound.least)) return 1;
            return evident(hs,c.args[0].minus(c.args[1]),strict ? Bound.least : Bound.above) ? 0 : -1;
        case ".not": auto x = decided(hs,c.args[0]); return x < 0 ? x : 1-x;
        case ".and": return both(0);
        case ".or": return both(1);
        default: return -1;
    }
}
/// `Cond.gives`
private Stated[] gives(Data c, bool holds) {
    Stated[] hs;
    foreach (f; facts(c,holds)) hs ~= Stated(f.bound,f.t.head == ".sub" ? f.t.args[0].minus(f.t.args[1]) : f.t);
    return hs;
}
/// What is known in a case, with values of the parameters.
private struct Situation {
    Known[] known;
    string knowledge() const { return known.length ? known[$-1].knowledge : null; }
    real[] at;
    // The conditions and what follows from them. The last ones come first, as `Knowledge.given` has them.
    Known[] conditions;
    Stated[] hs;
    Fact[] facts;

    Sums sums() {
        auto a = new Sums;
        a.parameters = at.dup;
        a.known = facts.dup;
        return a;
    }
    /// `Cond.case`
    int holds(Data c) const {
        foreach (k; conditions) if (k.condition == c) return k.holds;
        return c.closed ? decided(hs,c) : -1;
    }
}
/// A case with a report, without mass or without a value, or two of them for a
/// condition.
private final class Case {
    Known[] known;    // here beside those outside
    Data condition;   // of a split
    Case yes, no;
    Report report;
    string massive;   // the proof for a mass that is zero
    bool missing;     // The program has no value.
    bool unknown;     // Nothing is found, or this case is left out.
    bool single;      // A parameter has one value.
    bool gate, shut;  // This is the condition in front of a program, or the case without it.
    Situation at;
    string program;   // with fewer parts than outside
    string law, error, mean;    // in Lean
    bool sameLaw, sameMean;     // whether the condition holds or not
}

/// The report on a program from those in every case.
package struct Cases {
    /// The report on the parts of the program that are reached in a case. The
    /// certificate knows the case.
    alias Run = Report delegate(NumberProgram, ref Certificate, ref Shown) @safe;

    private Bindings b;
    private NumberProgram program;
    private Shown shown;
    private bool normalize;
    private Run run;
    private string type;        // of a result in Lean
    private Definitions definitions;
    private bool mean;          // It is asked for the mean.
    private string whole;       // the name of the program
    private size_t coordinates; // of the results, if they are tuples
    private bool partially;     // There can be no value.
    private size_t work;        // of all sums
    private uint fuel = 60;     // reports
    private uint lost;          // cases in which nothing is found
    private enum depth = 8, most = 600_000; // conditions, and the largest work

    static Report of(Arena a, Bindings b, NumberProgram p, const(Parameter)[] variables, bool normalize, scope Run run, string type = "ℝ", Definitions definitions = Definitions.init, bool mean = false) {
        auto shown = Shown(a,b);
        if (!p.parameters.length) {
            auto e = Certificate(new Sums);
            e.definitions = definitions;
            return run(p,e,shown);
        }
        // They are variables of the scalar language.
        foreach (x; p.parameters) {
            auto slot = x["(ξ.real ".length .. $-1].to!uint;
            if (slot >= variables.length) return Report.init;
            shown.parameters ~= a.variable(Sort.real_,slot);
        }
        shown.variables = variables;
        auto all = Cases(b,p,shown,normalize,(() @trusted => cast(Run)run)(),type,definitions,mean);
        auto root = p.gate.known ? all.gated : all.visit(null);
        return root is null ? Report.init : all.merged(root);
    }
    /* Programs that draw a part of a result (`SourceLaw.lean`). */

    /// A condition that holds for all numbers that the program depends on, with the proof.
    static struct Given { Data condition; string proof; }
    /// Whether the law is for all functions, whether there are finitely many values, and what makes them from the labels in Lean.
    static struct Entry { bool all, finite; string make, tame; }

    /// The law of such a program and its mean, as terms for `Source.Law` and `Source.Mean`. The numbers in it have these names,
    /// and there are other variables beside those of the program.
    static Report entry(Arena a, Bindings b, NumberProgram p, Term[] numbers, const(Parameter)[] variables, Given[] given, Entry x, bool normalize, scope Run run, string type, ref Definitions definitions, bool mean) {
        auto shown = Shown(a,b,numbers,variables);
        auto all = Cases(b,p,shown,normalize,(() @trusted => cast(Run)run)(),type,definitions,mean);
        Known[] known;
        foreach (g; given) known = all.with_(known,Known(g.condition,true,g.proof));
        auto root = all.visit(known,true);
        auto r = root is null || all.lost ? Report.init : all.entered(root,x);
        definitions = all.definitions;
        return r;
    }
    private Entry made;
    private string relation; // `Law` or `Mean` of a source
    private Report entered(Case root, Entry x) {
        Report r;
        auto all = paths(root,(c) => false);
        // A parameter with one value is not possible here yet.
        if (!all.all!(x => x.case_.report.available && !x.case_.missing && !x.case_.known.canFind!(k => k.value.known))) return r;
        made = x;
        whole = named(program.term);
        write(root);
        enum source = "Distribution.Rows.Source.";
        auto exact = normalize ? "false" : "true", values = "[" ~ program.parameters.join(", ") ~ "]", entry = text("(.of ",values," ",whole," ",x.make,")");
        string within(string x) { return "(letI : RealTerm.Values := .of " ~ values ~ ";\n      " ~ x ~ ")"; }
        // The program of a case.
        string part(Case c) { return text(" (values := ",values,") (e := ",c.program,") (make := ",x.make,") rfl "); }
        r.terms = new ObservedTerms;
        r.terms.value = whole;
        r.symbolicLaw = r.indexed = true;
        r.law.leanType = type;
        r.law.literal = root.law;
        r.cases = shownAs(paths(root,(c) => c.sameLaw),Region.init,(ref const Report x) => x.measure("@axis@",true));
        r.law.display = r.measure("@axis@");
        relation = "Law";
        r.terms.lawClaim = text(source,"Law ",x.all," ",exact," ",entry," (some (@law@))");
        auto fixed = x.all ? "(fun _ _ _ => rfl)" : x.finite ? "(fun _ => measurable_const)" : "Distribution.Rows.measurable_number";
        r.terms.law = within(proof(root,false,(c) => c.sameLaw,"fun law => " ~ r.terms.lawClaim.replace("(@law@)","(law.getD .zero)"),(c) {
            auto law = c.report.terms.law;
            if (x.finite && !x.all) law = "(Distribution.Rows." ~ (normalize ? "Normalized" : "TotalEq") ~ ".bounded " ~ law ~ ")";
            return "(" ~ source ~ (x.all ? "finite" : "bounded") ~ (normalize ? "" : "_raw") ~ part(c) ~ fixed ~
                "\n      (Distribution.Cylinder.Program.positive " ~ definitions.claim("positive",c.program ~ ".nonneg = true") ~ ")" ~ (normalize ? "" : " " ~ c.report.terms.massive ~ ".1") ~ " " ~ law ~ ")";
        }));
        if (all.all!(x => x.case_.report.provesMean && x.case_.report.law.mean.length && (normalize || x.case_.report.law.mass == "1"))) {
            r.means = shownAs(paths(root,(c) => c.sameMean),Region.init,(ref const Report x) => x.law.mean);
            r.law.mean = Report.inCases(r.means,(ref const Report x) => x.law.mean);
            r.law.score = all[0].case_.report.law.score;
            r.leanMean = root.mean;
            relation = "Mean";
            r.terms.meanClaim = text(source,"Mean ",exact," ",entry," (",r.law.score,") (@mean@)");
            r.terms.mean = within(proof(root,false,(c) => c.sameMean,"fun mean => " ~ r.terms.meanClaim.replace("(@mean@)","mean"),(c) =>
                "(" ~ source ~ (normalize ? "mean" : "raw_mean") ~ part(c) ~ x.tame ~ (normalize ? "" : " " ~ c.report.terms.massive ~ ".1") ~ " " ~ c.report.terms.mean ~ ")"));
        }
        return r;
    }

    // Without the condition of the gate everything fails, or there is nothing.
    private Case gated() {
        enum rounds = "Distribution.Rounds.";
        auto here = new Case, other = new Case;
        here.gate = true;
        here.condition = program.gate;
        here.yes = visit(with_(null,Known(program.gate,true)));
        here.no = other;
        other.shut = true;
        other.known = with_(null,Known(program.gate,false));
        auto fails = program.shutFails, marked = program.markers;
        if (!fails && normalize) {
            // The results are numbers.
            auto make = text("(make := ",marked ? "Distribution.Cylinder.flagged " : "","fun _ _ => (0 : ",type,"))");
            other.massive = "(" ~ rounds ~ "empty_mass reads) (" ~ rounds ~ "empty_" ~ (marked ? "reads " : "meets ") ~ make ~ " reads) rfl";
            return here.yes is null ? null : here;
        }
        auto r = &other.report, law = &r.law;
        r.relation = normalize ? "Normalized" : "TotalEq";
        law.display = law.mean = r.leanMean = "0";
        law.literal = "Distribution.zeroValue";
        law.error = r.leanError = law.leanError = fails ? "1" : "0";
        r.terms = new ObservedTerms;
        string lemma(string name) { return "(" ~ rounds ~ name ~ " reads)"; }
        r.terms.law = lemma(fails ? normalize ? "fails_normalized" : "fails_raw" : marked ? "empty_marked" : "empty_raw");
        r.terms.failure = lemma(fails ? normalize ? "fails_share" : "fails_mass" : "empty_failures");
        r.terms.mean = lemma(fails ? normalize ? "fails_mean" : "fails_moment" : marked ? "empty_marked_moment" : "empty_moment");
        r.terms.conditioned = true;
        return here.yes is null ? null : here;
    }

    /* The cases. */

    // Values for which these conditions hold, and are not close to where they change.
    private bool situation(Known[] known, out Situation s) {
        s.known = known;
        foreach (k; known) if (k.value.known) {
            foreach (ref c; s.conditions) c.condition = c.condition.fixed(k.parameter,k.value);
            foreach (ref h; s.hs) h.t = h.t.fixed(k.parameter,k.value);
        } else {
            s.conditions = k ~ s.conditions;
            s.hs = gives(k.condition,k.holds) ~ s.hs;
        }
        foreach (h; s.hs) s.facts ~= Fact.of(h.bound,h.t);
        auto a = new Sums;
        foreach (t; 0 .. 4000) {
            a.parameters = null;
            foreach (i; 0 .. program.parameters.length) {
                static immutable real[] steps = [0.6180339887L,0.7548776662L,0.5698402910L,0.4142135624L,0.7320508076L,0.2360679775L];
                auto u = ((t+1)*steps[i%$]*(1+0.01L*(i/steps.length))+0.1317L*i)%1, way = (t/(i+1)+i)%4;
                a.parameters ~= way == 0 ? u : way == 1 ? 4*u-2 : way == 2 ? 1+3*u : u < 0.5L ? -1/(u+0.03L) : 1/(1.03L-u);
            }
            foreach_reverse (k; known) if (k.value.known) a.parameters[k.parameter] = a.value(a.read(k.value,0));
            bool clear = true;
            int truth(Data c) {
                switch (c.head) {
                    case ".truth": return c.args[0].head == "true";
                    case ".le", ".lt":
                        import std.math : abs;
                        auto s = a.read(c.args[0],0), t = a.read(c.args[1],0);
                        Q q;
                        if (Sums.minus(t,s).number(q)) return c.head == ".lt" ? q > Q(0) : q >= Q(0);
                        auto x = a.value(s), y = a.value(t);
                        if (!(abs(y-x) > 1e-3L*(abs(x)+abs(y)))) clear = false;
                        return x < y;
                    case ".not": return !truth(c.args[0]);
                    case ".and": auto x = truth(c.args[0]), y = truth(c.args[1]); return x && y;
                    case ".or": auto x = truth(c.args[0]), y = truth(c.args[1]); return x || y;
                    default: return -1;
                }
            }
            bool good = true;
            foreach (k; s.conditions) if (truth(k.condition) != k.holds) { good = false; break; }
            if (!good || !clear) continue;
            s.at = a.parameters;
            return true;
        }
        return false;
    }
    // Why a condition holds in this case, or fails.
    private bool derived(ref Situation s, Data c, out Known k) {
        k.condition = c;
        auto n = new Reasons(s.sums,null,null);
        n.fuel = 60;
        // What it compares, as far as this can be known.
        void visit(Data x) {
            if (x.head != ".le" && x.head != ".lt") { foreach (y; x.args) visit(y); return; }
            auto up = x.args[1].minus(x.args[0]), down = x.args[0].minus(x.args[1]), strict = x.head == ".lt";
            if (decided(n.hs,x) < 0 && !n.tries(strict ? Bound.above : Bound.least,up)) n.tries(strict ? Bound.least : Bound.above,down);
        }
        visit(c);
        auto truth = decided(n.hs,c);
        definitions.knowledge = s.knowledge;
        if (truth >= 0) {
            k.holds = truth == 1;
            k.reason = "(RealTerm.Cond.derived " ~ definitions.claim("follows",text("RealTerm.Cond.follows ",c," ",n.shown," = some ",k.holds)) ~ ")";
            return true;
        }
        // Or a condition that was considered before would be wrong.
        foreach (assumed; [true,false]) foreach (d; s.conditions) if (decided(gives(c,assumed) ~ s.hs,d.condition) == !d.holds) {
            k.holds = !assumed;
            k.reason = "(RealTerm.Cond.refuted " ~ definitions.claim("clashes",text("RealTerm.Cond.clashes ",c," ",assumed," = true")) ~ ")";
            return true;
        }
        return false;
    }
    // Whether a polynomial in one parameter is zero, or on which side of zero it
    // is, is first the question on which side of a root the parameter is.
    private static Data simpler(ref Situation s, Data c) {
        import qsym.univariate : solved;
        auto e = c;
        while (e.head == ".not") e = e.args[0];
        if (e.head == ".and" && e.args[0].head == ".le" && e.args[1].head == ".le" && e.args[0].args[0] == e.args[1].args[1] && e.args[0].args[1] == e.args[1].args[0]) e = e.args[0];
        size_t i;
        Q[] cs, roots;
        if (e.head != ".le" && e.head != ".lt" || !e.args[1].minus(e.args[0]).inParameter(i,cs) || cs.length < 3 || !solved(cs,roots)) return c;
        auto x = Data.of(".fn",Data(parameter(i)),zero);
        foreach (r; roots) {
            auto y = Data.number(r), n = new Reasons(s.sums,null,null);
            auto most = n.tries(Bound.least,y.minus(x)), least = n.tries(Bound.least,x.minus(y));
            // Two of its sides can be left, or all three.
            auto d = most || !least ? Data.of(".lt",x,y) : Data.of(".lt",y,x);
            if (decided(n.hs,d) >= 0) d = most || !least ? Data.of(".le",x,y) : d;
            if (decided(n.hs,d) < 0 && !s.conditions.canFind!(k => k.condition == d)) return d;
        }
        return c;
    }
    // Two facts can say that a parameter has one value.
    private bool pinned(ref Situation s, out Known k) {
        auto n = new Reasons(s.sums,null,null);
        auto a = n.a;
        foreach (i, h; s.hs) foreach (g; s.hs[i+1 .. $]) if (h.bound == Bound.least && g.bound == Bound.least) {
            auto x = a.read(h.t,0), y = a.read(g.t,0);
            Q c;
            if (!Sums.multiple(Sums.negated(x),y,c) || !(c > Q(0))) continue;
            foreach (p; x.parts) if (p.powers.length == 1 && p.powers[0].n == 1 && !p.exponent.length) {
                auto t = a.atoms[p.powers[0].atom];
                if (t.kind != Atom.Kind.function_ || !isParameter(t.name)) continue;
                k.parameter = parameterIndex(t.name);
                k.value = a.data(Sums.scale(Sums.minus(Sum([p]),x),p.factor.inverse),0);
                if (k.value.fixed(k.parameter,zero) != k.value) continue; // It is in other places.
                // The differences in both directions are multiples of these facts.
                auto up = p.factor > Q(0), f = up ? p.factor.inverse : Q(0)-p.factor.inverse;
                auto z = Data.of(".fn",Data(t.name),zero);
                Data times(Q q, Data t) { return q.one ? t : Data.of(".mul",Data.number(q),t); }
                if (!n.given(Bound.least,up ? z.minus(k.value) : k.value.minus(z),times(f,h.t)) || !n.given(Bound.least,up ? k.value.minus(z) : z.minus(k.value),times(f*c,g.t))) return false;
                definitions.knowledge = s.knowledge;
                k.reason = definitions.claim("pins",text("RealTerm.Term.pins ",k.value," ",k.parameter," ",n.shown," = true"));
                return true;
            }
        }
        return false;
    }
    // With this, too.
    private Known[] with_(Known[] known, Known k) {
        auto before = known.length ? known[$-1].knowledge : ".none";
        k.knowledge = definitions.add("known",class_,k.value.known ? text("(.fixed ",before," ",k.parameter," ",k.value,")") : text("(.given ",before," ",k.condition," ",k.holds,")"),true,true);
        return known ~ k;
    }
    // A condition on the parameters that is not decided.
    private static Data undecided(ref Situation s, Data e) {
        if (e.head == ".choose" || e.head == ".mask") if (e.args[0].closed && s.holds(e.args[0]) < 0) return e.args[0];
        if (e.head == ".term" || e.head == ".point") return Data.init;
        foreach (x; e.args) { auto c = undecided(s,x); if (c.known) return c; }
        return Data.init;
    }

    private Case visit(Known[] known, bool first = false) {
        Situation s;
        auto here = new Case;
        if (known.length) here.known = first ? known : [known[$-1]];
        bool possible() {
            while (known.length <= 3*depth && !situation(known,s)) {
                Known k;
                if (!pinned(s,k)) return false;
                known = with_(known,k);
                here.known ~= known[$-1];
            }
            return known.length <= 3*depth;
        }
        Case nothing() {
            debug(cells) { import std.stdio : stderr; () @trusted { stderr.writeln("nothing is known for ",known.map!(k => text(k.holds ? "" : "not ",(k.value.known ? k.value : k.condition).written(null,program.parameters)))); }(); }
            here.unknown = true;
            here.at = s;
            return ++lost > 8 ? null : here;
        }
        if (!possible) return nothing;
        NumberProgram p;
        for (;;) {
            p = program;
            foreach (k; known) if (k.value.known) p = p.fixed(k.parameter,k.value);
            p = p.pruned((c) => s.holds(c));
            here.missing = p.fails;
            auto c = undecided(s,p.data);
            if (!c.known || here.missing) break;
            Known k;
            if (!derived(s,c,k)) return split(here,known,simpler(s,c));
            known = with_(known,k);
            here.known ~= known[$-1];
            if (!possible) return nothing;
        }
        here.program = named(p.term);
        here.single = known.canFind!(k => k.value.known);
        here.at = s;
        if (here.missing) return here;
        if (!fuel || work > most) return null;
        --fuel;
        auto before = definitions;
        auto e = report(here,s,s.knowledge,p);
        if (!here.report.available && e.reasoned.length && !e.least.length) {
            // The reason that a weight is not negative is known from there on.
            definitions = before;
            foreach (w; e.reasoned) {
                Known k;
                auto c = Data.of(".le",zero,w);
                if (known.canFind!(k => k.condition == c) || !derived(s,c,k) || !k.holds) continue;
                known = with_(known,k);
                here.known ~= known[$-1];
                if (!possible) return nothing;
            }
            before = definitions;
            e = report(here,s,s.knowledge,p);
        }
        debug(cells) {
            import std.stdio : stderr;
            () @trusted {
                stderr.writeln("case ",known.map!(k => text(k.holds ? "" : "not ",(k.value.known ? k.value : k.condition).written(null,program.parameters))),": ",here.report.available ? "report" : e.failure,
                    e.undecided.known ? " undecided " ~ e.undecided.toString : "",e.a.open.map!(x => " open " ~ e.a.data(x,0).written(null,program.parameters)));
            }();
        }
        if (program.claim.length && e.undecided.known) {
            // Nothing follows for the answer without this mass.
            auto c = e.undecided.head == ".zero" ? Data.init : positive(e,e.a.read(e.undecided,0));
            if (!c.known || known.canFind!(k => !k.value.known && k.condition == c)) return nothing;
            definitions = before;
            return split(here,known,simpler(s,c));
        }
        // The mass can be zero, or there can be no successes. Then the law is
        // empty, or it stays the same and the mean is zero.
        auto empty = here.massive.length != 0, meanless = mean && here.report.available && !here.report.law.mean.length;
        if (here.report.available && !(meanless && (e.successes.known || e.a.open.length))) return here;
        if (here.report.available && e.successes.known || empty) {
            auto M = empty ? e.undecided : e.successes;
            if (M.head == ".zero") return here;
            definitions = before;
            auto c = positive(e,e.a.read(M,0)), d = simpler(s,c);
            if (d != c) return split(here,known,d);
            // Otherwise it is zero or less by its form, or it is not seen directly.
            auto h = gives(c,false);
            Q k;
            if (h.length != 1 || h[0].bound != Bound.least || !Sums.multiple(e.a.read(zero.minus(M),0),e.a.read(h[0].t,0),k) || !(k > Q(0))) return split(here,known,c);
            auto y = new Case;
            y.known = with_(known,Known(c,false))[$-1 .. $];
            y.program = here.program;
            auto outside = definitions;
            bool same;
            foreach (_; 0 .. 2) {
                definitions = outside;
                y.report = Report.init;
                auto f = report(y,s,y.known[0].knowledge,p,Known(c,false),zero.minus(M));
                // The number can have another form there.
                auto N = empty ? f.undecided : f.successes;
                same = empty ? N == M : !N.known;
                if (same || !N.known) break;
                M = N;
            }
            if (!same) return nothing;
            here.condition = c;
            here.yes = visit(with_(known,Known(c,true)));
            here.no = y;
            return here.yes is null ? null : here;
        }
        definitions = before;
        // The simplest sign that was needed and did not follow, but better one
        // without functions. Weights come first.
        Data open;
        size_t length;
        foreach (i, x; e.least ~ e.a.open) {
            if (i == e.least.length && open.known) break;
            auto c = positive(e,x,i >= e.least.length);
            if (known.canFind!(k => !k.value.known && k.condition == c)) continue;
            auto n = c.size+e.a.data(x,0).size;
            if (c.mentions((f) => !isParameter(f) && f != ".pi" && f != ".sqrt")) n += 1000;
            if (!open.known || n < length) { open = c; length = n; }
        }
        // A law without a mean can have one for some of the parameters.
        if (!open.known) return meanless ? here : nothing;
        here.report = Report.init;
        return split(here,known,simpler(s,open));
    }
    // That a number is positive, or not negative, as a condition. A product has
    // the sign of its only factor with an unknown one. The parts of a sum are on
    // the side on which they are positive, and a single one with parameters
    // stands alone.
    private static Data positive(ref Certificate e, Sum s, bool strict = true) {
        auto a = e.a;
        // Denominators that are positive do not matter.
        Sum[] denominators;
        auto top = a.numerator(s,denominators);
        if (denominators.length && top.known && denominators.all!(d => e.closed.tries(Bound.above,a.data(d,0)))) s = top;
        // For a difference of two exponential functions it is that of the arguments.
        auto known(Power[] all) {
            foreach (x; all) if (!e.closed.tries(Bound.above,a.data(Sum([Part([x],Q(1))]),0))) return false;
            return true;
        }
        if (s.parts.length == 2 && (s.parts[0].exponent.length || s.parts[1].exponent.length) && s.parts[0].powers == s.parts[1].powers &&
            (s.parts[0].factor > Q(0)) != (s.parts[1].factor > Q(0)) && known(s.parts[0].powers)) {
            auto i = s.parts[0].factor > Q(0) ? 0 : 1;
            auto x = Sums.minus(Sum(s.parts[i].exponent),Sum(s.parts[1-i].exponent)), y = a.log(Sums.number((Q(0)-s.parts[1-i].factor)/s.parts[i].factor));
            if (y.known) s = Sums.minus(x,y);
        }
        while (s.parts.length == 1 && !s.parts[0].exponent.length) {
            Power[] open;
            foreach (x; s.parts[0].powers) if (!e.closed.tries(Bound.above,a.data(Sum([Part([Power(x.atom,1)],Q(1))]),0))) open ~= x;
            if (open.length != 1) break;
            auto x = &a.atoms[open[0].atom];
            bool same = x.kind == Atom.Kind.inverse || x.kind == Atom.Kind.function_ && x.name == ".sqrt";
            auto t = same ? x.argument : x.name == ".log" ? Sums.minus(x.argument,Sums.number(1)) : Sum([Part([Power(open[0].atom,1)],Q(1))]);
            if (strict && !(open[0].n & 1)) return Data.of(".not",Data.of(".and",Data.of(".le",a.data(t,0),zero),Data.of(".le",zero,a.data(t,0))));
            if (s.parts[0].factor < Q(0)) t = Sums.negated(t);
            if (Sums.same(t,s)) break;
            s = t;
        }
        Part[] above, below;
        auto constant = Q(0);
        foreach (x; s.parts) if (!x.powers.length && !x.exponent.length) constant = x.factor; else if (x.factor > Q(0)) above ~= x; else below ~= x;
        auto alone = above.length+below.length == 1 ? (above ~ below)[0].factor : Q(1);
        auto left = Sums.negated(Sum(below)), right = Sum(above), c = Sums.number(constant);
        if (!above.length || below.length && constant > Q(0)) right = Sums.add(right,c); else left = Sums.minus(left,c);
        auto k = alone < Q(0) ? Q(0)-alone.inverse : alone.inverse;
        return Data.of(strict ? ".lt" : ".le",a.data(Sums.scale(left,k),0),a.data(Sums.scale(right,k),0));
    }
    // What is found for these values of the parameters. There can be another
    // condition that a number is not negative there.
    private Certificate report(Case c, ref Situation s, string knowledge, NumberProgram p, Known also = Known.init, Data number = Data.init) {
        auto e = Certificate(s.sums);
        if (also.condition.known) {
            auto h = gives(also.condition,also.holds)[0];
            Q k;
            e.closed.hs = h ~ e.closed.hs;
            if (Sums.multiple(e.a.read(number,0),e.a.read(h.t,0),k)) e.closed.given(h.bound,number,k.one ? h.t : Data.of(".mul",Data.number(k),h.t));
        }
        e.definitions = definitions;
        e.definitions.knowledge = knowledge;
        e.program = c.program;
        if (p.positive(e)) c.report = run(p,e,shown);
        if (!c.report.available && e.undecided.known) c.massive = e.massive ~ "\n    " ~ e.reads;
        definitions = e.definitions;
        work += e.a.work;
        return e;
    }
    private Case split(Case here, Known[] known, Data c) {
        size_t open;
        foreach (k; known) open += !k.reason.length;
        if (open >= depth) return null;
        here.condition = c;
        here.yes = visit(with_(known,Known(c,true)));
        here.no = here.yes is null ? null : visit(with_(known,Known(c,false)));
        return here.no is null ? null : here;
    }

    /* All of them. */

    // The law and the share of the failures as Lean writes them, and the mean.
    // Where they are the same in both cases of a condition, it is left out.
    private void write(Case c) {
        if (c.yes is null) {
            auto r = &c.report;
            string present(string x) { return !partially ? x : c.missing ? "none" : "some (" ~ x ~ ")"; }
            if (c.unknown) return;
            c.law = c.missing ? "none" : r.available ? r.law.literal : "Distribution.zeroValue";
            c.error = present(!r.available ? "1" : r.leanError.length ? r.leanError : "0");
            auto parts = r.law.componentMeans;
            c.mean = present(parts.length ? "![" ~ parts.join(", ") ~ "]" : !coordinates ? (r.available ? r.leanMean : "0") : "fun _ => 0");
            return;
        }
        write(c.yes);
        write(c.no);
        auto x = c.yes, y = c.no;
        string both(string s, string t, bool same) { return same ? s : "if " ~ c.condition.written(null,program.parameters) ~ " then " ~ s ~ " else " ~ t; }
        // Where nothing is known, there is no reason for another one.
        if (!x.law.length) { x.law = y.law; x.error = y.error; x.mean = y.mean; }
        if (!y.law.length) { y.law = x.law; y.error = x.error; y.mean = x.mean; }
        c.sameLaw = x.law == y.law && x.error == y.error;
        c.sameMean = x.mean == y.mean;
        c.law = both(x.law,y.law,c.sameLaw);
        c.error = both(x.error,y.error,c.sameLaw);
        c.mean = both(x.mean,y.mean,c.sameMean);
    }
    // The proof of a statement from those in every case.
    private string proof(Case c, bool two, scope bool delegate(Case) @safe same, string statement, scope string delegate(Case) @safe leaf, size_t level = 0, string sound = "RealTerm.noSound",
        string program_ = null, string reads = "(evaluated γ ξ ρ)", Data inside = Data.init, string valid = null) {
        if (!program_.length) {
            program_ = whole;
            inside = limits;
            valid = text("((RealTerm.Cond.holds_statement [] ",limits.toString,").2 valid)");
        }
        string s;
        foreach (i, k; c.known) {
            auto name = text("s",level,i ? text("_",i) : ""), given = text(".given ",sound," rfl ",k.reason.length ? k.reason : text("h",level));
            if (k.value.known) {
                auto pin = "p" ~ name[1 .. $];
                s ~= text("have ",pin," := RealTerm.Term.pinned ",k.reason,"\n      ");
                given = text(".fixed ",sound," ",pin);
                program_ = text("(",program_,".fixed ",k.parameter," ",k.value,")");
                reads = text("(",reads,".fixed ",pin,")");
                if (inside.known) {
                    valid = text("((RealTerm.Cond.fixed_value ",pin," [] ",inside.toString,").trans ",valid,")");
                    inside = inside.fixed(k.parameter,k.value);
                }
            }
            s ~= text("haveI ",name," : @RealTerm.Sound _ ",k.knowledge," := ",given,"\n      letI : ",class_," := ",k.knowledge,"\n      ");
            sound = name;
            definitions.knowledge = k.knowledge;
        }
        if (c.unknown) {
            Known k;
            if (!derived(c.at,inside,k) || k.holds) excluded = false;
            return text(s,"(RealTerm.Cond.excluded ",valid," ",k.reason,")");
        }
        if (c.shut) return text(s,"have reads := ",reads,"\n      ",leaf(c));
        auto reached = c.yes is null ? definitions.claim("reached",program_ ~ ".pruned = " ~ c.program) : null;
        if (c.yes is null && relation.length) return text(s,"have reads := Distribution.Rows.made_",program.everywhere ? "meets" : "reads"," ",made.make," ",c.program,"\n      Distribution.Rows.Source.",relation,".within ",reached,"\n        ",leaf(c));
        if (c.yes is null) return text(s,"have reads := ",reads,".within ",reached,"\n      ",leaf(c));
        ++level;
        s ~= ns ~ (same(c) ? "both" : "split") ~ (two ? "₂" : "") ~ " (P := " ~ statement ~ ") " ~ c.condition.toString;
        foreach (i, x; [c.yes,c.no]) s ~= text("\n      (fun h",level," => ",
            proof(x,two,same,statement,leaf,level,sound,program_,c.gate ? text("(",reads,".",i+1," h",level,")") : reads,inside,valid),")");
        return s;
    }

    private static bool found(Case c) { return c.yes is null ? !c.unknown : found(c.yes) || found(c.no); }
    // The cases with the conditions that lead to them.
    private static struct Path { Region region; Case case_; }
    private static Path[] paths(Case c, scope bool delegate(Case) @safe same, Region before = Region.init) {
        if (c.yes is null) return c.unknown ? null : [Path(before,c)];
        if (same(c)) return paths(c.yes,same,before) ~ (found(c.yes) ? null : paths(c.no,same,before));
        return paths(c.yes,same,before.with_(c.condition)) ~ paths(c.no,same,before.with_(Region.opposite(c.condition)));
    }
    // Those with a text, and the same ones together, inside of a region.
    private Report.Case[] shownAs(Path[] all, Region valid, scope string delegate(ref const Report) @safe text) {
        // The law and the error use the same paths but can group them differently.
        all = all.dup;
        string[] texts;
        foreach (x; all) texts ~= text(x.case_.report);
        again: foreach (i; 0 .. all.length) foreach (j; i+1 .. all.length) {
            Region r;
            if (texts[i] != texts[j] || !Region.joined(all[i].region,all[j].region,r)) continue;
            all[i].region = r;
            all = all[0 .. j] ~ all[j+1 .. $];
            texts = texts[0 .. j] ~ texts[j+1 .. $];
            goto again;
        }
        Report.Case[] cases;
        foreach (i, x; all) if (texts[i].length) cases ~= Report.Case(x.region.inside(valid).shown((t) => shown.number(t),(t) => shown.condition(t)),x.case_.report);
        return cases;
    }

    private static size_t tuple(Case c) { return c.yes is null ? c.report.law.componentMeans.length : tuple(c.yes) ? tuple(c.yes) : tuple(c.no); }

    // Where there is a value: in a region, or where none of those holds in which there is none.
    private static Region domain(Path[] all) {
        Region[] live, dead;
        foreach (x; all) if (x.case_.missing) dead ~= x.region; else live ~= x.region;
        live = fewer(live);
        if (live.length == 1) return live[0];
        Region r;
        foreach (x; fewer(dead)) r = r.with_(x.opposite);
        return r;
    }
    private static Region[] fewer(Region[] rs) {
        again: foreach (i; 0 .. rs.length) foreach (j; i+1 .. rs.length) {
            Region r;
            if (!Region.joined(rs[i],rs[j],r)) continue;
            rs[i] = r;
            rs = rs[0 .. j] ~ rs[j+1 .. $];
            goto again;
        }
        return rs;
    }
    private Data limits;           // of the parameters, where nothing is known behind them
    private bool excluded = true;  // The cases without a report are behind them.

    private Report merged(Case root) {
        Report r;
        auto all = paths(root,(c) => false);
        if (!all.canFind!(x => x.case_.report.available)) return r;
        if (mean && all.canFind!(x => x.case_.report.available && x.case_.report.law.mean.length)) {
            // The other cases are left out.
            foreach (x; all) if (x.case_.report.available && !x.case_.report.law.mean.length) { x.case_.unknown = true; ++lost; }
            all = paths(root,(c) => false);
        }
        auto valid = Region.init;
        if (lost) {
            // They are left out, too, where there is no value.
            if (!all.canFind!(x => x.case_.report.available && !x.case_.single)) return r;
            Path[] some;
            foreach (x; all) if (x.case_.missing) x.case_.unknown = true; else some ~= x;
            all = some;
            Region[] rs;
            foreach (x; all) rs ~= x.region;
            rs = fewer(rs);
            foreach (x; rs) limits = limits.known ? Data.of(".or",limits,x.condition) : x.condition;
            valid = rs.length == 1 ? rs[0] : Region.init.with_(limits);
            foreach (c; valid.ordered) {
                size_t last;
                foreach (i; 0 .. program.parameters.length) if (c.mentions((f) => f == .parameter(i))) last = i;
                auto slot = program.parameters[last]["(ξ.real ".length .. $-1].to!uint;
                auto old = slot in r.limits;
                r.limits[slot] = (old is null ? "" : *old ~ "∧") ~ Region([c]).shown((t) => shown.number(t),(t) => shown.condition(t),valid.conditions.length > 1);
            }
        }
        partially = all.canFind!(x => x.case_.missing);
        coordinates = tuple(root);
        write(root);
        auto law = &r.law;
        if (partially) {
            valid = domain(all);
            r.domain = valid.shown((t) => shown.number(t),(t) => shown.condition(t));
        }
        // The cases with a value.
        Path[] present(scope bool delegate(Case) @safe same) {
            Path[] some;
            foreach (x; paths(root,same)) if (!x.case_.missing) some ~= Path(x.region.inside(valid),x.case_);
            return some;
        }
        auto laws = present((c) => c.sameLaw);
        bool lacks = partially && normalize, means = true;
        foreach (x; all) if (!x.case_.missing) {
            auto y = &x.case_.report;
            if (!y.available) { lacks = true; continue; }
            y.symbolicLaw = true;
            means = means && y.law.mean.length;
            if (!law.score.length) law.score = y.law.score;
            if (!law.componentMeans.length) law.componentMeans = y.law.componentMeans;
        }
        r.cases = shownAs(laws,valid,(ref const Report x) => x.available ? x.measure("@axis@") : null);
        if (!law.score.length) means = false;
        if (means) r.means = shownAs(present((c) => c.sameMean),valid,(ref const Report x) => x.available ? x.law.mean : null);
        auto markers = program.markers, finite = program.make != NumberProgram.init.make;
        r.symbolicLaw = r.indexed = true;
        law.leanType = type;
        law.mass = law.successMass = "1"; // It can depend on the case.
        law.display = r.measure("@axis@");
        law.literal = root.law;
        auto terms = r.terms = new ObservedTerms;
        whole = named(program.term);
        program.evaluated(terms,whole);

        // What is said of a law, the share of the failures and the mean.
        auto relation = finite ? (lacks ? (markers ? "Marked" : "") ~ "Conditioned" : normalize ? "Normalized" : "TotalEq") :
            (markers ? "Marked" : "") ~ "Bounded" ~ (lacks ? "Conditioned" : normalize ? "Normalized" : "Eq");
        auto live = markers ? "(Distribution.bindValue @d@ (some some))" : "@d@";
        r.relation = relation;
        auto shape = "Distribution." ~ relation ~ " @d@ " ~ (!markers ? "@law@" : lacks ? "@law@ @p@" : "(Distribution.withFailure @law@ @p@)");
        terms.lawClaim = partially && markers ? "Distribution.MarkedPartly @d@ (fun law p => " ~ shape.replace("@law@","law").replace("@p@","p") ~ ") @law@ @p@" : shape;
        terms.partially = partially;
        string number(string claim, string name) { return partially ? "Distribution.Partly @d@ (fun x => " ~ claim.replace(name,"x") ~ ") " ~ name : claim; }
        terms.failureClaim = number("Distribution." ~ (normalize ? "FailureShare " : "FailureMass ") ~ "@d@ " ~ live ~ " @p@","@p@");
        auto claimed = "Distribution." ~ (normalize ? "ConditionedMean " : "RawIntegral ") ~ live, n = coordinates;
        terms.meanClaim = number(n ? text("∀ i : Fin ",n,", ",claimed," (fun x => scores x i) (@mean@ i)") : claimed ~ " (" ~ law.score ~ ") @mean@","@mean@");
        string about(string claim, string name) { return "fun " ~ name[1 .. $-1] ~ " => " ~ claim.replace("@d@",answer).replace(name,name[1 .. $-1]); }

        string within(string x) { return "(letI : RealTerm.Values := .of [" ~ program.parameters.join(", ") ~ "];\n      " ~ x ~ ")"; }
        string evidence(Case c) { return c.massive ~ " rfl"; }
        auto nothing = "(" ~ ns ~ "no_value" ~ (program.everywhere ? "_met" : "") ~ " reads rfl)";
        terms.law = within(proof(root,markers,(c) => c.sameLaw,
            markers ? "fun law p => " ~ terms.lawClaim.replace("@d@",answer).replace("@law@","law").replace("@p@","p") : about(terms.lawClaim,"@law@"),(c) {
            if (c.missing) return markers ? "⟨" ~ nothing ~ ", rfl⟩" : normalize ? "(Or.inr (Or.inr ⟨" ~ nothing ~ ", rfl⟩))" :
                "(" ~ ns ~ "undefined_" ~ (finite ? "choice" : "law") ~ " reads rfl)";
            if (c.report.available) return lacks ? "(Or.inl " ~ c.report.terms.law ~ ")" : c.report.terms.law;
            auto none = "⟨" ~ ns ~ (markers ? "marked_" : "") ~ (finite ? "no_choice" : "no_law") ~ " " ~ evidence(c);
            return markers ? "(Or.inr " ~ none ~ ", rfl, rfl⟩)" : "(Or.inr (Or.inl " ~ none ~ ", rfl⟩))";
        }));
        law.error = "0";
        // Without mass everything has failed.
        string error(ref const Report x) @safe { return x.available ? x.law.error : "1"; }
        if (markers || lacks || partially) law.error = r.within(Report.inCases(shownAs(laws,valid,&error),&error));
        if (!markers && normalize && (lacks || partially || limits.known)) {
            r.leanError = root.error;
            terms.failure = within(proof(root,false,(c) => c.sameLaw,about(terms.failureClaim,"@p@"),(c) {
                if (c.missing) return nothing;
                if (c.report.available) return "(Distribution.Reported.noFailure " ~ c.report.terms.law ~ ")";
                auto none = "(" ~ ns ~ (program.everywhere ? "no_mass_met " : "no_mass ") ~ evidence(c) ~ ")";
                return "(Distribution.Reported.failureShare_none " ~ none ~ " " ~ none ~ ")";
            }));
        }
        if (markers) {
            r.leanError = root.error;
            terms.failure = within(proof(root,false,(c) => c.sameLaw,about(terms.failureClaim,"@p@"),
                (c) => c.missing ? nothing : c.report.available ? c.report.terms.failure : "(" ~ ns ~ "failure_none " ~ evidence(c) ~ ")"));
        }
        terms.conditioned = true;
        if (limits.known) terms.valid = limits.written(null,program.parameters);
        scope(exit) terms.definitions = definitions.code;
        if (means) {
            law.mean = r.within(Report.inCases(r.means,(ref const Report x) => x.law.mean));
            r.leanMean = root.mean;
            terms.mean = within(proof(root,false,(c) => c.sameMean,
                n ? text("fun (mean : ",partially ? "Option (" : "","Fin ",n," → ℝ",partially ? ")" : "",") => ",terms.meanClaim.replace("@d@",answer).replace("@mean@","mean")) : about(terms.meanClaim,"@mean@"),(c) {
                if (c.missing) return nothing;
                auto found = c.report.terms is null ? null : c.report.terms.mean;
                if (c.report.available && !normalize) return found;
                if (c.report.available && !c.report.terms.conditioned) return n ? "(Distribution.ConditionedMean.all " ~ found ~ ")" : "(Or.inl " ~ found ~ ")";
                if (!c.report.available) found = "(Or.inr ⟨" ~ ns ~ (markers ? "no_success_of_none " : program.everywhere ? "no_mass_met " : "no_mass ") ~ evidence(c) ~ ", rfl⟩)";
                return n ? "(fun _ => " ~ found ~ ")" : found;
            }));
        }
        return excluded ? r : Report.init;
    }
    private string named(string term) { return definitions.add("program","Distribution.Cylinder.Program",term); }
}
