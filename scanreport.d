/// Programs that draw rows of truth values and return whether something is so
/// for the entries, which a loop finds out. The entries of all rows have the
/// same law, so this is what a machine says of one long row.
module qsym.scanreport;

import qsym.automaton : exactMachineLength, machineLaw, substringAutomaton;
import qsym.binding : Bindings;
import qsym.collected : outcomeType;
import qsym.drawdata : Definitions;
import qsym.drawn : Drawn;
import qsym.drawnreport : Chain, place;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Builtin, Number, Rational, Sort, Term;
import qsym.machineproof : machineCertificate;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.passage : Passage;
import qsym.realterm : rationalForm;
import qsym.report : ObservedTerms, Report, renameWord;
import qsym.roundreport : roundReport;
import qsym.rowproduct : lengthNames;
import qsym.rowread : Row;
import qsym.rowscan : leanType;
import qsym.rowvalue : carrierOf, isRow;
import qsym.spec : Parameter;
import qsym.types : TypeId, TypeKind;
import std.algorithm : all, canFind;
import std.array : join, replace, split;
import std.ascii : isAlphaNum, isDigit;
import std.conv : text;

@safe:

private alias Q = Rational;
private alias argument = OpenEvaluation.argument;
private enum ns = "Distribution.Rows.", source = ns ~ "Source.";

private bool fail(string why) {
    debug(cells) { import std.stdio : stderr; () @trusted { stderr.writeln("scanned: ",why); }(); }
    return false;
}

/// The report on such a program.
package Report scanReport(Arena a, FunctionResult result, bool markers, bool normalize, FunctionSyntax* syntax, string axis, bool mean = false) {
    auto b = result.bindings;
    if (syntax is null || b is null || result.exhausted || result.lowered || result.scalarOnly) return Report.init;
    auto type = outcomeType(result,markers);
    Sort sort;
    TypeId entry;
    if (type == TypeId.init || b.typePool.view(type).kind != TypeKind.boolean && !b.typePool.scalarSort(type,sort) && !isRow(b,type,entry)) return Report.init;
    auto r = new LongRow;
    if (!r.open(a,b,syntax,markers,normalize,mean,result.reduction.output.id)) return Report.init;
    if (r.settled) return r.constant_(b.typePool.view(type).kind == TypeKind.boolean ? Sort.boolean : sort);
    if (r.whole !is null) return r.listed(type,axis);
    if (r.p.scan.counts) return roundReport(a,result,markers,normalize,syntax,mean,r);
    return r.weigh ? r.scanned : Report.init;
}

/// All rows that a program draws, one behind the other, if a loop reads them.
package struct LongRow {
    Chain* p;
    string proof, code;
    Q weight;        // of `true`
    string n, N;     // the length, as it is shown and in Lean
    bool concrete;
    ulong steps;
    private Row* whole; // It is what the program returns.
    private bool settled; // It is one truth value or number, whatever is drawn.

    bool open(Arena a, Bindings b, FunctionSyntax* syntax, bool markers, bool normalize, bool mean, uint root) {
        p = Chain.of(a,b,syntax,markers,normalize,mean);
        if (!p.loops(root)) return false;
        p.reads = true;
        Passage.State s;
        s.id = root;
        bool still;
        proof = p.draws(s,still);
        if (!proof.length || !p.parts.length) return false;
        settled = p.scan is null && p.joined is null && (p.result.kind == OpenValue.Kind.truth ? p.result.value.length != 0 : p.result.plain && p.result.form.number);
        if (settled) return true;
        if (p.scan !is null && p.result.value != p.scan.value || p.scan is null && p.joined is null) return false;
        // The rows that are read are all of them, in the order in which they are drawn.
        whole = p.scan is null ? p.joined : null;
        auto lists = whole !is null ? whole.lists : p.scan.row.lists;
        if (whole is null && p.scan.letters !is null) lists = p.scan.letters.lists ~ lists;
        if (lists.length != p.parts.length) return fail("not all rows");
        Term count;
        foreach (i, ref x; p.parts) {
            if (x.row is null || x.row.reads is null || lists[i] != x.row.reads.lists[0]) return fail("the order of the rows");
            if (whole is null && b.typePool.view(x.drawn.parts[0].type).kind != TypeKind.boolean) return fail("other entries");
            x.marks = [p.parts.length == 1 ? null : Chain.digits(i+1)];
            count = i ? a.call(Builtin.addN,[count,x.row.count]) : x.row.count;
        }
        if (p.parts.length == 1) { n = p.parts[0].row.n; N = p.parts[0].row.N; }
        else {
            import qsym.simplify : simplify;
            auto short_ = simplify(a,count);
            Term[] lengths = p.lengths.dup;
            string unused;
            if (short_.exhausted || !lengthNames(a,short_.output,*syntax,lengths,n,unused)) return fail("the length");
            count = short_.output;
            N = p.parts[$-1].row.N;
            foreach_reverse (ref x; p.parts[0 .. $-1]) N = "(" ~ x.row.N ~ " + " ~ N ~ ")";
        }
        Number size;
        concrete = b.literalNumber(count,size) && size.re.small;
        if (concrete) steps = size.re.integer;
        foreach (ref x; p.parts) proof = proof.replace("@" ~ x.name ~ "@",x.source_);
        return true;
    }
    /// The program for an entry of any row, if there is only one, with definitions for this.
    Drawn* entry(ref Definitions definitions) {
        auto x = &p.parts[0].drawn.parts[0];
        foreach (ref y; p.parts[1 .. $]) {
            auto z = &y.drawn.parts[0];
            if (z.program.term != x.program.term || z.program.parameters != x.program.parameters || z.making != x.making) return null;
        }
        auto name = definitions.add("program","Distribution.Cylinder.Program",x.program.term);
        foreach (ref y; p.parts) foreach (code; y.drawn.parts[0].defined(y.marks[0],true,name)) definitions.code ~= code;
        return x;
    }

    /// The weight of `true`, if it is the same number everywhere.
    private bool weigh() {
        string place = "i";
        while (p.syntax.scalar.variables.canFind!(x => x.name == place)) place ~= "₁";
        Definitions definitions;
        foreach (i, ref x; p.parts) {
            auto entry = &x.drawn.parts[0];
            auto l = entry.law(x.marks[0]," (hj : j < " ~ x.row.N ~ ")",p.syntax.scalar.variables ~ Parameter(place,Sort.natural),true,p.normalize,true,definitions);
            Q w;
            if (!l.known || !constant(l.report.law.mean,w) || i && w != weight) return fail("the weights of an entry");
            weight = w;
            // The entries have this law, if both values are possible.
            static string quotient(Q x) { return text("(",x.numerator," / ",x.denominator,")"); }
            if (l.literal != quotient(Q(1)-w) ~ " •ᵐ δᵐ (false) +ᵐ " ~ quotient(w) ~ " •ᵐ δᵐ (true)") return fail("the law of an entry: " ~ l.literal);
            x.laws = [l];
            code ~= l.code;
        }
        return true;
    }
    /// The program draws the rows and goes on with what the loop finds out, or returns them.
    string claim() {
        return ns ~ "Draws @answer@ (fun x : " ~ carrier ~ " => " ~ returned(over(whole !is null ? p.result.value : p.scan.value)) ~ ") " ~ (p.markers ? "(some Distribution.Presentation.zero)" : "none") ~ "\n      " ~ sources;
    }
    string sources() { return joined(source ~ "and",(size_t k) => p.parts[k].source_); }
    /// The rows as lists, and that their entries are drawn one after the other.
    string list() { return "(g := fun x : " ~ carrier ~ " => " ~ over(whole !is null ? whole.list : p.scan.letters is null ? p.scan.row.list : "(" ~ p.scan.letters.list ~ " ++ " ~ p.scan.row.list ~ ")") ~ ")"; }
    string like() const {
        auto x = ns ~ "listed_row";
        foreach (_; 1 .. p.parts.length) x = "(" ~ ns ~ "listed_joined (fun _ => List.length_ofFn) " ~ ns ~ "listed_row " ~ x ~ ")";
        return x;
    }
    // A number, as it is shown.
    private static bool constant(string x, out Q q) {
        auto xs = x.split("/");
        if (!xs.length || xs.length > 2) return false;
        foreach (y; xs) if (!y.length || !y.all!isDigit) return false;
        q = Q(xs[0]);
        if (xs.length == 2) q = q/Q(xs[1]);
        return true;
    }

    private string joined(string name, scope string delegate(size_t) @safe of) {
        auto x = of(p.parts.length-1);
        foreach_reverse (k; 0 .. p.parts.length-1) x = "(" ~ name ~ " " ~ of(k) ~ " " ~ x ~ ")";
        return x;
    }
    // The type of all rows, and a value for them.
    private string carrier() {
        auto x = p.parts[$-1].carrier;
        foreach_reverse (ref y; p.parts[0 .. $-1]) x = "(" ~ y.carrier ~ " × " ~ x ~ ")";
        return x;
    }
    private string over(string value) {
        foreach (k, ref x; p.parts) value = renameWord(value,x.name,place(p.parts.length,k,"x"));
        return value;
    }
    private string returned(string x) { return "some (.dirac " ~ (p.markers ? "(Distribution.Presentation.dirac " ~ x ~ ")" : x) ~ ")"; }

    // The report on a program that does not use what it draws.
    private Report constant_(Sort sort) {
        auto i = "i";
        while (p.syntax.scalar.variables.canFind!(x => x.name == i)) i ~= "₁";
        Definitions definitions;
        size_t programs;
        foreach (ref x; p.parts) {
            foreach (ref d; x.drawn.parts) {
                x.marks ~= Chain.digits(++programs);
                auto l = d.law(x.marks[$-1],x.row !is null ? " (hj : j < " ~ x.row.N ~ ")" : null,p.syntax.scalar.variables ~ (x.row !is null ? [Parameter(i,Sort.natural)] : null),d.finite,p.normalize,true,definitions);
                if (!l.known || !l.report.law.mean.length) { fail("the mass of a part"); return Report.init; }
                x.laws ~= l;
                code ~= l.code;
            }
            proof = proof.replace("@" ~ x.name ~ "@",x.source_);
        }
        // The value in Lean and as it is shown, and its number.
        auto truth = sort == Sort.boolean, holds = truth && p.result.holds;
        auto shown = truth ? holds ? "1" : "0" : p.result.form.value.toString, type = truth ? "Bool" : leanType(sort);
        auto value = truth ? p.result.value : "(" ~ shown ~ " : " ~ type ~ ")";
        Report r;
        auto law = &r.law;
        r.symbolicLaw = r.indexed = true;
        r.scalarParameters = p.lengths;
        r.relation = p.normalize ? "Normalized" : "TotalEq";
        law.leanType = type;
        law.display = "δ(" ~ shown ~ ")[@axis@]";
        law.literal = "(some (.dirac " ~ value ~ "))";
        law.mass = law.successMass = "1";
        law.error = "0";
        auto terms = r.terms = new ObservedTerms;
        terms.definitions = code;
        terms.claim = ns ~ "Draws @answer@ (fun x : " ~ carrier ~ " => " ~ returned(value) ~ ") " ~ (p.markers ? "(some Distribution.Presentation.zero)" : "none") ~ "\n      " ~ sources;
        terms.evaluation = proof;
        auto through = "(" ~ ns ~ "Draws.through (p := fun x : " ~ carrier ~ " => " ~ value ~ ") (rest := fun x => " ~ returned("x") ~ ")\n      (evaluated γ ξ ρ)).returns", mass = joined(ns ~ "both",(size_t k) => p.parts[k].massive);
        terms.law = "(" ~ ns ~ "Returns." ~ (p.markers ? "marked_" : "") ~ (p.normalize ? "normalized" : "total") ~ " " ~ through ~ "\n      (" ~ source ~ "Law.settled " ~ mass ~ " " ~ value ~ ") " ~ ns ~ "Spelled.same)";
        if (!p.mean) return r;
        law.mean = shown;
        law.score = truth ? "fun x => if x then 1 else 0" : "fun x => (x : ℝ)";
        r.leanMean = truth ? shown : sort == Sort.real_ ? value : "(" ~ value ~ " : ℝ)";
        terms.meanClaim = "Distribution." ~ (p.normalize ? "ConditionalMean " : "RawIntegral ") ~ (p.markers ? "(Distribution.bindValue @d@ (some some))" : "@d@") ~ " (" ~ law.score ~ ") (@mean@)";
        terms.mean = "(" ~ ns ~ "Returns." ~ (p.markers ? "marked_" : "") ~ (p.normalize ? "mean" : "raw") ~ " " ~ through ~ " _\n      (" ~ source ~ "Mean.settled (γ := " ~ carrier ~ ") (S := " ~ sources ~ ") " ~ mass ~ " " ~ r.leanMean ~ "))";
        return r;
    }

    // The report on the long row as the result, whose entries have the same law everywhere.
    private Report listed(TypeId type, string axis) {
        auto i = "i";
        while (axis == i || p.syntax.scalar.variables.canFind!(x => x.name == i)) i ~= "₁";
        bool finite = true;
        foreach (ref x; p.parts) finite = finite && x.drawn.parts[0].finite;
        Definitions definitions;
        foreach (k, ref x; p.parts) {
            auto l = x.drawn.parts[0].law(x.marks[0]," (hj : j < " ~ x.row.N ~ ")",p.syntax.scalar.variables ~ Parameter(i,Sort.natural),finite,p.normalize,p.mean,definitions);
            if (!l.known || renameWord(l.literal,"j","") != l.literal || k && l.literal != p.parts[0].laws[0].literal) { fail("the laws of the entries"); return Report.init; }
            x.laws = [l];
            code ~= l.code;
        }
        auto each = &p.parts[0].laws[0];
        Report r;
        auto law = &r.law;
        r.symbolicLaw = r.indexed = true;
        r.scalarParameters = p.lengths;
        r.relation = finite ? p.normalize ? "Normalized" : "TotalEq" : (p.markers ? "Marked" : "") ~ (p.normalize ? "ImageNormalized" : "ImageEq");
        law.leanType = carrierOf(p.a,p.b,type);
        law.latticePMF = each.report.rowPMF(n,i);
        law.display = each.single.length ? "δ([" ~ each.single ~ " for " ~ i ~ " in 0.." ~ n ~ "])[@axis@]" : "∏(" ~ i ~ "<" ~ n ~ "). (" ~ each.report.measure("@axis@[" ~ i ~ "]",true) ~ ")";
        law.literal = "Distribution.IndependentProduct.independent " ~ argument(N) ~ " (fun j : ℕ => " ~ each.literal ~ ") " ~ ns ~ "row";
        if (p.normalize || p.parts.all!(x => x.laws[0].report.cases.all!(c => c.report.law.mass == "1"))) law.mass = law.successMass = "1";
        law.error = "0";
        auto terms = r.terms = new ObservedTerms;
        terms.definitions = code;
        terms.claim = claim;
        terms.evaluation = proof;
        auto through = "(" ~ ns ~ "Draws.through (p := fun x : " ~ carrier ~ " => " ~ over(p.result.value) ~ ") (rest := fun x => " ~ returned("x") ~ ")\n      (evaluated γ ξ ρ)).returns";
        auto entries = joined(ns ~ "spliced_law (p := fun _ => " ~ each.literal ~ ")",(size_t k) => "(entry" ~ p.parts[k].marks[0] ~ "_law ξ)");
        terms.law = "(" ~ ns ~ "Returns." ~ (p.markers ? "marked_" : "") ~ (finite ? "" : p.normalize ? "image_" : "image") ~ (p.normalize ? "normalized" : finite ? "total" : "") ~ (finite ? "" : " measurable_id") ~ " " ~ through ~
            "\n      (" ~ source ~ "Like.rows " ~ list ~ " " ~ like ~ " " ~ entries ~ ") " ~ ns ~ "Spelled.same)";
        auto m = &each.report;
        if (!p.mean || !m.law.mean.length || !p.parts.all!(x => x.laws[0].report.leanMean == m.leanMean) || renameWord(m.leanMean,"j","") != m.leanMean) return r;
        r.indexedMean(n,N,i,m.law.mean,"(fun j : ℕ => " ~ m.leanMean ~ ")");
        r.meanFromLaw = false;
        law.score = m.law.score;
        auto score = ns ~ "place (β := " ~ p.parts[0].drawn.parts[0].carrier ~ ") (" ~ law.score ~ ") i.val";
        terms.meanClaim = "∀ i : Fin " ~ argument(N) ~ ", Distribution." ~ (p.normalize ? "ConditionalMean " : "RawIntegral ") ~ (p.markers ? "(Distribution.bindValue @d@ (some some))" : "@d@") ~ " (" ~ score ~ ") ((@mean@) i)";
        terms.mean = "(fun i => " ~ ns ~ "Returns." ~ (p.markers ? "marked_" : "") ~ (p.normalize ? "mean" : "raw") ~ " (evaluated γ ξ ρ).returns _\n      (" ~ source ~ "Like.places " ~ list ~ " " ~ like ~ " i.isLt " ~
            joined(ns ~ "spliced_mean (a := fun _ => " ~ m.leanMean ~ ")",(size_t k) => "(entry" ~ p.parts[k].marks[0] ~ "_mean ξ)") ~ "))";
        return r;
    }

    // What is said of the long row.
    private static struct Said {
        string hit, miss;      // the probabilities, as they are shown
        string value, missing; // the same in Lean
        string term;           // the proof
        string sum;            // that the weights are one together
        string complement;     // that this is so for the probabilities
        bool plain;            // The weights are not written as quotients of natural numbers.
    }
    private Said machine(Q rest, string m, string M, ulong last) {
        auto scan = p.scan;
        auto weights = machineLaw(scan.machine,[rest,weight]);
        string bits;
        foreach (x; scan.word) bits ~= x ? '1' : '0';
        auto c = machineCertificate(scan.machine,weight,M,bits,scan.looks,concrete);
        Said x;
        if (concrete && exactMachineLength(scan.machine.next.length,weight,last)) {
            auto v = weights.probability(last);
            x.hit = v.toString;
            x.miss = (Q(1)-v).toString;
        } else {
            x.hit = weights.formula(m);
            x.miss = "(1-" ~ x.hit ~ ")";
        }
        x.value = c.value;
        x.missing = c.miss;
        x.term = c.term;
        x.sum = c.sum;
        x.complement = c.complement;
        return x;
    }
    // A word that is drawn like the other entries.
    private Said wordlike(Q rest) {
        enum ns = "Distribution.Automaton.";
        Said x;
        auto m = p.scan.many, n = cast(size_t)steps-m;
        // The numbers for all words are added up.
        if (!concrete || (n << m) > 2048) { fail("too many words"); return x; }
        auto all = Q(0);
        foreach (w; 0 .. 1u << m) {
            uint[] word;
            auto weight = Q(1);
            foreach (k; 0 .. m) { word ~= w>>k&1; weight = weight*(word[k] ? this.weight : rest); }
            all = all+weight*machineLaw(substringAutomaton(word),[rest,this.weight]).probability(n);
        }
        auto a = text(rest.numerator*(weight.denominator/rest.denominator)), b = text(weight.numerator), den = text(weight.denominator);
        auto num = text(all.numerator), total = text(all.denominator), other = text(all.denominator-all.numerator);
        string ratio(string x) { return text("(((",x," : ℕ) : ℝ) / ((",total," : ℕ) : ℝ))"); }
        x.hit = all.toString;
        x.miss = (Q(1)-all).toString;
        x.value = ratio(num);
        x.missing = ratio(other);
        x.complement = text("(",ns,"one_sub_ratio ",num," ",total," ",other," rfl)");
        x.term = text(ns,"report_probability\n    (",ns,"sought_law ",m," ",n," ",a," ",b," ",den," ",num," ",total," rfl) rfl\n    ",x.complement);
        x.sum = text("(",ns,"ratio_sum ",a," ",b," ",den," rfl)");
        return x;
    }
    // A number that goes up and down over a barrier.
    private Said above(Q rest) {
        enum ns = "Distribution.Ballot.";
        auto w = p.scan.walk;
        auto down = w.flipped ? weight : rest, up = w.flipped ? rest : weight;
        bool fair = down == up;
        auto i = w.from, k = w.to;
        Said x;
        if (!w.ends && (!fair || i)) { fail("a barrier"); return x; }
        // The weights as quotients.
        auto a = text(rest.numerator*(weight.denominator/rest.denominator)), b = text(weight.numerator), den = text(weight.denominator);
        string ratio(string n) { return "(((" ~ n ~ " : ℕ) : ℝ) / ((" ~ den ~ " : ℕ) : ℝ))"; }
        auto q = ratio(a), r = ratio(b);
        x.sum = text("(Distribution.Automaton.ratio_sum ",a," ",b," ",den," rfl)");
        x.complement = "rfl";
        auto half = "divN(" ~ n ~ ",2)", power = n.all!(c => isAlphaNum(c) || c == '_') ? "2^" ~ n : "2^(" ~ n ~ ")";
        if (!w.ends) {
            x.plain = true;
            x.hit = "choose(" ~ n ~ "," ~ half ~ ")/" ~ power;
            x.value = ns ~ "survive " ~ argument(N);
            x.term = ns ~ "law_survive" ~ (w.flipped ? "_flip " : " ") ~ argument(N);
        } else {
            auto law = text("(",ns,"law",w.flipped ? "_flip " : " ",argument(N)," ",i," ",k," ",q," ",r," ",x.sum,")"), ways = w.flipped ? r ~ " " ~ q : q ~ " " ~ r;
            auto far = i > k ? i-k : k-i;
            if (concrete && (steps < far || (steps-far)%2)) {
                // It is never there.
                x.hit = "0";
                x.miss = "1";
                x.value = "0";
                x.missing = "1 - 0";
                x.term = "Distribution.Automaton.report_probability " ~ law ~ " (if_neg (of_decide_eq_true rfl)) rfl";
                return x;
            }
            if (!i && !k) {
                auto ways_ = "[2·" ~ half ~ "=" ~ n ~ "]·choose(" ~ n ~ "," ~ half ~ ")";
                x.hit = fair ? text(ways_,"/((",half,"+1)·",power,")") : text(ways_,"/(",half,"+1)·(",down*up,")^",half);
                x.value = ns ~ "balanced " ~ argument(N) ~ " " ~ ways;
                x.term = "Distribution.Automaton.report_probability " ~ law ~ " (" ~ ns ~ "probability_balanced " ~ argument(N) ~ " " ~ ways ~ ") rfl";
            } else {
                // Quotients that are defined where such a way is too short, too.
                auto fewer = far ? text("floorN((",n,"-",far,")/2)") : half, more = far ? text("divN(",n,"+",far,",2)") : half;
                auto rise = i > k ? fewer : more, fall = i > k ? more : fewer, total = text(n,"+",i+k);
                auto ways_ = text("[",far ? text(far,"≤",n,"∧") : "","2·divN(",total,",2)=",total,"]·(choose(",n,",",more,")-choose(",n,",divN(",total,",2)+1))");
                x.hit = ways_ ~ (fair ? "/" ~ power : text("·(",down,")^",fall,"·(",up,")^",rise));
                x.value = text(ns,"probability ",argument(N)," ",i," ",k," ",ways);
                x.term = "Distribution.Automaton.report_probability " ~ law ~ " rfl rfl";
            }
        }
        x.miss = "(1-" ~ x.hit ~ ")";
        x.missing = "1 - (" ~ x.value ~ ")";
        return x;
    }

    Report scanned() {
        auto scan = p.scan;
        auto rest = Q(1)-weight, left = scan.left;
        if (left && p.parts.length > 2) return Report.init;
        // The number of the entries that matter.
        auto m = n, M = N;
        auto last = steps > left ? steps-left : 0;
        if (concrete) m = M = text(last);
        else if (left) {
            m = text("floorN(",n,"-",left,")");
            M = text("(",N," - ",left,")");
        }
        auto c = scan.letters !is null ? wordlike(rest) : scan.walks ? above(rest) : machine(rest,m,M,last);
        if (!c.term.length) return Report.init;
        auto hit = c.hit, miss = c.miss;
        Report r;
        auto law = &r.law;
        r.symbolicLaw = !concrete;
        r.indexed = true;
        r.scalarParameters = p.lengths;
        r.relation = p.normalize ? "Normalized" : "TotalEq";
        law.leanType = "Bool";
        law.display = hit == "1" ? "δ(1)[@axis@]" : hit == "0" ? "δ(0)[@axis@]" : miss ~ "·δ(0)[@axis@]+" ~ hit ~ "·δ(1)[@axis@]";
        law.literal = "(some (Distribution.IndependentProduct.two (" ~ c.missing ~ ") (" ~ c.value ~ ") false true))";
        law.mass = law.successMass = "1";
        law.error = "0";
        auto terms = r.terms = new ObservedTerms;
        terms.definitions = code ~ scan.definitions;
        auto value = over(scan.value);
        terms.claim = claim;
        terms.evaluation = proof;
        // The value is what the machine says of the entries, or of the first ones.
        auto through = "(" ~ ns ~ "Draws.through (p := fun x : " ~ carrier ~ " => " ~ value ~ ") (rest := fun x => " ~ returned("x") ~ ")\n      (evaluated γ ξ ρ)).returns";
        // The same weights as quotients of natural numbers.
        string cast_(string x) { return x == "0" ? "Nat.cast_zero" : x == "1" ? "Nat.cast_one" : "Nat.cast_ofNat"; }
        auto den = text(weight.denominator);
        string same(Q x) {
            auto num = text(x.numerator*(weight.denominator/x.denominator));
            if (c.plain) return "rfl";
            return "((congrArg₂ (fun p q : ℝ => p / q) " ~ cast_(num) ~ " " ~ cast_(den) ~ ").trans (RealTerm.equal [] (.div " ~ rationalForm(x*Q(den)).term ~ " " ~ rationalForm(Q(den)).term ~ ") " ~ rationalForm(x).term ~ " rfl))";
        }
        // All rows are one long one, whose entries have this law.
        auto entries = joined(ns ~ "spliced_law (p := fun _ => " ~ p.parts[0].laws[0].literal ~ ")",(size_t k) => "(entry" ~ p.parts[k].marks[0] ~ "_law ξ)");
        auto lawful = text("(",source,"Like.scanned",left ? "_first" : ""," ",list," ",like," (",scan.letters is null ? scan.event : text("Distribution.Automaton.sought ",scan.many),")",left ? text(" ",left) : ""," ",same(rest)," ",same(weight),left ? " " ~ c.sum : "",
            " ",entries,"\n      (",c.term,"))");
        terms.law = "(" ~ ns ~ "Returns." ~ (p.markers ? "marked_" : "") ~ (p.normalize ? "normalized" : "total") ~ " " ~ through ~ "\n      " ~ lawful ~ " " ~ ns ~ "Spelled.same)";
        if (!p.mean) return r;
        law.mean = hit;
        law.score = "fun x => if x then 1 else 0";
        r.leanMean = c.value;
        terms.meanClaim = "Distribution." ~ (p.normalize ? "ConditionalMean " : "RawIntegral ") ~ (p.markers ? "(Distribution.bindValue @d@ (some some))" : "@d@") ~ " (" ~ law.score ~ ") (@mean@)";
        terms.mean = "(" ~ ns ~ "Returns." ~ (p.markers ? "marked_" : "") ~ (p.normalize ? "mean" : "raw") ~ " " ~ through ~ " _\n      (" ~ source ~ "Law.mean_bit " ~ lawful ~ " " ~ c.complement ~ "))";
        return r;
    }
}

@system unittest {
    import core.exception : AssertError;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report report(string term, bool normalize = true) {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        syntax.declare("n:ℕ,m:ℕ");
        auto result = syntax.run(a,term.replace("B","(ℕ×(ℕ→𝔹))").replace("P(","Distribution(")), loop = result;
        // As it is before it becomes a law of paths.
        if (result.bindings.beforePaths(loop.reduction)) result = loop;
        return scanReport(a,result,true,normalize,&syntax,"x",true);
    }
    void check(string term, string shown, string mean, bool normalize = true, size_t line = __LINE__) {
        auto r = report(term,normalize);
        if (r.measure("x") != shown || r.law.mean != mean) throw new AssertError(r.measure("x") ~ " with mean " ~ r.law.mean,__FILE__,line);
    }
    void truth(string term, string mean, size_t line = __LINE__) { check(term,"(1-" ~ mean ~ ")·δ(0)[x]+" ~ mean ~ "·δ(1)[x]",mean,true,line); }
    // A row with `n` entries, which are true with the probability `p`: a function writes one behind the row that it returned for the number below.
    string longer(string p, string mark = "") {
        string one(string bit) { return "δ(" ~ mark ~ "((get(q,0)+1,λ(i:ℕ).guard(i<get(q,0)+1,if i<get(q,0) then get(q,1)(i) else " ~ bit ~ "))))" ~ (mark.length ? ")" : ""); }
        return "λ(q:B).addD(scaleD(1-(" ~ p ~ ")," ~ one("false") ~ "),scaleD(" ~ p ~ "," ~ one("true") ~ "))";
    }
    string row(string n, string p = "1/3") { return "(μ₀(k:ℕ→P(B)).λ(m:ℕ).if m=0 then δ(((0:ℕ),λ(i:ℕ).undefined(𝔹))) else bindD(k(m sub 1)," ~ longer(p) ~ "))(" ~ n ~ ")"; }
    string over(string draw, string rest, string name = "r") { return "bindD(" ~ draw ~ ",λ(" ~ name ~ ":B)." ~ rest ~ ")"; }
    // The same as programs that can fail.
    string success(string draw, string type, string rest) { return "bindD(" ~ draw ~ ",λ(d:P(B)).if massD(d)=0 then δ(zeroD(" ~ type ~ ")) else bindD(d," ~ rest ~ "))"; }
    string marked(string n, string p = "1/3") {
        return "(μ₀(k:ℕ→P(P(B))).λ(m:ℕ).if m=0 then δ(δ(((0:ℕ),λ(i:ℕ).undefined(𝔹)))) else " ~ success("k(m sub 1)","B",longer(p,"δ(")) ~ ")(" ~ n ~ ")";
    }
    // A loop over the row `r`. It keeps a number `t`, which begins with `start`. In a round it goes on or returns something, as the entry says.
    string loop(string start, string yes, string no, string last, string type = "𝔹") {
        return ("(μ(k:ℕ×ℤ→P(P(" ~ type ~ "))).λ(s:ℕ×ℤ).if get(s,0)<get(r,0) then if get(r,1)(get(s,0)) then " ~ yes ~ " else " ~ no ~ " else δ(δ(" ~ last ~ ")))(((0:ℕ)," ~ start ~ "))").replace("next(","k((get(s,0)+1,").replace(";","))").replace("t'","get(s,1)");
    }

    // Finitely many states: two entries in a row are true.
    auto twice = loop("0","if t'=1 then δ(δ(true)) else next(t'+1;","next(0;","false");
    enum automaton = "get(((2,1,0),(2,0,1),(0,0,3))^n@(0,0,1),0)/3^n";
    truth(over(row("n"),twice),automaton);
    truth(success(marked("n"),"𝔹","λ(r:B)." ~ twice),automaton);
    check(over(row("n"),twice),"(1-" ~ automaton ~ ")·δ(0)[x]+" ~ automaton ~ "·δ(1)[x]",automaton,false);
    // A walk that never goes below its first number, or that also ends there.
    auto walk = over(row("n","1/2"),loop("0","next(t'+1;","if t'=0 then δ(δ(false)) else next(t'-1;","true"));
    truth(walk,"choose(n,divN(n,2))/2^n");
    truth(walk.replace("δ(δ(true)))","δ(δ(get(s,1)=0)))"),"[2·divN(n,2)=n]·choose(n,divN(n,2))/((divN(n,2)+1)·2^n)");
    // A word.
    string find(string word, size_t places) { return "(μ(k:ℕ→P(P(𝔹))).λ(s:ℕ).if s+" ~ text(places) ~ "≤get(r,0) then if " ~ word ~ " then δ(δ(true)) else k(s+1) else δ(δ(false)))((0:ℕ))"; }
    truth(over(row("n"),find("get(r,1)(s)∧¬get(r,1)(s+1)∧get(r,1)(s+2)",3)),"get(((2,1,0,0),(0,1,2,0),(2,0,0,1),(0,0,0,3))^n@(0,0,0,1),0)/3^n");
    // The word is another row, or the rest of the program compares two rows.
    string known(string word, string size = "5") { return success(marked("2"),"𝔹","λ(q:B)." ~ success(marked(size),"𝔹","λ(r:B)." ~ find(word,2))); }
    check(known("(get(r,1)(s)=get(q,1)(0))∧(get(r,1)(s+1)=get(q,1)(1))"),"196/729·δ(0)[x]+533/729·δ(1)[x]","533/729");
    string same(size_t compared) {
        string test = "get(r,1)(0)=get(q,1)(0)";
        foreach (k; 1 .. compared) test ~= text(" ∧ get(r,1)(",k,")=get(q,1)(",k,")");
        return success(marked("6"),"𝔹","λ(q:B)." ~ success(marked("6"),"𝔹","λ(r:B).if " ~ test ~ " then δ(δ(true)) else δ(δ(false))"));
    }
    check(same(6),"515816/531441·δ(0)[x]+15625/531441·δ(1)[x]","15625/531441");
    // It takes the first entry away in every round.
    enum behind = "k((get(s,0) sub 1,λ(i:ℕ).guard(i<get(s,0) sub 1,get(s,1)(i+1))))";
    string consumed(string yes, string no, string last) { return "(μ(k:B→P(P(𝔹))).λ(s:B).if get(s,0)=0 then δ(δ(" ~ last ~ ")) else if get(s,1)(0) then " ~ yes ~ " else " ~ no ~ ")(r)"; }
    truth(over(row("n"),consumed("δ(δ(true))",behind,"false")),"get(((2,1),(0,3))^n@(0,1),0)/3^n");
    truth(over(row("n"),consumed(behind,"δ(δ(false))","true")),"get(((1,2),(0,3))^n@(1,0),0)/3^n");
    // Numbers that every entry changes.
    auto count = loop("0","next(t'+1;","next(t';","t'","ℤ");
    check(over(row("n"),count),"∑(k:ℕ). [k≤n]·choose(n,k)·(1/3)^k·(2/3)^(n-k)·δ(k)[x]","1/3·n");
    check(over(row("n"),loop("2","next(3*t'+1;","next(3*t';","2*t'+1","ℤ")),"∑(k:ℕ). [k<2^n]·(1/3)^popcount(k)·(2/3)^(n-popcount(k))·δ(4·3^n+2·radix(3,n,k)+1)[x]","4·3^n+2/3·(3^n-1)/2+1");
    check(over(row("n"),loop("1","next(t'/2+1;","next(t'/2;","t'","ℝ").replace("ℕ×ℤ","ℕ×ℝ")),"∑(k:ℕ). [k<2^n]·(1/3)^popcount(k)·(2/3)^(n-popcount(k))·δ((1/2)^n+radix(1/2,n,k))[x]","(1/2)^n+1/3·(1-(1/2)^n)/(1/2)");
    // Joined rows as the result, and in loops.
    string both(string rest, string p = "1/3") {
        return over(row("n"),over(row("m",p),"bindD(δ((get(q,0)+get(p,0),λ(i:ℕ).guard(i<get(q,0)+get(p,0),if i<get(q,0) then get(q,1)(i) else get(p,1)(i sub get(q,0))))),λ(r:B)." ~ rest ~ ")","p"),"q");
    }
    check(both("δ(δ(r))"),"∏(i<n+m). (2/3·δ(0)[x[i]]+1/3·δ(1)[x[i]])","[1/3 for i in 0..n+m]");
    check(both(count),"∑(k:ℕ). [k≤n+m]·choose(n+m,k)·(1/3)^k·(2/3)^(n+m-k)·δ(k)[x]","1/3·(n+m)");
    truth(both(twice),automaton.replace("^n","^(n+m)"));
    // Something else is returned.
    check(over(row("n"),"δ(δ(true))"),"δ(1)[x]","1");
    check(over(row("n"),"δ(δ((7:ℤ)))"),"δ(7)[x]","7");
    check(over(row("n"),"δ(δ((-1/3:ℝ)))"),"δ(-1/3)[x]","-1/3");

    void refused(string term, size_t line = __LINE__) { if (report(term).available) throw new AssertError("There is a report.",__FILE__,line); }
    // The change depends on the round, not all letters are compared, or they are in another order.
    refused(over(row("n"),loop("0","next(t'+get(s,0);","next(t';","t'","ℤ")));
    refused(known("get(r,1)(s)=get(q,1)(0)"));
    refused(known("(get(r,1)(s)=get(q,1)(1))∧(get(r,1)(s+1)=get(q,1)(0))"));
    refused(same(5));
    // The entries have different weights, or only one of two rows is read.
    refused(both(twice,"1/2"));
    refused(over(row("m"),over(row("n"),count),"q"));
}
