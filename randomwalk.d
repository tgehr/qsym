module qsym.randomwalk;

import std.conv : text;
import qsym.collected : Collected;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Rational, Term;
import qsym.randomwalkchecked : checkedWalk, fixedWalk, forwardWalk;
import qsym.report : Report;

/// A finite path is indexed by its binary digits. Coincident outcomes
/// collect by number of successes for addition, and the binary code
/// itself is the outcome for doubling. These are terminal observations,
/// not equalities of the underlying distribution presentations.
package Report walkReport(Arena a, FunctionResult r, bool checked, string axis, ref FunctionSyntax syntax) {
    uint count, parameter, m, seed, jump;
    auto b = r.bindings;
    auto application = r.reduction.output.id;
    Rational q;
    auto vars = syntax.scalar.variables;
    auto slot(uint id) { return a.view(a.at(b.node(b.at(id)).data)).value; }
    Term length;
    if (forwardWalk(a,b,application,length,q,m,seed,jump,checked,parameter)) {
        import qsym.rowproduct : lengthNames;
        string n, N;
        Term[] lengths;
        bool symbolic = parameter != uint.max;
        if (symbolic && slot(parameter) >= vars.length || !lengthNames(a,length,syntax,lengths,n,N)) return Report.init;
        auto source = symbolic ? WalkSource.checkedForward : checked ? WalkSource.markedForward : WalkSource.forward;
        auto report = binaryLaw(axis,n,N,q,m,seed,jump,source,
            symbolic ? vars[slot(parameter)].name : null,symbolic ? text("(ξ.real ",slot(parameter),")") : null);
        report.lengths = lengths;
        return report;
    }
    if (checked ? !checkedWalk(a,b,application,count,parameter,m,seed,jump) :
                  !fixedWalk(a,b,application,count,q,m,seed,jump)) return Report.init;
    if (!m || !jump) return Report.init;
    if (slot(count) >= vars.length || checked && slot(parameter) >= vars.length) return Report.init;
    auto n = vars[slot(count)].name;
    auto N = text("(ξ.natural ",slot(count),")");
    return binaryLaw(axis,n,N,q,m,seed,jump,checked ? WalkSource.checked : WalkSource.fixed,
        checked ? vars[slot(parameter)].name : null,checked ? text("(ξ.real ",slot(parameter),")") : null);
}

package enum WalkSource { fixed, checked, forward, row, rowRaw, checkedForward, markedForward }

/// Recursing over a length, iterating a transition, and folding an
/// independent row induce the same finite binary path measure.
package Report binaryLaw(string axis, string n, string N, Rational q, uint m, uint seed, uint jump,
                         WalkSource source, string p = null, string P = null, uint drift = 0, bool flipped = false) @safe {
    import std.string : indexOf;
    auto checked = source == WalkSource.checked || source == WalkSource.checkedForward;
    auto row = source == WalkSource.row || source == WalkSource.rowRaw;
    if (!m || !jump) return Report.init;
    if (!checked) {
        p = q.toString;
        P = "(" ~ p ~ ")";
    }
    auto exponent = n.indexOf('+') >= 0 || n.indexOf('·') >= 0 || n.indexOf('^') >= 0 ||
        n.indexOf('-') >= 0 ? "(" ~ n ~ ")" : n;
    enum ns = "Distribution.BinaryWalk.";
    if (source == WalkSource.fixed && (q.zero || q.one)) {
        // At an endpoint only one path has nonzero mass. Its state
        // advances by a deterministic affine map at each step.
        auto initial = m == 1 || !seed ? text(seed) :
            text(seed == 1 ? "" : text(seed,"·"),m,"^",n);
        auto outcome = initial;
        auto point = text(seed,"*",m,"^",N);
        auto lemma = text(ns,"moments_zero ",seed," ",m," ",jump," ",N);
        if (q.one) {
            auto shift = m == 1 ? n : text(m,"^",n,"-1");
            if (m > 2 || m == 2 && jump > 1)
                shift = "(" ~ shift ~ ")" ~ (m > 2 ? text("/",m-1) : "");
            outcome = (seed ? initial ~ "+" : "") ~ (jump == 1 ? "" : text(jump,"·")) ~ shift;
            point = m == 1 ? text(seed,"+",jump,"*",N) :
                text(point,"+",jump,"*((",m,"^",N,"-1)/(",m,"-1))");
            lemma = m == 1 ? text(ns,"moments_one_add ",seed," ",jump," ",N) :
                text(ns,"moments_one ",seed," ",m," ",jump," ",N," (by norm_num)");
        }
        auto literal = "some (δᵐ (" ~ point ~ "))";
        auto law = Collected("δ(" ~ outcome ~ ")[@axis@]","ℕ",literal,"1","fun x : ℕ => (x : ℝ)",outcome,"0","1");
        law.latticePMF = "[" ~ axis ~ "=" ~ outcome ~ "]";
        auto tactic = text("qsym_point_walk ",seed," ",m," ",jump," ",P," ",N," (",lemma,")");
        auto result = Report(law,"Normalized",tactic,null,true);
        result.symbolicLaw = true;
        result.meanFromLaw = true;
        result.leanMean = "((" ~ point ~ " : ℕ) : ℝ)";
        result.meanTactic = "exact (reported γ ξ ρ).mean _ _ rfl";
        return result;
    }
    auto fair = !checked && (q+q).one;
    auto valid = text(n,"=0∨(0≤",p,"∧",p,"≤1)");
    auto active = checked ? "[" ~ valid ~ "]·" : "";
    string k = "k";
    // The bound can itself be a composite expression using k.
    while (n.indexOf(k) >= 0 || k == p || k == axis) k ~= "₁";
    string bound(string i) { return i ~ (m == 1 ? "≤" ~ n : "<2^" ~ exponent); }
    string weight(string i) {
        auto successes = m == 1 ? i : "popcount(" ~ i ~ ")";
        auto bias = checked ? p : "(" ~ p ~ ")";
        auto rest = checked ? "(1-" ~ p ~ ")" : "(" ~ (Rational(1)-q).toString ~ ")";
        auto w = fair ? "(1/2)^" ~ exponent : bias ~ "^" ~ successes ~ "·" ~ rest ~ "^(" ~ n ~ "-" ~ successes ~ ")";
        return (m == 1 ? text("choose(",n,",",i,")·") : "") ~ w;
    }
    auto start = !seed ? "" : m == 1 ? text(seed,"+") : text(seed,"·",m,"^",exponent,"+");
    auto offset = start;
    if (drift) {
        if (m == 1) offset ~= text(drift == 1 ? "" : text(drift,"·"),exponent,"+");
        else offset ~= text(drift == 1 ? "" : text(drift,"·"),"(",m,"^",exponent,"-1)",
            m == 2 ? "+" : text("/",m-1,"+"));
    }
    auto increment = jump == 1 ? "" : text(jump,"·");
    auto value = offset ~ increment ~ (m <= 2 ? k : text("radix(",m,",",n,",",k,")"));
    auto sum = text("∑(",k,":ℕ). [",bound(k),"]·",weight(k),"·");
    auto display = active ~ sum ~ "δ(" ~ value ~ ")[@axis@]";
    auto validLean = ns ~ "valid " ~ P ~ " " ~ N;
    auto success = m == 1 ? "k" : "(" ~ ns ~ "ones k)";
    auto w = fair ? "(1/2 : ℝ)^" ~ N : P ~ "^" ~ success ~ "*(1-" ~ P ~ ")^(" ~ N ~ "-" ~ success ~ ")";
    if (m == 1) {
        auto size = N[0] == '(' ? N : "(" ~ N ~ " : ℕ)";
        w = "(" ~ size ~ ".choose k : ℝ)*" ~ w;
    }
    auto x = m == 1 ? text(seed) : text(seed,"*",m,"^",N);
    auto y = m <= 2 ? "k" : text(ns,"radix ",m," ",N," k");
    auto boundLean = m == 1 ? N ~ "+1" : "2^" ~ N;
    if (drift) x = text(ns,"shift ",m," ",drift," ",N," + (",x);
    auto atoms = text(ns,"atoms (",boundLean,")\n    (fun k => ",w,") (fun k => ",x,"+",jump,"*",y,drift ? "))" : ")");
    auto literal = checked ? "if " ~ validLean ~ " then\n    " ~ atoms ~ "\n  else Distribution.zeroValue" : atoms;
    auto error = checked ? text("[0<",n,"∧(",p,"<0∨1<",p,")]") : "0";
    auto law = Collected(display,"ℕ",literal,"1","fun x : ℕ => (x : ℝ)",null,error,checked ? "[" ~ valid ~ "]" : "1");
    // The point view is a singleton test, including when digit encodings
    // leave holes in the numeric range.
    law.latticePMF = !seed && !drift && jump == 1 && m <= 2
        ? active ~ "[" ~ axis ~ "∈ℕ∧" ~ bound(axis) ~ "]·" ~ weight(axis)
        : active ~ sum ~ "[" ~ axis ~ "=" ~ value ~ "]";
    auto pattern = m == 1 ? "count" : m == 2 ? "bits" : "digits";
    auto weights = text("(",ns,pattern,fair ? "_half " : " ",seed," ",m <= 2 ? "" : text(m," "),
                        jump," ",fair ? "" : P ~ " ",N,")");
    auto bit = flipped ? Rational(1)-q : q;
    auto scan = "qsym_row_walk" ~ (drift ? "_offset" : "") ~ (flipped ? "_flip" : "") ~
        (source == WalkSource.rowRaw && !drift && !flipped ? "_raw " : " ");
    bool forward = source == WalkSource.forward || source == WalkSource.markedForward;
    auto tactic = row ?
        text(scan,N," (",Rational(1)-bit,") (",bit,") ",seed," ",m," ",drift ? text(drift," ") : "",jump," ",weights) :
        text(source == WalkSource.checkedForward ? "qsym_checked_forward_walk " :
            checked ? "qsym_checked_walk " : forward ? "qsym_forward_walk " : "qsym_walk ",
            seed," ",m," ",jump," ",P," ",N," ",weights);
    bool marked = checked || source == WalkSource.row || source == WalkSource.markedForward;
    auto relation = marked ? "BinaryWalk.Marked (errorProbability ξ)" :
        source == WalkSource.rowRaw ? "TotalEq" : "Normalized";
    Report result = Report(law,relation,tactic,null,true);
    result.symbolicLaw = true;
    if (source == WalkSource.rowRaw) return result;
    result.meanFromLaw = true;
    if (marked) result.leanError = checked ? "if " ~ validLean ~ " then 0 else 1" : "0";
    auto gain = m == 1 ? exponent : text("(",m,"^",exponent,"-1)",m == 2 ? "" : text("/",m-1));
    auto rateValue = Rational(drift) + Rational(jump) * q;
    auto stepMean = checked ? increment ~ p ~ "·" : rateValue.one ? "" : text(rateValue,"·");
    result.law.mean = (checked ? "if " ~ valid ~ " then " : "") ~ start ~ stepMean ~ gain ~
        (checked ? " else ⊥" : "");
    auto rate = drift ? text("(",drift,"+",jump,"*",P,")") : text(jump,"*",P);
    // Coerce the completed natural count. Otherwise ℝ multiplication
    // can turn an integer quotient in the bound into real division.
    auto count = N.indexOf(" / ") >= 0 || N.indexOf(" * ") >= 0 || N.indexOf(" ^ ") >= 0 ?
        text("(",N," : ℕ)") : N;
    result.leanMean = m == 1 ? text("(",seed,":ℝ)+",rate,"*",count) :
        text("(",seed,":ℝ)*",m,"^",N,"+",rate,"*(((",m,":ℝ)^",N,"-1)/((",m,":ℝ)-1))");
    auto shift = drift ? text(drift," ") : "";
    auto prefix = ns ~ (drift ? "shift_mean_" : "mean_");
    auto mean = m == 1 ? text(prefix,"one ",seed," ",shift,jump," ",P," ",N) :
        text(prefix,"geometric ",seed," ",m," ",shift,jump," ",P," ",N," (by norm_num)");
    if (drift) weights ~= text(" (fun x => ((",ns,"shift ",m," ",drift," ",N," + x : ℕ) : ℝ))");
    result.meanTactic = (marked ?
        "intro h\n  refine Distribution.BinaryWalk.projectedMean (reported γ ξ ρ) h ?_\n  " ~
        (checked ? "unfold errorProbability at h\n  unfold displayed average\n  split_ifs at * <;> try norm_num at h\n  " :
            "unfold displayed average\n  ") :
        "refine (reported γ ξ ρ).mean _ _ ?_\n  unfold displayed average\n  ") ~
        "rw [Distribution.BinaryWalk.pair_atoms, ← " ~ weights ~ ", " ~ mean ~ "] <;> norm_num";
    return result;
}
