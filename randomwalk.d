module qsym.randomwalk;

import std.conv : text;
import qsym.collected : Collected;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Rational;
import qsym.randomwalkchecked : checkedWalk, fixedWalk;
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
    if (checked ? !checkedWalk(a,b,application,count,parameter,m,seed,jump) :
                  !fixedWalk(a,b,application,count,q,m,seed,jump)) return Report.init;
    if (!m || !jump) return Report.init;
    auto vars = syntax.scalar.variables;
    auto slot(uint id) { return a.view(a.at(b.node(b.at(id)).data)).value; }
    if (slot(count) >= vars.length || checked && slot(parameter) >= vars.length) return Report.init;
    auto n = vars[slot(count)].name;
    auto p = checked ? vars[slot(parameter)].name : q.toString;
    auto N = text("(ξ.natural ",slot(count),")");
    auto P = checked ? text("(ξ.real ",slot(parameter),")") : "(" ~ p ~ ")";
    enum ns = "Distribution.BinaryWalk.";
    if (!checked && (q.zero || q.one)) {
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
    while (k == n || k == p || k == axis) k ~= "₁";
    string bound(string i) { return i ~ (m == 1 ? "≤" : "<2^") ~ n; }
    string weight(string i) {
        auto successes = m == 1 ? i : "popcount(" ~ i ~ ")";
        auto bias = checked ? p : "(" ~ p ~ ")";
        auto rest = checked ? "(1-" ~ p ~ ")" : "(" ~ (Rational(1)-q).toString ~ ")";
        auto w = fair ? "(1/2)^" ~ n : bias ~ "^" ~ successes ~ "·" ~ rest ~ "^(" ~ n ~ "-" ~ successes ~ ")";
        return (m == 1 ? text("choose(",n,",",i,")·") : "") ~ w;
    }
    auto offset = !seed ? "" : m == 1 ? text(seed,"+") : text(seed,"·",m,"^",n,"+");
    auto increment = jump == 1 ? "" : text(jump,"·");
    auto value = offset ~ increment ~ (m <= 2 ? k : text("radix(",m,",",n,",",k,")"));
    auto sum = text("∑(",k,":ℕ). [",bound(k),"]·",weight(k),"·");
    auto display = active ~ sum ~ "δ(" ~ value ~ ")[@axis@]";
    auto validLean = ns ~ "valid " ~ P ~ " " ~ N;
    auto success = m == 1 ? "k" : "(" ~ ns ~ "ones k)";
    auto w = fair ? "(1/2 : ℝ)^" ~ N : P ~ "^" ~ success ~ "*(1-" ~ P ~ ")^(" ~ N ~ "-" ~ success ~ ")";
    if (m == 1) w = "(" ~ N ~ ".choose k : ℝ)*" ~ w;
    auto x = m == 1 ? text(seed) : text(seed,"*",m,"^",N);
    auto y = m <= 2 ? "k" : text(ns,"radix ",m," ",N," k");
    auto boundLean = m == 1 ? N ~ "+1" : "2^" ~ N;
    auto atoms = text(ns,"atoms (",boundLean,")\n    (fun k => ",w,") (fun k => ",x,"+",jump,"*",y,")");
    auto literal = checked ? "if " ~ validLean ~ " then\n    " ~ atoms ~ "\n  else Distribution.zeroValue" : atoms;
    auto error = checked ? text("[0<",n,"∧(",p,"<0∨1<",p,")]") : "0";
    auto law = Collected(display,"ℕ",literal,"1","fun x : ℕ => (x : ℝ)",null,error,checked ? "[" ~ valid ~ "]" : "1");
    // The point view is a singleton test, including when digit encodings
    // leave holes in the numeric range.
    law.latticePMF = !seed && jump == 1 && m <= 2
        ? active ~ "[" ~ axis ~ "∈ℕ∧" ~ bound(axis) ~ "]·" ~ weight(axis)
        : active ~ sum ~ "[" ~ axis ~ "=" ~ value ~ "]";
    auto pattern = m == 1 ? "count" : m == 2 ? "bits" : "digits";
    auto weights = text("(",ns,pattern,fair ? "_half " : " ",seed," ",m <= 2 ? "" : text(m," "),
                        jump," ",fair ? "" : P ~ " ",N,")");
    auto tactic = text(checked ? "qsym_checked_walk " : "qsym_walk ",seed," ",m," ",jump," ",P," ",N," ",weights);
    Report result = Report(law,checked ? "BinaryWalk.Marked (errorProbability ξ)" : "Normalized",tactic,null,true);
    result.symbolicLaw = true;
    result.meanFromLaw = true;
    if (checked) result.leanError = "if " ~ validLean ~ " then 0 else 1";
    auto gain = m == 1 ? n : text("(",m,"^",n,"-1)",m == 2 ? "" : text("/",m-1));
    result.law.mean = (checked ? "if " ~ valid ~ " then " : "") ~ offset ~ increment ~ p ~ "·" ~ gain ~
        (checked ? " else ⊥" : "");
    result.leanMean = m == 1 ? text("(",seed,":ℝ)+",jump,"*",P,"*",N) :
        text("(",seed,":ℝ)*",m,"^",N,"+",jump,"*",P,"*(((",m,":ℝ)^",N,"-1)/((",m,":ℝ)-1))");
    auto mean = m == 1 ? text(ns,"mean_one ",seed," ",jump," ",P," ",N) :
        text(ns,"mean_geometric ",seed," ",m," ",jump," ",P," ",N," (by norm_num)");
    result.meanTactic = (checked ?
        "intro h\n  refine Distribution.BinaryWalk.projectedMean (reported γ ξ ρ) h ?_\n  " ~
        "unfold errorProbability at h\n  unfold displayed average\n  split_ifs at * <;> try norm_num at h\n  " :
        "refine (reported γ ξ ρ).mean _ _ ?_\n  unfold displayed average\n  ") ~
        "rw [Distribution.BinaryWalk.pair_atoms, ← " ~ weights ~ ", " ~ mean ~ "] <;> norm_num";
    return result;
}
