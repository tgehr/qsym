module qsym.randomwalk;

import std.conv : text;
import qsym.collected : Collected;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Rational, Term;
import qsym.report : Report;

/// The law of a binomial kernel: a sum over the number of successes.
package Report binomialReport(Arena a, FunctionResult r, string axis, ref FunctionSyntax syntax) {
    import qsym.binomialrange : binomialRange;
    import qsym.rowproduct : lengthNames;
    uint parameter;
    Rational q;
    auto b = r.bindings;
    auto vars = syntax.scalar.variables;
    Term length;
    if (!binomialRange(a,b,r.reduction.output.id,length,q,parameter)) return Report.init;
    bool symbolic = parameter != uint.max;
    auto slot = symbolic ? a.view(a.at(b.node(b.at(parameter)).data)).value : 0;
    // The bound has to be a natural number.
    string n, N;
    Term[] lengths;
    if (symbolic && slot >= vars.length || !lengthNames(a,length,syntax,lengths,n,N)) return Report.init;
    auto report = binaryLaw(axis,n,N,q,1,0,1,symbolic ? WalkSource.checkedRange : WalkSource.markedRange,
        symbolic ? vars[slot].name : null,symbolic ? text("(ξ.real ",slot,")") : null);
    report.scalarParameters = lengths;
    return report;
}

package enum WalkSource { row, rowRaw, checkedRange, markedRange }

private string asFactor(string n) @safe {
    import std.string : indexOf;
    return n.indexOf('+') >= 0 || n.indexOf('·') >= 0 || n.indexOf('^') >= 0 ||
        n.indexOf('-') >= 0 ? "(" ~ n ~ ")" : n;
}

/// Recursing over a length, iterating a transition, and folding an
/// independent row induce the same finite binary path measure.
package Report binaryLaw(string axis, string n, string N, Rational q, uint m, uint seed, uint jump,
                         WalkSource source, string p = null, string P = null, uint drift = 0, bool flipped = false) @safe {
    import std.string : indexOf;
    auto checked = source == WalkSource.checkedRange;
    auto row = source == WalkSource.row || source == WalkSource.rowRaw;
    if (!m || !jump) return Report.init;
    if (!checked) {
        p = q.toString;
        P = "(" ~ p ~ ")";
    }
    auto exponent = asFactor(n);
    enum ns = "Distribution.BinaryWalk.";
    if (source == WalkSource.markedRange && (q.zero || q.one)) {
        // At an endpoint only one number of successes has a weight.
        auto outcome = q.one ? exponent : "0", point = q.one ? "0+1*" ~ N : "0*1^" ~ N;
        auto lemma = q.one ? text(ns,"moments_one_add 0 1 ",N) : text(ns,"moments_zero 0 1 1 ",N);
        auto law = Collected("δ(" ~ outcome ~ ")[@axis@]","ℕ","some (δᵐ (" ~ point ~ "))","1","fun x : ℕ => (x : ℝ)",outcome,"0","1");
        law.latticePMF = "[" ~ axis ~ "=" ~ outcome ~ "]";
        auto weights = text("(",ns,"count 0 1 ",P," ",N,")");
        auto result = Report(law,"BinaryWalk.Marked (errorProbability ξ)",text("refine ",ns,"markedPoint ",weights," (",lemma,") ?_\n  ","qsym_binomial_range True ",P," ",N," ",weights),null,true);
        result.symbolicLaw = true;
        result.meanFromLaw = true;
        result.leanError = "0";
        result.leanMean = "((" ~ point ~ " : ℕ) : ℝ)";
        result.meanTactic = "intro h\n  exact Distribution.BinaryWalk.projectedMean (reported γ ξ ρ) h rfl";
        return result;
    }
    auto fair = !checked && (q+q).one;
    auto valid = text("0≤",p,"∧",p,"≤1");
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
    // choose(n,k) is zero for k>n. Erase the support guard only
    // when every other factor and the atom are total there. In the
    // biased law the exponent n-k is a partial natural subtraction.
    bool selfBounded = m == 1 && fair;
    auto support = selfBounded ? "" : "[" ~ bound(k) ~ "]·";
    auto sum = text("∑(",k,":ℕ). ",support,weight(k),"·");
    auto display = active ~ sum ~ "δ(" ~ value ~ ")[@axis@]";
    auto validLean = text("(0 ≤ ",P," ∧ ",P," ≤ 1)");
    auto success = m == 1 ? "k" : "(" ~ ns ~ "ones k)";
    auto w = fair ? "(1/2 : ℝ)^" ~ N : P ~ "^" ~ success ~ "*(1-" ~ P ~ ")^(" ~ N ~ "-" ~ success ~ ")";
    if (m == 1 && !selfBounded) {
        auto size = N[0] == '(' ? N : "(" ~ N ~ " : ℕ)";
        w = "(" ~ size ~ ".choose k : ℝ)*" ~ w;
    }
    auto x = m == 1 ? text(seed) : text(seed,"*",m,"^",N);
    auto y = m <= 2 ? "k" : text(ns,"radix ",m," ",N," k");
    auto boundLean = m == 1 ? N ~ "+1" : "2^" ~ N;
    if (drift) x = text(ns,"shift ",m," ",drift," ",N," + (",x);
    auto head = selfBounded ? "chooseAtoms " ~ N : "atoms (" ~ boundLean ~ ")";
    auto atoms = text(ns,head,"\n    (fun k => ",w,") (fun k => ",x,"+",jump,"*",y,drift ? "))" : ")");
    auto literal = checked ? "if " ~ validLean ~ " then\n    " ~ atoms ~ "\n  else Distribution.zeroValue" : atoms;
    auto error = checked ? text("[",p,"<0∨1<",p,"]") : "0";
    auto law = Collected(display,"ℕ",literal,"1","fun x : ℕ => (x : ℝ)",null,error,checked ? "[" ~ valid ~ "]" : "1");
    // The point view is a singleton test, including when digit encodings
    // leave holes in the numeric range.
    law.latticePMF = !seed && !drift && jump == 1 && m <= 2
        ? active ~ "[" ~ axis ~ "∈ℕ" ~ (selfBounded ? "" : "∧" ~ bound(axis)) ~ "]·" ~ weight(axis)
        : active ~ sum ~ "[" ~ axis ~ "=" ~ value ~ "]";
    auto pattern = m == 1 ? "count" : m == 2 ? "bits" : "digits";
    auto weights = text("(",ns,pattern,fair ? "_half " : " ",seed," ",m <= 2 ? "" : text(m," "),
                        jump," ",fair ? "" : P ~ " ",N,")");
    auto bit = flipped ? Rational(1)-q : q;
    auto scan = "qsym_row_walk" ~ (drift ? "_offset" : "") ~ (flipped ? "_flip" : "") ~
        (source == WalkSource.rowRaw && !drift && !flipped ? "_raw " : " ");
    auto tactic = row ?
        text(scan,N," (",Rational(1)-bit,") (",bit,") ",seed," ",m," ",drift ? text(drift," ") : "",jump," ",weights) :
        text("qsym_binomial_range ",checked ? validLean : "True"," ",P," ",N," ",weights);
    bool marked = source != WalkSource.rowRaw;
    auto relation = marked ? "BinaryWalk.Marked (errorProbability ξ)" :
        "TotalEq";
    if (selfBounded) {
        auto transport = source == WalkSource.rowRaw ?
            "Distribution.Automaton.report_raw (Distribution.BinaryWalk.chooseSupport _ _ _)" :
            ns ~ "markedChoose";
        tactic = "apply " ~ transport ~ "\n  " ~ tactic;
    }
    Report result = Report(law,relation,tactic,null,true);
    result.symbolicLaw = true;
    if (source == WalkSource.rowRaw) return result;
    result.meanFromLaw = true;
    result.leanError = checked ? "if " ~ validLean ~ " then 0 else 1" : "0";
    auto gain = m == 1 ? exponent : text("(",m,"^",exponent,"-1)",m == 2 ? "" : text("/",m-1));
    auto rateValue = Rational(drift) + Rational(jump) * q;
    auto stepMean = checked ? (drift ? text("(",drift,"+",increment,p,")·") : increment ~ p ~ "·") :
        rateValue.one ? "" : text(rateValue,"·");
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
    result.meanTactic = "intro h\n  refine Distribution.BinaryWalk.projectedMean (reported γ ξ ρ) h ?_\n  " ~
        (checked ? "unfold errorProbability at h\n  unfold displayed average\n  split_ifs at * <;> try norm_num at h\n  " :
            "unfold displayed average\n  ") ~
        "rw [" ~ ns ~ (selfBounded ? "pair_chooseAtoms" : "pair_atoms") ~
        ", ← " ~ weights ~ ", " ~ mean ~ "] <;> norm_num";
    return result;
}

unittest {
    import std.string : indexOf;
    auto half = Rational(1)/Rational(2);
    auto count = binaryLaw("r","n","n",half,1,0,1,WalkSource.markedRange);
    assert(count.measure("r") == "∑(k:ℕ). choose(n,k)·(1/2)^n·δ(k)[r]");
    assert(count.pointView("r") == "[r∈ℕ]·choose(n,r)·(1/2)^n");
    // A success count multiplied by a stride has the same support in k.
    auto stride = binaryLaw("r","n","n",half,1,3,2,WalkSource.row);
    assert(stride.pointView("r") == "∑(k:ℕ). choose(n,k)·(1/2)^n·[r=3+2·k]");
    auto biased = binaryLaw("r","n","n",Rational(1)/Rational(3),1,0,1,WalkSource.markedRange);
    assert(biased.measure("r").indexOf("[k≤n]·choose(n,k)") >= 0);
    assert(biased.pointView("r").indexOf("[r∈ℕ∧r≤n]") >= 0);
    auto digits = binaryLaw("r","n","n",half,2,0,1,WalkSource.row);
    assert(digits.measure("r").indexOf("[k<2^n]") >= 0);
}
