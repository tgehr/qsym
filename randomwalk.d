module qsym.randomwalk;

import std.conv : text;
import qsym.collected : Collected;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Rational, Term;
import qsym.randomwalkchecked : ShiftOrder, WalkPlan, checkedWalk, fixedWalk, forwardWalk;
import qsym.report : Report;

/// A finite path is indexed by its binary digits. Coincident outcomes
/// collect by number of successes for addition, and the binary code
/// itself is the outcome for doubling. These are terminal observations,
/// not equalities of the underlying distribution presentations.
package Report walkReport(Arena a, FunctionResult r, bool checked, string axis, ref FunctionSyntax syntax) {
    uint count, parameter, m, seed, jump, drift;
    bool flipped, countdown;
    auto b = r.bindings;
    auto application = r.reduction.output.id;
    Rational q;
    auto vars = syntax.scalar.variables;
    auto slot(uint id) { return a.view(a.at(b.node(b.at(id)).data)).value; }
    import qsym.rowproduct : lengthNames;
    WalkSource source;
    WalkPlan plan;
    ShiftOrder shifted;
    Term length;
    bool symbolic;
    import qsym.binomialrange : binomialRange, reducedRange;
    if (checked) {
        auto reduced = reducedRange(a,b,application,axis,syntax);
        if (reduced.available) return reduced;
    }
    bool kernel = checked && binomialRange(a,b,application,length,q,parameter);
    if (kernel || forwardWalk(a,b,application,length,q,m,seed,jump,checked,parameter,drift,flipped,countdown)) {
        symbolic = parameter != uint.max;
        source = symbolic ? WalkSource.checkedForward : checked ? WalkSource.markedForward : WalkSource.forward;
        if (kernel) {
            m = jump = 1;
            seed = 0;
            source = symbolic ? WalkSource.checkedRange : WalkSource.markedRange;
        }
    } else {
        if (checked ? !checkedWalk(a,b,application,count,parameter,m,seed,jump,plan,&shifted) :
                      !fixedWalk(a,b,application,count,q,m,seed,jump,drift,plan)) return Report.init;
        length = a.at(b.node(b.at(count)).data);
        symbolic = checked;
        flipped = countdown = false;
        source = checked ? WalkSource.checked : WalkSource.fixed;
    }
    // A loop bound and a recursive argument have the same obligation:
    // every evaluation must produce a natural count, including zero.
    string n, N;
    Term[] lengths;
    if (symbolic && slot(parameter) >= vars.length || !lengthNames(a,length,syntax,lengths,n,N)) return Report.init;
    auto report = binaryLaw(axis,n,N,q,m,seed,jump,source,
        symbolic ? vars[slot(parameter)].name : null,symbolic ? text("(ξ.real ",slot(parameter),")") : null,
        drift,flipped,plan,countdown);
    if (shifted != ShiftOrder.absent) {
        import qsym.ir : Op;
        import qsym.report : ObservedTerms;
        if (!report.available || !a.isNumber(length) && a.view(length).op != Op.variable) return Report.init;
        auto P = text("(ξ.real ",slot(parameter),")");
        auto radix = plan.radix, k = plan.cutoff, shift = plan.shift;
        enum ns = "Distribution.BinaryWalk.ShiftedTrials.";
        auto args = text(radix," ",k," ",shift," ",seed," ",jump," ");
        auto marked = text("(",ns,"law ",args,shifted == ShiftOrder.before," ",N," ",P,
            " (of_decide_eq_true rfl) (of_decide_eq_true rfl))");
        auto terms = new ObservedTerms;
        terms.program = true;
        terms.law = marked ~ ".1";
        terms.failure = marked ~ ".2.2";
        terms.mean = text("(",ns,"mean ",args,N," ",P," ",marked,")");
        report.leanMean = text("((",seed," : ℕ) : ℝ) + ((",jump," : ℕ) : ℝ)*",P,
            "*(DivideConquer.shiftedDepth ",radix," ",k," ",shift," ",N,")");
        report.relation = "Normalized";
        report.tactic = report.meanTactic = null;
        report.terms = terms;
    }
    report.scalarParameters = lengths;
    return report;
}

package enum WalkSource { fixed, checked, forward, row, rowRaw, checkedForward, markedForward, checkedRange, markedRange }

private string asFactor(string n) @safe {
    import std.string : indexOf;
    return n.indexOf('+') >= 0 || n.indexOf('·') >= 0 || n.indexOf('^') >= 0 ||
        n.indexOf('-') >= 0 ? "(" ~ n ~ ")" : n;
}

/// Reindex both views by the number of draws. The Lean tactic receives
/// the original argument and a proof that this is the descent height.
/// For (n+r) div b the shifted coordinate (b−1)n−r scales by b.
private string rankWalk(WalkPlan plan, ref string n, ref string N) @safe {
    if (!plan.cutoff) return null;
    auto input = N;
    auto d = plan.stride, k = plan.cutoff, b = plan.radix, r = plan.shift;
    string descent, equality = "rfl";
    if (d == 1 && k == 1) return text("Distribution.BinaryWalk.unitPlan ",input," rfl ");
    if (d) {
        descent = text("stridePlan ",d," ",k);
        if (d == k) {
            n = text("divN(",n,",",d,")");
            N = text("(",N," / ",d,")");
            equality = text("(Countdown.exactCut ",d," ",input," (by decide))");
        } else {
            auto tail = d == 1 ? text(n," sub ",k-1) : text("divN(",n," sub ",k,",",d,")+1");
            n = text("[",k,"≤",n,"]·(",tail,")");
            N = text("(Countdown.height ",d," ",k," ",N,")");
        }
    } else if (!r) {
        descent = text("floorPlan ",b," ",k);
        if (b == k) {
            n = text("logN(",b,",",n,")");
            N = text("(Nat.log ",b," ",N,")");
            equality = text("(DivideConquer.depth_radix ",b," ",input," (by decide))");
        } else {
            auto qn = k == 1 ? n : text("divN(",n,",",k,")");
            n = text("logN(",b,",",qn,")+[",k,"≤",n,"]");
            N = text("(DivideConquer.depth ",b," ",k," ",N,")");
        }
    } else {
        descent = text("shiftPlan ",b," ",k," ",r);
        ulong den = cast(ulong)(b-1)*k-r;
        auto x = b == 2 ? n : text(b-1,"·",asFactor(n));
        x ~= text(" sub ",r);
        if (den != 1) x = text("divN(",x,",",den,")");
        n = text("[",k,"≤",n,"]·(logN(",b,",",x,")+1)");
        N = text("(DivideConquer.shiftedDepth ",b," ",k," ",r," ",N,")");
    }
    return text("(DivideConquer.",descent," (by decide) (by decide)) ",input," ",equality," ");
}

/// Recursing over a length, iterating a transition, and folding an
/// independent row induce the same finite binary path measure.
package Report binaryLaw(string axis, string n, string N, Rational q, uint m, uint seed, uint jump,
                         WalkSource source, string p = null, string P = null, uint drift = 0, bool flipped = false,
                         WalkPlan plan = WalkPlan.init, bool countdown = false) @safe {
    import std.string : indexOf;
    bool asserted = source == WalkSource.checkedRange;
    auto checked = source == WalkSource.checked || source == WalkSource.checkedForward || asserted;
    auto row = source == WalkSource.row || source == WalkSource.rowRaw;
    if (!m || !jump) return Report.init;
    if (!checked) {
        p = q.toString;
        if (!P.length) P = "(" ~ p ~ ")";
    }
    auto original = n, originalLean = N;
    auto rank = rankWalk(plan,n,N);
    auto exponent = asFactor(n);
    enum ns = "Distribution.BinaryWalk.";
    if ((source == WalkSource.fixed || source == WalkSource.markedRange) && !drift && (q.zero || q.one)) {
        // At an endpoint only one path has nonzero mass. Its state
        // advances by a deterministic affine map at each step.
        auto initial = m == 1 || !seed ? text(seed) :
            text(seed == 1 ? "" : text(seed,"·"),m,"^",exponent);
        auto outcome = initial;
        auto point = text(seed,"*",m,"^",N);
        auto lemma = text(ns,"moments_zero ",seed," ",m," ",jump," ",N);
        if (q.one) {
            auto shift = m == 1 ? exponent : text(m,"^",exponent,"-1");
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
        auto tactic = text(rank.length ? "qsym_rank_point " : "qsym_point_walk ",
            rank,seed," ",m," ",jump," ",P," ",N," (",lemma,")");
        auto result = Report(law,"Normalized",tactic,null,true);
        result.symbolicLaw = true;
        result.meanFromLaw = true;
        result.leanMean = "((" ~ point ~ " : ℕ) : ℝ)";
        result.meanTactic = "exact (reported γ ξ ρ).mean _ _ rfl";
        if (source == WalkSource.markedRange) {
            result.relation = "BinaryWalk.Marked (errorProbability ξ)";
            result.leanError = "0";
            auto weights = text("(",ns,"count 0 1 ",P," ",N,")");
            result.tactic = text("refine ",ns,"markedPoint ",weights," (",lemma,") ?_\n  ",
                "qsym_binomial_range True ",P," ",N," ",weights);
            result.meanTactic = "intro h\n  exact Distribution.BinaryWalk.projectedMean (reported γ ξ ρ) h rfl";
        }
        return result;
    }
    auto fair = !checked && (q+q).one;
    // A draw with an explicit precondition checks p even for zero trials.
    auto valid = text("0≤",p,"∧",p,"≤1");
    auto stop = plan.cutoff > 1 ? text(original,"<",plan.cutoff) : original ~ "=0";
    auto live = plan.cutoff > 1 ? text(plan.cutoff,"≤",original) : "0<" ~ original;
    if (!asserted) valid = stop ~ "∨(" ~ valid ~ ")";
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
    auto validLean = asserted ? text("(0 ≤ ",P," ∧ ",P," ≤ 1)") : ns ~ "valid " ~ P ~ " " ~ N;
    if (plan.cutoff && checked)
        validLean = text("(",originalLean," < ",plan.cutoff," ∨ 0 ≤ ",P," ∧ ",P," ≤ 1)");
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
    auto error = asserted ? text("[",p,"<0∨1<",p,"]") :
        checked ? text("[",live,"∧(",p,"<0∨1<",p,")]") : "0";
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
    bool forward = source == WalkSource.forward || source == WalkSource.markedForward;
    auto tactic = rank.length ?
        text(checked ? "qsym_rank_checked " : "qsym_rank_walk ",rank,seed," ",m," ",
            checked ? "" : text(drift," "),jump," ",P," ",N," ",weights) :
        row ?
        text(scan,N," (",Rational(1)-bit,") (",bit,") ",seed," ",m," ",drift ? text(drift," ") : "",jump," ",weights) :
        text(source == WalkSource.checkedForward ?
                (countdown ? "qsym_checked_countdown_walk " : "qsym_checked_forward_walk ") :
            checked ? "qsym_checked_walk " : countdown ? "qsym_countdown_walk_using " :
            forward ? "qsym_forward_walk_using " : "qsym_walk_using ",
            seed," ",m," ",checked && source != WalkSource.checkedForward ? "" : text(drift," "),
            forward ? (flipped ? "true " : "false ") : "",jump," ",P," ",N," ",weights);
    if (asserted || source == WalkSource.markedRange)
        tactic = text("qsym_binomial_range ",asserted ? validLean : "True"," ",P," ",N," ",weights);
    bool marked = checked || source == WalkSource.row || source == WalkSource.markedForward || source == WalkSource.markedRange;
    auto relation = marked ? "BinaryWalk.Marked (errorProbability ξ)" :
        source == WalkSource.rowRaw ? "TotalEq" : "Normalized";
    if (selfBounded) {
        auto transport = source == WalkSource.rowRaw ?
            "Distribution.Automaton.report_raw (Distribution.BinaryWalk.chooseSupport _ _ _)" :
            ns ~ (marked ? "markedChoose" : "normalizedChoose");
        tactic = "apply " ~ transport ~ "\n  " ~ tactic;
    }
    Report result = Report(law,relation,tactic,null,true);
    result.symbolicLaw = true;
    if (source == WalkSource.rowRaw) return result;
    result.meanFromLaw = true;
    if (marked) result.leanError = checked ? "if " ~ validLean ~ " then 0 else 1" : "0";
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
    result.meanTactic = (marked ?
        "intro h\n  refine Distribution.BinaryWalk.projectedMean (reported γ ξ ρ) h ?_\n  " ~
        (checked ? "unfold errorProbability at h\n  unfold displayed average\n  split_ifs at * <;> try norm_num at h\n  " :
            "unfold displayed average\n  ") :
        "refine (reported γ ξ ρ).mean _ _ ?_\n  unfold displayed average\n  ") ~
        "rw [" ~ ns ~ (selfBounded ? "pair_chooseAtoms" : "pair_atoms") ~
        ", ← " ~ weights ~ ", " ~ mean ~ "] <;> norm_num";
    return result;
}

unittest {
    import std.string : indexOf;
    auto half = Rational(1)/Rational(2);
    auto count = binaryLaw("r","n","n",half,1,0,1,WalkSource.fixed);
    assert(count.measure("r") == "∑(k:ℕ). choose(n,k)·(1/2)^n·δ(k)[r]");
    assert(count.pointView("r") == "[r∈ℕ]·choose(n,r)·(1/2)^n");
    // A success count multiplied by a stride has the same support in k.
    auto stride = binaryLaw("r","n","n",half,1,3,2,WalkSource.row);
    assert(stride.pointView("r") == "∑(k:ℕ). choose(n,k)·(1/2)^n·[r=3+2·k]");
    auto biased = binaryLaw("r","n","n",Rational(1)/Rational(3),1,0,1,WalkSource.fixed);
    assert(biased.measure("r").indexOf("[k≤n]·choose(n,k)") >= 0);
    assert(biased.pointView("r").indexOf("[r∈ℕ∧r≤n]") >= 0);
    auto digits = binaryLaw("r","n","n",half,2,0,1,WalkSource.row);
    assert(digits.measure("r").indexOf("[k<2^n]") >= 0);
}
