module qsym.booleanevent;

import qsym.collected : Collected;
import qsym.number : Rational;
import qsym.report : Report;
import std.conv : text;
import std.string : replace;

@safe:

/// The probability of a Boolean event together with a proof of its law.
/// A symbolic probability can be combined without evaluating its parameter.
/// The proof of every branch is about the unnormalized marked measure.
package struct BooleanEvent {
    string hit, miss, leanHit, leanMiss, proof;
    Rational probability;
    bool concrete, symbolic;

    void exact(Rational p) {
        probability = p;
        concrete = true;
        hit = leanHit = p.toString;
        miss = leanMiss = (Rational(1)-p).toString;
    }

    void expression(string value, string lean) {
        hit = value;
        leanHit = lean;
        miss = "(1-" ~ hit ~ ")";
        leanMiss = "1 - (" ~ leanHit ~ ")";
    }

    Report report(string axis, bool normalize) {
        if (!proof.length) return Report.init;
        auto literal = "(some (Distribution.IndependentProduct.two (" ~ leanMiss ~ ") (" ~ leanHit ~ ") false true))";
        auto display = miss ~ "·δ(0)[@axis@]+" ~ hit ~ "·δ(1)[@axis@]";
        auto law = Collected(display,"Bool",literal,"1",null,null,"0","1");
        law.latticePMF = miss ~ "·[" ~ axis ~ "=0]+" ~ hit ~ "·[" ~ axis ~ "=1]";
        if (concrete && (probability.zero || probability.one)) {
            auto bit = probability.one ? "1" : "0";
            law.display = "δ(" ~ bit ~ ")[@axis@]";
            law.latticePMF = "[" ~ axis ~ "=" ~ bit ~ "]";
        }
        auto tactic = proof;
        if (normalize) tactic = "apply Distribution.Automaton.normalize_" ~
            (concrete ? "two (by norm_num)" : "complement") ~ "\n  " ~ proof;
        auto r = Report(law,normalize ? "Normalized" : "TotalEq",tactic,null,true);
        r.symbolicLaw = symbolic;
        return r;
    }

    // For a total Boolean fold, the mean of the numeric encoding is
    // its acceptance probability, including when the length is symbolic.
    Report expectation(string axis) {
        auto r = report(axis,false);
        r.relation = "Automaton.Marked (errorProbability ξ)";
        r.leanError = "0";
        r.law.score = "fun x : Bool => if x then 1 else 0";
        r.meanFromLaw = true;
        r.law.mean = hit;
        r.leanMean = leanHit;
        r.meanTactic = "intro h\n  exact Distribution.Automaton.projectedMean (reported γ ξ ρ) h";
        return r;
    }

    // Normalize only after both branches are proved. In particular, do not
    // discard an undefined branch just because its coefficient is zero.
    static BooleanEvent mix(Rational u, Rational v, BooleanEvent x, BooleanEvent y, bool raw = false) {
        if (!x.proof.length || !y.proof.length || u < Rational(0) || v < Rational(0) || !(u+v).one)
            return BooleanEvent.init;
        BooleanEvent e;
        e.symbolic = x.symbolic || y.symbolic;
        if (x.concrete && y.concrete) e.exact(u*x.probability + v*y.probability);
        else e.expression(text("(",u,"·",x.hit,"+",v,"·",y.hit,")"),
            text("(",u,") * (",x.leanHit,") + (",v,") * (",y.leanHit,")"));
        auto weights = text(" (",u,") (",v,")");
        auto suffix = raw ? "_raw" : "";
        if (!x.concrete && !y.concrete) {
            // Keep matrix powers opaque. Only the branch weights need a
            // numerical proof when combining two complementary pairs.
            e.proof = "refine Distribution.Automaton.mix_complement" ~ suffix ~
                weights ~ (raw ? "" : weights) ~ " (by norm_num) ?_ ?_";
        } else {
            e.proof = text("refine Distribution.Automaton.mix_two",suffix,weights," (",x.leanMiss,") (",
                x.leanHit,") (",y.leanMiss,") (",y.leanHit,") ?_ ?_ ?_ ?_");
            auto solve = e.concrete ? "norm_num" : "norm_num <;> ring";
            e.proof ~= "\n  · " ~ solve ~ "\n  · " ~ solve;
        }
        e.proof ~= "\n  · " ~ x.proof.replace("\n","\n  ") ~ "\n  · " ~ y.proof.replace("\n","\n  ");
        return e;
    }
}
