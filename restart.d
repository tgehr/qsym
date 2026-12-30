// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.restart;

import qsym.number : BigInt, Rational;
import std.array : join;
import std.conv : text;

// A rank and a horizon may be open independently. Keep Lean binders
// separate from surface names (including names which shadow an index).
struct Bound {
    string view, term;
    long literal = -1;
    bool valid() const { return term.length != 0; }
}

struct Readings {
    string row, result, equality;
}

// Visit i consumes through the (i+1)st stopping trial, if it exists.
// All entries come from the same binomial law. Construct small closed
// tables with integer weights and leave larger ones as finite CDFs.
struct Stops {
    Bound initial, cap, times;
    long stride;
    Rational keep;
    long lo, hi=1;

    string weights() const {
        return text(keep.numerator, " ", keep.denominator-keep.numerator);
    }
    string odds() const {
        return "(prob " ~ weights ~ ")";
    }
    string rank() const {
        return text("(left ",cap.term," ",stride," ",initial.term,")");
    }
    string rewards() const {
        return text(lo," ",hi);
    }
    string formula() const {
        return text(rewards," ",odds," ",rank," ",times.term);
    }

    Readings solve(string[] names) const {
        long n = -1;
        if (initial.literal>=0 && cap.literal>=0) {
            auto gap = cap.literal-initial.literal;
            n = gap<=0 ? 0 : 1+(gap-1)/stride;
        }
        // Bound cell count and the size of integer intermediates, including
        // for an enormous exact probability written with a decimal exponent.
        if (n>=0 && n<=128 && times.literal>=0 && times.literal<=64 &&
            n*times.literal<=1024 && keep.words*(n+1)<=512)
            return tabulate(n);
        string fresh(string name) {
            import std.algorithm : canFind;
            while (names.canFind(name)) name~="'";
            return name;
        }
        string trials = cap.view;
        if (initial.literal!=0) trials = text("(",trials," sub ",initial.view,")");
        if (stride!=1) trials = text("ceil(",trials,"/",stride,")");
        if (n>=0) trials=text(n);
        auto i=fresh("i");
        auto cdf=text("binomialCDF(",trials,",",Rational(1)-keep,",",i,")");
        string cost;
        if(hi==lo) cost=text(lo);
        else {
            auto diff=hi>lo?hi-lo:lo-hi;
            cost=text(lo==0?"":text(lo,hi>lo?"+":"-"),diff==1?"":text(diff,"·"),cdf);
        }
        return Readings(text("[",cost," for ",i," in 0..",times.view,"]"),
            "(closed " ~ formula ~ ")", "answers_closed " ~ formula);
    }

    private Readings tabulate(long n) const {
        auto a=keep.numerator, d=keep.denominator, b=d-a;
        auto prev = new BigInt[cast(size_t)times.literal];
        foreach (ref x; prev) x=BigInt(1);
        foreach (_; 0..n) foreach_reverse (j,ref x;prev)
            x=a*x+(j ? b*prev[j-1] : BigInt(0));
        auto total = d^^n;
        string[] values, pairs;
        foreach (w;prev) {
            auto v=Rational(lo*(total-w)+hi*w,total);
            values~=v.toString();
            pairs~=text("(",v.numerator,",",v.denominator,")");
        }
        auto list="([" ~ pairs.join(",") ~ "] : List (ℕ × ℕ))";
        auto args=rewards ~ " " ~ weights;
        auto size=rank ~ " " ~ times.term;
        auto proof=text("Eq.trans (answers_codes ",args," (of_decide_eq_true rfl) ",size,")\n",
            "    (congrArg (List.map fraction) (show codes ",args," ",size," = ",list,
            " from of_decide_eq_true rfl))");
        return Readings("[" ~ values.join(",") ~ "]", "(" ~ list ~ ".map fraction)", proof);
    }
}
