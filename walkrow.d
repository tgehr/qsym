// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.walkrow;

import qsym.number : BigInt, Rational;
import qsym.walk : Form, Trial, OutsideWalk;
import std.array : join;
import std.conv : text;

// Contract a product of binomial coefficients in the two coordinates
// (j, n-j) of a single trial row. An ordinary factor is order one.
// Keeping them in two lists preserves dependence between complementary
// counts, including when a later loop uses either count as its length.
package struct Orders {
    size_t[] hits,misses;

    string key() { return text(hits," ",misses); }

    private static size_t degree(size_t[] orders) {
        size_t d;
        foreach(k;orders) {
            if(k>Form.budget-d) throw new OutsideWalk;
            d+=k;
        }
        return d;
    }

    // Forward differences of Π choose(x, k) at x=0. The certificate
    // checks the complete coefficient list, including the constant.
    private static BigInt[] differences(size_t[] orders,size_t d) {
        auto row=new BigInt[d+1];
        foreach(i,ref v;row) {
            v=BigInt(1);
            foreach(k;orders) v*=Form.binomial(BigInt(i),k);
        }
        foreach(i;0..d)
            foreach_reverse(j;i+1..d+1)
                row[j]-=row[j-1];
        return row;
    }

    Rational[] expand(Trial t,out string proof,ref size_t work) {
        auto s=degree(hits), m=degree(misses), d=s+m;
        work+=(d+1)*(d+1);
        if(work>Form.budget) throw new OutsideWalk;
        auto xs=differences(hits,s), ys=differences(misses,m);
        auto a=t.p.numerator, b=t.p.denominator-a;
        string[] terms;
        Rational[] cs;
        // Choose which of the k distinct visits produced a hit. The two
        // remaining factors count covers of the hit and miss subsets.
        foreach(k;1..d+1) {
            BigInt z;
            foreach(r;k>m?k-m:0..(k<s?k:s)+1)
                z+=Form.binomial(BigInt(k),r)*xs[r]*ys[k-r]*(a^^r)*(b^^(k-r));
            auto c=Rational(z,t.p.denominator^^k);
            cs~=c;
            terms~=text("(",c.numerator,",",c.denominator,")");
        }
        proof=text("(WalkBinomialMean.expand ",t.misses.control.term," ",t.args," ",key,
            " (of_decide_eq_true rfl) ",xs," ",ys," [",terms.join(","),"] rfl)");
        return cs;
    }
}
