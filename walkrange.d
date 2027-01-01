// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.walkrange;

import qsym.walk : Form, K, OutsideWalk;
import qsym.walkfactor : cancel, divide, dominated, polynomialEquality;
import std.conv : text;

// These applications retain both original endpoints in the source.
// In the reverse direction the stride is stored as a magnitude.
package string application(Form f,string lo,string hi) {
    auto op=f.descending?"backward":f.kind==K.span?"count":"first";
    return text("(WalkRange.",op," ",lo," ",hi," ",f.control.term,
        " ",!!(f.order&1)," ",!!(f.order&2),")");
}

private Form difference(Form a,Form b,out string h) {
    if(a.kind==K.literal && b.kind==K.literal) {
        auto n=Form.lit(a.number<b.number?"0":text(a.number-b.number));
        h="(Eq.refl " ~ n.term ~ ")";
        return n;
    }
    if(b.kind==K.literal && b.number.zero) { h="(Nat.sub_zero " ~ a.term ~ ")"; return a; }
    if(a.kind==K.literal && a.number.zero) { h="(Nat.zero_sub " ~ b.term ~ ")"; return a; }
    if(a.term==b.term) { h="(Nat.sub_self " ~ a.term ~ ")"; return Form.lit("0"); }
    if(b.kind==K.divN) {
        try {
            if(auto e=dominated(a,b.l,b.r)) { h=e; return a; }
        } catch(OutsideWalk) {}
    }
    try {
        string eq;
        if(auto d=cancel(a,b,eq)) {
            string tail;
            auto v=difference(d.l,d.r,tail);
            h=text("(Eq.trans ",eq," ",tail,")");
            return v;
        }
    } catch(OutsideWalk) {} // The symbolic difference still denotes an exact count.
    auto d=Form.binary(K.cut,a,b);
    h="(Eq.refl " ~ d.term ~ ")";
    return d;
}

// A variable stride must be positive for every assignment. Even
// a single positive summand suffices, including after a random draw.
string positive(Form f) {
    if(f.kind==K.literal && !f.number.zero)
        return text("(of_decide_eq_true rfl : 0 < ",f.term,")");
    if(f.kind==K.add) {
        if(auto x=positive(f.l)) return text("(Nat.add_pos_left ",x," ",f.r.term,")");
        if(auto y=positive(f.r)) return text("(Nat.add_pos_right ",f.l.term," ",y,")");
    }
    if(f.kind==K.mul) {
        auto x=positive(f.l), y=positive(f.r);
        if(x && y) return text("(Nat.mul_pos ",x," ",y,")");
    }
    return null;
}

// Move a whole number of strides through a clipped subtraction.
// For floor division the lower endpoint must be aligned. For ceiling
// division it is the upper endpoint. Check the rounding offset as
// a polynomial since both the stride and its predecessor may be sums.
private Form clipped(Form a,Form s,out string proof) {
    bool up=a.kind==K.add;
    auto diff=up?a.l:a;
    if(diff.kind!=K.cut) return null;
    auto x=diff.l, y=diff.r;
    string exact;
    auto q=divide(up?x:y,s,false,exact,true);
    if(!q) return null;
    string h;
    Form t;
    if(up) {
        auto e=polynomialEquality(s,a.r.plus(Form.lit("1")));
        if(!e) return null;
        h=text("(WalkRange.ceilClip ",x.term," ",y.term," ",s.term," ",q.term,
            " ",a.r.term," ",positive(s)," ",exact," ",e,")");
        t=Form.binary(K.cut,q,Form.binary(K.divN,y,s));
    } else {
        h=text("(WalkRange.floorClip ",x.term," ",y.term," ",s.term," ",q.term,
            " ",positive(s)," ",exact,")");
        t=Form.binary(K.cut,Form.binary(K.divN,x,s),q);
    }
    // Only recurse after removing an operation.
    if(t.cost>=a.cost+s.cost+1) return null;
    string tail;
    auto v=t.reduce(tail);
    proof=text("(Eq.trans ",h," ",tail,")");
    return v;
}

private Form quotient(Form a,Form b,out string h) {
    auto hs=positive(b);
    if(!hs) throw new OutsideWalk;
    if(b.kind==K.literal && b.number.one) { h="(Nat.div_one " ~ a.term ~ ")"; return a; }
    if(a.kind==K.literal && b.kind==K.literal) {
        auto n=Form.lit(text(a.number.numerator/b.number.numerator));
        h="(Eq.refl " ~ n.term ~ ")";
        return n;
    }
    try {
        if(auto q=clipped(a,b,h)) return q;
    } catch(OutsideWalk) {}
    try {
        if(auto q=divide(a,b,false,h)) return q;
    } catch(OutsideWalk) {}
    auto result=Form.binary(K.divN,a,b);
    h="(Eq.refl " ~ result.term ~ ")";
    return result;
}

// A signed displacement must keep its sign until the remainder
// is taken. Cancel common terms before testing for divisibility.
private Form offset(Form a,Form b,Form s,out string h) {
    if(!positive(s)) throw new OutsideWalk;
    if(a.kind==K.literal && b.kind==K.literal && s.kind==K.literal) {
        auto d=a.number.numerator-b.number.numerator;
        auto m=s.number.numerator;
        auto result=Form.lit(text((d%m+m)%m));
        h="(Eq.refl " ~ result.term ~ ")";
        return result;
    }
    try {
        if(b.kind==K.literal && b.number.zero) {
            if(auto r=divide(a,s,true,h)) return r;
        } else {
            string e;
            if(auto f=cancel(a,b,e,s)) {
                string tail;
                auto v=offset(f.l,f.r,s,tail);
                h=text("(Eq.trans ",e," ",tail,")");
                return v;
            }
            // Subtracting b modulo s is the same as adding b*(s-1).
            // Keep the signed form if no smaller residue follows.
            string pred, lift;
            auto step=difference(s,Form.lit("1"),pred);
            auto n=a.plus(b.times(step));
            if(auto r=divide(n,s,true,lift)) if(r.cost<a.cost+b.cost+s.cost+1) {
                h=text("(Eq.trans (WalkRange.residueLift ",a.term," ",b.term," ",s.term,
                    " ",positive(s),") (Eq.trans (congrArg (fun d : ℕ => WalkRange.residue (",
                    a.term," + ",b.term," * d) 0 ",s.term,") ",pred,") ",lift,"))");
                return r;
            }
        }
    } catch(OutsideWalk) {}
    auto result=Form.residue(a,b,s);
    h="(Eq.refl " ~ result.term ~ ")";
    return result;
}

package Form simplify(Form f,Form a,Form b,string ha,string hb,out string proof) {
    void then(string h) { proof=text("(Eq.trans ",proof," ",h,")"); }
    string eq;
    if(f.kind==K.residue) {
        string hc;
        auto s=f.control.reduce(hc);
        proof=text("(WalkRange.congrResidue ",ha," ",hb," ",hc,")");
        auto v=offset(a,b,s,eq);
        then(eq);
        return v;
    }
    auto op=f.discrete?f.binaryOp:"(fun x y : ℕ => " ~ application(f,"x","y") ~ ")";
    proof=text("(congrArg₂ ",op," ",ha," ",hb,")");
    if(f.discrete) {
        auto v=f.kind==K.cut?difference(a,b,eq):quotient(a,b,eq);
        then(eq);
        return v;
    }
    bool left=!!(f.order&1), right=!!(f.order&2);
    bool down=f.descending;
    auto s=f.control;
    auto hs=positive(s);
    if(!hs) throw new OutsideWalk;
    bool first=f.kind==K.first;
    bool unit=s.kind==K.literal && s.number.one;
    auto rule=unit?(first?"unitFirst":down?"backwardUnit":"unit"):
        first?"firstAligned":down?"backwardAligned":"countAligned";
    auto stepArgs=unit?"":text(" ",s.term," ",hs);
    then(text("(WalkRange.",rule," ",a.term," ",b.term,stepArgs," ",left," ",right,")"));
    auto one=Form.lit("1"), two=Form.lit("2");
    auto period=left==right?two.times(s):s;
    Form result;
    if(first) {
        result=left?a.plus(one):a;
        if(!unit) {
            // Alignment with the midpoint uses one period of twice
            // the stride. Open endpoints exclude the old boundary.
            if(left==right) {
                auto delta=Form.residue(b,left?a.plus(two):a,period);
                result=result.plus(Form.binary(K.divN,delta,two));
            } else if(left) result=result.plus(Form.residue(b,result,s));
            else result=result.plus(Form.lit("0"));
        }
    } else {
        auto start=down?b:a, end=down?a:b;
        auto width=Form.binary(K.cut,right?end:end.plus(one),left?start.plus(one):start);
        if(unit) result=width;
        else {
            // With midpoint alignment, count the two sides independently.
            // This removes all index arithmetic for a count-only body.
            auto up=width.plus(Form.binary(K.cut,period,one));
            result=Form.binary(K.divN,up,period);
            if(left==right) result=result.plus(Form.binary(K.divN,width,period));
        }
    }
    auto v=result.reduce(eq);
    then(eq);
    try {
        import qsym.walkfactor : collectSum;
        if(auto t=collectSum(v,eq)) {
            then(eq);
            return t;
        }
    } catch(OutsideWalk) {}
    return v;
}
