// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.walkrange;

import qsym.walk : Form, K, OutsideWalk;
import qsym.walkfactor : cancel, divide;
import std.conv : text;

// These applications retain both original endpoints in the source.
// The size of a half-open range in the opposite direction is computed
// using the magnitude of its stride.
package string application(Form f,string lo,string hi) {
    if(f.descending) return text("(WalkRange.descending ",lo," ",hi," ",f.control.term,")");
    return text("(WalkRange.",f.kind==K.span?"count":"first"," ",lo," ",hi," ",f.control.term,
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
        if(b.kind==K.literal) {
            if(auto q=divide(a,b,h)) return q;
        } else {
            import qsym.walkfactor : exactDivision;
            if(auto q=exactDivision(a,b,hs,h)) return q;
        }
    } catch(OutsideWalk) {}
    auto result=Form.binary(K.divN,a,b);
    h="(Eq.refl " ~ result.term ~ ")";
    return result;
}

package Form simplify(Form f,Form a,Form b,string ha,string hb,out string proof) {
    auto op=f.clipped?f.binaryOp:"(fun x y : ℕ => " ~ application(f,"x","y") ~ ")";
    proof=text("(congrArg₂ ",op," ",ha," ",hb,")");
    void then(string h) { proof=text("(Eq.trans ",proof," ",h,")"); }
    string eq;
    if(f.clipped) {
        auto v=f.kind==K.cut?difference(a,b,eq):quotient(a,b,eq);
        then(eq);
        return v;
    }
    bool left=!!(f.order&1), right=!!(f.order&2);
    bool down=f.descending;
    auto s=f.control;
    auto hs=positive(s);
    if(!hs) throw new OutsideWalk;
    auto rule=f.unitStride?"unit":down?"down":"stride";
    auto args=f.unitStride?text(" ",left," ",right):text(" ",s.term," ",hs);
    then(text("(WalkRange.",rule,f.kind==K.first?"First":""," ",a.term," ",b.term,args,")"));
    if(left) a=a.plus(Form.lit("1"));
    if(f.kind==K.first) {
        if(!left) return a;
        auto v=a.reduce(eq);
        then(eq);
        return v;
    }
    if(!right) b=b.plus(Form.lit("1"));
    if(f.unitStride) {
        auto n=difference(b,a,eq);
        then(eq);
        return n;
    }
    auto width=Form.binary(K.cut,down?a:b,down?b:a);
    auto numerator=width.plus(Form.binary(K.cut,s,Form.lit("1")));
    auto result=Form.binary(K.divN,numerator,s).reduce(eq);
    then(eq);
    return result;
}
