// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.walk;

import qsym.walkmask : Guard, sampleStep, guardPlan = schedule, alignStep;
import qsym.walkfuse : Encoding, Prepared, recode;
import qsym.walkreverse : Reversal;
import qsym.walktree : Visit, solveTree;
import qsym.walknewton : Newton;
import qsym.number : Rational, BigInt;
import std.conv : text;
import std.array : join;
import std.algorithm : canFind, startsWith;

// The source state, the solved state and the final readout have separate
// lifetimes. Never use a fresh copy of the law when reading an old register.
class OutsideWalk : Exception {
    this(string file=__FILE__,size_t line=__LINE__) {
        super("outside the geometric walk fragment", file, line);
    }
}

package string pair(string[] parts, string op=",") {
    if(!parts.length) return "()";
    string s=parts[$-1];
    foreach_reverse(p;parts[0..$-1]) s="(" ~ p ~ op ~ s ~ ")";
    return s;
}

package string projection(string name,size_t i,size_t n) {
    foreach(_;0..i) name~=".2";
    if(i+1<n) name~=".1";
    return name;
}

// A polynomial expression with both local (current state) and captured
// (earlier state) references. Substitution for a captured state preserves
// sharing through the same summation index at all its occurrences.
final class Form {
    enum Kind { literal, parameter, index, bit, opposite, misses, select, current, captured, hidden, add, mul, moment, choose, bound, span, first, cut, divN, equal, ne, lt, le, meanSum, residue, downAt }
    Kind kind;
    string name, pretty;
    Rational number;
    Form l, r, value, control;
    enum budget=4096;
    size_t cost=1;
    size_t order=2;
    static Form lit(string n) {
        auto t=new Form;
        t.number=Rational(n);
        return t;
    }

    static Form symbol(Kind kind,string name,string pretty=null) {
        auto t=new Form;
        t.kind=kind;
        t.name=name;
        t.pretty=pretty;
        return t;
    }

    static Form binary(Kind op,Form a,Form b) {
        auto t=new Form;
        t.kind=op;
        t.l=a;
        t.r=b;
        t.cost=a.cost+b.cost+1;
        if(t.cost>budget) throw new OutsideWalk;
        return t;
    }

    package static BigInt binomial(BigInt n,size_t k) {
        if(n<k) return BigInt(0);
        auto v=BigInt(1);
        foreach(i;0..k) v=v*(n-i)/(i+1);
        return v;
    }

    static Form choose(Form i,size_t order) {
        auto t=new Form;
        t.kind=Kind.choose;
        t.order=order;
        t.cost=i.cost+1;
        if(t.cost>budget) throw new OutsideWalk;
        t.l=i;
        return t;
    }

    static Form select(Form test,Form yes,Form no) {
        auto t=binary(Kind.select,yes,no);
        t.control=test;
        t.cost+=test.cost;
        if(t.cost>budget) throw new OutsideWalk;
        return t;
    }

    // Range endpoints are evaluated once. Keep the alignment and
    // stride in the source until both endpoints have been expanded.
    static Form range(Kind op,Form lo,Form hi,Form stride,bool leftOpen,bool rightOpen,bool down) {
        auto f=binary(op,lo,hi);
        f.control=stride;
        f.cost+=stride.cost;
        if(f.cost>budget) throw new OutsideWalk;
        f.order=(leftOpen?1:0)+(rightOpen?2:0)+(down?4:0);
        return f;
    }

    static Form residue(Form a,Form b,Form stride) {
        auto f=binary(Kind.residue,a,b);
        f.control=stride;
        f.cost+=stride.cost;
        if(f.cost>budget) throw new OutsideWalk;
        return f;
    }

    bool interval() { return kind==Kind.span || kind==Kind.first; }
    bool discrete() { return comparison || kind==Kind.cut || kind==Kind.divN || kind==Kind.residue; }

    bool descending() { return interval && !!(order&4); }
    bool unitStride() { return interval && !descending && control.kind==Kind.literal && control.number.one; }

    package Form rebuild(Form a,Form b,Form c) {
        if(kind==Kind.select) return select(c,a,b);
        if(kind==Kind.residue) return residue(a,b,c);
        if(interval) return range(kind,a,b,c,!!(order&1),!!(order&2),descending);
        return binary(kind,a,b);
    }

    Form plus(Form b) { return binary(Kind.add,this,b); }
    Form times(Form b) { return binary(Kind.mul,this,b); }

    Form expand() { return substitute(true,null,null); }

    bool visible() {
        if(kind==Kind.choose || kind==Kind.bound) return l.visible;
        return kind!=Kind.hidden && (kind!=Kind.residue || control.visible) && (!r || (l.visible && r.visible));
    }

    bool local() {
        return kind==Kind.current || kind==Kind.residue && control.local || r && (l.local || r.local);
    }
    bool uses(Form index) {
        return this is index || control && control.uses(index) || l && (l.uses(index) || r && r.uses(index));
    }

    // Liveness for a readout may ignore vanishing products. Keep
    // uses() syntactic for back edges and projection proofs. The
    // final reduction still has to prove every cancellation.
    private bool vanishes() {
        if(kind==Kind.literal) return number.zero;
        if(kind==Kind.mul) return l.vanishes || r.vanishes;
        if(kind==Kind.add || kind==Kind.select) return l.vanishes && r.vanishes;
        return false;
    }
    private bool reads(Form key) {
        if(this is key) return true;
        if(kind==Kind.choose || kind==Kind.bound) return l.reads(key);
        if(!r) return false;
        if(kind==Kind.mul && vanishes) return false;
        return control && control.reads(key) || l.reads(key) || r.reads(key);
    }

    string term() {
        if(kind==Kind.downAt)
            return text("(WalkRange.downAt ",l.l.term," ",l.r.term," ",l.control.term,
                " ",!!(l.order&1)," ",!!(l.order&2)," ",r.term,")");
        if(kind==Kind.bound) return name;
        if(interval) {
            import qsym.walkrange : application;
            return application(this,l.term,r.term);
        }
        if(kind==Kind.select)
            return text("(TrialPath.select ",control.term," ",l.term," ",r.term,")");
        if(kind==Kind.misses) return "((" ~ control.term ~ " - " ~ l.term ~ ") : ℕ)";
        if(kind==Kind.opposite) return "((!" ~ l.name ~ ").toNat)";
        if(kind==Kind.bit) return "(" ~ name ~ ".toNat)";
        if(kind==Kind.choose) return text("(Nat.choose ",l.term," ",order,")");
        if(l) return applied(l.term,r.term);
        return kind==Kind.literal ? text("(",number," : ℕ)") : name;
    }

    string asReal() {
        if(r && !discrete) return "(" ~ l.asReal ~ (kind==Kind.add?" + ":" * ") ~ r.asReal ~ ")";
        return kind==Kind.moment || kind==Kind.meanSum ? name : "(" ~ term ~ " : ℝ)";
    }

    string castProof() {
        if(!r || discrete) return "(Eq.refl " ~ asReal ~ ")";
        return (kind==Kind.add?"(castSum ":"(castProduct ") ~ l.castProof ~ " " ~ r.castProof ~ ")";
    }

    string show(int parent=0) {
        if(kind==Kind.bound) return l.show(parent);
        if(kind==Kind.meanSum) return parent?"(" ~ pretty ~ ")":pretty;
        if(interval) throw new OutsideWalk;
        if(comparison) {
            import std.string : strip;
            return text("[",l.show,relation.strip,r.show,"]");
        }
        if(kind==Kind.cut) return text("max(",l.show,"-",r.show(2),",0)");
        if(kind==Kind.residue) {
            auto arg=r.kind==Kind.literal && r.number.zero?l.show:text(l.show,"-",r.show(2));
            return text("modZ(",arg,",",control.show,")");
        }
        if(kind==Kind.divN) return text("divN(",l.show,",",r.show,")");
        if(kind==Kind.opposite) return "(1-" ~ l.show ~ ")";
        if(kind==Kind.misses) return "(" ~ control.show ~ "-" ~ l.show ~ ")";
        if(kind==Kind.choose) return text("choose(",l.show,",",order,")");
        if(!l) return kind==Kind.literal ? number.toString : pretty;
        int prec=kind==Kind.add?1:2;
        auto s=l.show(prec) ~ (kind==Kind.add?"+":"·") ~ r.show(prec);
        return prec<parent?"(" ~ s ~ ")":s;
    }

    bool comparison() { return kind>=Kind.equal && kind<=Kind.le; }

    private string relation() {
        return kind==Kind.equal?" = ":kind==Kind.ne?" ≠ ":kind==Kind.lt?" < ":" ≤ ";
    }

    // The source and the congruence proof must use the same operator,
    // including under a guarded sampler or a contracted subexpression.
    string binaryOp() {
        if(kind==Kind.select) return "(TrialPath.select " ~ control.term ~ ")";
        if(comparison) return "(fun x y : ℕ => (decide (x" ~ relation ~ "y)).toNat)";
        if(kind==Kind.cut) return "Nat.sub";
        if(kind==Kind.divN) return "Nat.div";
        if(kind==Kind.residue) return "(fun x y : ℕ => WalkRange.residue x y " ~ control.term ~ ")";
        if(kind==Kind.add) return "Nat.add";
        if(kind==Kind.mul) return "Nat.mul";
        throw new OutsideWalk;
    }

    string applied(string a,string b) {
        if(comparison) return text("((decide (",a,relation,b,")).toNat)");
        if(kind==Kind.residue) return text("(WalkRange.residue ",a," ",b," ",control.term,")");
        if(discrete) return text("(",binaryOp," ",a," ",b,")");
        return "(" ~ a ~ (kind==Kind.add?" + ":" * ") ~ b ~ ")";
    }

    // The head of a decision diagram is an existing draw. Replacing
    // the same draw at every reference preserves repeated observations.
    private Form firstBit() {
        if(kind==Kind.bit) return this;
        if(kind==Kind.choose) return l.firstBit;
        if(!r) return null;
        if(control) if(auto b=control.firstBit) return b;
        if(auto b=l.firstBit) return b;
        return r.firstBit;
    }

    Form cofactor(Form bit,Form val) {
        if(this is bit) return val;
        if(kind==Kind.opposite && l is bit) {
            if(val.kind==Kind.literal) return lit(val.number.zero?"1":"0");
            auto rev=symbol(Kind.opposite,null);
            rev.l=val;
            return rev;
        }
        if(kind==Kind.choose) return choose(l.cofactor(bit,val),order);
        if(!r || !uses(bit)) return this;
        if(kind==Kind.select) {
            auto test=control.cofactor(bit,val);
            if(test.kind==Kind.literal)
                return (test.number.zero?r:l).cofactor(bit,val);
            return select(test,l.cofactor(bit,val),r.cofactor(bit,val));
        }
        return rebuild(l.cofactor(bit,val),r.cofactor(bit,val),control?control.cofactor(bit,val):null);
    }

    private Form splitOn(Form bit,out string proof) {
        auto yes=cofactor(bit,lit("1")), no=cofactor(bit,lit("0"));
        // Abstract only the references actually substituted. In particular
        // a discarded orbit can still mention the original draw in its seed.
        auto body=cofactor(bit,symbol(Kind.bit,"splitBit"));
        proof=text("(WalkSelect.split (fun splitBit : Bool => ",body.term,") ",bit.name,")");
        return select(bit,yes,no);
    }

    // Look through products for an indicator that is read again on
    // the other side. In one cofactor this entire product vanishes.
    private Form sharedFactor(Form other) {
        if(kind==Kind.bit && other.uses(this)) return this;
        if(kind==Kind.opposite && other.uses(l)) return l;
        if(kind==Kind.mul) {
            if(auto bit=l.sharedFactor(other)) return bit;
            return r.sharedFactor(other);
        }
        return null;
    }

    private Form expose(out string proof) {
        if(!finiteTest) throw new OutsideWalk;
        if(auto b=firstBit) return splitOn(b,proof);
        string ignore;
        auto a=l.reduce(ignore), b=r.reduce(ignore);
        if(a.kind!=Kind.literal || b.kind!=Kind.literal) throw new OutsideWalk;
        bool test=kind==Kind.equal?a.number==b.number:kind==Kind.ne?a.number!=b.number:
            kind==Kind.lt?a.number<b.number:a.number<=b.number;
        auto value=lit(test?"1":"0");
        proof=text("(Eq.refl ",value.term,")");
        return value;
    }

    // Only finite tests can be expanded into a polynomial of previously
    // drawn bits. In particular an arbitrary natural need not be a bit.
    bool finiteTest() {
        if(kind==Kind.bit || kind==Kind.literal) return true;
        return r && (!control || control.finiteTest) && l.finiteTest && r.finiteTest;
    }

    string bitProof() {
        if(comparison) return text("(WalkSelect.Bit.coin (decide (",l.term,relation,r.term,")))");
        if(kind==Kind.bit) return "(WalkSelect.Bit.coin " ~ name ~ ")";
        if(kind==Kind.literal && number.zero) return "WalkSelect.Bit.zero";
        if(kind==Kind.literal && number.one) return "WalkSelect.Bit.one";
        if(kind==Kind.select) return text("(WalkSelect.Bit.branch ",control.term,
            " ",l.bitProof," ",r.bitProof,")");
        throw new OutsideWalk;
    }

    // Conditions in the path are facts about the *same* sample. This
    // discharges the mask on a value used only in its selected arm.
    private Form decide(out string proof,Guard[] facts,ref size_t remaining) {
        auto t=control;
        if(t.kind==Kind.literal) {
            string h;
            auto value=(t.number.zero?r:l).reduceUnder(h,facts,remaining);
            proof=text("(Eq.trans (Eq.refl ",(t.number.zero?r:l).term,") ",h,")");
            return value;
        }
        if(t.comparison) {
            string p,h;
            auto u=t.expose(p);
            auto result=select(u,l,r).reduceUnder(h,facts,remaining);
            proof=text("(Eq.trans (congrArg (fun test : ℕ => TrialPath.select test ",
                l.term," ",r.term,") ",p,") ",h,")");
            return result;
        }
        if(t.kind!=Kind.bit) {
            Form split;
            string lemma;
            if(t.kind==Kind.select) {
                split=select(t.control,select(t.l,l,r),select(t.r,l,r));
                lemma="distrib " ~ t.control.term;
            } else if(t.kind==Kind.mul) {
                split=select(t.l,select(t.r,l,r),r);
                lemma="product";
            } else if(t.kind==Kind.add) {
                split=select(t.l,l,select(t.r,l,r));
                lemma="sum";
            } else throw new OutsideWalk;
            string h;
            auto result=split.reduceUnder(h,facts,remaining);
            proof=text("(Eq.trans (WalkSelect.",lemma," ",t.l.term," ",t.r.term," ",
                l.term," ",r.term,") ",h,")");
            return result;
        }
        foreach(i,g;facts) if(t is g.test) {
            string h;
            auto result=(g.yes?l:r).reduceUnder(h,facts,remaining);
            proof=text("(Eq.trans (WalkSelect.",g.yes?"yes":"no"," (t := ",t.term,") fact",i," ",
                l.term," ",r.term,") ",h,")");
            return result;
        }
        string x,y;
        auto a=l.reduceUnder(x,facts ~ Guard(t,true),remaining);
        auto b=r.reduceUnder(y,facts ~ Guard(t,false),remaining);
        auto no=symbol(Kind.opposite,null);
        no.l=t;
        string clean;
        Form result;
        if(a.term==b.term) {
            result=a;
            clean=text("(WalkSelect.equal ",t.name," ",a.term,")");
        } else result=t.times(a).plus(no.times(b)).reduceUnder(clean,facts,remaining);
        // Keep the ordinary proof small when neither arm needs its guard.
        if(!l.uses(t) && !r.uses(t)) {
            proof=text("(Eq.trans (TrialPath.gates ",t.name," ",x," ",y,") ",clean,")");
        } else {
            auto fact=text("fact",facts.length);
            proof=text("(Eq.trans (MaskMap.branch (i := ",t.term,") (j := ",t.term,
                ") (x := ",l.term,") (y := ",r.term,") (u := ",a.term,") (v := ",b.term,") rfl (fun ",fact,
                " => ",x,") (fun ",fact," => ",y,")) (Eq.trans (TrialPath.gates ",
                t.name," (Eq.refl ",a.term,") (Eq.refl ",b.term,")) ",clean,"))");
        }
        return result;
    }

    // Reduce identities with a witness. Deciding whether a draw is live
    // happens after this pass, so multiplying a read by zero can erase it.
    Form reduce(out string proof) {
        // A small result may still require an exponentially large proof
        // when cofactoring a finite test. Bound the whole decision tree.
        size_t remaining=budget;
        return reduceUnder(proof,null,remaining);
    }

    private Form reduceUnder(out string proof,Guard[] facts,ref size_t remaining) {
        if(kind==Kind.misses && value) {
            // The displayed count may simplify the bound of the source row.
            string h;
            control.reduce(h);
            proof=text("(congrArg (fun n : ℕ => n - ",l.term,") ",h,")");
            return value;
        }
        if(kind==Kind.bound) {
            string h;
            auto n=l.reduceUnder(h,facts,remaining);
            proof=text("(Eq.trans h",name," ",h,")");
            return n;
        }
        if(kind==Kind.choose) {
            string h;
            auto n=l.reduceUnder(h,facts,remaining);
            proof=text("(WalkCount.congr ",order," ",h,")");
            if(n.kind!=Kind.literal) return choose(n,order);
            auto count=n.number.numerator;
            auto v=binomial(count,order);
            proof=text("(Eq.trans ",proof," (WalkCount.numeral ",count," ",order,
                " ",v," rfl))");
            return lit(text(v));
        }
        if(!r) {
            proof="(Eq.refl " ~ term ~ ")";
            return this;
        }
        // An inactive cofactor can erase a whole unsolved orbit.
        if(kind==Kind.mul) {
            if(l.kind==Kind.literal && l.number.zero) {
                proof=text("(Nat.zero_mul ",r.term,")");
                return l;
            }
            if(r.kind==Kind.literal && r.number.zero) {
                proof=text("(Nat.mul_zero ",l.term,")");
                return r;
            }
        }
        if(kind==Kind.select || comparison) {
            if(!remaining) throw new OutsideWalk;
            --remaining;
        }
        if(kind==Kind.select) return decide(proof,facts,remaining);
        if(comparison && finiteTest) {
            string p,h;
            auto result=expose(p).reduceUnder(h,facts,remaining);
            proof=text("(Eq.trans ",p," ",h,")");
            return result;
        }
        string x,y;
        auto a=l.reduceUnder(x,facts,remaining), b=r.reduceUnder(y,facts,remaining);
        // A symbolic visit count can remain as an indicator. Preserve
        // the natural-number comparison across the cast to a real mean.
        if(comparison) {
            proof=text("(congrArg₂ ",binaryOp," ",x," ",y,")");
            auto cmp=binary(kind,a,b);
            if(!cmp.finiteTest) return cmp;
            string h;
            auto v=cmp.reduceUnder(h,facts,remaining);
            proof=text("(Eq.trans ",proof," ",h,")");
            return v;
        }
        if(interval || discrete) {
            import qsym.walkrange : simplify;
            return simplify(this,a,b,x,y,proof);
        }
        bool add=kind==Kind.add;
        proof=text("(congrArg₂ Nat.",add?"add":"mul"," ",x," ",y,")");
        Form finish(Form t,string h) {
            proof=text("(Eq.trans ",proof," ",h,")");
            return t;
        }
        if(a.kind==Kind.literal && b.kind==Kind.literal) {
            auto t=new Form;
            t.number=add?a.number+b.number:a.number*b.number;
            return finish(t,"(Eq.refl " ~ t.term ~ ")");
        }
        if(a.kind==Kind.literal){
            if(a.number.zero) return finish(add?b:a,add?"(Nat.zero_add _)":"(Nat.zero_mul _)");
            if(!add && a.number.one) return finish(b,"(Nat.one_mul _)");
        }
        if(b.kind==Kind.literal){
            if(b.number.zero) return finish(add?a:b,add?"(Nat.add_zero _)":"(Nat.mul_zero _)");
            if(!add && b.number.one) return finish(a,"(Nat.mul_one _)");
        }
        auto result=binary(kind,a,b);
        if(!add) {
            auto bit=a.sharedFactor(b);
            if(!bit) bit=b.sharedFactor(a);
            if(bit) {
                string split,h;
                auto value=result.splitOn(bit,split).reduceUnder(h,facts,remaining);
                return finish(value,text("(Eq.trans ",split," ",h,")"));
            }
        }
        return result;
    }

    Form replaceSlots(Form[] slots,Form[] values) {
        return substitute(false,slots,values);
    }

    // Instantiate a deterministic trajectory once at its captured
    // length. Keep the trajectory itself universally quantified.
    Form atTime(Form index,Form count) {
        if(this is index) return count;
        if(!uses(index)) return this;
        if(kind==Kind.misses) {
            auto t=symbol(Kind.misses,null);
            t.control=control.atTime(index,count);
            t.l=l;
            t.value=this;
            return t;
        }
        if(kind==Kind.choose) return choose(l.atTime(index,count),order);
        if(!r) throw new OutsideWalk;
        auto a=l.atTime(index,count), b=r.atTime(index,count);
        return rebuild(a,b,control?control.atTime(index,count):null);
    }

    private Form substitute(bool expandCaptures,Form[] slots,Form[] values) {
        // Preserve sharing between the two arms of a conditional.
        // The same old value can have been updated several times.
        Form[Form] memo;
        Form replace(Form t) {
            if(expandCaptures && t.kind==Kind.captured) return t.value;
            if(!expandCaptures && t.kind==Kind.current) {
                foreach(j,s;slots) if(s is t && values[j]) return values[j];
                throw new OutsideWalk;
            }
            if(!t.r) return t;
            if(auto prev=t in memo) return *prev;
            auto a=replace(t.l), b=replace(t.r);
            auto c=t.control && (expandCaptures || t.kind==Kind.residue)?replace(t.control):t.control;
            auto result=a is t.l && b is t.r && c is t.control?t:
                t.rebuild(a,b,c);
            memo[t]=result;
            return result;
        }
        return replace(this);
    }

    // Pull a shared additive prefix through a join. Both arms must
    // extend the same value. A reset or a second use of the register
    // must not be mistaken for an additive update.
    private Form prefix(Form slot) {
        auto t=l;
        while(t !is slot) {
            if(r.uses(t)) return t;
            if(!t.r || t.kind!=Kind.add && t.kind!=Kind.select) break;
            t=t.l.uses(slot)?t.l:t.r;
        }
        return slot;
    }

    // Local accumulators have no slot of their own. Expose a common
    // summand in a conditional anywhere inside a visit increment. A
    // candidate must admit an additive proof in *both* arms.
    private Form regroup(out string eq) {
        if(!r) return this;
        if(kind==Kind.select) {
            Form split(Form t) {
                if(r.uses(t)) {
                    string h;
                    Form d;
                    try d=drift(t,h);
                    catch(OutsideWalk) {}
                    if(d) {
                        eq=text("(",h," ",t.term,")");
                        return t.plus(d);
                    }
                }
                if(t.kind!=Kind.add) return null;
                if(auto a=split(t.l)) return a;
                return split(t.r);
            }
            if(auto z=split(l)) {
                string h;
                auto result=z.regroup(h);
                if(h) eq=text("(Eq.trans ",eq," ",h,")");
                return result;
            }
        }
        string x,y;
        auto a=l.regroup(x), b=r.regroup(y);
        if(!x && !y) return this;
        if(!x) x=text("(Eq.refl ",l.term,")");
        if(!y) y=text("(Eq.refl ",r.term,")");
        auto op=binaryOp;
        eq=text("(congrArg₂ ",op," ",x," ",y,")");
        return kind==Kind.select?select(control,a,b):binary(kind,a,b);
    }

    Form increment(Form slot,out string proof) {
        auto d=drift(slot,proof);
        string h;
        auto sum=d.regroup(h);
        if(h) proof=text("(BatchPath.replaceDrift ",proof," ",h,")");
        return sum;
    }

    // Separate the old value from the increment. Other registers can
    // still occur in that increment. Prove each reassociation locally.
    // A structural transformation happens before the preceding clocks
    // have been refined. Preserve their captures until the actual replay.
    Form drift(Form slot,out string proof,bool preserveCaptures=false) {
        if(this is slot) {
            proof="Drift.here";
            return lit("0");
        }
        if(kind==Kind.select) {
            string x,y;
            auto prev=prefix(slot);
            auto a=l.drift(prev,x,preserveCaptures), b=r.drift(prev,y,preserveCaptures);
            auto test=preserveCaptures?control:control.expand;
            proof=text("(TrialPath.driftIf ",test.term," ",x," ",y,")");
            auto delta=select(test,a,b);
            if(prev is slot) return delta;
            if(!prev.uses(slot) || delta.uses(slot)) throw new OutsideWalk;
            string h;
            auto before=prev.drift(slot,h,preserveCaptures);
            proof=text("(BatchPath.composeDrift ",h," ",proof,")");
            return before.plus(delta);
        }
        if(kind!=Kind.add || l.uses(slot)==r.uses(slot)) throw new OutsideWalk;
        auto left=l.uses(slot);
        auto prev=left?l:r, increment=left?r:l;
        if(!preserveCaptures) increment=increment.expand;
        if(prev is slot) {
            proof=text(left?"(plusRight ":"(plusLeft ",increment.term,")");
            return increment;
        }
        string h;
        auto d=prev.drift(slot,h,preserveCaptures);
        proof=text(left?"(Drift.after ":"(Drift.before ",h," ",increment.term,")");
        return d.plus(increment);
    }
}

alias K=Form.Kind;

// One Bernoulli input to a transition. A visit reads bit, while the
// trajectory sees only the number of visits and the number of hits.
// Bit expressions are affine even when a sampled value is reused in a
// product, since the same bit is idempotent in that product.
final class Trial {
    Form bit, hits, misses;
    Guard[] guards;
    Rational p;
    bool live;

    this(string suffix,Rational p,Form time) {
        if(p<=Rational(0) || p>=Rational(1)) throw new OutsideWalk;
        this.p=p;
        bit=Form.symbol(K.bit,"bit" ~ suffix);
        hits=Form.symbol(K.index,"hits" ~ suffix);
        misses=Form.symbol(K.misses,null);
        misses.control=time;
        misses.l=hits;
    }

    string args() { return text(p.numerator," ",p.denominator-p.numerator); }
    string rate() { return "(rate " ~ args ~ ")"; }

    struct Slope {
        Form base, extra, other;
        string proof;
    }

    Slope linear(Form f) {
        auto zero=Form.lit("0");
        if(!f.uses(bit))
            return Slope(f,zero,zero,"(TrialPath.Slope.fixed " ~ f.term ~ ")");
        if(f.comparison) throw new OutsideWalk;
        if(f is bit) return Slope(zero,Form.lit("1"),zero,"TrialPath.Slope.bit");
        if(!f.r) throw new OutsideWalk;
        auto x=linear(f.l), y=linear(f.r);
        if(f.kind==K.select) {
            if(f.control !is bit && f.control.uses(bit)) throw new OutsideWalk;
            if(f.control is bit)
                return Slope(zero,x.base.plus(x.extra),y.base.plus(y.other),
                    text("(TrialPath.Slope.branch ",x.proof," ",y.proof,")"));
            Form pick(Form a,Form b) { return Form.select(f.control,a,b); }
            return Slope(pick(x.base,y.base),pick(x.extra,y.extra),pick(x.other,y.other),
                text("(TrialPath.Slope.cond ",f.control.term," ",x.proof," ",y.proof,")"));
        }
        if(f.kind==K.add)
            return Slope(x.base.plus(y.base),x.extra.plus(y.extra),x.other.plus(y.other),
                text("(TrialPath.Slope.add ",x.proof," ",y.proof,")"));
        Form cross(Form a,Form b) {
            return x.base.times(b).plus(a.times(y.base)).plus(a.times(b));
        }
        return Slope(x.base.times(y.base),cross(x.extra,y.extra),cross(x.other,y.other),
            text("(TrialPath.Slope.mul ",x.proof," ",y.proof,")"));
    }

    string weight(Form count) {
        auto n=count.show;
        auto j=hits.pretty;
        auto scale=text("[",j,"≤",n,"]·choose(",n,",",j,")·");
        if(p+p==Rational(1)) return scale ~ "(1/2)^" ~ count.show(3);
        return text(scale,"(",p,")^",j,"·(",Rational(1)-p,")^(",n,"-",j,")");
    }

    string series(string n,string g) {
        return text("(WalkTrials.trials ",n," ",rate," (fun ",hits.name," => ",g,"))");
    }

    string weightTerm(string n) {
        bool fair=p+p==Rational(1);
        return text("(Nat.choose ",n," ",hits.name," : ℝ) * ",
            fair?"(1/2 : ℝ)^" ~ n:text("(ratio ",p.numerator," ",p.denominator,")^",hits.name,
                " * (ratio ",p.denominator-p.numerator," ",p.denominator,")^(",n,"-",hits.name,")"));
    }

    string display(string n,string semantic,string point,ref string proof) {
        auto binder="(fun " ~ hits.name ~ " : ℕ => ";
        bool fair=p+p==Rational(1);
        auto w=weightTerm(n);
        auto lemma=fair?"WalkTrials.fair " ~ n:
            text("WalkTrials.weights ",n," ",args," (of_decide_eq_true rfl)");
        proof=text("(",lemma," ",binder,semantic,") ",binder,point,") ",binder,proof,"))");
        return text("(WalkTrials.printed ",n," ",binder,w,") ",binder,point,"))");
    }
}

// A single independent time coordinate. A primitive geometric variate
// and an iterated guard enter the same downstream algebra.
final class Clock {
    Rational q;
    Form index,limit;
    string binder;
    Form[] input, slots, next, returned;
    enum Source { loop, geometric, coin, binomial }
    Source sourceKind;
    // Keep the source draw order separate from the count coordinates
    // that remain live after reducing the continuation.
    Trial[] trials, active;
    Visit tree;
    private Encoding encoding;
    private bool encoded() { return encoding.original.length!=0; }
    private Trial[] sourceDraws() { return encoded?encoding.original:trials; }

    package bool masked;

    Form fresh(Rational p,Guard[] guards=null) {
        auto name=binder ~ (trials.length?text("_",trials.length):"");
        auto t=new Trial(name,p,index);
        t.guards=guards;
        if(guards.length) masked=true;
        trials~=t;
        return t.bit;
    }

    private bool sampled(Form f) {
        foreach(t;trials) if(f.uses(t.bit)) return true;
        return false;
    }
    private bool refined;
    bool batch() { return trials.length>1 || limit && trial || encoded || masked || refined; }
    Trial trial() { return trials.length?trials[0]:null; }
    Trial counted() { return active.length?active[0]:null; }
    string rates(size_t first=0,bool source=false) {
        string[] terms;
        foreach(t;(source?sourceDraws:trials)[first..$]) terms~=t.rate;
        return "[" ~ terms.join(",") ~ "]";
    }
    string validRates(bool source=false) {
        string h="True.intro";
        foreach_reverse(t;source?sourceDraws:trials) h=text("(And.intro (admissible ",t.args,
            " (of_decide_eq_true rfl)) ",h,")");
        return h;
    }

    // Unpack the product used by the kernel proof into the same
    // immutable variables used by the scalar expression algebra.
    string unpack(bool bits,bool visible=false,bool original=false) {
        auto source=(bits?"bits":"keys") ~ binder;
        string bindings;
        foreach(t;original?sourceDraws:visible?active:trials) {
            bindings~=text("let ",bits?t.bit.name:t.hits.name," := ",source,".1; ");
            source~=".2";
        }
        return bindings;
    }
    string stepBinder(string state,string type,string body,bool original=false) {
        auto bit=batch?text("(bits",binder," : Batch.Bits ",rates(0,original),")"):trial.bit.name;
        return text("(fun ",bit," (",state," : ",type,") => ",batch?unpack(true,false,original):"",body,")");
    }

    string jointArgs() {
        return args ~ " " ~ trial.args ~ " (of_decide_eq_true rfl) (of_decide_eq_true rfl)";
    }
    bool trackHits() { return active.length!=0; }
    bool binomial() { return sourceKind==Source.binomial; }
    bool primitive() { return sourceKind==Source.geometric; }
    bool coin() { return sourceKind==Source.coin; }
    string domain() { return coin?"Bool":"ℕ"; }
    string path;

    this(size_t pos,Rational q,Form[] initial,Source kind=Source.loop,Form limit=null) {
        this.limit=limit;
        if(!limit && (q<=Rational(0) || q>=Rational(1))) throw new OutsideWalk;
        this.q=q;
        sourceKind=kind;
        index=Form.symbol(coin?K.bit:K.index,text("time",pos));
        binder=text("st",pos);
        input=initial;
        if(binomial) {
            trials=[new Trial(binder,q,limit)];
            returned=[Form.symbol(K.captured,binder)];
            return;
        }
        if(primitive || coin) return;
        foreach(j;0..input.length)
            slots~=Form.symbol(K.current,projection(binder,j,input.length));
    }

    // Contributions to a single register can come from several
    // independent draws. A repeated read of one draw stays in one
    // contribution, including products. Distinct draws may share a
    // sum but their product would require a joint outcome count.
    private struct Flow {
        Form total;
        string proof;
    }

    private Flow flow(Form f,Newton paths) {
        size_t first=trials.length;
        bool several;
        foreach(i,t;trials) if(f.uses(t.bit)) {
            if(first<trials.length) { several=true; break; }
            first=i;
        }
        if(!several) {
            if(first==trials.length) first=0;
            auto t=trials[first];
            auto a=paths.expand(f,t).mixed;
            auto total=a.total(index,t);
            auto h=text("(WalkNewton.Mixed.head ",t.rate," ",rates(first+1)," ",a.proof,")");
            foreach_reverse(v;trials[0..first]) h=text("(BatchPath.Flow.tail ",v.rate," ",h,")");
            return Flow(total,h);
        }
        if(f.kind==K.add || f.kind==K.select && !sampled(f.control)) {
            auto a=flow(f.l,paths), b=flow(f.r,paths);
            if(f.kind==K.add) return Flow(a.total.plus(b.total),
                text("(BatchPath.Flow.add ",a.proof," ",b.proof,")"));
            return Flow(Form.select(f.control,a.total,b.total),
                text("(BatchPath.Flow.cond ",f.control.term," ",a.proof," ",b.proof,")"));
        }
        if(f.kind==K.mul) {
            bool left=sampled(f.l);
            auto fixed=left?f.r:f.l;
            if(fixed.local || sampled(fixed)) throw new OutsideWalk;
            auto a=flow(left?f.l:f.r,paths);
            if(left) return Flow(a.total.times(fixed),
                text("(BatchPath.Flow.right ",a.proof," ",fixed.term,")"));
            return Flow(fixed.times(a.total),
                text("(BatchPath.Flow.left ",fixed.term," ",a.proof,")"));
        }
        throw new OutsideWalk;
    }

    private struct Witness {
        string start, advance;
    }

    // The first step can disprove constancy but cannot establish it on
    // its own. Start with every coordinate whose update preserves its
    // seed, then remove each one that also reads a varying coordinate.
    // The remaining set is a simultaneous inductive invariant.
    private string[] constants(Form[] action,Form[] difference) {
        auto keep=new string[action.length];
        // Already solved lines can still be invariant dependencies of
        // unsolved registers, for example a counter with zero slope.
        bool needed;
        foreach(j,f;action) if(f && !returned[j].value) {
            needed=true;
            break;
        }
        if(!needed) return keep;
        Form[] seeds;
        foreach(x;input) seeds~=x.expand;
        foreach(j,f;action) if(f) {
            try {
                string before,after;
                auto x=seeds[j].reduce(before);
                auto y=f.expand.replaceSlots(slots,seeds).reduce(after);
                if(x.term==y.term) keep[j]=text("(Eq.trans ",after," (Eq.symm ",before,"))");
            } catch(OutsideWalk) {}
        }
        size_t[] varying;
        foreach(j,h;keep) if(!h) varying~=j;
        if(varying.length==action.length) return keep;
        for(size_t i=0;i<varying.length;++i) {
            auto slot=slots[varying[i]];
            foreach(j,ref h;keep) if(h && action[j].uses(slot)) {
                h=null;
                varying~=j;
            }
        }
        if(varying.length<action.length) {
            auto values=slots.dup;
            foreach(j,h;keep) if(h) values[j]=seeds[j];
            foreach(j,ref d;difference) {
                if(keep[j]) d=null;
                else if(d && d.local) d=d.replaceSlots(slots,values);
            }
        }
        return keep;
    }

    // A register overwritten each visit stores the last write, or its
    // initial value on the empty range. Close acyclic chains of such rows
    // over already solved trajectories. A count of successes cannot tell
    // us the final draw, or the count just before the last visit.
    private bool lastWrites(Form[] action,Form[] difference,Witness[] paths) {
        auto seen=new bool[slots.length];
        auto values=new Form[slots.length];
        bool changed;
        Form solve(size_t j) {
            if(seen[j]) return values[j];
            seen[j]=true;
            if(auto v=returned[j].value) return values[j]=v;
            auto a=action[j];
            if(!a || difference[j] || sampled(a)) return null;
            foreach(k,x;slots) if(a.uses(x) && !solve(k)) return null;
            try {
                auto u=a.expand.replaceSlots(slots,values);
                foreach(x;slots) if(u.uses(x)) return null;
                foreach(t;trials) if(u.uses(t.hits)) return null;
                auto seed=input[j].expand;
                auto zero=Form.lit("0");
                auto empty=Form.binary(K.equal,index,zero);
                auto prior=Form.binary(K.cut,index,Form.lit("1"));
                auto last=Form.binary(K.lt,zero,index).times(u.atTime(index,prior));
                auto row=empty.times(seed).plus(last);
                auto args=text(seed.term," (fun ",index.name," : ℕ => ",u.term,")");
                paths[j]=Witness(text("(WalkNewton.lastStart ",args,")"),
                    text("(WalkNewton.lastAdvance ",args," ",index.name,")"));
                changed=true;
                return values[j]=returned[j].value=row;
            } catch(OutsideWalk) { return null; }
        }
        foreach(j;0..slots.length) solve(j);
        return changed;
    }

    // For interacting registers prove the joint step, rather than
    // multiplying marginal proofs. Unsolved components are projected out.
    private string joint(Form[] action,Form[] difference,Witness[] paths, size_t n) {
        Form[] coordinates=new Form[slots.length], values=new Form[slots.length];
        size_t k;
        foreach(j,v;returned) if(v.value) {
            coordinates[j]=Form.symbol(K.current,projection("kept",k++,n));
            values[j]=v.value;
        }
        string[] types, initial, step, solved, zero, succ;
        foreach(j,v;returned) if(v.value) {
            auto seed=input[j].expand.term;
            types~="ℕ";
            initial~=seed;
            solved~=v.value.term;
            step~=action[j].expand.replaceSlots(slots,coordinates).term;
            auto d=difference[j];
            if(!d) {
                zero~=paths[j].start?paths[j].start:text("(Eq.refl ",seed,")");
                succ~=paths[j].advance;
                continue;
            }
            string advance, h;
            if(paths[j].start) {
                zero~=paths[j].start;
                advance=paths[j].advance;
            } else {
                zero~=text("(lineInit ",seed," ",d.term,")");
                advance=text("(lineNext ",seed," ",d.term," ",index.name,")");
            }
            values[j]=slots[j];
            action[j].replaceSlots(slots,values).increment(slots[j],h);
            values[j]=v.value;
            succ~=text("(Eq.trans (",h," ",v.value.term,") ",advance,")");
        }
        string combine(string[] eqs) {
            auto p=eqs[$-1];
            foreach_reverse(e;eqs[0..$-1]) p=text("(GeometricScope.parallel ",e," ",p,")");
            return p;
        }
        if(batch) return text("(BatchPath.Path.mk (ps := ",rates,") (step := ",
            stepBinder("kept",pair(types," × "),pair(step)),") (x := ",pair(initial),
            ") (w := fun ",index.name," (keys",binder," : Batch.Counts ",rates,") => ",
            unpack(false),pair(solved),") ",combine(zero)," (fun bits",binder," ",index.name,
            " keys",binder," reachable => ",unpack(true),unpack(false),combine(succ),"))");
        if(trial) return text("(TrialPath.trajectory (fun ",trial.bit.name," (kept : ",
            pair(types," × "),") => ",pair(step),") ",pair(initial)," (fun ",index.name," ",
            trial.hits.name," => ",pair(solved),") ",combine(zero)," (fun ",trial.bit.name," ",
            index.name," ",trial.hits.name," reachable => ",combine(succ),"))");
        return text("(trajectory (fun kept : ",pair(types," × ")," => ",pair(step),") ",
            pair(initial)," (fun ",index.name," => ",pair(solved),") ",combine(zero),
            " (fun ",index.name," => ",combine(succ),"))");
    }

    // Use a fresh variable while projecting the orbit. Otherwise even
    // conversion of a pair projection may evaluate choose(1000000,3).
    // Preserve tests on bits for cofactoring and masking.
    private Form count;
    private Form visits;
    private string visitsEq;

    private Reversal reversal;

    void solve(Form[] step,Form descendingIndex=null) {
        if(descendingIndex && Reversal.needed(step,descendingIndex)) {
            reversal=new Reversal;
            step=reversal.prepare(this,step,descendingIndex);
        }
        // A checked binomial sampler supplies the very same row as
        // a count of fresh flips. Preserve the sampler in the source.
        if(binomial) {
            visits=limit.expand.reduce(visitsEq);
            trial.misses.control=visits;
            returned[0].value=trial.hits;
            maskOutputs();
            return;
        }
        if(limit) foreach(t;trials) t.misses.control=index;
        if(limit) {
            count=limit.expand;
            if(count.kind==K.literal || count.r && !count.firstBit) {
                auto bound=Form.symbol(K.bound,"bound" ~ binder);
                bound.l=count;
                bound.cost=count.cost;
                count=bound;
            }
        }
        solveRaw(step);
        finishPath();
    }

    // Instantiate the visit count only after building the joint path.
    private void finishPath() {
        if(limit) {
            foreach(v;returned) v.value=v.value.atTime(index,count);
            if(trial) {
                visits=limit.expand.reduce(visitsEq);
                foreach(t;tree?tree.nodes:trials)
                    if(t.misses.control is index) t.misses.control=visits;
            }
        }
        maskOutputs();
    }

    private void solveRaw(Form[] step) {
        if(primitive || coin) {
            auto r=Form.symbol(K.captured,coin && !guard?"(" ~ binder ~ ".toNat)":binder);
            r.value=index;
            returned=[r];
            return;
        }
        if(step.length!=input.length) throw new OutsideWalk;
        next=step;
        if(encoded) step=encoding.step;
        else if(reversal) step=reversal.project(step,slots[$-1]);
        // A replay must update the captured objects in place. Later
        // loops and the final readout refer to these same objects.
        if(!returned.length) foreach(v;slots)
            returned~=Form.symbol(K.captured,v.name);
        auto witnesses=new Witness[input.length];
        auto difference=new Form[input.length];
        bool dependent;
        string[] proofs, selected;
        foreach(j,x;input) {
            auto v=returned[j];
            v.value=null;
            if(!step[j]) continue;
            // Failure to solve one register must not prevent projecting
            // another. Keep its exact orbit until the readout is known.
            Form d;
            string h;
            try d=step[j].increment(slots[j],h);
            catch(OutsideWalk) continue;
            difference[j]=d;
            if(d.local || sampled(d)) continue;
            auto seed=x.expand;
            v.value=seed.plus(index.times(d));

            proofs~=text("(GeometricScope.Path.add ",h," ",seed.term,")");
        }
        auto stable=constants(step,difference);
        auto pureSteps=difference.dup;
        foreach(ref d;pureSteps) if(d && sampled(d)) d=null;
        auto paths=new Newton(this,pureSteps);
        foreach(j,d;difference) {
            if(stable[j]) {
                returned[j].value=input[j].expand;
                witnesses[j].advance=stable[j];
                dependent=true;
            } else if(!d) continue;
            else if(sampled(d)) {
                try {
                    auto seed=input[j].expand;
                    if(batch) {
                        auto a=flow(d,paths);
                        returned[j].value=seed.plus(a.total);
                        witnesses[j]=Witness(text("(BatchPath.start ",seed.term," ",a.proof,")"),
                            text("(BatchPath.advance ",seed.term," ",a.proof," bits",binder,
                                " ",index.name," keys",binder," reachable)"));
                    } else {
                        auto a=paths.expand(d,trial).mixed;
                        returned[j].value=seed.plus(a.total(index,trial));
                        witnesses[j]=Witness(text("(WalkNewton.Mixed.start ",seed.term," ",a.proof,")"),
                            text("(WalkNewton.Mixed.advance ",seed.term," ",a.proof," ",trial.bit.name,
                                " ",index.name," ",trial.hits.name," reachable)"));
                    }
                } catch(OutsideWalk) { continue; }
            } else if(!returned[j].value) {
                try {
                    auto a=paths.drift(j);
                    auto seed=input[j].expand;
                    returned[j].value=seed.plus(a.integral(index));
                    witnesses[j]=Witness(text("(WalkNewton.start ",seed.term," ",a.proof,")"),
                        text("(WalkNewton.advance ",seed.term," ",a.proof," ",index.name,")"));
                } catch(OutsideWalk) { continue; }
                dependent=true;
            }
        }
        if(limit && lastWrites(step,difference,witnesses)) dependent=true;
        foreach(j,v;returned) if(v.value) selected~=slots[j].name;
        if(trial && !selected.length) path=batch?"(BatchPath.empty " ~ rates ~ ")":"TrialPath.empty";
        else if(trial || dependent) path=joint(step,difference,witnesses,selected.length);
        else {
            path=proofs.length?proofs[$-1]:"GeometricScope.Path.unit";
            if(proofs.length) foreach_reverse(h;proofs[0..$-1])
                path="(GeometricScope.Path.pair " ~ h ~ " " ~ path ~ ")";
        }
        if(!trial && selected.length==input.length) return;

        string[] raw, initial, put;
        foreach(v;next) raw~=v.expand.term;
        foreach(v;input) initial~=v.expand.term;
        auto transition=trial?stepBinder(binder,ty,pair(raw),true):
            text("(fun ",binder," : ",ty," => ",pair(raw),")");
        // A discarded deterministic state has a unique orbit. For a
        // trial loop the exit proof instead quantifies over every
        // possible hidden state. No solution for it is required.
        auto orbit=trial?"rest" ~ binder:
            text("(GeometricScope.orbit ",transition," ",pair(initial)," ",limit?count.term:index.name,")");
        size_t k;
        foreach(j,v;returned) {
            if(v.value) put~=projection("kept",k++,selected.length);
            else {
                put~=slots[j].name;
                v.value=Form.symbol(K.hidden,projection(orbit,j,input.length));
            }
        }
        path=text(transition," ",pair(initial)," (fun ",binder," => ",pair(selected),
            ") (fun kept ",binder," => ",pair(put),") ",path);
        if(encoded || masked) {
            foreach(j,action;encoding.step)
                if(action && returned[j].value.kind==K.hidden) throw new OutsideWalk;
            auto map=encoding.map;
            if(masked) {
                Form[] kept;
                foreach(j,v;returned) if(v.value.kind!=K.hidden) kept~=next[j].expand;
                map=alignStep(sourceDraws,kept,map);
            }
            path~=text(" (fun bits",binder," ",binder," => ",unpack(true,false,true),
                map,") (fun _ => rfl)");
        } else if(trial) path~=" (fun _ _ => rfl) (fun _ => rfl)";
        else path="(GeometricScope.Path.extend " ~ path ~ " (fun _ => rfl) (fun _ => rfl))";
    }

    string ty() {
        if(primitive || coin || binomial) return domain;
        if(!input.length) return "Unit";
        string[] types;
        foreach(_;input) types~="ℕ";
        return pair(types," × ");
    }

    string state() {
        if(coin && !guard) return index.name;
        string[] parts;
        foreach(v;returned) parts~=v.value.term;
        return pair(parts);
    }

    string args() { return text(q.numerator," ",q.denominator-q.numerator); }
    string param() { return "(rate " ~ args ~ ")"; }
    string checked() { return args ~ " (of_decide_eq_true rfl)"; }
    string draw(string g) {
        foreach_reverse(t;active) g=t.series(t.misses.control.term,g);
        if(limit) return g;
        auto mix=coin?"WalkChoice.mix " ~ args:"GeometricBind.draw " ~ param;
        return text("(",mix," (fun ",index.name," => ",g,"))");
    }
    // Integrating a continuation which is constant in this coordinate
    // only needs unit mass, independently of the source of the draw.
    string fixed(string body,string test,string z,string h) {
        foreach_reverse(t;active) {
            h=text("(WalkTrials.fixed ",t.misses.control.term," ",t.rate," (fun ",t.hits.name,
                " => ",body,") ",test," ",z," (fun ",t.hits.name," => ",h,"))");
            body=t.series(t.misses.control.term,body);
        }
        if(limit) return h;
        return text(coin?"(WalkChoice.fixed ":"(GeometricScope.reads ",checked,
            " (fun ",index.name," => ",body,") ",test," ",coin?z:"(Line.fixed _ " ~ z ~ ")",
            " (fun ",index.name," => ",h,"))");
    }
    string weight() {
        auto v=index.pretty;
        if(coin) {
            auto bound=text("[",v,"≤1]·");
            if(q+q==Rational(1)) return bound ~ "1/2";
            return text(bound,"(",q,")^",v,"·(",Rational(1)-q,")^(1-",v,")");
        }
        if((q+q)==Rational(1)) return text("(1/2)^(",v,"+1)");
        return text(Rational(1)-q,"·(",q,")^",v);
    }

    // The source skips an inactive computation. Only its continuation
    // sees a placeholder. In the count law we can draw unconditionally
    // and mask the value, by the discard proof for this source.
    Form guard;

    string stateType() { return coin && guard?"ℕ":ty; }

    private string fallback() {
        if(coin) return "false";
        if(primitive || binomial) return "(0 : ℕ)";
        string[] xs;
        foreach(_;input) xs~="(0 : ℕ)";
        return pair(xs);
    }

    string source() {
        auto d=rawSource();
        if(!guard) return d;
        return text("(⟨if decide (",guard.term," ≠ 0) then ",d,
            ".run else some (.dirac ",fallback,")⟩ : Program ",ty,")");
    }

    private void maskOutputs() {
        if(guard) foreach(v;returned)
            v.value=Form.select(guard.expand,v.value,Form.lit("0"));
    }

    private string countArgs() {
        return text("(fun p : Program ",ty," => p.run) (fun s : ",ty,
            " => ret (some s)) (fun _ => rfl) repeatLoop (fun _ _ _ _ => rfl) ",limit.expand.term);
    }

    private string sampledBody() {
        string[] step;
        foreach(v;next) step~=v.expand.term;
        auto resume="again " ~ pair(step);
        foreach_reverse(t;sourceDraws) resume=sampleStep(t,resume,true);
        return text("(fun ",binder," : ",ty," => fun again => ",resume,") ",rates(0,true));
    }

    private string dropProof() {
        if(binomial) return text("(WalkBinomialPrimitive.drop ",limit.expand.term,
            " ",param," (valid ",checked,"))");
        if(limit && trial) {
            string[] raw, initial;
            foreach(v;next) raw~=v.expand.term;
            foreach(v;input) initial~=v.expand.term;
            return text("(WalkBinomial.drop ",countArgs," ",sampledBody," ",guardPlan(sourceDraws),
                " ",stepBinder(binder,ty,pair(raw),true)," ",pair(initial)," (fun _ _ => rfl))");
        }
        if(limit) return text("(WalkCount.drop ",countArgs," ",path,")");
        auto ok="(valid " ~ checked ~ ")";
        if(primitive) return text("(WalkGate.dropPrimitive ",param," ",ok,")");
        if(batch) {
            // Match the source of the path theorem before unification.
            // The map of a batch is higher order and can't reliably be
            // inferred by unfolding a masked loop to its fixed point.
            string[] updates, initial;
            foreach(v;next) updates~=v.expand.term;
            foreach(v;input) initial~=v.expand.term;
            auto plan=tree || masked?guardPlan(sourceDraws) ~ " ":"";
            return text(plan.length?"(WalkGate.dropMask ":"(WalkGate.dropBatch ",param," ",
                rates(0,true)," ",ok," ",validRates(true)," ",plan,
                stepBinder(binder,ty,pair(updates),true)," ",pair(initial),")");
        }
        if(trial) return text("(WalkGate.dropTrial ",param," ",trial.rate," ",ok,
            " (admissible ",trial.args," (of_decide_eq_true rfl)) _ _)");
        return text("(WalkGate.dropLoop ",param," ",ok," _ _)");
    }

    private string mask(string gate,out string eq) {
        if(coin) return "(fun b : Bool => TrialPath.select " ~ gate ~ " b.toNat 0)";
        string[] xs;
        auto h="(WalkGate.nat " ~ gate ~ ")";
        foreach(j;0..returned.length) {
            xs~=text("(TrialPath.select ",gate," ",projection("s",j,returned.length)," 0)");
            eq=eq?text("(WalkGate.pair ",h," ",eq,")"):h;
        }
        if(!eq) eq="(WalkGate.unit " ~ gate ~ ")";
        return text("(fun s : ",ty," => ",pair(xs),")");
    }

    private string rawSource() {
        if(binomial) return text("(successes (PSI.binomial (some ((",limit.term,
            " : ℕ) : ℝ)) (some (",param," : ℝ))))");
        if(coin) return text("(PSI.flip ",param," (admissible ",checked,"))");
        if(primitive) return "(successes (PSI.geometric (some (1 - (" ~ param ~ " : ℝ)))))";
        string[] initial,step;
        foreach(v;input) initial~=v.term;
        foreach(v;next) step~=v.term;
        auto resume="again " ~ pair(step);
        if(reversal) resume=reversal.source(this);
        foreach_reverse(t;sourceDraws) resume=sampleStep(t,resume);
        if(limit) return text("(repeatLoop ",limit.term," (fun ",binder," : ",ty,
            " => fun again => ",resume,") ",pair(initial)," (fun finalState => ret (some finalState)))");
        return text("(whileLoop (fun _ : ",ty," => PSI.flip ",param," (admissible ",checked,
            ")) (fun ",binder," again => ",resume,") ",pair(initial),
            " (fun finalState => ret (some finalState)))");
    }
}

struct Plan {
    Clock[] clocks;
    bool[] live;

    // A product can be one bit for one continuation and carry more
    // information for another. Discover the required state backwards
    // from the raw readout, closing under all loop-carried dependencies,
    // then replay forwards so prior captures have their refined values.
    void refine(Form[] wanted) {
        auto required=new bool[][clocks.length];
        bool mentions(Form key) {
            foreach(f;wanted) if(f.reads(key)) return true;
            return false;
        }
        foreach_reverse(i,c;clocks) if(!c.primitive && !c.coin) {
            if(c.binomial) {
                if(mentions(c.returned[0])) wanted~=c.limit;
                continue;
            }
            auto live=new bool[c.slots.length];
            size_t[] work;
            foreach(j,v;c.returned) if(mentions(v)) {
                live[j]=true;
                work~=j;
            }
            if(work.length && c.limit) wanted~=c.limit;
            for(size_t n=0;n<work.length;++n) {
                auto j=work[n];
                wanted~=c.input[j];
                wanted~=c.next[j];
                foreach(k,slot;c.slots) if(!live[k] && c.next[j].uses(slot)) {
                    live[k]=true;
                    work~=k;
                }
            }
            required[i]=live;
        }
        bool replay;
        foreach(i,c;clocks) if(!c.primitive && !c.coin) {
            if(c.binomial) {
                if(replay) c.solve(null);
                continue;
            }
            if(c.trial) foreach(j,live;required[i])
                if(live && (c.guard?c.returned[j].value.l:c.returned[j].value).kind==K.hidden) {
                    if(c.reversal && c.reversal.forward(j)) throw new OutsideWalk;
                    Prepared prepared;
                    auto draws=c.trials;
                    try {
                        c.encoding=recode(c,required[i],prepared);
                        c.trials=c.encoding.draws;
                        c.solve(c.next);
                    } catch(OutsideWalk e) {
                        // A successful recoding can still leave a nonlinear
                        // read of an independent bit. Keep the original
                        // source draws when replaying the prepared tree.
                        if(!prepared.draws.length) throw e;
                        c.encoding=Encoding.init;
                        c.trials=draws;
                        c.refined=true;
                        c.tree=solveTree(c,prepared);
                        c.finishPath();
                    }
                    replay=true;
                    break;
                }
            if(replay && !c.tree && !c.encoded) c.solve(c.next);
        }
        if(!replay || hiddenCount) throw new OutsideWalk;
    }

    bool hiddenCount() {
        foreach(c;clocks) if(c.visits && !c.visits.visible) return true;
        return false;
    }

    void schedule(Form[] values,string[] occupied) {
        live=new bool[clocks.length];
        // A live row may read an earlier clock only through its length.
        // Compute that closure before assigning names in source order.
        foreach_reverse(i,c;clocks) {
            c.active=c.tree?c.tree.nodes:null;
            foreach(t;c.trials) t.live=false;
            foreach(v;values) {
                if(v.uses(c.index)) live[i]=true;
                foreach(t;c.trials) if(v.uses(t.hits)) t.live=true;
            }
            // The conditional count uses its parent even when no field
            // mentions the number of iterations directly.
            foreach(t;c.trials) if(t.live) c.active~=t;
            if(c.trackHits) live[i]=true;
            if(live[i] && c.visits) values~=c.visits;
        }
        label(occupied);
    }

    void label(string[] occupied) {
        size_t ordinal;
        string fresh() {
            string name;
            do {
                name=ordinal<3?["i","j","k"][ordinal]:text("i",ordinal);
                ++ordinal;
            } while(occupied.canFind(name));
            return name;
        }
        foreach(i,c;clocks) if(live[i]) {
            if(!c.limit) c.index.pretty=fresh();
            foreach(t;c.active) t.hits.pretty=fresh();
        }
    }

    string law(string point) {
        void wrap(string name,string w) {
            point=text("∑(",name,":ℕ). ",w,"·",point.startsWith("∑")?"(" ~ point ~ ")":point);
        }
        foreach_reverse(i,c;clocks) if(live[i]) {
            foreach_reverse(t;c.active) wrap(t.hits.pretty,t.weight(t.misses.control));
            if(!c.limit) wrap(c.index.pretty,c.weight);
        }
        return point;
    }

    string series(string point,size_t start=0) {
        foreach_reverse(j;start..clocks.length) if(live[j]) point=clocks[j].draw(point);
        return point;
    }

    // Keep the printed atom weights independent of the orbit solver.
    // The correspondence is an exported equality, including at 1/2.
    string display(string point,out string proof) {
        auto semantic=point;
        proof="rfl";
        foreach_reverse(i,c;clocks) if(live[i]) {
            auto inner=semantic;
            foreach_reverse(t;c.active) {
                point=t.display(t.misses.control.term,inner,point,proof);
                inner=t.series(t.misses.control.term,inner);
            }
            if(c.limit) {
                semantic=inner;
                continue;
            }
            auto binder=text("(fun ",c.index.name," : ",c.domain," => ");
            auto half=c.q+c.q==Rational(1);
            auto w=half?"(1/2 : ℝ)^(" ~ c.index.name ~ "+1)":
                text("(ratio ",c.q.denominator-c.q.numerator," ",c.q.denominator,") * (ratio ",
                    c.q.numerator," ",c.q.denominator,")^",c.index.name);
            auto lemma=half?"GeometricScope.half":"GeometricScope.coefficients " ~ c.checked;
            if(c.coin) {
                auto bit=c.index.term;
                w=half?"(1/2 : ℝ)":text("(ratio ",c.q.numerator," ",c.q.denominator,")^",bit,
                    " * (ratio ",c.q.denominator-c.q.numerator," ",c.q.denominator,")^(1-",bit,")");
                lemma=half?"WalkChoice.fair":"WalkChoice.weights " ~ c.args;
            }
            proof=text("(",lemma," ",binder,inner,") ",binder,point,") ",binder,proof,"))");
            point=text(c.coin?"(WalkChoice.pair ":"(GeometricScope.series ",binder,w,") ",binder,point,"))");
            semantic=c.draw(semantic);
        }
        return point;
    }

    string mass() {
        string proof="rfl";
        foreach_reverse(j,c;clocks) if(live[j]) {
            foreach_reverse(t;c.active) proof=text("(WalkTrials.unit ",t.misses.control.term," ",t.rate,
                " _ (fun ",t.hits.name," => ",proof,"))");
            if(!c.limit) proof=text(c.coin?"(WalkChoice.unit ":"(GeometricScope.unit ",c.checked," _ (fun ",c.index.name," => ",proof,"))");
        }
        return proof;
    }

    string stepProof(size_t i,string k,string result,string tail) {
        auto c=clocks[i];
        auto proof=guardedStep(i,k,result,tail);
        if(!c.reversal) return proof;
        auto eq=c.reversal.equality(c);
        auto d=live[i]?c.draw(result):result;
        if(c.reversal.ordered) {
            if(c.guard) eq=text("(WalkReverse.guarded (fun p : Program ",c.ty,
                " => p.run) (fun d => ⟨d⟩) (fun _ => rfl) (decide (",c.guard.expand.term,
                " ≠ 0)) (some (.dirac ",c.fallback,")) ",eq,")");
            return text("(WalkReverse.orderedTransfer (fun p : Program ",c.ty," => p.run) ",
                k," ",d," ",eq," (fun _ => rfl) ",proof,")");
        }
        if(c.guard) eq=text("(congrArg (fun p : Program ",c.ty," => (⟨if decide (",
            c.guard.expand.term," ≠ 0) then p.run else some (.dirac ",c.fallback,
            ")⟩ : Program ",c.ty,")) ",eq,")");
        return text("(WalkReverse.transfer (fun p : Program ",c.ty," => p.run) ",
            k," ",d," ",eq," ",proof,")");
    }

    private string guardedStep(size_t i,string k,string result,string tail) {
        auto c=clocks[i];
        if(!c.guard) return stepBody(i,k,result,tail);
        auto gate=c.guard.expand.term;
        string eq;
        auto mask=c.mask(gate,eq);
        auto body=stepBody(i,text("(fun t : ",c.ty," => ",k," (",mask," t))"),result,tail);
        auto law=live[i]?c.draw(result):result;
        if(c.coin) return text("(WalkGate.liftBit ",gate," ",c.checked," ",k," ",law," ",body,")");
        return text("(WalkGate.lift (decide (",gate," ≠ 0)) ",c.fallback," _ ",k," ",law,
            " ",mask," ",eq," ",c.dropProof," ",body,")");
    }

    private string stepBody(size_t i,string k,string result,string tail) {
        auto c=clocks[i];
        if(c.binomial) {
            auto bind="(fun " ~ c.trial.hits.name ~ " : ℕ => ";
            auto main=text("(WalkBinomialPrimitive.compose ",c.limit.expand.term," ",c.visits.term,
                " ",c.visitsEq," ",c.param," (valid ",c.checked,") ",k," ",bind,result,") ",bind,tail,"))");
            if(!live[i]) main=text("(Same.trans ",main," (WalkTrials.trials_const ",c.visits.term,
                " ",c.param," ",result,"))");
            return main;
        }
        if(c.limit && !c.trial) {
            auto args=c.countArgs ~ " " ~ c.path;
            if(c.count.kind==K.bound)
                return text("(WalkCount.specialize ",args," ",k," ",result," (fun ",
                    c.count.name," h",c.count.name," => ",tail,"))");
            return text("(WalkCount.lift ",args," ",k," ",result," ",tail,")");
        }
        auto bound=c.limit && c.count.kind==K.bound;
        auto finite=c.limit?text(c.countArgs," ",c.visits.term," ",c.visitsEq," ",c.sampledBody," "):"";
        auto lift=bound?text(c.count.name," h",c.count.name," "):"";
        auto h="(fun " ~ c.index.name ~ " => " ~ tail ~ ")";
        auto g=text("(fun ",c.index.name," : ",c.domain," => ",result,")");
        if(c.tree) {
            auto head=c.tree.binder(c);
            auto lets=c.tree.unpack("keys" ~ c.binder);
            if(c.limit) {
                head=text("(fun (keys",c.binder," : VisitTree.Keys ",c.tree.term,") => ",lets);
                return text("(",c.tree.bindings,bound?"WalkBinomial.treeSpecialize ":"WalkBinomial.tree ",
                    finite,c.path," (fun _ _ => rfl) ",k," ",head,result,") (fun ",lift,"keys",c.binder,
                    " rest",c.binder," => ",lets,tail,"))");
            }
            return text("(",c.tree.bindings,"VisitTree.lift ",c.path," ",k," ",head," => ",
                lets,result,") ",head," rest",c.binder," => ",lets,tail,"))");
        }
        if(c.batch) {
            auto n=c.limit?c.visits.term:c.index.name;
            string all=result, visible=result, shrink="(Same.refl " ~ result ~ ")";
            foreach_reverse(t;c.trials) {
                auto bind="(fun " ~ t.hits.name ~ " : ℕ => ";
                shrink=text(t.live?"(WalkTrials.trials_congr ":"(BatchPath.drop ",n," ",t.rate,
                    " ",bind,all,") ",t.live?bind ~ visible ~ ")":visible," ",bind,shrink,"))");
                all=t.series(n,all);
                if(t.live) visible=t.series(n,visible);
            }
            if(c.limit) {
                auto code=c.encoded?c.encoding.code:"(Fuse.Codes.id " ~ c.rates ~ ")";
                return text(bound?"(WalkBinomial.specialize ":"(WalkBinomial.lift ",
                    finite,c.rates," _ ",code," ",guardPlan(c.sourceDraws)," ",c.path,
                    " (fun _ _ => rfl) ",k," (fun keys",c.binder," => ",c.unpack(false),
                    result,") ",visible," (fun ",lift,"keys",c.binder," rest",c.binder," => ",
                    c.unpack(false),tail,") ",shrink,")");
            }
            auto head=text("(fun ",n," (keys",c.binder," : Batch.Counts ",c.rates,")");
            string prefix;
            if(c.encoded || c.masked) {
                auto code=c.encoded?c.encoding.code:"(Fuse.Codes.id " ~ c.rates ~ ")";
                prefix=text(c.masked?"(Mask.lift ":"(Fuse.lift ",c.param," ",c.rates(0,true)," ",c.rates,
                    " (valid ",c.checked,") ",c.validRates(true)," ",c.validRates," _ ",code);
                if(c.masked) prefix~=" " ~ guardPlan(c.sourceDraws);
            } else prefix=text("(BatchPath.lift ",c.param," ",c.rates," (valid ",c.checked,") ",c.validRates);
            auto main=text(prefix," ",c.path," ",k," ",head," => ",c.unpack(false),result,") ",
                "(fun ",n," => ",visible,") ",head," rest",c.binder," => ",c.unpack(false),tail,
                ") (fun ",n," => ",shrink,"))");
            if(!live[i]) main=text("(Same.trans ",main," (draw_const ",c.param,
                " (valid ",c.checked,") ",result,"))");
            return main;
        }
        if(c.trial) {
            auto t=c.trial;
            auto main=text("(TrialPath.lift ",c.jointArgs," ",c.path," ",k,
                " (fun ",c.index.name," ",t.hits.name," : ℕ => ",result,") ",
                "(fun ",c.index.name," ",t.hits.name," rest",c.binder," => ",tail,"))");
            if(!c.trackHits) main=text("(TrialPath.hide ",c.param," ",t.rate," _ ",g," ",main,")");
            if(!live[i]) main=text("(Same.trans ",main," (draw_const ",c.param,
                " (valid ",c.checked,") ",result,"))");
            return main;
        }
        if(c.coin) return text(live[i]?"(WalkChoice.lift ":"(WalkChoice.discard ",
            c.checked," ",k," ",live[i]?g:result," ",h,")");
        if(c.primitive) {
            auto ok="(valid " ~ c.checked ~ ")";
            auto main=text("(GeometricPrimitive.compose ",c.param," ",ok," _ rfl ",k," ",g," ",h,")");
            if(!live[i]) main=text("(Same.trans ",main," (draw_const ",c.param," ",ok," ",result,"))");
            return main;
        }
        return text(live[i]?"(GeometricScope.lift ":"(GeometricScope.discard ",c.checked," ",c.path,
            " ",k," ",live[i]?g:result," ",h,")");
    }
}
