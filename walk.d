// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.walk;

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

private string pair(string[] parts, string op=",") {
    if(!parts.length) return "()";
    string s=parts[$-1];
    foreach_reverse(p;parts[0..$-1]) s="(" ~ p ~ op ~ s ~ ")";
    return s;
}

private string projection(string name,size_t i,size_t n) {
    foreach(_;0..i) name~=".2";
    if(i+1<n) name~=".1";
    return name;
}

// A polynomial expression with both local (current state) and captured
// (earlier state) references. Substitution for a captured state preserves
// sharing through the same summation index at all its occurrences.
final class Form {
    enum Kind { literal, parameter, index, bit, opposite, misses, select, current, captured, hidden, add, mul, moment, choose }
    Kind kind;
    string name, pretty;
    Rational number;
    Form l, r, value, control;
    enum budget=4096;
    size_t cost=1;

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

    static Form chooseTwo(Form i) {
        auto t=new Form;
        t.kind=Kind.choose;
        t.l=i;
        return t;
    }

    static Form select(Form test,Form yes,Form no) {
        auto t=binary(Kind.select,yes,no);
        t.control=test;
        return t;
    }

    Form plus(Form b) { return binary(Kind.add,this,b); }
    Form times(Form b) { return binary(Kind.mul,this,b); }

    Form expand() {
        if(kind==Kind.captured) return value;
        if(!r) return this;
        if(kind==Kind.select) return select(control.expand,l.expand,r.expand);
        return binary(kind,l.expand,r.expand);
    }

    bool visible() {
        return kind!=Kind.hidden && (!r || (l.visible && r.visible));
    }

    bool local() {
        return kind==Kind.current || r && (l.local || r.local);
    }
    bool uses(Form index) {
        return this is index || control && control.uses(index) || l && (l.uses(index) || r && r.uses(index));
    }

    string term() {
        if(kind==Kind.select)
            return text("(TrialPath.select ",control.term," ",l.term," ",r.term,")");
        if(kind==Kind.misses) return "((" ~ control.term ~ " - " ~ l.term ~ ") : ℕ)";
        if(kind==Kind.opposite) return "((!" ~ l.name ~ ").toNat)";
        if(kind==Kind.bit) return "(" ~ name ~ ".toNat)";
        if(kind==Kind.choose) return "(Nat.choose " ~ l.term ~ " 2)";
        if(l) return "(" ~ l.term ~ (kind==Kind.add?" + ":" * ") ~ r.term ~ ")";
        return kind==Kind.literal ? text("(",number," : ℕ)") : name;
    }

    string asReal() {
        if(r) return "(" ~ l.asReal ~ (kind==Kind.add?" + ":" * ") ~ r.asReal ~ ")";
        return kind==Kind.moment ? name : "(" ~ term ~ " : ℝ)";
    }

    string castProof() {
        if(!r) return "(Eq.refl " ~ asReal ~ ")";
        return (kind==Kind.add?"(castSum ":"(castProduct ") ~ l.castProof ~ " " ~ r.castProof ~ ")";
    }

    string show(int parent=0) {
        if(kind==Kind.opposite) return "(1-" ~ l.show ~ ")";
        if(kind==Kind.misses) return "(" ~ control.show ~ "-" ~ l.show ~ ")";
        if(kind==Kind.choose) return text("choose(",l.show,",2)");
        if(!l) return kind==Kind.literal ? number.toString : pretty;
        int prec=kind==Kind.add?1:2;
        auto s=l.show(prec) ~ (kind==Kind.add?"+":"·") ~ r.show(prec);
        return prec<parent?"(" ~ s ~ ")":s;
    }

    // Reduce identities with a witness. Deciding whether a draw is live
    // happens *after* this pass, so multiplying a read by zero can erase it.
    Form reduce(out string proof) {
        if(!r) {
            proof="(Eq.refl " ~ term ~ ")";
            return this;
        }
        string x,y;
        auto a=l.reduce(x), b=r.reduce(y);
        if(kind==Kind.select) {
            if(control.kind!=Kind.bit) throw new OutsideWalk;
            auto no=symbol(Kind.opposite,null);
            no.l=control;
            string clean;
            auto result=control.times(a).plus(no.times(b)).reduce(clean);
            proof=text("(Eq.trans (TrialPath.gates ",control.name," ",x," ",y,") ",clean,")");
            return result;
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
        return binary(kind,a,b);
    }

    Form replaceSlots(Form[] slots,Form[] values) {
        if(kind==Kind.current) {
            foreach(j,s;slots) if(s is this && values[j]) return values[j];
            throw new OutsideWalk;
        }
        if(!r) return this;
        if(kind==Kind.select)
            return select(control,l.replaceSlots(slots,values),r.replaceSlots(slots,values));
        return binary(kind,l.replaceSlots(slots,values),r.replaceSlots(slots,values));
    }

    // Separate the old value from the increment. Other registers can
    // still occur in that increment. Prove each reassociation locally.
    Form drift(Form slot,out string proof) {
        if(this is slot) {
            proof="Drift.here";
            return lit("0");
        }
        if(kind==Kind.select) {
            string x,y;
            auto a=l.drift(slot,x), b=r.drift(slot,y);
            auto test=control.expand;
            proof=text("(TrialPath.driftIf ",test.term," ",x," ",y,")");
            return select(test,a,b);
        }
        if(kind!=Kind.add || l.uses(slot)==r.uses(slot)) throw new OutsideWalk;
        auto left=l.uses(slot);
        auto prev=left?l:r, increment=(left?r:l).expand;
        if(prev is slot) {
            proof=text(left?"(plusRight ":"(plusLeft ",increment.term,")");
            return increment;
        }
        string h;
        auto d=prev.drift(slot,h);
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
        if(f is bit) return Slope(zero,Form.lit("1"),zero,"TrialPath.Slope.bit");
        if(!f.r) throw new OutsideWalk;
        auto x=linear(f.l), y=linear(f.r);
        if(f.kind==K.select) {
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

    string weight(string n) {
        auto j=hits.pretty;
        auto scale=text("[",j,"≤",n,"]·choose(",n,",",j,")·");
        if(p+p==Rational(1)) return scale ~ "(1/2)^" ~ n;
        return text(scale,"(",p,")^",j,"·(",Rational(1)-p,")^(",n,"-",j,")");
    }

    string series(string n,string g) {
        return text("(WalkTrials.trials ",n," ",rate," (fun ",hits.name," => ",g,"))");
    }

    string display(string n,string semantic,string point,ref string proof) {
        auto binder="(fun " ~ hits.name ~ " : ℕ => ";
        bool fair=p+p==Rational(1);
        auto w=text("(Nat.choose ",n," ",hits.name," : ℝ) * ",
            fair?"(1/2 : ℝ)^" ~ n:text("(ratio ",p.numerator," ",p.denominator,")^",hits.name,
                " * (ratio ",p.denominator-p.numerator," ",p.denominator,")^(",n,"-",hits.name,")"));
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
    Form index;
    string binder;
    Form[] input, slots, next, returned;
    enum Source { loop, geometric, coin }
    Source sourceKind;
    Trial trial;
    string jointArgs() {
        return args ~ " " ~ trial.args ~ " (of_decide_eq_true rfl) (of_decide_eq_true rfl)";
    }
    bool trackHits() { return trial && trial.live; }
    bool primitive() { return sourceKind==Source.geometric; }
    bool coin() { return sourceKind==Source.coin; }
    string domain() { return coin?"Bool":"ℕ"; }
    string path;

    this(size_t pos,Rational q,Form[] initial,Source kind=Source.loop) {
        if(q<=Rational(0) || q>=Rational(1)) throw new OutsideWalk;
        this.q=q;
        sourceKind=kind;
        index=Form.symbol(coin?K.bit:K.index,text("time",pos));
        binder=text("st",pos);
        input=initial;
        if(primitive || coin) return;
        foreach(j;0..input.length)
            slots~=Form.symbol(K.current,projection(binder,j,input.length));
    }

    // Witness that an increment is affine in this loop's clock. The
    // environment is the full state, so the declaration and assignment
    // order of independent registers is immaterial.
    private struct Ramp {
        Form base, slope;
        string proof;
    }
    private Ramp ramp(Form f,Form[] difference) {
        if(!f.local) return Ramp(f,Form.lit("0"),"(Ramp.fixed " ~ f.term ~ ")");
        if(f.kind==K.current) {
            foreach(j,v;slots) if(v is f && difference[j] && !difference[j].local &&
                    (!trial || !difference[j].uses(trial.bit))) {
                auto a=input[j].expand, b=difference[j];
                return Ramp(a,b,text("(Ramp.line ",a.term," ",b.term,")"));
            }
        }
        if(f.kind==K.add) {
            auto a=ramp(f.l,difference), b=ramp(f.r,difference);
            return Ramp(a.base.plus(b.base),a.slope.plus(b.slope),
                text("(Ramp.add ",a.proof," ",b.proof,")"));
        }
        if(f.kind==K.mul && f.l.local!=f.r.local) {
            auto a=ramp(f.l.local?f.l:f.r,difference);
            if(f.l.local) return Ramp(a.base.times(f.r),a.slope.times(f.r),
                text("(Ramp.right ",a.proof," ",f.r.term,")"));
            return Ramp(f.l.times(a.base),f.l.times(a.slope),
                text("(Ramp.left ",f.l.term," ",a.proof,")"));
        }
        throw new OutsideWalk;
    }

    // A visit-dependent increment and a fresh choice can share a
    // transition. A product between the time and the fresh bit would
    // depend on the order of the draws, so leave it unsolved.
    private struct Linear {
        Form base, slope, yes, no;
        string proof;
    }

    private Linear decompose(Form f,Form[] difference) {
        auto zero=Form.lit("0");
        if(!f.uses(trial.bit)) {
            auto r=ramp(f,difference);
            return Linear(r.base,r.slope,zero,zero,"(TrialPath.Linear.ramp " ~ r.proof ~ ")");
        }
        if(!f.local) {
            auto a=trial.linear(f);
            return Linear(a.base,zero,a.extra,a.other,"(TrialPath.Linear.coin " ~ a.proof ~ ")");
        }
        if(f.kind==K.add) {
            auto a=decompose(f.l,difference), b=decompose(f.r,difference);
            return Linear(a.base.plus(b.base),a.slope.plus(b.slope),a.yes.plus(b.yes),a.no.plus(b.no),
                text("(TrialPath.Linear.add ",a.proof," ",b.proof,")"));
        }
        if(f.kind==K.mul) {
            auto fixed=f.l.local?f.r:f.l;
            if(fixed.local || fixed.uses(trial.bit)) throw new OutsideWalk;
            auto a=decompose(f.l.local?f.l:f.r,difference);
            if(f.l.local)
                return Linear(a.base.times(fixed),a.slope.times(fixed),a.yes.times(fixed),a.no.times(fixed),
                    text("(TrialPath.Linear.right ",a.proof," ",fixed.term,")"));
            return Linear(fixed.times(a.base),fixed.times(a.slope),fixed.times(a.yes),fixed.times(a.no),
                text("(TrialPath.Linear.left ",fixed.term," ",a.proof,")"));
        }
        throw new OutsideWalk;
    }

    // For interacting registers prove the joint step, rather than
    // multiplying marginal proofs. Unsolved components are projected out.
    private string joint(Form[] difference, Ramp[] ramps, Linear[] mixed, size_t n) {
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
            step~=next[j].expand.replaceSlots(slots,coordinates).term;
            auto d=difference[j];
            auto coeff=ramps[j];
            string advance, h;
            if(trial && mixed[j].proof) {
                auto a=mixed[j];
                zero~=text("(TrialPath.start ",seed," ",a.base.term," ",a.slope.term," ",
                    a.yes.term," ",a.no.term,")");
                advance=text("(TrialPath.advance ",seed," ",a.proof," ",trial.bit.name," ",
                    index.name," ",trial.hits.name," reachable)");
            } else if(d.local) {
                zero~=text("(rampInit ",seed," ",coeff.base.term," ",coeff.slope.term,")");
                advance=text("(rampNext ",seed," ",coeff.proof," ",index.name,")");
            } else {
                zero~=text("(lineInit ",seed," ",d.term,")");
                advance=text("(lineNext ",seed," ",d.term," ",index.name,")");
            }
            values[j]=slots[j];
            next[j].replaceSlots(slots,values).drift(slots[j],h);
            values[j]=v.value;
            succ~=text("(Eq.trans (",h," ",v.value.term,") ",advance,")");
        }
        string combine(string[] eqs) {
            auto p=eqs[$-1];
            foreach_reverse(e;eqs[0..$-1]) p=text("(GeometricScope.parallel ",e," ",p,")");
            return p;
        }
        if(trial) return text("(TrialPath.trajectory (fun ",trial.bit.name," (kept : ",
            pair(types," × "),") => ",pair(step),") ",pair(initial)," (fun ",index.name," ",
            trial.hits.name," => ",pair(solved),") ",combine(zero)," (fun ",trial.bit.name," ",
            index.name," ",trial.hits.name," reachable => ",combine(succ),"))");
        return text("(trajectory (fun kept : ",pair(types," × ")," => ",pair(step),") ",
            pair(initial)," (fun ",index.name," => ",pair(solved),") ",combine(zero),
            " (fun ",index.name," => ",combine(succ),"))");
    }

    void solve(Form[] step) {
        if(primitive || coin) {
            auto r=Form.symbol(K.captured,coin?"(" ~ binder ~ ".toNat)":binder);
            r.value=index;
            returned=[r];
            return;
        }
        if(step.length!=input.length) throw new OutsideWalk;
        next=step;
        auto mixed=trial?new Linear[input.length]:null;
        auto difference=new Form[input.length];
        auto ramps=new Ramp[input.length];
        bool dependent;
        string[] proofs, selected;
        foreach(j,x;input) {
            auto v=Form.symbol(K.captured,slots[j].name);
            returned~=v;
            // Failure to solve one register must not prevent projecting
            // another. Keep its exact orbit until the readout is known.
            Form d;
            string h;
            try d=next[j].drift(slots[j],h);
            catch(OutsideWalk) continue;
            difference[j]=d;
            if(d.local || trial && d.uses(trial.bit)) continue;
            auto seed=x.expand;
            v.value=seed.plus(index.times(d));

            proofs~=text("(GeometricScope.Path.add ",h," ",seed.term,")");
        }
        foreach(j,d;difference) {
            if(!d) continue;
            if(trial && d.uses(trial.bit)) {
                try mixed[j]=decompose(d,difference);
                catch(OutsideWalk) continue;
                auto a=mixed[j];
                returned[j].value=input[j].expand.plus(index.times(a.base))
                    .plus(Form.chooseTwo(index).times(a.slope))
                    .plus(trial.hits.times(a.yes)).plus(trial.misses.times(a.no));
            } else if(d.local) {
                try ramps[j]=ramp(d,difference);
                catch(OutsideWalk) continue;
                auto c=ramps[j];
                returned[j].value=input[j].expand.plus(index.times(c.base))
                    .plus(Form.chooseTwo(index).times(c.slope));
                dependent=true;
            }
            selected~=slots[j].name;
        }
        if(trial && !selected.length) path="TrialPath.empty";
        else if(trial || dependent) path=joint(difference,ramps,mixed,selected.length);
        else {
            path=proofs.length?proofs[$-1]:"GeometricScope.Path.unit";
            if(proofs.length) foreach_reverse(h;proofs[0..$-1])
                path="(GeometricScope.Path.pair " ~ h ~ " " ~ path ~ ")";
        }
        if(!trial && selected.length==input.length) return;

        string[] raw, initial, put;
        foreach(v;next) raw~=v.expand.term;
        foreach(v;input) initial~=v.expand.term;
        auto transition=trial?text("(fun ",trial.bit.name," (",binder," : ",ty,") => ",pair(raw),")"):
            text("(fun ",binder," : ",ty," => ",pair(raw),")");
        // A discarded deterministic state has a unique orbit. For a
        // trial loop the exit proof instead quantifies over every
        // possible hidden state. No solution for it is required.
        auto orbit=trial?"rest" ~ binder:
            text("(GeometricScope.orbit ",transition," ",pair(initial)," ",index.name,")");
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
        if(trial) path~=" (fun _ _ => rfl) (fun _ => rfl)";
        else path="(GeometricScope.Path.extend " ~ path ~ " (fun _ => rfl) (fun _ => rfl))";
    }

    string ty() {
        if(primitive || coin) return domain;
        if(!input.length) return "Unit";
        string[] types;
        foreach(_;input) types~="ℕ";
        return pair(types," × ");
    }

    string state() {
        if(coin) return index.name;
        string[] parts;
        foreach(v;returned) parts~=v.value.term;
        return pair(parts);
    }

    string args() { return text(q.numerator," ",q.denominator-q.numerator); }
    string param() { return "(rate " ~ args ~ ")"; }
    string checked() { return args ~ " (of_decide_eq_true rfl)"; }
    string draw(string g) {
        if(trackHits) g=trial.series(index.name,g);
        auto mix=coin?"WalkChoice.mix " ~ args:"GeometricBind.draw " ~ param;
        return text("(",mix," (fun ",index.name," => ",g,"))");
    }
    // Integrating a continuation which is constant in this coordinate
    // only needs unit mass, independently of the source of the draw.
    string fixed(string body,string test,string z,string h) {
        if(trackHits) {
            h=text("(WalkTrials.fixed ",index.name," ",trial.rate," (fun ",trial.hits.name,
                " => ",body,") ",test," ",z," (fun ",trial.hits.name," => ",h,"))");
            body=trial.series(index.name,body);
        }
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

    string source() {
        if(coin) return text("(PSI.flip ",param," (admissible ",checked,"))");
        if(primitive) return "(successes (PSI.geometric (some (1 - (" ~ param ~ " : ℝ)))))";
        string[] initial,step;
        foreach(v;input) initial~=v.term;
        foreach(v;next) step~=v.term;
        auto resume="again " ~ pair(step);
        if(trial) resume=text("sample (PSI.flip ",trial.rate," (admissible ",trial.args,
            " (of_decide_eq_true rfl))) (fun ",trial.bit.name," => ",resume,")");
        return text("(whileLoop (fun _ : ",ty," => PSI.flip ",param," (admissible ",checked,
            ")) (fun ",binder," again => ",resume,") ",pair(initial),
            " (fun finalState => ret (some finalState)))");
    }
}

struct Plan {
    Clock[] clocks;
    bool[] live;

    void schedule(Form[] values,string[] occupied) {
        live=new bool[clocks.length];
        size_t ordinal;
        string fresh() {
            string name;
            do {
                name=ordinal<3?["i","j","k"][ordinal]:text("i",ordinal);
                ++ordinal;
            } while(occupied.canFind(name));
            return name;
        }
        foreach(i,c;clocks) {
            foreach(v;values) {
                if(v.uses(c.index)) live[i]=true;
                if(c.trial && v.uses(c.trial.hits)) c.trial.live=true;
            }
            // The conditional count uses its parent even when no field
            // mentions the number of iterations directly.
            if(c.trackHits) live[i]=true;
            if(!live[i]) continue;
            c.index.pretty=fresh();
            if(c.trackHits) c.trial.hits.pretty=fresh();
        }
    }

    string law(string point) {
        void wrap(string name,string w) {
            point=text("∑(",name,":ℕ). ",w,"·",point.startsWith("∑")?"(" ~ point ~ ")":point);
        }
        foreach_reverse(i,c;clocks) if(live[i]) {
            if(c.trackHits) wrap(c.trial.hits.pretty,c.trial.weight(c.index.pretty));
            wrap(c.index.pretty,c.weight);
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
            if(c.trackHits) {
                point=c.trial.display(c.index.name,semantic,point,proof);
                inner=c.trial.series(c.index.name,semantic);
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
            if(c.trackHits) proof=text("(WalkTrials.unit ",c.index.name," ",c.trial.rate,
                " _ (fun ",c.trial.hits.name," => ",proof,"))");
            proof=text(c.coin?"(WalkChoice.unit ":"(GeometricScope.unit ",c.checked," _ (fun ",c.index.name," => ",proof,"))");
        }
        return proof;
    }

    string stepProof(size_t i,string k,string result,string tail) {
        auto c=clocks[i];
        auto h="(fun " ~ c.index.name ~ " => " ~ tail ~ ")";
        auto g=text("(fun ",c.index.name," : ",c.domain," => ",result,")");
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
