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
    enum Kind { literal, parameter, index, current, captured, hidden, add, mul, moment, choose }
    Kind kind;
    string name, pretty;
    Rational number;
    Form l, r, value;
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

    Form plus(Form b) { return binary(Kind.add,this,b); }
    Form times(Form b) { return binary(Kind.mul,this,b); }

    Form expand() {
        if(kind==Kind.captured) return value;
        if(!r) return this;
        return binary(kind,l.expand,r.expand);
    }

    bool visible() {
        return kind!=Kind.hidden && (!r || (l.visible && r.visible));
    }

    bool local() {
        return kind==Kind.current || r && (l.local || r.local);
    }
    bool uses(Form index) {
        return this is index || l && (l.uses(index) || r && r.uses(index));
    }

    string term() {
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
        return binary(kind,l.replaceSlots(slots,values),r.replaceSlots(slots,values));
    }

    // Separate the old value from the increment. Other registers can
    // still occur in that increment. Prove each reassociation locally.
    Form drift(Form slot,out string proof) {
        if(this is slot) {
            proof="Drift.here";
            return lit("0");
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

// A single independent time coordinate. A primitive geometric variate
// and an iterated guard enter the same downstream algebra.
final class Clock {
    Rational q;
    Form index;
    string binder;
    Form[] input, slots, next, returned;
    bool primitive;
    string path;

    this(size_t pos,Rational q,Form[] initial,bool primitive=false) {
        if(q<=Rational(0) || q>=Rational(1)) throw new OutsideWalk;
        this.q=q;
        this.primitive=primitive;
        index=Form.symbol(K.index,text("time",pos));
        binder=text("st",pos);
        input=initial;
        if(primitive) return;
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
            foreach(j,v;slots) if(v is f && difference[j] && !difference[j].local) {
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

    // For interacting registers prove the joint step, rather than
    // multiplying marginal proofs. Unsolved components are projected out.
    private string joint(Form[] difference, Ramp[] ramps, size_t n) {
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
            if(d.local) {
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
        return text("(trajectory (fun kept : ",pair(types," × ")," => ",pair(step),") ",
            pair(initial)," (fun ",index.name," => ",pair(solved),") ",combine(zero),
            " (fun ",index.name," => ",combine(succ),"))");
    }

    void solve(Form[] step) {
        if(primitive) {
            auto r=Form.symbol(K.captured,binder);
            r.value=index;
            returned=[r];
            return;
        }
        if(step.length!=input.length) throw new OutsideWalk;
        next=step;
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
            if(d.local) continue;
            auto seed=x.expand;
            v.value=seed.plus(index.times(d));

            proofs~=text("(GeometricScope.Path.add ",h," ",seed.term,")");
        }
        foreach(j,d;difference) {
            if(!d) continue;
            if(d.local) {
                try ramps[j]=ramp(d,difference);
                catch(OutsideWalk) continue;
                auto c=ramps[j];
                returned[j].value=input[j].expand.plus(index.times(c.base))
                    .plus(Form.chooseTwo(index).times(c.slope));
                dependent=true;
            }
            selected~=slots[j].name;
        }
        if(dependent) path=joint(difference,ramps,selected.length);
        else {
            path=proofs.length?proofs[$-1]:"GeometricScope.Path.unit";
            if(proofs.length) foreach_reverse(h;proofs[0..$-1])
                path="(GeometricScope.Path.pair " ~ h ~ " " ~ path ~ ")";
        }
        if(selected.length==input.length) return;

        string[] raw, initial, put;
        foreach(v;next) raw~=v.expand.term;
        foreach(v;input) initial~=v.expand.term;
        auto transition=text("(fun ",binder," : ",ty," => ",pair(raw),")");
        auto orbit=text("(GeometricScope.orbit ",transition," ",pair(initial)," ",index.name,")");
        size_t k;
        foreach(j,v;returned) {
            if(v.value) put~=projection("kept",k++,selected.length);
            else {
                put~=slots[j].name;
                v.value=Form.symbol(K.hidden,projection(orbit,j,input.length));
            }
        }
        path=text("(GeometricScope.Path.extend ",transition," ",pair(initial),
            " (fun ",binder," => ",pair(selected),") (fun kept ",binder," => ",pair(put),") ",
            path," (fun _ => rfl) (fun _ => rfl))");
    }

    string ty() {
        if(primitive) return "ℕ";
        if(!input.length) return "Unit";
        string[] types;
        foreach(_;input) types~="ℕ";
        return pair(types," × ");
    }

    string state() {
        string[] parts;
        foreach(v;returned) parts~=v.value.term;
        return pair(parts);
    }

    string args() { return text(q.numerator," ",q.denominator-q.numerator); }
    string param() { return "(rate " ~ args ~ ")"; }
    string checked() { return args ~ " (of_decide_eq_true rfl)"; }
    string draw(string g) { return text("(GeometricBind.draw ",param," (fun ",index.name," => ",g,"))"); }
    string weight() {
        auto v=index.pretty;
        if((q+q)==Rational(1)) return text("(1/2)^(",v,"+1)");
        return text(Rational(1)-q,"·(",q,")^",v);
    }

    string source() {
        if(primitive) return "(successes (PSI.geometric (some (1 - (" ~ param ~ " : ℝ)))))";
        string[] initial,step;
        foreach(v;input) initial~=v.term;
        foreach(v;next) step~=v.term;
        return text("(whileLoop (fun _ : ",ty," => PSI.flip ",param," (admissible ",checked,
            ")) (fun ",binder," again => again ",pair(step),") ",pair(initial),
            " (fun finalState => ret (some finalState)))");
    }
}

struct Plan {
    Clock[] clocks;
    bool[] live;

    void schedule(Form[] values,string[] occupied) {
        live=new bool[clocks.length];
        size_t ordinal;
        foreach(i,c;clocks) {
            foreach(v;values) if(v.uses(c.index)) live[i]=true;
            if(!live[i]) continue;
            string name;
            do {
                name=ordinal<3?["i","j","k"][ordinal]:text("i",ordinal);
                ++ordinal;
            } while(occupied.canFind(name));
            c.index.pretty=name;
        }
    }

    string law(string point) {
        foreach_reverse(i,c;clocks) if(live[i])
            point=text("∑(",c.index.pretty,":ℕ). ",c.weight,"·",
                point.startsWith("∑")?"(" ~ point ~ ")":point);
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
            auto binder="(fun " ~ c.index.name ~ " : ℕ => ";
            auto half=c.q+c.q==Rational(1);
            auto w=half?"(1/2 : ℝ)^(" ~ c.index.name ~ "+1)":
                text("(ratio ",c.q.denominator-c.q.numerator," ",c.q.denominator,") * (ratio ",
                    c.q.numerator," ",c.q.denominator,")^",c.index.name);
            auto lemma=half?"GeometricScope.half":"GeometricScope.coefficients " ~ c.checked;
            proof=text("(",lemma," ",binder,semantic,") ",binder,point,") ",binder,proof,"))");
            point=text("(GeometricScope.series ",binder,w,") ",binder,point,"))");
            semantic=c.draw(semantic);
        }
        return point;
    }

    string mass() {
        string proof="rfl";
        foreach_reverse(j,c;clocks) if(live[j])
            proof=text("(GeometricScope.unit ",c.checked," _ (fun ",c.index.name," => ",proof,"))");
        return proof;
    }

    string stepProof(size_t i,string k,string result,string tail) {
        auto c=clocks[i];
        auto h="(fun " ~ c.index.name ~ " => " ~ tail ~ ")";
        auto g=text("(fun ",c.index.name," : ℕ => ",result,")");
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
