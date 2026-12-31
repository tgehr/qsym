// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.walkfuse;

import qsym.walk : Clock, Form, K, OutsideWalk, Trial;
import qsym.number : Rational;
import std.array : join;
import std.conv : text;
import std.algorithm : canFind;

// Each independent block is recoded once per visit. Source samples
// remain untouched in the program and in the full state transition.
struct Encoding {
    Trial[] original, draws;
    Form[] step;
    string code, map;
}

private string rates(Trial[] ts) {
    string[] terms;
    foreach(t;ts) terms~=t.rate;
    return "[" ~ terms.join(",") ~ "]";
}

private string pair(string[] terms) {
    auto v="()";
    foreach_reverse(s;terms) v=text("(",s,",",v,")");
    return v;
}

// A component contains the source draws that interact in an increment.
// We partition the *vector* of effects, never one register at a time.
private final class Block {
    Trial[] inputs;
    Form[] parts;
    string[][] equations;
    bool[] tags;
    Trial bit;
    Form[] lo, hi;
    string flag;

    void include(Form f) {
        if(!parts.canFind(f)) parts~=f;
    }

    private Form assign(Form f,size_t row) {
        foreach(i,t;inputs) if(t.bit is f)
            return Form.lit((row>>(inputs.length-i-1))&1?"1":"0");
        if(!f.r) return f;
        auto a=assign(f.l,row), b=assign(f.r,row);
        return f.kind==K.select?Form.select(assign(f.control,row),a,b):Form.binary(f.kind,a,b);
    }

    private string predicate(size_t start,size_t n,string path) {
        if(n==1) return tags[start]?"true":"false";
        auto l=predicate(start,n/2,path~".2");
        auto r=predicate(start+n/2,n/2,path~".2");
        if(l==r) return l;
        if(l=="false" && r=="true") return path~".1";
        return text("(if ",path,".1 then ",r," else ",l,")");
    }

    void classify(Clock clock,size_t ordinal) {
        // Independent additions do not enter this exponential pass.
        // Bound the expansion by the expression budget, not a global
        // limit on the number of draws in the loop.
        size_t count=1;
        foreach(t;inputs) {
            if(count>Form.budget/2) throw new OutsideWalk;
            count*=2;
        }
        if(parts.length>Form.budget/count) throw new OutsideWalk;
        string low,high;
        auto probability=Rational(0);
        foreach(row;0..count) {
            Form[] v;
            string[] hs, terms;
            foreach(f;parts) {
                string h;
                auto x=assign(f,row).reduce(h);
                v~=x;
                hs~=h;
                terms~=x.term;
            }
            equations~=hs;
            auto key=terms.join(",");
            if(!lo) { lo=v; low=key; }
            if(key==low) { tags~=false; continue; }
            if(!hi) { hi=v; high=key; }
            if(key!=high) throw new OutsideWalk;
            tags~=true;
            auto mass=Rational(1);
            foreach(i,t;inputs)
                mass=mass*((row>>(inputs.length-i-1))&1?t.p:Rational(1)-t.p);
            probability=probability+mass;
        }
        if(!hi) return;
        // Prefer zero as the base so a one-sided effect uses hits.
        size_t cost(Form[] row) {
            size_t n;
            foreach(f;row) if(f.kind!=K.literal || !f.number.zero) n+=f.cost;
            return n;
        }
        if(cost(lo)>cost(hi)) {
            auto tmp=lo;lo=hi;hi=tmp;
            foreach(ref v;tags) v=!v;
            probability=Rational(1)-probability;
        }
        bit=new Trial(text(clock.binder,"_event",ordinal),probability,clock.index);
        flag=predicate(0,count,"bs");
    }

    // Check the original expression and its replacement at every
    // assignment, with no assumptions about external parameters.
    Form read(Form f,out string h) {
        size_t j;
        while(j<parts.length && parts[j] !is f) ++j;
        if(j==parts.length) throw new OutsideWalk;
        string rows(size_t offset,size_t n) {
            if(n==1) return equations[offset][j];
            return text("(And.intro ",rows(offset,n/2)," ",rows(offset+n/2,n/2),")");
        }
        string lets,path="bs";
        string[] args;
        foreach(t;inputs) {
            lets~=text("let ",t.bit.name," := ",path,".1; ");
            path~=".2";
            args~=t.bit.name;
        }
        auto x=lo[j];
        string rhs=x.term;
        if(bit && hi[j].term!=rhs) {
            x=x.kind==K.literal && x.number.zero && hi[j].kind==K.literal && hi[j].number.one?
                bit.bit:Form.select(bit.bit,hi[j],lo[j]);
            rhs=text("(let ",bit.bit.name," := ",flag,"; ",x.term,")");
        }
        h=text("(Fuse.agree ",rates(inputs)," (fun bs => ",lets,f.term,") ",
            "(fun bs => ",rhs,") ",rows(0,tags.length)," ",pair(args),")");
        return x;
    }
}

// Find connected components before enumerating anything. Addition
// and multiplication by an invariant preserve a decomposition. A
// sampled branch or a product with two random factors links the bits.
private struct Builder {
    Trial[] inputs;
    size_t[] parent;
    Block[] blocks;

    size_t find(size_t i) {
        while(parent[i]!=i) {
            parent[i]=parent[parent[i]];
            i=parent[i];
        }
        return i;
    }

    bool random(Form f) {
        foreach(t;inputs) if(f.uses(t.bit)) return true;
        return false;
    }

    void connect(Form f) {
        if(!f.r) return;
        if(f.kind==K.add || f.kind==K.select && !random(f.control) ||
                f.kind==K.mul && (!random(f.l) || !random(f.r))) {
            connect(f.l);
            connect(f.r);
            return;
        }
        size_t key=inputs.length;
        foreach(i,t;inputs) if(f.uses(t.bit)) {
            if(key==inputs.length) key=find(i);
            else parent[find(i)]=key;
        }
    }

    // Collect a maximal effect belonging to a single component. Keep
    // separate clock terms and constant coefficients outside the table.
    Block owner(Form f) {
        Block b;
        foreach(i,t;inputs) if(f.uses(t.bit)) {
            auto current=blocks[find(i)];
            if(b && b !is current) return null;
            b=current;
        }
        if(!b || b.inputs.length<2 || f.local) return null;
        if(f.kind==K.select && !random(f.control)) return null;
        if((f.kind==K.mul || f.kind==K.add) && (!random(f.l) || !random(f.r))) return null;
        return b;
    }

    // Both passes walk exactly the same partition. A singleton retains
    // the original bit. A selection whose control is recoded must be
    // covered as a whole by its block.
    Form visit(Form f,bool collect,out string h) {
        if(auto b=owner(f)) {
            if(!collect) return b.read(f,h);
            b.include(f);
            return f;
        }
        if(!f.r || !random(f)) {
            if(!collect) h="(Eq.refl " ~ f.term ~ ")";
            return f;
        }
        if(f.control) foreach(i,t;inputs)
            if(f.control.uses(t.bit) && blocks[find(i)].inputs.length>1) throw new OutsideWalk;
        string x,y;
        auto a=visit(f.l,collect,x), b=visit(f.r,collect,y);
        if(collect) return f;
        auto op=f.kind==K.select?"(TrialPath.select " ~ f.control.term ~ ")":
            f.kind==K.add?"Nat.add":"Nat.mul";
        h=text("(congrArg₂ ",op," ",x," ",y,")");
        return f.kind==K.select?Form.select(f.control,a,b):Form.binary(f.kind,a,b);
    }

    void partition(Form[] ds) {
        foreach(i,t;inputs) parent~=i;
        foreach(d;ds) if(d) connect(d);
        blocks=new Block[inputs.length];
        foreach(i,t;inputs) {
            auto k=find(i);
            if(!blocks[k]) blocks[k]=new Block;
            blocks[k].inputs~=t;
        }
    }

    // An isolated subexpression can itself be a sufficient statistic.
    // Prove such reductions bottom up before making a joint table. A
    // chain of independent Boolean operations needs only small tables.
    Block inner(Clock c,Form[] ds,size_t ordinal) {
        bool exposed(Form f,Form cut,Form bit) {
            if(f is cut) return false;
            if(f is bit) return true;
            return f.r && (f.control && exposed(f.control,cut,bit) ||
                exposed(f.l,cut,bit) || exposed(f.r,cut,bit));
        }
        Block candidate(Form f) {
            if(!f.r) return null;
            if(auto b=candidate(f.l)) return b;
            if(auto b=candidate(f.r)) return b;
            auto group=owner(f);
            if(!group || group.inputs.length<=2) return null;
            auto part=new Block;
            foreach(t;group.inputs) if(f.uses(t.bit)) part.inputs~=t;
            if(part.inputs.length<2 || part.inputs.length==group.inputs.length) return null;
            foreach(t;part.inputs) foreach(d;ds)
                if(d && exposed(d,f,t.bit)) return null;
            part.include(f);
            try part.classify(c,ordinal);
            catch(OutsideWalk) return null;
            return part.bit?part:null;
        }
        foreach(d;ds) if(d) if(auto b=candidate(d)) return b;
        return null;
    }

    // Replace every use of the same intermediate value. The equations
    // expose only original source bits and let-bound recodings.
    static string contract(Block part,Form[] ds,string[] proofs) {
        auto cut=part.parts[0];
        string eq;
        auto outValue=part.read(cut,eq);
        Form rewrite(Form f,out string h) {
            if(f is cut) { h=eq; return outValue; }
            if(!f.uses(cut)) {
                h=text("(Eq.refl ",f.term,")");
                return f;
            }
            if(!f.r || f.control && f.control.uses(cut)) throw new OutsideWalk;
            string x,y;
            auto a=rewrite(f.l,x), b=rewrite(f.r,y);
            auto op=f.kind==K.select?"(TrialPath.select " ~ f.control.term ~ ")":
                f.kind==K.add?"Nat.add":"Nat.mul";
            h=text("(congrArg₂ ",op," ",x," ",y,")");
            return f.kind==K.select?Form.select(f.control,a,b):Form.binary(f.kind,a,b);
        }
        foreach(j,ref d;ds) if(d && d.uses(cut)) {
            string h;
            d=rewrite(d,h);
            proofs[j]=proofs[j]?text("(Eq.trans ",proofs[j]," ",h,")"):h;
        }
        string[] names;
        foreach(t;part.inputs) names~=t.bit.name;
        return text("let ",part.bit.bit.name," := (fun bs : Batch.Bits ",rates(part.inputs),
            " => ",part.flag,") ",pair(names),"; ");
    }

    // Bring a block together by adjacent exchanges. Inputs belonging
    // to other blocks retain their original order.
    void encode(ref Encoding res,bool gatherOnly=false) {
        res.draws=inputs.dup;
        void compose(size_t pos,string h) {
            foreach_reverse(t;res.draws[0..pos])
                h=text("(Fuse.Codes.keep ",t.rate," ",h,")");
            res.code=res.code?text("(Fuse.Codes.trans ",res.code," ",h,")"):h;
        }
        if(gatherOnly) {
            bool[Trial] keep;
            foreach(b;blocks) foreach(t;b.inputs) keep[t]=true;
            // Integrate discarded source draws without adding any
            // state or tree depth to the projected count law.
            foreach_reverse(i;0..res.draws.length) if(res.draws[i] !in keep) {
                compose(i,text("(Fuse.Codes.drop ",res.draws[i].rate," ",rates(res.draws[i+1..$]),")"));
                res.draws=res.draws[0..i] ~ res.draws[i+1..$];
            }
        }
        size_t cursor;
        foreach(b;blocks) if(b && (gatherOnly || b.bit)) {
            size_t first;
            if(gatherOnly) {
                first=cursor;
                cursor+=b.inputs.length;
            } else while(res.draws[first] !is b.inputs[0]) ++first;
            string[] xs;
            foreach(j,t;b.inputs) {
                auto k=first+j;
                while(res.draws[k] !is t) ++k;
                while(k>first+j) {
                    auto a=res.draws[k-1];
                    compose(k-1,text("(Fuse.Codes.swap ",a.rate," ",t.rate," ",
                        rates(res.draws[k+1..$]),")"));
                    res.draws[k]=a;
                    res.draws[--k]=t;
                }
                xs~=text("(",t.p.numerator,",",t.p.denominator-t.p.numerator,")");
            }
            if(gatherOnly) continue;
            auto tail=res.draws[first+b.inputs.length..$];
            compose(first,text("(Fuse.Codes.pack [",xs.join(","),"] ",b.bit.args,
                " ",rates(tail)," (fun bs => ",b.flag,") rfl)"));
            res.draws=res.draws[0..first] ~ [b.bit] ~ tail;
        }
        if(!res.code) res.code=text("(Fuse.Codes.id ",rates(inputs),")");
    }
}

// Keep certified contractions of independent subexpressions even when
// the remaining joint effect needs more than one bit.
struct Prepared {
    Trial[] draws;
    Form[] deltas;
    string[] drift;
    string bindings, code;

    // Regroup interleaved components without packing their effects.
    // They will be counted independently at the same stopping time.
    Trial[][] groups() {
        auto b=Builder(draws);
        b.partition(deltas);
        // Put widely shared decisions first. For example with (ab,b),
        // conditioning on b makes a irrelevant on the entire miss arm.
        // Every reordering is certified by adjacent exchanges.
        size_t[Trial] uses;
        size_t frequency(Form d,Form bit) {
            if(d.kind==K.add) return frequency(d.l,bit)+frequency(d.r,bit);
            return d.uses(bit)?1:0;
        }
        foreach(t;draws) {
            uses[t]=0;
            foreach(d;deltas) if(d) uses[t]+=frequency(d,t.bit);
        }
        Block[] ordered;
        Trial[][] result;
        foreach(i,t;draws) {
            auto group=b.blocks[b.find(i)];
            if(group.inputs[0] !is t || !uses[t]) continue;
            ordered~=group;
            result~=group.inputs;
        }
        foreach(ts;result) foreach(i,t;ts) {
            auto j=i;
            while(j && uses[ts[j-1]]<uses[t]) {
                ts[j]=ts[j-1];
                --j;
            }
            ts[j]=t;
        }
        b.blocks=ordered;
        Encoding res;
        res.code=code;
        b.encode(res,true);
        code=res.code;
        return result;
    }
}

Encoding recode(Clock c,bool[] needed,out Prepared prepared) {
    Encoding res;
    res.original=c.trials;
    auto deltas=new Form[needed.length];
    auto drift=new string[needed.length];
    foreach(j,live;needed) if(live)
        deltas[j]=c.next[j].increment(c.slots[j],drift[j]);
    auto prior=new string[needed.length];
    string bindings;
    auto b=Builder(c.trials);
    size_t ordinal;
    while(true) {
        b.partition(deltas);
        auto part=b.inner(c,deltas,ordinal);
        if(!part) break;
        bindings~=Builder.contract(part,deltas,prior);
        b.blocks=[part];
        b.encode(res);
        b=Builder(res.draws);
        ++ordinal;
    }
    prepared=Prepared(b.inputs,deltas,drift.dup,bindings,res.code);
    foreach(j,h;prior) if(h)
        prepared.drift[j]=text("(BatchPath.replaceDrift ",drift[j]," ",h,")");
    foreach(d;deltas) if(d) {
        string dummy;
        b.visit(d,true,dummy);
    }
    bool any;
    foreach(i,group;b.blocks) if(group && group.parts.length) {
        any=true;
        group.classify(c,ordinal+i);
    }
    if(!any) throw new OutsideWalk;
    b.encode(res);
    res.step=new Form[needed.length];
    string[] equations;
    foreach(j,d;deltas) if(d) {
        auto slot=c.slots[j];
        string h;
        res.step[j]=slot.plus(b.visit(d,false,h));
        if(prior[j]) h=text("(Eq.trans ",prior[j]," ",h,")");
        equations~=text("(Eq.trans (",drift[j]," ",slot.term,") (congrArg (Nat.add ",
            slot.term,") ",h,"))");
    }
    res.map=equations[$-1];
    foreach_reverse(e;equations[0..$-1])
        res.map=text("(GeometricScope.parallel ",e," ",res.map,")");
    res.map=bindings ~ res.map;
    return res;
}
