// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.walktree;

import qsym.walk : Clock, Form, K, OutsideWalk, Trial, pair, projection;
import qsym.walkfuse : Prepared;
import qsym.walkmask : alignStep, guardPlan = schedule;
import qsym.walkbatch : Column, applyRow, combineRows = combine, conditional, geometric;
import qsym.number : BigInt, Rational;
import std.array : join;
import std.conv : text;

// When the joint effect is not binary, partition visits by the bits
// that still matter under the decisions already made. Every coordinate
// uses this same partition. No independence of overlapping effects is
// assumed, even when each marginal would be a single Bernoulli count.
final class Visit {
    Trial split;
    Visit yes, no;
    size_t column;
    string term, bindings;
    Trial[] nodes;
    private size_t first;
    private Form incoming;
    private Form[] constants;
    private string[] equations;
    private string code;
    private bool[] left;

    private bool product() { return !split && yes !is null; }

    string unpack(string path) {
        if(product) return yes.unpack(path ~ ".1") ~ no.unpack(path ~ ".2");
        if(!split) return "";
        return text("let ",split.hits.name," := ",path,".1; ",
            yes.unpack(path ~ ".2.1"),no.unpack(path ~ ".2.2"));
    }

    string binder(Clock c) {
        return text("(fun ",c.index.name," (keys",c.binder," : VisitTree.Keys ",term,")");
    }

    // Both children count disjoint subsets of the same incoming visits.
    // Convolve their falling-factorial rows, then eliminate the root
    // against the geometric time. The proof recomputes the fraction
    // independently using VisitMoment.fold.
    private BigInt[] weights(Column[] cols,ref BigInt denominator) {
        if(product) {
            auto a=yes.weights(cols,denominator);
            auto b=no.weights(cols,denominator);
            return sameCount(a,b);
        }
        if(!split) return [BigInt(1)];
        auto d=cols[column];
        auto p=d.p.numerator, b=d.p.denominator;
        auto left=conditional(yes.weights(cols,denominator),d.hits,p,b);
        auto right=conditional(no.weights(cols,denominator),d.misses,b-p,b);
        auto row=combineRows(left,right);
        foreach(_;1..row.length) denominator*=b;
        return row;
    }

    // Two independent groups receive the same count X. In the product
    // (X)_i (X)_j, k positions can name the same visit. There are
    // choose(i,k) choose(j,k) k! identifications of this kind.
    private static BigInt[] sameCount(BigInt[] a,BigInt[] b) {
        if(a.length==1) return b;
        if(b.length==1) return a;
        auto result=new BigInt[a.length+b.length-1];
        foreach(i,x;a) if(x!=0) foreach(j,y;b) if(y!=0) {
            auto w=x*y;
            for(size_t k=0;;++k) {
                result[i+j-k]+=w;
                if(k==i || k==j) break;
                w=w*(i-k)*(j-k)/(k+1);
            }
        }
        return result;
    }

    Rational moment(Rational q,size_t n,size_t t,Column[] cols) {
        auto scale=BigInt(1);
        auto row=weights(cols,scale);
        BigInt den;
        auto g=geometric(q,n,t,row.length-1,den);
        auto value=applyRow(g,row,BigInt(1),den);
        return Rational(value[0],den*scale);
    }

    string spec(Column[] cols) {
        if(product) return text("(VisitMoment.Spec.cross ",yes.spec(cols)," ",no.spec(cols),")");
        if(!split) return "VisitMoment.Spec.leaf";
        auto d=cols[column];
        return text("(VisitMoment.Spec.split ",split.args," ",d.hits," ",d.misses," ",
            yes.spec(cols)," ",no.spec(cols),")");
    }

    string shift(size_t i,string side) {
        if(product) {
            if(i<no.column) return text("(VisitRead.Shift.left ",no.term," ",yes.shift(i,side),")");
            return text("(VisitRead.Shift.right ",yes.term," ",no.shift(i,side),")");
        }
        if(column==i) return text("(VisitRead.Shift",side," ",split.args," ",yes.term," ",no.term,")");
        if(i<no.column) return text("(VisitRead.Shift.yes ",split.args," ",no.term," ",yes.shift(i,side),")");
        return text("(VisitRead.Shift.no ",split.args," ",yes.term," ",no.shift(i,side),")");
    }

    // A coordinate can be constant on a branch even if other coordinates
    // still need its descendants. Use the parent count directly there.
    private Form total(size_t j,out string proof) {
        if(auto x=constants[j]) {
            proof=text("(VisitPath.Flow.fixed ",term," ",x.term,")");
            return incoming.times(x);
        }
        if(product) {
            auto value=(left[j]?yes:no).total(j,proof);
            proof=left[j]?text("(VisitPath.Flow.left ",no.term," ",proof,")"):
                text("(VisitPath.Flow.right ",yes.term," ",proof,")");
            return value;
        }
        string u,v;
        auto a=yes.total(j,u), b=no.total(j,v);
        proof=text("(VisitPath.Flow.fork ",split.args," ",u," ",v,")");
        return a.plus(b);
    }
}

private string rates(Trial[] ts) {
    string[] rs;
    foreach(t;ts) rs~=t.rate;
    return "[" ~ rs.join(",") ~ "]";
}

private string unpackBits(Trial[] ts) {
    string binds,path="bs";
    foreach(t;ts) {
        binds~=text("let ",t.bit.name," := ",path,".1; ");
        path~=".2";
    }
    return binds;
}

// Substitute a source decision consistently in tests and both arms.
// A selected arm agrees by computation and drops all dead dependencies.
private Form specialize(Form f,Form bit,Form value) {
    if(f is bit) return value;
    if(!f.r || !f.uses(bit)) return f;
    if(f.kind==K.select) {
        auto test=specialize(f.control,bit,value);
        if(test.kind==K.literal) return specialize(test.number.zero?f.r:f.l,bit,value);
        return Form.select(test,specialize(f.l,bit,value),specialize(f.r,bit,value));
    }
    return Form.binary(f.kind,specialize(f.l,bit,value),specialize(f.r,bit,value));
}

private struct Partition {
    Clock c;
    Trial[] inputs, nodes;
    size_t budget=Form.budget;

    // Once a shared decision has been fixed, test independence again.
    // For (ab,ac), conditioning on a leaves two ordinary counts of the
    // same number of visits. Neither b nor c should duplicate the other.
    private bool separate(Visit v,Form[] ds,size_t start,size_t end) {
        // A cut is valid iff no remaining effect crosses it. Computing
        // the prefix closure first makes this independent of field order.
        auto last=new size_t[end-start];
        foreach(j,d;ds) if(d && !v.constants[j]) {
            size_t first=end;
            foreach(i;start..end) if(d.uses(inputs[i].bit)) {
                if(first==end) first=i;
                if(last[first-start]<i+1) last[first-start]=i+1;
            }
        }
        size_t cut=start+1;
        foreach(i;start..end) {
            if(i==cut) break;
            if(last[i-start]>cut) cut=last[i-start];
        }
        if(cut>=end) return false;
        auto a=new Form[ds.length], b=new Form[ds.length];
        v.left=new bool[ds.length];
        bool hasLeft,hasRight;
        foreach(j,d;ds) if(d && !v.constants[j]) {
            bool l,r;
            foreach(i;start..end) if(d.uses(inputs[i].bit)) {
                if(i<cut) l=true;
                else r=true;
            }
            if(l==r) return false;
            v.left[j]=l;
            if(l) { a[j]=d; hasLeft=true; }
            else { b[j]=d; hasRight=true; }
        }
        if(!hasLeft || !hasRight) return false;
        v.yes=build(start,cut,a,v.incoming);
        v.no=build(cut,end,b,v.incoming);
        v.term=text("(VisitTree.Tree.cross ",v.yes.term," ",v.no.term,")");
        v.code=text("(VisitTree.Codes.cross ",v.yes.code," ",v.no.code,")");
        return true;
    }

    Visit build(size_t start,size_t end,Form[] ds,Form time) {
        auto v=new Visit;
        v.incoming=time;
        v.column=nodes.length;
        auto i=start;
        bool used(Form f) {
            foreach(t;inputs[i..end]) if(f.uses(t.bit)) return true;
            return false;
        }
        bool needed(Form bit) {
            foreach(d;ds) if(d && d.uses(bit)) return true;
            return false;
        }
        while(i<end && !needed(inputs[i].bit)) ++i;
        v.first=i;
        v.constants=new Form[ds.length];
        v.equations=new string[ds.length];
        bool leaf=true;
        foreach(j,d;ds) if(d) {
            if(!budget) throw new OutsideWalk;
            --budget;
            auto f=d.reduce(v.equations[j]);
            if(used(f)) leaf=false;
            else v.constants[j]=f;
        }
        if(leaf) {
            v.term="VisitTree.Tree.leaf";
            v.code=text("(VisitTree.Codes.leaf ",rates(inputs[i..end]),")");
        } else if(i+1>=end || !separate(v,ds,i,end)) {
            auto t=inputs[i];
            auto u=new Trial(text(c.binder,"_part",v.column),t.p,time);
            v.split=u;
            nodes~=u;
            Visit branch(string val,Form n) {
                auto bit=Form.lit(val);
                auto child=ds.dup;
                foreach(ref d;child) if(d) d=specialize(d,t.bit,bit);
                return build(i+1,end,child,n);
            }
            v.yes=branch("1",u.hits);
            v.no=branch("0",u.misses);
            v.term=text("(VisitTree.Tree.split ",u.args," ",v.yes.term," ",v.no.term,")");
            v.code=text("(VisitTree.Codes.split ",u.args," ",v.yes.code," ",v.no.code,")");
            foreach(j,a;v.yes.constants) if(a && v.no.constants[j] && a.term==v.no.constants[j].term)
                v.constants[j]=a;
        }
        foreach_reverse(t;inputs[start..i]) v.code=text("(VisitTree.Codes.skip ",t.rate," ",v.code,")");
        return v;
    }

    // The proof follows the same pruning as the classifier. In
    // particular there is no truth table for an unused suffix.
    string rows(Visit v,size_t j,size_t start=0,string prefix="") {
        if(start<v.first) {
            auto rest=rows(v,j,start+1,prefix ~ "(false,");
            return text("(fun bs => (",rest," : ∀ bs : Batch.Bits ",rates(inputs[start+1..$]),
                ", P ",prefixBits(prefix ~ "(false,",start+1),") bs.2)");
        }
        if(v.product && !v.constants[j]) return rows(v.left[j]?v.yes:v.no,j,start,prefix);
        if(!v.split) return text("(fun bs => ",unpackBits(inputs[start..$]),v.equations[j],")");
        auto pred=start?"(fun bs => P " ~ prefixBits(prefix,start) ~ ")":"P";
        return text("(VisitPath.both ",inputs[start].rate," ",rates(inputs[start+1..$])," ",pred," ",
            rows(v.yes,j,start+1,prefix ~ "(true,")," ",rows(v.no,j,start+1,prefix ~ "(false,"),")");
    }

    string prefixBits(string prefix,size_t n) {
        auto result=prefix ~ "bs";
        foreach(_;0..n) result~=')';
        return result;
    }

    string check(Visit root,size_t j,Form d,string flow) {
        string bits="()";
        foreach_reverse(t;inputs) bits=text("(",t.bit.name,",",bits,")");
        auto ps=rates(inputs);
        return text("(let P := fun bs : Batch.Bits ",ps," => ",unpackBits(inputs),
            d.term," = VisitPath.effect ",flow," (tag bs); (",rows(root,j),
            " : ∀ bs, P bs) ",bits,")");
    }
}

private string combine(string[] eqs) {
    auto h=eqs[$-1];
    foreach_reverse(e;eqs[0..$-1]) h=text("(GeometricScope.parallel ",e," ",h,")");
    return h;
}

private struct Group {
    Trial[] inputs;
    Form[] effects, totals;
    Visit tree;
    string tag;
}

private struct Action {
    Form total;
    string proof, step, map;
}

// Split the additive path at independent components and deterministic
// summands. A subtree shared between outputs is classified only once.
private struct Paths {
    Clock c;
    Group[] blocks;
    Form[] coordinates, differences;
    Visit root;

    private bool uses(Form d,Trial[] ts) {
        foreach(t;ts) if(d.uses(t.bit)) return true;
        return false;
    }

    private bool sampled(Form d) {
        foreach(ref b;blocks) if(uses(d,b.inputs)) return true;
        return false;
    }

    private string lift(Visit v,Visit child,string proof,out string arg,string path="event") {
        if(v is child) {
            arg=path;
            return proof;
        }
        if(v.yes is child) {
            arg=path ~ ".1";
            return text("(VisitPath.Flow.left ",v.no.term," ",proof,")");
        }
        return text("(VisitPath.Flow.right ",v.yes.term," ",lift(v.no,child,proof,arg,path ~ ".2"),")");
    }

    private Action atom(Form d,ref Group b) {
        size_t j;
        while(j<b.effects.length && b.effects[j] !is d) ++j;
        if(!root) {
            if(j==b.effects.length) {
                b.effects~=d;
                b.totals~=cast(Form)null;
            }
            return Action.init;
        }
        auto key=text(b.tag,"_",j);
        string h,arg;
        if(!b.totals[j]) {
            b.totals[j]=b.tree.total(j,h);
            root.bindings~=text("let ",key," := ",h,"; ");
        }
        auto proof=lift(root,b.tree,key,arg);
        auto plan=Partition(c,b.inputs);
        auto eq=text("(let tag := VisitPath.tag ",b.tag,"; ",plan.check(b.tree,j,d,key),")");
        return Action(b.totals[j],"(VisitPath.Path.event " ~ proof ~ ")",
            text("(VisitPath.effect ",key," ",arg,")"),eq);
    }

    Action visit(Form d) {
        Group* owner;
        bool multiple;
        foreach(ref b;blocks) if(uses(d,b.inputs)) {
            if(owner) multiple=true;
            owner=&b;
        }
        if(!owner && !d.local) {
            if(!root) return Action.init;
            return Action(c.index.times(d),text("(VisitPath.Path.event (VisitPath.Flow.fixed ",
                root.term," ",d.term,"))"),d.term,"(Eq.refl " ~ d.term ~ ")");
        }
        if(!owner && d.kind!=K.select) {
            if(!root) return Action.init;
            auto a=c.ramp(d,differences);
            return Action(c.index.times(a.base).plus(Form.chooseTwo(c.index).times(a.slope)),
                text("(VisitPath.Path.ramp ",root.term," ",a.proof,")"),
                d.replaceSlots(c.slots,coordinates).term,"(Eq.refl " ~ d.term ~ ")");
        }
        // Preserve the summands even when they initially belong to
        // the same group. A later split can expose independence.
        if(owner && !multiple && !d.local && d.kind!=K.add &&
                (d.kind!=K.select || sampled(d.control))) return atom(d,*owner);
        if(d.kind==K.mul) {
            auto left=!d.l.local && !sampled(d.l);
            auto fixed=left?d.l:d.r;
            if(fixed.local || sampled(fixed)) throw new OutsideWalk;
            auto a=visit(left?d.r:d.l);
            if(!root) return Action.init;
            auto k=fixed.term;
            if(left) return Action(fixed.times(a.total),text("(VisitPath.Path.scaleLeft ",k," ",a.proof,")"),
                text("(",k," * ",a.step,")"),text("(congrArg (Nat.mul ",k,") ",a.map,")"));
            return Action(a.total.times(fixed),text("(VisitPath.Path.scaleRight ",a.proof," ",k,")"),
                text("(",a.step," * ",k,")"),text("(congrArg (fun v => v * ",k,") ",a.map,")"));
        }
        if(d.kind!=K.add && !(d.kind==K.select && !sampled(d.control))) throw new OutsideWalk;
        auto a=visit(d.l), b=visit(d.r);
        if(!root) return Action.init;
        if(d.kind==K.add) return Action(a.total.plus(b.total),
            text("(VisitPath.Path.add ",a.proof," ",b.proof,")"),text("(",a.step," + ",b.step,")"),
            text("(congrArg₂ Nat.add ",a.map," ",b.map,")"));
        auto x=d.control.term;
        return Action(Form.select(d.control,a.total,b.total),
            text("(VisitPath.Path.branch ",x," ",a.proof," ",b.proof,")"),
            text("(TrialPath.select ",x," ",a.step," ",b.step,")"),
            text("(congrArg₂ (TrialPath.select ",x,") ",a.map," ",b.map,")"));
    }

    Visit prepare(ref Prepared base,size_t count) {
        foreach(ts;base.groups) blocks~=Group(ts);
        differences=base.deltas.dup;
        coordinates=new Form[differences.length];
        size_t k;
        foreach(j,d;base.deltas) if(d) {
            coordinates[j]=Form.symbol(K.current,projection("kept",k++,count));
            if(sampled(d)) differences[j]=null;
            visit(d);
        }
        auto plan=Partition(c);
        string lets;
        foreach(i,ref b;blocks) {
            plan.inputs=b.inputs;
            b.tree=plan.build(0,b.inputs.length,b.effects,c.index);
            b.tag=text("group",c.binder,"_",i);
            lets~=text("let ",b.tag," := ",b.tree.code,"; ");
            b.tree.code=b.tag;
        }
        if(!plan.nodes.length) throw new OutsideWalk;
        foreach_reverse(ref b;blocks) {
            if(!root) { root=b.tree; continue; }
            auto v=new Visit;
            v.yes=b.tree;
            v.no=root;
            v.column=v.yes.column;
            v.term=text("(VisitTree.Tree.cross ",v.yes.term," ",v.no.term,")");
            v.code=text("(VisitTree.Codes.cross ",b.tag," ",root.code,")");
            root=v;
        }
        root.nodes=plan.nodes;
        root.bindings=lets;
        return root;
    }
}

Visit solveTree(Clock c,Prepared base) {
    string[] raw, initial, projectionTerms, put, step, solved, zero, succ, maps;
    Form[] kept;
    foreach(j,d;base.deltas) if(d) {
        projectionTerms~=c.slots[j].term;
        kept~=c.next[j].expand;
    }
    auto paths=Paths(c);
    auto root=paths.prepare(base,kept.length);
    foreach(j,d;base.deltas) {
        auto slot=c.slots[j];
        raw~=c.next[j].expand.term;
        auto seed=c.input[j].expand;
        initial~=seed.term;
        if(!d) {
            put~=slot.term;
            c.returned[j].value=Form.symbol(K.hidden,projection("rest" ~ c.binder,j,c.input.length));
            continue;
        }
        auto coord=paths.coordinates[j].term;
        put~=coord;
        auto flow=text("flow",c.binder,"_",j);
        auto a=paths.visit(d);
        root.bindings~=text("let ",flow," := ",a.proof,"; ");
        c.returned[j].value=seed.plus(a.total);
        solved~=c.returned[j].value.term;
        step~=text("(",coord," + ",a.step,")");
        zero~=text("(VisitPath.start ",seed.term," ",flow,")");
        succ~=text("(VisitPath.advance ",seed.term," ",flow," event ",c.index.name,
            " keys",c.binder," reachable)");
        maps~=text("(Eq.trans (",base.drift[j]," ",slot.term,") (congrArg (Nat.add ",
            slot.term,") ",a.map,"))");
    }
    auto map=base.bindings ~ combine(maps);
    if(c.masked) map=alignStep(c.trials,kept,map);
    auto code="route" ~ c.binder;
    root.bindings~=text("let ",code," := VisitTree.Codes.comp ",base.code," ",root.code,"; ");
    c.path=text(c.param," ",c.rates," ",root.term," (valid ",c.checked,") ",c.validRates," _ ",
        code," ",guardPlan(c.trials)," ",c.stepBinder(c.binder,c.ty,pair(raw))," ",pair(initial),
        " (fun ",c.binder," => ",pair(projectionTerms),") (fun kept ",c.binder," => ",pair(put),") ",
        "(fun event kept => ",pair(step),") ",root.binder(c)," => ",root.unpack("keys" ~ c.binder),
        pair(solved),") ",combine(zero)," (fun event ",c.index.name," keys",c.binder,
        " reachable => ",combine(succ),") (fun bits",c.binder," ",c.binder," => ",c.unpack(true),
        map,") (fun _ => rfl)");
    return root;
}
