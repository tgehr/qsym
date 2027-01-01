// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.walkmarginal;

import qsym.walk : Form, K, Clock, Trial, Plan, OutsideWalk;
import qsym.number : Rational;
import qsym.walkfactor : Group, Change;
import std.conv : text;

// Marginalize after solving the paths. The input program can obtain a
// conditional binomial row from separate loops or from one joint visit
// partition. The law and its continuation determine which counts matter.
private alias Point = string delegate(Form[]);

private Clock axis(Trial t) {
    auto c=new Clock(0,Rational.init,null,Clock.Source.loop,t.misses.control);
    c.active=[t];
    return c;
}

private string wrap(Clock[] rows,string atom) {
    foreach_reverse(c;rows) atom=c.draw(atom);
    return atom;
}

private string under(Clock[] outer,string x,string y,string h) {
    foreach_reverse(c;outer) {
        auto t=c.counted;
        auto binder="(fun " ~ (t?t.hits.name:c.index.name) ~ " => ";
        auto lemma=t?text("WalkTrials.trials_congr ",t.misses.control.term," ",t.rate):
            c.coin?"WalkThin.mixCongr " ~ c.args:"draw_congr " ~ c.param;
        h=text("(",lemma," ",binder,x,") ",binder,y,") ",binder,h,"))");
        x=c.draw(x);
        y=c.draw(y);
    }
    return h;
}

// A proposed statistic has to preserve every read, including all
// subsequent row lengths. Refuse a projection if either component of
// a proposed sum is also observed by itself.
private struct Projection {
    Form left,right,output,back;
    bool matched;
    Form secondLeft,secondRight,secondOutput;
    Form coin,negative;
    Form[Form] replacements;
    bool[Form] removed;

    Form rewrite(Form f) {
        if(auto p=f in replacements) return *p;
        if(coin && f.kind==K.opposite && f.l is coin) return negative;
        if(left && f.kind==K.add) {
            if(secondLeft && f.l is secondLeft && f.r is secondRight) return secondOutput;
            if(f.l is left && f.r is right) { matched=true; return output; }
            if(back && f.l is right && f.r is left) { matched=true; return back; }
        }
        if(f in removed) throw new OutsideWalk;
        if(f.kind==K.choose) return Form.choose(rewrite(f.l),f.order);
        if(!f.r) return f;
        if(!f.discrete && f.kind!=K.add && f.kind!=K.mul) throw new OutsideWalk;
        auto x=rewrite(f.l), y=rewrite(f.r);
        if(!f.discrete && x.kind==K.literal && y.kind==K.literal)
            return Form.lit(text(f.kind==K.add?x.number+y.number:x.number*y.number));
        if(f.kind==K.residue) return Form.residue(x,y,rewrite(f.control));
        return Form.binary(f.kind,x,y);
    }

    void forget(Trial t) {
        removed[t.hits]=true;
        removed[t.misses]=true;
    }
}

private enum Law { zero, drop, complement, thin, miss, sum, reverse, split, splitRev, keep, keepMiss, sumBoth, splitBoth }

private struct Marginal {
    Clock[] rows;
    Form[] fields;
    Point atom;
    string proof;
    size_t serial, partitions;

    private Trial row(size_t i) {
        return i<rows.length?rows[i].counted:null;
    }

    private Trial fresh(Rational p,Form n) {
        return new Trial(text("pool",serial++),p,n);
    }

    // Push a row through an independent finite choice only when
    // doing so enables a contraction. Never commute infinite series.
    private void exchange(size_t i) {
        auto a=row(i), b=row(i+1);
        auto next=rows[i+1];
        auto inner=wrap(rows[i+2..$],atom(fields));
        auto x=rows[i].draw(next.draw(inner));
        auto y=next.draw(rows[i].draw(inner));
        auto law=!a?text("WalkUnit.bitExchange ",b.misses.control.term," ",b.rate," ",rows[i].checked):
            !b?text("WalkThin.exchangeBit ",a.misses.control.term," ",a.rate," ",next.checked):
            text("WalkThin.exchange ",a.misses.control.term," ",b.misses.control.term," ",a.rate," ",b.rate);
        auto h=text("(",law," (fun ",a?a.hits.name:rows[i].index.name," ",
            b?b.hits.name:next.index.name," => ",inner,"))");
        h=under(rows[0..i],x,y,h);
        proof=proof?text("(Same.trans ",proof," ",h,")"):h;
        rows[i+1]=rows[i];
        rows[i]=next;
    }

    private bool combine(size_t i) {
        return tryRule(i,Law.split) || tryRule(i,Law.splitRev) ||
               tryRule(i,Law.thin) || tryRule(i,Law.miss) ||
               tryRule(i,Law.keep) || tryRule(i,Law.keepMiss) ||
               tryRule(i,Law.sum) || tryRule(i,Law.reverse) ||
               tryRule(i,Law.sumBoth) || tryRule(i,Law.splitBoth);
    }

    // Two conditional samples can be taken in either order, with
    // intervening draws. Their lengths refer directly to the parent,
    // so neither child depends on any finite row that it passes.
    // Emit exchanges only if the entire continuation admits the split.
    private bool gather(size_t i) {
        auto parent=row(i);
        auto draft=this;
        draft.rows=rows.dup;
        draft.proof=null;
        size_t[] swaps;
        size_t start=i+1;
        foreach(count;[parent.hits,parent.misses]) {
            size_t j=start;
            for(;;++j) {
                if(j==rows.length) return false;
                auto t=draft.row(j);
                if(!t && !draft.rows[j].coin) return false;
                if(t && t.misses.control is count) break;
            }
            auto child=draft.rows[j];
            while(j>start) {
                swaps~=j-1;
                draft.rows[j]=draft.rows[j-1];
                --j;
            }
            draft.rows[start++]=child;
        }
        if(!swaps.length || !(draft.tryRule(i,Law.split) || draft.tryRule(i,Law.splitRev) ||
                              draft.tryRule(i,Law.splitBoth))) return false;
        foreach(j;swaps) exchange(j);
        draft.proof=text("(Same.trans ",proof," ",draft.proof,")");
        this=draft;
        return true;
    }

    // A single independent draw is the one-trial instance of a row.
    // Use this view only when it permits a contraction. In particular,
    // keep the original Boolean binder when it is returned directly.
    private bool asRow(size_t i) {
        auto c=rows[i];
        if(!c.coin) return false;
        foreach(f;fields)
            if(f is c.index || f.kind==K.opposite && f.l is c.index) return false;
        auto v=fresh(c.q,Form.lit("1"));
        Projection map;
        map.coin=c.index;
        map.negative=Form.symbol(K.parameter,"otherBit");
        map.replacements[c.index]=v.hits;
        Clock[] tail;
        Form[] result;
        if(!project(i+1,map,tail,result)) return false;
        auto body=wrap(tail,atom(result));
        map.negative=v.misses;
        if(!project(i+1,map,tail,result)) return false;
        auto h=text("(WalkUnit.coin ",c.checked," (fun ",v.hits.name," otherBit => ",body,"))");
        auto before=wrap(rows[i..$],atom(fields));
        tail=axis(v) ~ tail;
        h=under(rows[0..i],before,wrap(tail,atom(result)),h);
        proof=proof?text("(Same.trans ",proof," ",h,")"):h;
        fields=result;
        rows=rows[0..i] ~ tail;
        // Orient an exclusively negated switch before comparing rates.
        tryRule(i,Law.complement);
        return true;
    }

    // Keep finite choices as switches while they can gate a whole
    // sample. Only try the count view after those rewrites settle.
    bool poolBit() {
        if(rows.length<2) return false;
        foreach(i,c;rows) if(c.coin) {
            auto draft=this;
            try {
                if(!draft.asRow(i)) continue;
                foreach_reverse(j;0..i+1) {
                    if(!draft.rows[j].limit && !draft.rows[j].coin) break;
                    if(!draft.row(j)) continue;
                    auto test=draft;
                    if(test.contract(j) && test.rows.length<rows.length) {
                        this=test;
                        return true;
                    }
                }
                // Two isolated choices can pool with one another even
                // when every other row is retained independently.
                foreach(j;i+1..rows.length) {
                    if(!rows[j].coin && !row(j)) break;
                    if(!rows[j].coin) continue;
                    auto pair=draft;
                    if(pair.asRow(j) && pair.contract(i) && pair.rows.length<rows.length) {
                        this=pair;
                        return true;
                    }
                }
            } catch(OutsideWalk) { continue; }
        }
        return false;
    }

    void solve() {
        // An earlier partition can simplify a length already examined
        // on the way out. Revisit the entire suffix on the next pass.
        for(;;) {
            auto size=rows.length, seen=partitions;
            foreach_reverse(i;0..size) if(row(i)) {
                if(!contract(i)) tryRule(i,Law.complement);
            }
            if(rows.length==size && seen==partitions && !poolBit()) return;
            // Substituted lengths can expose zero factors or new
            // constants. Reuse the ordinary natural simplifier before
            // recomputing which draws remain observable.
            Group clean;
            clean.simplify=true;
            try transport(0,clean);
            catch(OutsideWalk) {}
        }
    }

    bool contract(size_t i) {
        if(tryRule(i,Law.zero)) return true;
        auto parent=row(i);
        try group(i+1,parent.hits,parent.misses,true);
        catch(OutsideWalk) {} // Optional factorization can exceed the polynomial budget.
        partition(i);
        if(tryRule(i,Law.drop) || combine(i) || gather(i)) return true;
        auto a=row(i);
        auto draft=this;
        draft.rows=rows.dup;
        draft.proof=null;
        for(size_t k=i;k+2<rows.length;++k) {
            auto c=rows[k+1];
            if(!c.coin && (!c.counted || c.counted.misses.control.uses(a.hits))) break;
            draft.rows[k]=c;
            draft.rows[k+1]=rows[i];
            if(!draft.combine(k+1)) continue;
            foreach(j;i..k+1) exchange(j);
            draft.proof=text("(Same.trans ",proof," ",draft.proof,")");
            this=draft;
            return true;
        }
        return false;
    }

    // A projection also acts on later binders. Rebuild each row with
    // the new length before substituting its hits and misses downstream.
    private bool project(size_t start,ref Projection map,out Clock[] tail,out Form[] result) {
        try {
            foreach(next;rows[start..$]) {
                if(auto old=next.counted) {
                    auto count=map.rewrite(old.misses.control);
                    auto t=fresh(old.p,count);
                    map.replacements[old.hits]=t.hits;
                    map.replacements[old.misses]=t.misses;
                    tail~=axis(t);
                } else tail~=next;
            }
            foreach(f;fields) result~=map.rewrite(f);
        } catch(OutsideWalk) {
            return false;
        }
        return true;
    }

    // Use the support of this row before looking for a coarser law.
    // First abstract the two syntactic orders, then instantiate both
    // with the number of trials. Other reads can retain this row.
    private void partition(size_t i) {
        auto a=row(i);
        auto n=a.misses.control;
        auto f=Form.symbol(K.parameter,"partSum");
        auto g=Form.symbol(K.parameter,"partRev");
        auto map=Projection(a.hits,a.misses,f,g);
        Clock[] tail;
        Form[] result;
        if(!project(i+1,map,tail,result) || !map.matched) return;
        auto abstracted=wrap(tail,atom(result));
        map=Projection(a.hits,a.misses,n,n);
        if(!project(i+1,map,tail,result)) return;
        auto h=text("(WalkThin.partition ",n.term," ",a.rate,
            " (fun ",a.hits.name," ",f.name," ",g.name," => ",abstracted,"))");
        auto before=wrap(rows[i..$],atom(fields));
        auto after=rows[i].draw(wrap(tail,atom(result)));
        h=under(rows[0..i],before,after,h);
        proof=proof?text("(Same.trans ",proof," ",h,")"):h;
        fields=result;
        rows=rows[0..i+1] ~ tail;
        ++partitions;
    }

    // Prove a change of variables under the original binders. An
    // updated length changes its row's complement too, so transport
    // those uses before considering any later length or output.
    private bool group(size_t start,Form left,Form right,bool bothOrders=false) {
        auto plan=Group(left,right,bothOrders);
        return transport(start,plan);
    }

    private bool transport(size_t start,ref Group plan) {
        auto changed=rows.dup;
        auto sizes=new string[rows.length];
        foreach(i;start..rows.length) if(auto old=row(i)) {
            auto size=plan.apply(old.misses.control);
            if(!size.eq) continue;
            auto t=fresh(old.p,size.value);
            t.hits=t.misses.l=old.hits;
            plan.aliases[old.misses]=Change(t.misses,
                text("(congrArg (fun n : ℕ => n - ",old.hits.term,") ",size.eq,")"));
            sizes[i]=size.eq;
            changed[i]=axis(t);
        }
        auto result=fields.dup;
        string h;
        foreach(i,f;fields) {
            auto field=plan.apply(f);
            if(!field.eq) continue;
            auto before=atom(result);
            result[i]=Form.symbol(K.parameter,"newField");
            auto point=atom(result);
            result[i]=field.value;
            auto step=text("(Same.congr ",before," ",atom(result),
                " (congrArg (fun newField : ℕ => ",point,") ",field.eq,"))");
            h=h?text("(Same.trans ",h," ",step,")"):step;
        }
        if(!plan.changed) return false;
        auto x=atom(fields), y=atom(result);
        if(!h) h="(Same.refl " ~ x ~ ")";
        foreach_reverse(i;0..rows.length) {
            if(auto eq=sizes[i]) {
                auto a=row(i), b=changed[i].counted;
                auto binder=" (fun " ~ a.hits.name ~ " => ";
                h=text("(WalkUnit.resize ",a.misses.control.term," ",b.misses.control.term,
                    " ",a.rate,binder,x,")",binder,y,") ",eq,binder,h,"))");
            } else if(plan.support && i+1==start) {
                auto a=row(i);
                auto binder=" (fun " ~ a.hits.name;
                h=text("(WalkRange.onSupport ",a.misses.control.term," ",a.rate,
                    binder," => ",x,")",binder," => ",y,")",binder," withinRow => ",h,"))");
            } else h=under(rows[i..i+1],x,y,h);
            x=rows[i].draw(x);
            y=changed[i].draw(y);
        }
        proof=proof?text("(Same.trans ",proof," ",h,")"):h;
        fields=result;
        rows=changed;
        return true;
    }

    // Only a Boolean (or a product of Booleans) can gate a row.
    // Multiplication by a general count replicates the parent draws.
    private string bit(Form f) {
        if(f.kind==K.bit) return "(WalkUnit.bit " ~ f.name ~ ")";
        if(f.kind==K.opposite) return "(WalkUnit.bit (!" ~ f.l.name ~ "))";
        if(f.kind!=K.mul) return null;
        auto x=bit(f.l), y=bit(f.r);
        return x && y?text("(WalkUnit.mul ",x," ",y,")"):null;
    }

    // Remove one occurrence of a factor, preserving the order of
    // the other factors. A repeated count fails the Boolean check.
    private Form without(Form x,Form factor) {
        if(x.kind!=K.mul) return null;
        if(x.l is factor) return x.r;
        if(x.r is factor) return x.l;
        if(auto a=without(x.l,factor)) return a.times(x.r);
        if(auto b=without(x.r,factor)) return x.l.times(b);
        return null;
    }

    private bool regroup(size_t pos,Law law,Form size,Form parent) {
        try {
            auto rest=without(size,parent);
            if(!rest || !bit(rest)) return false;
            Group plan;
            auto draft=this;
            if(!plan.reorder(size,rest.times(parent)) || !draft.transport(pos+1,plan) ||
               !draft.tryRule(pos,law,false)) return false;
            this=draft;
            return true;
        } catch(OutsideWalk) { return false; }
    }

    bool tryRule(size_t pos,Law law,bool allowGroup=true) {
        auto a=row(pos), b=row(pos+1), c=row(pos+2);
        auto n=a.misses.control;
        auto prefix=rows[0..pos];
        Projection map;
        map.forget(a);
        Trial v;
        string lemma;
        auto ns="WalkThin.";
        string twoArgs;
        size_t used=1;
        auto one=Rational(1);
        final switch(law) {
        case Law.drop: break;
        case Law.zero:
            if(n.kind!=K.literal || !n.number.zero) return false;
            map.replacements[a.hits]=map.replacements[a.misses]=Form.lit("0");
            break;
        case Law.complement:
            v=fresh(one-a.p,n);
            map.replacements[a.misses]=v.hits;
            lemma=text("complement ",n.term," ",a.rate," ",v.rate," (WalkThin.opposite ",a.args," rfl)");
            break;
        case Law.thin:
        case Law.miss:
            bool yes=law==Law.thin;
            if(!b) return false;
            auto parent=yes?a.hits:a.misses;
            auto size=b.misses.control;
            Form gate;
            string bound;
            bool revGate;
            if(size !is parent) {
                if(size.kind!=K.mul) return false;
                if(size.l !is parent && size.r !is parent)
                    return allowGroup && regroup(pos,law,size,parent);
                revGate=size.l is parent;
                gate=revGate?size.r:size.l;
                bound=bit(gate);
                if(!bound) return false;
            }
            auto count=gate?(revGate?n.times(gate):gate.times(n)):n;
            v=fresh((yes?a.p:one-a.p)*b.p,count);
            used=2;
            map.forget(b);
            map.replacements[b.hits]=v.hits;
            auto name=yes?"thin":"thinMiss";
            if(gate) {
                ns="WalkUnit.";
                name=(yes?"gate":"gateMiss") ~ (revGate?"Rev":"");
            }
            lemma=text(name," ",n.term," ",a.rate," ",b.rate," ",v.rate,
                yes?" (WalkThin.product ":" (WalkThin.productMiss ",a.args," ",b.args," ",v.args," rfl)");
            if(gate) lemma~=text(" ",gate.term," ",bound);
            break;
        case Law.keep:
        case Law.keepMiss:
            bool hit=law==Law.keep;
            if(!b || b.misses.control !is (hit?a.misses:a.hits)) return false;
            v=fresh(hit?a.p+(one-a.p)*b.p:(one-a.p)+a.p*b.p,n);
            used=2;
            map.forget(b);
            map.left=hit?a.hits:a.misses;
            map.right=b.hits;
            map.output=v.hits;
            ns="WalkUnit.";
            lemma=text(hit?"keep ":"keepMiss ",n.term," ",a.rate," ",b.rate," ",v.rate,
                hit?" (WalkUnit.retained ":" (WalkUnit.retainedMiss ",a.args," ",b.args," ",v.args," rfl)");
            break;
        case Law.sum:
        case Law.reverse:
        case Law.sumBoth:
            if(!b || b.p!=a.p || b.misses.control.uses(a.hits)) return false;
            auto m=b.misses.control;
            auto total=n.kind==K.literal && m.kind==K.literal?
                Form.lit(text(n.number+m.number)):n.plus(m);
            v=fresh(a.p,total);
            used=2;
            map.forget(b);
            bool rev=law==Law.reverse;
            map.left=rev?b.hits:a.hits;
            map.right=rev?a.hits:b.hits;
            map.output=v.hits;
            lemma=text(rev?"sumRev ":"sum ",n.term," ",m.term," ",a.rate);
            if(law==Law.sumBoth) {
                map.secondLeft=a.misses;
                map.secondRight=b.misses;
                ns="WalkUnit.";
                lemma=text("sumBoth ",n.term," ",m.term," ",a.rate);
            }
            break;
        case Law.split:
        case Law.splitRev:
        case Law.splitBoth:
            if(!b || !c || b.misses.control !is a.hits || c.misses.control !is a.misses) return false;
            v=fresh(a.p*b.p+(one-a.p)*c.p,n);
            used=3;
            map.forget(b);
            map.forget(c);
            bool backwards=law==Law.splitRev;
            map.left=backwards?c.hits:b.hits;
            map.right=backwards?b.hits:c.hits;
            map.output=v.hits;
            if(law==Law.splitBoth) {
                map.secondLeft=b.misses;
                map.secondRight=c.misses;
                ns="WalkUnit.";
            }
            lemma=text(backwards?"splitRev ":law==Law.splitBoth?"splitBoth ":"split ",n.term," ",a.rate," ",b.rate," ",c.rate," ",v.rate,
                " (WalkThin.blend ",a.args," ",b.args," ",c.args," ",v.args," rfl)");
            break;
        }
        Clock[] tail;
        Form[] result;
        if(map.secondLeft) map.secondOutput=v.misses;
        if(!project(pos+used,map,tail,result)) {
            if(!allowGroup || !map.left || law==Law.reverse || law==Law.splitRev) return false;
            auto draft=this;
            try {
                auto grouped=draft.group(pos+used,map.left,map.right);
                if(map.secondLeft)
                    grouped=draft.group(pos+used,map.secondLeft,map.secondRight) || grouped;
                if(!grouped || !draft.tryRule(pos,law,false)) return false;
            } catch(OutsideWalk) { return false; }
            this=draft;
            return true;
        }
        if(map.secondLeft) {
            auto abstractMap=map;
            abstractMap.secondOutput=Form.symbol(K.parameter,"otherTotal");
            Clock[] rest;
            Form[] values;
            if(!project(pos+used,abstractMap,rest,values)) return false;
            twoArgs=text(" otherTotal => ",wrap(rest,atom(values)));
        }
        auto before=wrap(rows[pos..$],atom(fields));
        auto after=wrap(tail,atom(result));
        string h;
        if(v) {
            h=text("(",ns,lemma," (fun ",v.hits.name,twoArgs?twoArgs:" => " ~ after,"))");
            tail=axis(v) ~ tail;
            after=tail[0].draw(after);
        } else if(law==Law.drop)
            h=text("(WalkTrials.trials_const ",n.term," ",a.rate," ",after,")");
        else h=text("(WalkThin.zero ",a.rate," (fun ",a.hits.name," => ",
            wrap(rows[pos+1..$],atom(fields)),"))");
        h=under(prefix,before,after,h);
        proof=proof?text("(Same.trans ",proof," ",h,")"):h;
        fields=result;
        rows=prefix ~ tail;
        return true;
    }
}

Plan marginal(Plan source,ref Form[] fields,Point atom,string[] occupied,out string proof) {
    Marginal m;
    m.fields=fields;
    m.atom=atom;
    foreach(i,c;source.clocks) if(source.live[i]) {
        if(!c.limit) {
            auto t=new Clock(i,c.q,null,c.coin?Clock.Source.coin:Clock.Source.geometric);
            t.index=c.index;
            m.rows~=t;
        }
        foreach(t;c.active) m.rows~=axis(t);
    }
    m.solve();
    if(!m.proof) return source;
    fields=m.fields;
    proof=m.proof;
    auto result=Plan(m.rows,new bool[m.rows.length]);
    result.live[]=true;
    result.label(occupied);
    return result;
}
