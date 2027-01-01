// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.walkmarginal;

import qsym.walk : Form, K, Clock, Trial, Plan, OutsideWalk;
import qsym.number : Rational;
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
    Form[Form] replacements;
    bool[Form] removed;

    Form rewrite(Form f) {
        if(auto p=f in replacements) return *p;
        if(left && f.kind==K.add) {
            if(f.l is left && f.r is right) { matched=true; return output; }
            if(back && f.l is right && f.r is left) { matched=true; return back; }
        }
        if(f in removed) throw new OutsideWalk;
        if(f.kind==K.choose) return Form.choose(rewrite(f.l),f.order);
        if(!f.r) return f;
        if(f.kind!=K.add && f.kind!=K.mul) throw new OutsideWalk;
        auto x=rewrite(f.l), y=rewrite(f.r);
        if(x.kind==K.literal && y.kind==K.literal)
            return Form.lit(text(f.kind==K.add?x.number+y.number:x.number*y.number));
        return Form.binary(f.kind,x,y);
    }

    void forget(Trial t) {
        removed[t.hits]=true;
        removed[t.misses]=true;
    }
}

private enum Law { zero, drop, complement, thin, miss, sum, reverse, split, splitRev }

private struct Marginal {
    Clock[] rows;
    Form[] fields;
    Point atom;
    string proof;
    size_t serial;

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
        auto law=b?text("exchange ",a.misses.control.term," ",b.misses.control.term,
            " ",a.rate," ",b.rate):text("exchangeBit ",a.misses.control.term,
            " ",a.rate," ",next.checked);
        auto h=text("(WalkThin.",law," (fun ",a.hits.name," ",
            b?b.hits.name:next.index.name," => ",inner,"))");
        h=under(rows[0..i],x,y,h);
        proof=proof?text("(Same.trans ",proof," ",h,")"):h;
        rows[i+1]=rows[i];
        rows[i]=next;
    }

    private bool combine(size_t i) {
        return tryRule(i,Law.split) || tryRule(i,Law.splitRev) ||
               tryRule(i,Law.thin) || tryRule(i,Law.miss) ||
               tryRule(i,Law.sum) || tryRule(i,Law.reverse);
    }

    bool contract(size_t i) {
        if(tryRule(i,Law.zero)) return true;
        partition(i);
        if(tryRule(i,Law.drop) || combine(i)) return true;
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
    }

    bool tryRule(size_t pos,Law law) {
        auto a=row(pos), b=row(pos+1), c=row(pos+2);
        auto n=a.misses.control;
        auto prefix=rows[0..pos];
        Projection map;
        map.forget(a);
        Trial v;
        string lemma;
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
            if(!b || b.misses.control !is (yes?a.hits:a.misses)) return false;
            v=fresh((yes?a.p:one-a.p)*b.p,n);
            used=2;
            map.forget(b);
            map.replacements[b.hits]=v.hits;
            lemma=text(yes?"thin ":"thinMiss ",n.term," ",a.rate," ",b.rate," ",v.rate,
                yes?" (WalkThin.product ":" (WalkThin.productMiss ",a.args," ",b.args," ",v.args," rfl)");
            break;
        case Law.sum:
        case Law.reverse:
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
            break;
        case Law.split:
        case Law.splitRev:
            if(!b || !c || b.misses.control !is a.hits || c.misses.control !is a.misses) return false;
            v=fresh(a.p*b.p+(one-a.p)*c.p,n);
            used=3;
            map.forget(b);
            map.forget(c);
            bool backwards=law==Law.splitRev;
            map.left=backwards?c.hits:b.hits;
            map.right=backwards?b.hits:c.hits;
            map.output=v.hits;
            lemma=text(backwards?"splitRev ":"split ",n.term," ",a.rate," ",b.rate," ",c.rate," ",v.rate,
                " (WalkThin.blend ",a.args," ",b.args," ",c.args," ",v.args," rfl)");
            break;
        }
        Clock[] tail;
        Form[] result;
        if(!project(pos+used,map,tail,result)) return false;
        auto before=wrap(rows[pos..$],atom(fields));
        auto after=wrap(tail,atom(result));
        string h;
        if(v) {
            h=text("(WalkThin.",lemma," (fun ",v.hits.name," => ",after,"))");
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
    // Revisit the parent when a child row disappears. A mirror may
    // be applied just once: the new variable denotes the former misses.
    for(size_t i=m.rows.length;i>0;) {
        --i;
        if(!m.row(i)) continue;
        if(m.contract(i)) {
            if(i<m.rows.length) ++i;
        } else m.tryRule(i,Law.complement);
    }
    if(!m.proof) return source;
    fields=m.fields;
    proof=m.proof;
    auto result=Plan(m.rows,new bool[m.rows.length]);
    result.live[]=true;
    result.label(occupied);
    return result;
}
