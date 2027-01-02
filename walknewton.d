// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.walknewton;

import qsym.walk : Clock, Form, K, OutsideWalk, Trial;
import std.array : join;
import std.conv : text;

// A trajectory is represented by its successive forward differences at
// zero. Its indefinite sum has the same coefficients shifted one place.
// Keep captures symbolic, including the times and bits of earlier loops.
private alias Coefficients=Form[];

private Form compose(K op,Form x,Form y) {
    // Closed arithmetic reduces definitionally in the kernel. Leave
    // algebraic identities with symbolic terms for the readout proof.
    if(x.kind==K.literal && y.kind==K.literal) {
        auto z=new Form;
        z.number=op==K.add?x.number+y.number:x.number*y.number;
        return z;
    }
    return Form.binary(op,x,y);
}

private Coefficients combine(Coefficients a,Coefficients b,Form test=null) {
    auto r=new Form[a.length>b.length?a.length:b.length];
    foreach(i,ref z;r) {
        auto x=i<a.length?a[i]:null, y=i<b.length?b[i]:null;
        if(test) z=Form.select(test,x?x:Form.lit("0"),y?y:Form.lit("0"));
        else z=!x?y:!y?x:compose(K.add,x,y);
    }
    return r;
}

// For each pair of suffixes use Δ(fg) = (Δf)g + f(Δg) + (Δf)(Δg).
// Only two rows of the product table need to be live at once.
private Coefficients product(Coefficients a,Coefficients b) {
    if(a.length*b.length>Form.budget) throw new OutsideWalk;
    auto below=new Coefficients[b.length+1];
    foreach_reverse(x;a) {
        auto row=new Coefficients[b.length+1];
        foreach_reverse(j,y;b) {
            auto tail=combine(combine(below[j],row[j+1]),below[j+1]);
            row[j]=[compose(K.mul,x,y)] ~ tail;
        }
        below=row;
    }
    return below[0];
}

private string terms(Coefficients cs) {
    string[] entries;
    foreach(v;cs) entries~=v.term;
    return "[" ~ entries.join(",") ~ "]";
}

package Form prefixSum(Form[] c,Form n) {
    auto total=n.times(c[0]);
    foreach(i;1..c.length)
        total=total.plus(Form.choose(n,i+1).times(c[i]));
    return total;
}

// The two optional constants count fresh successes and misses. This
// separates time-dependent drift from the order-independent bit effects.
package struct Series {
    private Coefficients c;
    string proof;
    private Form yes,no;

    Form integral(Form n) { return prefixSum(c,n); }

    Form total(Form n,Trial t) {
        return integral(n).plus(t.hits.times(yes)).plus(t.misses.times(no));
    }

    Series mixed() {
        if(yes) return this;
        auto zero=Form.lit("0");
        return Series(c,"(WalkNewton.Mixed.poly " ~ proof ~ ")",zero,zero);
    }

    // The product table reuses a coefficient along many diagonals.
    // Reduce it before those copies diverge, with an equality for the
    // complete vector so later steps still read the same trajectory.
    private Series normalized() {
        auto cs=c.dup;
        auto proofs=new string[c.length];
        bool changed;
        foreach(j,x;c) if(x.cost>1) {
            try {
                string h;
                auto y=x.reduce(h);
                if(y.cost>=x.cost) continue;
                cs[j]=y;
                proofs[j]=h;
                changed=true;
            } catch(OutsideWalk) {}
        }
        if(!changed) return this;
        string eq="(Eq.refl ([] : List ℕ))";
        foreach_reverse(j,x;c) {
            auto h=proofs[j]?proofs[j]:"(Eq.refl " ~ x.term ~ ")";
            eq=text("(congrArg₂ List.cons ",h," ",eq,")");
        }
        return Series(cs,text("(WalkNewton.Poly.normalize ",proof," ",eq,")"));
    }

    private Series scale(Form x,bool left) {
        Form times(Form t) { return left?compose(K.mul,x,t):compose(K.mul,t,x); }
        auto cs=new Form[c.length];
        foreach(i,v;c) cs[i]=times(v);
        auto head=yes?"WalkNewton.Mixed":"WalkNewton.Poly";
        auto h=left?text("(",head,".left ",x.term," ",proof,")"):
            text("(",head,".right ",proof," ",x.term,")");
        return Series(cs,h,yes?times(yes):null,no?times(no):null);
    }

    private Series join(Series other,Form test) {
        auto a=this,b=other;
        if(yes || b.yes) { a=a.mixed; b=b.mixed; }
        auto head=a.yes?"WalkNewton.Mixed":"WalkNewton.Poly";
        auto op=test?".cond " ~ test.term:".add";
        auto h=text("(",head,op," ",a.proof," ",b.proof,")");
        auto cs=combine(a.c,b.c,test);
        if(!a.yes) return Series(cs,h);
        Form comb(Form x,Form y) { return test?Form.select(test,x,y):compose(K.add,x,y); }
        return Series(cs,h,comb(a.yes,b.yes),comb(a.no,b.no));
    }
}

// Resolve register dependencies on demand. Only deterministic sequences
// may be read through a back edge here. Fresh increments in other slots
// do not obstruct the solution. A cycle leaves that projection unsolved.
package final class Newton {
    private Clock clock;
    private Form[] delta;
    private Series[] cache;
    private bool[] busy;

    this(Clock clock,Form[] deterministic) {
        this.clock=clock;
        delta=deterministic;
        cache=new Series[delta.length];
        busy=new bool[delta.length];
    }

    Series drift(size_t j) {
        if(cache[j].c.length) return cache[j];
        if(!delta[j] || busy[j]) throw new OutsideWalk;
        busy[j]=true;
        scope(exit) busy[j]=false;
        auto a=expand(delta[j]);
        // An oversized dependency must also invalidate its dependants.
        clock.input[j].expand.plus(a.integral(clock.index));
        return cache[j]=a;
    }

    // A selected source bit can enter a visit through an arbitrary
    // finite observation. Products with elapsed time require the order
    // of the hits, so only the independent-of-time part can be counted.
    Series expand(Form f,Trial t=null) {
        if(t && !f.uses(t.bit)) t=null;
        if(!f.local) {
            if(!t) return Series([f],"(WalkNewton.Poly.fixed " ~ f.term ~ ")");
            auto a=t.linear(f);
            return Series([a.base],"(WalkNewton.Mixed.coin " ~ a.proof ~ ")",a.extra,a.other);
        }
        if(f.kind==K.current) {
            foreach(j,v;clock.slots) if(v is f) {
                auto cs=[clock.input[j].expand] ~ drift(j).c;
                return Series(cs,"(WalkNewton.Poly.eval " ~ terms(cs) ~ ")");
            }
            throw new OutsideWalk;
        }
        if(f.kind==K.add || f.kind==K.select && !(t && f.control.uses(t.bit)))
            return expand(f.l,t).join(expand(f.r,t),f.control);
        if(f.kind==K.mul) {
            if(!f.l.local && (!t || !f.l.uses(t.bit))) return expand(f.r,t).scale(f.l,true);
            if(!f.r.local && (!t || !f.r.uses(t.bit))) return expand(f.l,t).scale(f.r,false);
            if(t) throw new OutsideWalk;
            auto a=expand(f.l).normalized, b=expand(f.r).normalized;
            return Series(product(a.c,b.c),text("(WalkNewton.Poly.mul ",a.proof," ",b.proof,")"));
        }
        throw new OutsideWalk;
    }
}
