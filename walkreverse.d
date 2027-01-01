// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.walkreverse;

import qsym.walk : Clock, Form, K, OutsideWalk, Trial, pair, projection;
import qsym.walkfactor : polynomialEquality;
import qsym.walkmask : sampleStep;
import qsym.walkrange : positive;
import std.conv : text;

// A descending counter generally has negative differences. Try reversing
// just the sequence of indices, leaving the draws and their order intact.
// The two-step check covers the entire state, including hidden registers.
package final class Reversal {
    private Form position, start;
    private Form[] original;
    private Trial[] draws;

    static bool needed(Form[] step,Form index) {
        foreach(f;step) if(f.uses(index)) return true;
        return false;
    }

    Form[] prepare(Clock c,Form[] step,Form index) {
        position=index;
        draws=c.trials.dup;
        foreach(t;draws) foreach(g;t.guards) if(g.test.local) throw new OutsideWalk;
        // Keep a tick, rather than a raw index, in both states. The tick
        // is equal after both traversals, even for an empty range.
        c.input~=Form.lit("0");
        auto tick=Form.symbol(K.current,null);
        c.slots~=tick;
        foreach(j,f;c.slots) f.name=projection(c.binder,j,c.slots.length);
        original=step ~ tick.plus(Form.lit("1"));
        auto f=c.limit;
        start=Form.range(K.first,f.r,f.l,f.control,!!(f.order&2),!!(f.order&1),false);
        // Require a witness for ordinary evaluation as well as export.
        commute(c,false);
        return apply(c,start.plus(tick.times(f.control)),null,c.slots);
    }

    private Form[] apply(Clock c,Form label,string bits,Form[] state) {
        Form[Form] env;
        env[position]=label;
        foreach(j,x;c.slots) env[x]=state[j];
        if(bits) foreach(j,t;draws)
            env[t.bit]=Form.symbol(K.bit,projection(bits,j,draws.length));
        Form visit(Form f) {
            if(auto p=f in env) return *p;
            if(!f.r) {
                if(f.kind==K.opposite) {
                    auto v=Form.symbol(K.opposite,null);
                    v.l=visit(f.l);
                    return v;
                }
                return f;
            }
            auto a=visit(f.l), b=visit(f.r);
            auto v=f.kind==K.select?Form.select(visit(f.control),a,b):Form.binary(f.kind,a,b);
            env[f]=v;
            return v;
        }
        Form[] result;
        foreach(f;original) result~=visit(f);
        return result;
    }

    private string commute(Clock c,bool expanded) {
        auto i=Form.symbol(K.current,"visitI"), j=Form.symbol(K.current,"visitJ");
        auto x=apply(c,i,"late",apply(c,j,"early",c.slots));
        auto y=apply(c,j,"late",apply(c,i,"early",c.slots));
        string proof;
        foreach_reverse(k;0..x.length) {
            auto a=expanded?x[k].expand:x[k], b=expanded?y[k].expand:y[k];
            auto h=polynomialEquality(a,b);
            if(!h) throw new OutsideWalk;
            proof=proof?text("(GeometricScope.parallel ",h," ",proof,")"):h;
        }
        return proof;
    }

    string source(Clock c) {
        auto f=c.limit;
        auto point=text("(WalkRange.downAt ",f.l.term," ",f.r.term," ",f.control.term,
            " ",!!(f.order&1)," ",!!(f.order&2)," ",c.slots[$-1].term,")");
        string[] update;
        foreach(v;original) update~=v.term;
        return text("let ",position.name," := ",point,"; again ",pair(update));
    }

    string equality(Clock c) {
        auto f=c.limit.expand;
        auto s=f.control;
        auto hs=positive(s);
        if(!hs) throw new OutsideWalk;
        auto bounds=text(f.l.term," ",f.r.term," ",s.term);
        auto flags=text(" ",!!(f.order&1)," ",!!(f.order&2));
        auto a=text("(WalkRange.downAt ",bounds,flags,")");
        auto b=text("(fun tick : ℕ => ",start.expand.term," + tick * ",s.term,")");
        auto reflect=text("(WalkRange.reflect ",bounds," ",hs,flags,")");
        string[] types, vars, updates, initial;
        foreach(t;draws) {
            types~="Bool";
            vars~=t.bit.name;
        }
        auto tuple=types.length?pair(types," × "):"Unit";
        auto draw="resume " ~ pair(vars);
        foreach_reverse(t;draws) draw=sampleStep(t,draw,true);
        foreach(v;apply(c,position,"batchValue",c.slots)) updates~=v.expand.term;
        foreach(v;c.input) initial~=v.expand.term;
        auto step=text("(fun ",position.name," (batchValue : ",tuple,") (",c.binder," : ",c.ty,") => ",
            pair(updates),")");
        return text("(WalkReverse.reverse (σ := ",c.ty,") (P := Program ",c.ty,") (E := ",tuple,
            ") repeatLoop (fun _ _ _ _ => rfl) ",f.term," ",a," ",b," ",reflect,
            " (fun ",c.binder," : ",c.ty," => ",c.slots[$-1].term,") (fun resume => ",draw,") ",step,
            " (fun _ _ _ => rfl) (fun visitI visitJ late early ",c.binder," => ",commute(c,true),") ",
            pair(initial)," rfl (fun st => ret (some st)))");
    }
}
