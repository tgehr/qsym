// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.walkreverse;

import qsym.walk : Clock, Form, K, OutsideWalk, Trial, pair, projection;
import qsym.walkordered : Ordered, equalities, instantiate;
import qsym.walkmask : sampleStep, probeBatch;
import qsym.walkrange : positive;
import std.conv : text;

// A descending counter generally has negative differences. Try reversing
// just the sequence of indices, leaving the draws and their order intact.
// The two-step check covers the entire state, including hidden registers.
package final class Reversal {
    private Form position, start;
    private Form[] original;
    private Trial[] draws;
    private Ordered suffix;
    bool ordered() { return suffix !is null; }

    bool forward(size_t j) { return ordered && suffix.forward(j); }

    // A forward row using the original descending label is not a
    // polynomial in the increasing clock. Keep it in the orbit while
    // allowing independent forward rows to use the normal path solver.
    Form[] project(Form[] step,Form tick) {
        if(!ordered || !suffix.mixed) return step;
        auto visible=step.dup;
        foreach(j,ref x;visible) if(forward(j) && x.uses(tick)) x=null;
        return visible;
    }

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
        auto ascending=start.plus(tick.times(f.control));
        try commute(c,false);
        catch(OutsideWalk) {
            // Keep the original registers in the same positions. Auxiliary
            // coefficients are private to the proof and the transformed path.
            suffix=new Ordered(c,step,position,draws);
            original=step ~ c.slots[step.length..$-1] ~ tick.plus(Form.lit("1"));
            suffix.witness(c,null,false);
            return instantiate(suffix.next,null,null,position,ascending);
        }
        return apply(c,ascending,null,c.slots);
    }

    private Form[] apply(Clock c,Form label,string bits,Form[] state) {
        return instantiate(original,c.slots,state,position,label,draws,bits);
    }

    private string commute(Clock c,bool expanded) {
        auto i=Form.symbol(K.current,"visitI"), j=Form.symbol(K.current,"visitJ");
        auto x=apply(c,i,"late",apply(c,j,"early",c.slots));
        auto y=apply(c,j,"late",apply(c,i,"early",c.slots));
        return equalities(x,y,expanded);
    }

    string source(Clock c) {
        auto point=Form.binary(K.downAt,c.limit,c.slots[$-1]).term;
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
        auto head=text("(WalkReverse.",ordered?(suffix.mixed?"orderedWith":"ordered"):"reverse",
            " (σ := ",c.ty,") (P := Program ",c.ty,") (E := ",tuple,
            ") repeatLoop (fun _ _ _ _ => rfl) ",f.term," ",a," ",b," ",reflect,
            " (fun ",c.binder," : ",c.ty," => ",c.slots[$-1].term,") (fun resume => ",draw,") ",step);
        if(ordered) {
            string[] right;
            foreach(v;instantiate(suffix.next,null,null,position,position,draws,"batchValue"))
                right~=v.expand.term;
            return text(head," (fun ",position.name," (batchValue : ",tuple,") (",c.binder,
                " : ",c.ty,") => ",pair(right),") (fun _ _ _ => rfl) (fun _ _ _ => rfl) ",
                pair(initial)," rfl (fun st => ret (some st)) (fun p => p.run) (fun _ => rfl) ",
                probeBatch(draws,pair(vars)),suffix.witness(c,tuple,true),")");
        }
        return text(head," (fun _ _ _ => rfl) (fun visitI visitJ late early ",c.binder," => ",
            commute(c,true),") ",pair(initial)," rfl (fun st => ret (some st)))");
    }
}
