// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.walkmask;

import qsym.walk : Trial, Form, K, OutsideWalk;
import std.conv : text;

// A draw's scope is a conjunction of decisions made before that draw.
// Keep references to the values at the branch, not the final registers.
struct Guard {
    Form test;
    bool yes;
}

private string condition(Guard[] guards,string delegate(Form) render) {
    string active;
    foreach(g;guards) {
        auto h=text("(decide (",render(g.test)," ≠ 0))");
        if(!g.yes) h="(!" ~ h ~ ")";
        active=active?"(" ~ active ~ " && " ~ h ~ ")":h;
    }
    return active?active:"true";
}

// Retain the conditional draw in the source. The unused arm takes a
// placeholder value, which must be proved irrelevant to the transition.
string sampleStep(Trial t,string resume,bool expanded=false) {
    auto coin=text("(PSI.flip ",t.rate," (admissible ",t.args," (of_decide_eq_true rfl)))");
    auto k=text("(fun ",t.bit.name," : Bool => ",resume,")");
    if(!t.guards.length) return text("sample ",coin," (fun ",t.bit.name," => ",resume,")");
    auto test=condition(t.guards,(Form f) => expanded?f.expand.term:f.term);
    return text("(let cont := ",k,"; (⟨if ",test," then (sample ",coin,
        " cont).run else (cont false).run⟩ : Program _))");
}

string schedule(Trial[] ts) {
    string plan="()";
    foreach_reverse(t;ts) {
        auto active=condition(t.guards,(Form f) => f.expand.term);
        plan=text("(",active,",fun ",t.bit.name," : Bool => ",plan,")");
    }
    return plan;
}

// Along a selected branch every draw used there is active. This
// induction follows the value expression, avoiding a truth table over
// all guards or all branches of the whole program.
private struct Alignment {
    Trial[] ts;
    string[Form] forced;

    // A mask changes only references to guarded draws in this batch.
    // A captured counter, alignment expression or earlier batch needs
    // no traversal or assumption about the head operation.
    bool affected(Form f) {
        foreach(bit;forced.byKey) if(f.uses(bit)) return true;
        return false;
    }

    string value(Form f) {
        if(!affected(f)) return f.term;
        if(auto name=f in forced) return "(" ~ *name ~ ".toNat)";
        if(!f.r) return f.term;
        if(f.kind==K.select) return text("(TrialPath.select ",value(f.control)," ",
            value(f.l)," ",value(f.r),")");
        return f.applied(value(f.l),value(f.r));
    }

    string bind() {
        string lets;
        foreach(t;ts) if(t.guards.length) {
            auto test=condition(t.guards,(Form f) => value(f.expand));
            auto name="actual" ~ t.bit.name;
            lets~=text("let ",name," := if ",test," then ",t.bit.name," else false; ");
            forced[t.bit]=name;
        }
        return lets;
    }

    string prove(Form f,Guard[] facts=null) {
        if(!affected(f)) return text("(Eq.refl ",f.term,")");
        if(f in forced) {
            foreach(t;ts) if(t.bit is f) {
                string active;
                foreach(g;t.guards) {
                    string h;
                    foreach(i,r;facts) if(r.yes==g.yes && r.test.term==g.test.expand.term) {
                        h=text("arm",i);
                        break;
                    }
                    if(!h) throw new OutsideWalk;
                    if(!g.yes) h="(MaskMap.negative " ~ h ~ ")";
                    active=active?text("(MaskMap.both ",active," ",h,")"):h;
                }
                return text("(MaskMap.used ",t.bit.name," ",active,")");
            }
        }
        if(!f.r) return text("(Eq.refl ",f.term,")");
        if(f.kind==K.select) {
            auto test=f.control;
            string arm(bool yes, Form side) {
                auto sub=prove(side,facts ~ Guard(test,yes));
                return text("(fun arm",facts.length," : decide (",value(test)," ≠ 0) = ",
                    yes?"true":"false"," => ",sub,")");
            }
            return text("(MaskMap.branch ",prove(test,facts)," ",arm(true,f.l)," ",arm(false,f.r),")");
        }
        return text("(congrArg₂ ",f.binaryOp," ",
            prove(f.l,facts)," ",prove(f.r,facts),")");
    }
}

string alignStep(Trial[] ts,Form[] selected,string map) {
    auto work=Alignment(ts);
    auto lets=work.bind();
    string eq;
    foreach_reverse(f;selected) {
        auto h=work.prove(f);
        eq=eq?text("(GeometricScope.parallel ",h," ",eq,")"):h;
    }
    if(!eq) return "rfl";
    if(map) eq=text("(Eq.trans ",eq," (",map,"))");
    return lets ~ eq;
}

// Moving deterministic work across an entire tuple of random draws
// preserves probes even for a draw guarded by an earlier bit.
package string probeBatch(Trial[] ts,string args) {
    auto h="traceEq " ~ args;
    auto l="leftRun " ~ args, r="rightRun " ~ args;
    foreach_reverse(t;ts) {
        auto test=condition(t.guards,(Form f) => f.expand.term);
        auto coin=text("(PSI.flip ",t.rate," (admissible ",t.args," (of_decide_eq_true rfl)))");
        auto bind=text("(fun ",t.bit.name," : Bool => ");
        h=text("WalkReverse.branch probeTest ",test," ",coin,".run ",
            bind,"(",l,").run) ",bind,"(",r,").run) ",bind,h,")");
        l=sampleStep(t,l,true);
        r=sampleStep(t,r,true);
    }
    return text("(fun probeTest leftRun rightRun traceEq => ",h,")");
}
