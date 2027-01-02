// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.walkordered;

import qsym.walk : Clock, Form, K, OutsideWalk, Trial, pair, projection;
import qsym.walkfactor : polynomialEquality;
import std.algorithm : sort;
import std.conv : text;

// Monomials in the displacements from the initial register values.
// Coefficients can depend on the label, parameters and previous draws.
private alias Powers=immutable(size_t)[];
private alias Polynomial=Form[Powers];

private Form times(Form a,Form b) {
    if(a.kind==K.literal) {
        if(a.number.zero) return a;
        if(a.number.one) return b;
        if(b.kind==K.literal) return Form.lit(text(a.number*b.number));
    }
    if(b.kind==K.literal) {
        if(b.number.zero) return b;
        if(b.number.one) return a;
    }
    return a.times(b);
}

private Form add(Form a,Form b) {
    if(!a || a.kind==K.literal && a.number.zero) return b;
    if(b.kind==K.literal) {
        if(b.number.zero) return a;
        if(a.kind==K.literal) return Form.lit(text(a.number+b.number));
    }
    return a.plus(b);
}

private void insert(ref Polynomial p,Powers m,Form c) {
    if(c.kind==K.literal && c.number.zero) return;
    p[m]=add(p.get(m,null),c);
}

private struct Basis {
    Form[] slots,seeds;
    Polynomial[] images;
    Polynomial[Powers] increments;
    size_t work;

    void charge(size_t n) {
        if(n>Form.budget-work) throw new OutsideWalk;
        work+=n;
    }

    Polynomial multiply(Polynomial a,Polynomial b) {
        Polynomial p;
        auto ys=b.keys.sort;
        foreach(x;a.keys.sort) foreach(y;ys) {
            charge(x.length+y.length+1);
            auto terms=(x ~ y).dup;
            terms.sort;
            insert(p,terms.idup,times(a[x],b[y]));
        }
        return p;
    }

    Polynomial read(Form f) {
        charge(1);
        foreach(j,x;slots) if(x is f) return [[j].idup:Form.lit("1")];
        if(f.kind==K.add || f.kind==K.mul) {
            auto a=read(f.l), b=read(f.r);
            if(f.kind==K.mul) return multiply(a,b);
            foreach(m,c;b) insert(a,m,c);
            return a;
        }
        foreach(x;slots) if(f.uses(x)) throw new OutsideWalk;
        Polynomial c;
        insert(c,null,f);
        return c;
    }

    // Separate the carried copy of each register. Evaluate its increment
    // at seed+d to obtain the recurrence on displacements without subtraction.
    void build(Form[] source) {
        Polynomial[] shifted;
        foreach(j,x;seeds) {
            Polynomial p;
            insert(p,null,x);
            insert(p,[j].idup,Form.lit("1"));
            shifted~=p;
        }
        foreach(j,x;source) {
            auto terms=read(x);
            auto key=[j].idup;
            auto copy=terms.get(key,null);
            if(!copy || copy.kind!=K.literal || !copy.number.one) throw new OutsideWalk;
            terms.remove(key);
            Polynomial p;
            insert(p,key,copy);
            foreach(m;terms.keys.sort) {
                Polynomial product;
                insert(product,null,terms[m]);
                foreach(k;m) product=multiply(product,shifted[k]);
                foreach(h,c;product) insert(p,h,c);
            }
            images~=p;
        }
    }

    // Each monomial carries itself with coefficient one. The other
    // terms describe its change over a single visit.
    Polynomial delta(Powers m) {
        if(auto v=m in increments) return *v;
        Polynomial p;
        insert(p,null,Form.lit("1"));
        foreach(j;m) p=multiply(p,images[j]);
        auto diag=p.get(m,null);
        if(!diag || diag.kind!=K.literal || !diag.number.one) throw new OutsideWalk;
        p.remove(m);
        increments[m]=p;
        return p;
    }
}

private Form evaluate(Polynomial p,Form[] args,Form initial=null) {
    auto result=initial;
    foreach(m;p.keys.sort) {
        auto t=p[m];
        foreach(j;m) t=times(t,args[j]);
        result=add(result,t);
    }
    return result?result:Form.lit("0");
}

// A suffix is a polynomial function of the incoming displacement d.
// Row j stores its value at d=0 plus coefficients of the nonconstant
// monomials. The coefficient of d[j] is always one and needs no slot.
// Appending an earlier visit on the right preserves the original order.
package final class Ordered {
    private Polynomial[] rows,images;
    private size_t n;
    private Form[] seed,raw,visible;
    private size_t[] kept;
    private bool[] normalize;
    private bool[] omitted;
    private size_t copies;
    private Form[] actual;

    bool mixed() { return n < omitted.length; }

    bool forward(size_t j) {
        return j<omitted.length?omitted[j]:mixed && j>=copies && j<copies+n;
    }

    private Form label;
    private Trial[] trials;
    Form[] next;

    // Expose additive updates through conditional branches. The source
    // retains each original join and the drift witness relates the two.
    private static Form additive(Form update,Form slot,out string proof,bool expanded=false) {
        auto d=update.drift(slot,proof,!expanded);
        if(expanded) proof=text("(",proof," ",slot.expand.term,")");
        return slot.plus(d);
    }

    // Keep the largest closed triangular projection. A row with an
    // unsolved back edge must not poison unrelated rows. Other registers
    // are carried forward without requiring a solution for them.
    private Form[] project(Clock c,Form[] step) {
        auto work=step.dup;
        auto slots=c.slots[0..step.length];
        omitted=new bool[step.length];
        auto joins=new bool[step.length];
        bool conditional(Form f) {
            return f.kind==K.select || f.r && (conditional(f.l) || conditional(f.r));
        }
        foreach(j,x;slots) {
            try {
                if(conditional(step[j])) {
                    string h;
                    work[j]=additive(step[j],x,h);
                    joins[j]=true;
                }
                Basis check;
                check.slots=slots;
                auto coeff=check.read(work[j]).get([j].idup,null);
                if(!coeff || coeff.kind!=K.literal || !coeff.number.one) omitted[j]=true;
            } catch(OutsideWalk) { omitted[j]=true; }
            if(omitted[j]) work[j]=x;
        }
        if(trials.length) {
            auto i=Form.symbol(K.current,"visitI"), j=Form.symbol(K.current,"visitJ");
            Form[] act(Form visit,string bits,Form[] state) {
                return instantiate(work,slots,state,label,visit,trials,bits);
            }
            auto a=act(i,"early",act(j,"late",slots));
            auto b=act(i,"late",act(j,"early",slots));
            foreach(k,x;slots) if(!omitted[k]) {
                try {
                    if(!polynomialEquality(a[k],b[k])) omitted[k]=true;
                } catch(OutsideWalk) { omitted[k]=true; }
            }
        }
        auto seen=new bool[step.length];
        bool keep(size_t j) {
            if(seen[j]) return !omitted[j];
            seen[j]=true;
            if(omitted[j]) return false;
            omitted[j]=true;
            foreach(k,x;slots) if(j!=k && step[j].uses(x) && !keep(k)) return false;
            omitted[j]=false;
            return true;
        }
        Form[] result;
        foreach(j,x;slots) if(keep(j)) {
            kept~=j;
            visible~=x;
            seed~=c.input[j];
            raw~=step[j];
            result~=work[j];
            normalize~=joins[j];
        }
        return result;
    }

    this(Clock c,Form[] step,Form position,Trial[] draws) {
        label=position;
        trials=draws;
        auto selected=project(c,step);
        n=kept.length;
        auto tick=c.slots[$-1];
        Basis basis;
        basis.slots=visible;
        basis.seeds=seed;
        basis.build(selected);
        images=basis.images;
        c.slots=c.slots[0..$-1].dup;
        c.input=c.input[0..$-1].dup;
        next=c.slots.dup;
        foreach(j,x;basis.slots) {
            Polynomial row, drift;
            auto key=[j].idup;
            row[key]=Form.lit("1");
            Powers[] work=[key];
            size_t[] targets=[j];
            for(size_t a=0;a<work.length;++a) {
                auto m=work[a];
                auto delta=basis.delta(m);
                foreach(h;delta.keys.sort) {
                    basis.charge(1);
                    insert(drift,h,times(row[m],delta[h]));
                    if(!h.length || h in row) continue;
                    auto slot=Form.symbol(K.current,null);
                    targets~=c.slots.length;
                    row[h]=slot;
                    work~=h;
                    c.slots~=slot;
                    c.input~=Form.lit("0");
                    next~=slot;
                }
            }
            Powers constant;
            if(auto d=constant in drift) next[kept[j]]=x.plus(*d);
            foreach(i;1..work.length) {
                auto k=targets[i];
                next[k]=next[k].plus(drift[work[i]]);
            }
            rows~=row;
        }
        if(mixed) {
            // The omitted rows may read any register. Give those reads a
            // forward copy of each projected register on the same draws.
            // This is private proof state, never an extra random sample.
            copies=c.slots.length;
            actual=c.slots[0..step.length].dup;
            foreach(k,j;kept) {
                auto slot=Form.symbol(K.current,null);
                actual[j]=slot;
                c.slots~=slot;
                c.input~=seed[k];
            }
            auto point=Form.binary(K.downAt,c.limit,tick);
            auto forwardStep=instantiate(step,visible,c.slots[copies..$],label,point);
            foreach(j,drop;omitted) if(drop) next[j]=forwardStep[j];
            foreach(j;kept) next~=forwardStep[j];
        }
        c.slots~=tick;
        c.input~=Form.lit("0");
        next~=tick.plus(Form.lit("1"));
        foreach(j,v;c.slots) v.name=projection(c.binder,j,c.slots.length);
    }

    private Form[] tuple(string name) {
        Form[] result;
        foreach(j;0..n) result~=Form.symbol(K.parameter,projection(name,j,n));
        return result;
    }

    private Form[] shifted(Form[] d) {
        Form[] result;
        foreach(j,x;d) result~=seed[j].plus(x);
        return result;
    }

    private static string render(Form[] xs) {
        string[] ts;
        foreach(x;xs) ts~=x.expand.term;
        return pair(ts);
    }

    // The new trajectory reconstructs the original state at every
    // depth. At the exit the ordered rows agree with their forward
    // copies, so we can expose all the original fields to the next loop.
    private string simulation(Clock c,string valueType) {
        auto count=omitted.length;
        auto shadow=c.input.dup;
        shadow[0..count]=actual[];
        shadow[$-1]=c.slots[$-1];

        auto outState=c.slots[0..count];
        auto replace=outState.dup;
        auto v=tuple("vis");
        foreach(k,j;kept) replace[j]=v[k];
        auto put=new Form[c.slots.length];
        put[]=Form.lit("0");
        string[] types;
        foreach(j;0..count) {
            types~="ℕ";
            put[j]=Form.symbol(K.parameter,projection("outState",j,count));
        }
        auto bind=text(" (fun ",c.binder," : ",c.ty," => ");
        return text(bind,render(shadow),")",bind,render(outState),")",
            " (fun outState : ",pair(types," × ")," => ",render(put),") rfl (fun _ _ => rfl)",
            " (fun ",c.binder," h => congrArg (fun vis : ",valueType," => ",render(replace),") h)");
    }

    // Check the commuting square at each update, including a separate
    // adjacent exchange test for *draws* with the index labels fixed.
    // Every equality used in ordinary evaluation is also checked in Lean.
    string witness(Clock c,string bitsType,bool expanded) {
        Form[] d=tuple("displ"), zeros, f, decode;
        string[] types;
        foreach(j;0..n) {
            types~="ℕ";
            zeros~=Form.lit("0");
            f~=evaluate(images[j],d);
            decode~=evaluate(rows[j],d,visible[j]);
        }
        auto valueType=n?pair(types," × "):"Unit";
        auto seeded=shifted(d);
        auto i=Form.symbol(K.current,"visitI"), j=Form.symbol(K.current,"visitJ");
        Form[] act(Form visit,string bits,Form[] values) {
            return instantiate(f,d,values,label,visit,trials,bits);
        }
        auto image=act(label,"batchValue",d);
        auto actual=instantiate(raw,visible,seeded,label,label,trials,"batchValue");
        auto joins=new string[n];
        foreach(k,join;normalize) if(join)
            actual[k]=additive(actual[k],seeded[k],joins[k],expanded);
        auto hs=equalities(actual,shifted(image),expanded,joins);
        auto hd=equalities(instantiate(decode,c.slots,c.input),seeded,expanded);
        auto hp=equalities(instantiate(decode,d,zeros),visible,expanded);
        auto updates=instantiate(next,null,null,label,label,trials,"batchValue");
        auto comp=equalities(instantiate(decode,c.slots,updates),instantiate(decode,d,image),expanded);
        auto comm=equalities(act(i,"early",act(j,"late",d)),
            act(i,"late",act(j,"early",d)),expanded);
        if(!expanded) return null;

        auto v=tuple("vis");
        auto embed=new Form[c.slots.length];
        embed[]=Form.lit("0");
        foreach(k,jj;kept) embed[jj]=v[k];
        auto body=instantiate(raw,visible,v,label,label,trials,"batchValue");
        auto bind=text(" (",label.name," : ℕ) (batchValue : ",bitsType,") ");
        auto state=text(" (",c.binder," : ",c.ty,") ");
        auto arg=text(" (displ : ",valueType,") ");
        return text(" (fun",state,"=> ",render(visible),")",
            mixed?"":text(" (fun vis : ",valueType," => ",render(embed),")")," ",render(zeros),
            " (fun",arg,"=> ",render(seeded),")",
            " (fun",bind,arg,"=> ",render(image),")",
            " (fun",state,arg,"=> ",render(decode),") rfl",
            " (fun",bind,state,arg,"sourceEq => Eq.trans (congrArg (fun vis : ",valueType,
                " => ",render(body),") sourceEq) ",hs,")",
            " (fun displ => ",hd,") (fun ",c.binder," => ",hp,")",
            " (fun",bind,state,arg,"=> ",comp,")",
            " (fun visitI visitJ early late displ => ",comm,")",
            mixed?simulation(c,valueType):"");
    }
}

// Simultaneously substitute registers, a visit label and an arbitrary
// tuple of draw results. Captures belong to the enclosing scope.
package Form[] instantiate(Form[] forms,Form[] vars,Form[] values,
        Form position=null,Form label=null,Trial[] draws=null,string bits=null) {
    Form[Form] env;
    if(position) env[position]=label;
    foreach(j,x;vars) env[x]=values[j];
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
        auto a=visit(f.l), b=visit(f.r), t=f.control?visit(f.control):null;
        auto v=a is f.l && b is f.r && t is f.control?f:f.rebuild(a,b,t);
        env[f]=v;
        return v;
    }
    Form[] result;
    foreach(f;forms) result~=visit(f);
    return result;
}

package string equalities(Form[] x,Form[] y,bool expanded,string[] before=null) {
    if(!x.length) return "rfl";
    string proof;
    foreach_reverse(k;0..x.length) {
        auto a=expanded?x[k].expand:x[k], b=expanded?y[k].expand:y[k];
        auto h=polynomialEquality(a,b);
        if(!h) throw new OutsideWalk;
        if(before && before[k]) h=text("(Eq.trans ",before[k]," ",h,")");
        proof=proof?text("(GeometricScope.parallel ",h," ",proof,")"):h;
    }
    return proof;
}
