// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.familykernel;

import std.conv : text;

// A type abstraction can range over carriers which cannot be represented
// by one Binding.Ty. Keep its argument abstract until instantiation. This
// fragment has checked computations and pure values, including closures.
// Binders have distinct keys even when their printed names coincide.
struct Binder {
    string key, name;
}

// Render at the instantiated result type, independently of names in a
// polymorphic definition that might already have been specialized.
struct Signature {
    string carrier, domain, parameter;
}

final class Term {
    private enum Op { symbol, project, lambda, apply, local, bind, point, fault }
    private Op op;
    private Binder binder;
    private Term left, right;

    private this(Op op, Binder binder, Term left=null, Term right=null) {
        this.op=op;
        this.binder=binder;
        this.left=left;
        this.right=right;
    }

    static Term symbol(Binder x) { return new Term(Op.symbol,x); }
    static Term project(Term tuple, string path, string index) {
        return new Term(Op.project,Binder(path,index),tuple);
    }
    static Term lambda(Binder x, Term body) { return new Term(Op.lambda,x,body); }
    static Term apply(Term f, Term v) { return new Term(Op.apply,Binder.init,f,v); }
    static Term local(Binder x, Term v, Term body) { return new Term(Op.local,x,v,body); }
    static Term bind(Binder x, Term d, Term rest) { return new Term(Op.bind,x,d,rest); }
    static Term point(Term v) { return new Term(Op.point,Binder.init,v); }
    static Term fault() { return new Term(Op.fault,Binder.init); }
}

struct Normal {
    string view, lean, proof;
    string value;
    bool failure;
    bool valid() const { return proof.length!=0; }
}

// Evaluate to a head first. In particular, a failed invocation of a
// returned function does not make constructing that function fail.
private final class Scope {
    Scope outer;
    string key;
    Head value;
    this(Scope outer, string key, Head value) {
        this.outer=outer;
        this.key=key;
        this.value=value;
    }
}

private struct Head {
    Term term;
    Scope env;
    // Proof frames belong to the computation, never to the resulting
    // value. The outermost frame comes first, including when a nested
    // computation faults before its continuation can run.
    string[] frames;

    string proof(string terminal="rfl") {
        foreach_reverse(s;frames) terminal=s ~ terminal ~ ")";
        return terminal;
    }
}

private struct Evaluator {
    size_t fuel;
    Signature[] signature;
    bool[string] used;
    alias Op=Term.Op;

    Head head(Term t, Scope env, uint depth) {
        if(!t || !fuel || depth>256) return Head.init;
        --fuel;
        final switch(t.op) {
        case Op.symbol:
            for(auto s=env;s;s=s.outer) if(s.key==t.binder.key) return s.value;
            return Head(t);
        case Op.project:
            auto tuple=head(t.left,env,depth+1);
            if(!tuple.term || tuple.frames.length || tuple.term.op!=Op.symbol) return Head.init;
            auto pair=tuple.term.binder;
            return Head(Term.symbol(Binder("(" ~ pair.key ~ t.binder.key ~ ")",
                pair.name ~ "[" ~ t.binder.name ~ "]")));
        case Op.lambda: case Op.fault: return Head(t,env);
        case Op.point: return head(t.left,env,depth+1);
        case Op.apply:
            auto f=head(t.left,env,depth+1);
            if(!f.term || f.frames.length || f.term.op!=Op.lambda) return Head.init;
            auto v=head(t.right,env,depth+1);
            if(!v.term || v.frames.length || v.term.op==Op.fault) return Head.init;
            return head(f.term.left,new Scope(f.env,f.term.binder.key,v),depth+1);
        case Op.local: case Op.bind:
            auto v=head(t.left,env,depth+1);
            if(!v.term) return Head.init;
            if(v.term.op==Op.fault) {
                if(t.op!=Op.bind) return Head.init;
                v.frames="(stopChecked " ~ v.frames;
                return v;
            }
            auto bare=Head(v.term,v.env);
            auto k=head(t.right,new Scope(env,t.binder.key,bare),depth+1);
            if(t.op==Op.bind) k.frames=("(resume " ~ v.proof() ~ " ") ~ k.frames;
            else if(v.frames.length) return Head.init;
            return k;
        }
    }

    Normal quote(Term t, Scope env, uint depth) {
        if(depth>=signature.length) return Normal.init;
        auto sig=signature[depth];
        auto v=head(t,env,depth);
        if(!v.term) return Normal.init;
        if(v.term.op==Op.fault)
            return Normal("δ(Λ(x:" ~ sig.carrier ~ "). 0)","RankedRows.fault",v.proof(),null,true);
        auto x=v.term.binder;
        string view=x.name, value=x.key, proof="rfl";
        if(v.term.op==Op.lambda) {
            if(!sig.domain) return Normal.init;
            if(sig.parameter) x.name=sig.parameter;
            else while(x.name in used) x.name~="'";
            used[x.name]=true;
            auto arg=Head(Term.symbol(x));
            auto body=quote(v.term.left,new Scope(v.env,x.key,arg),depth+1);
            if(!body.valid) return Normal.init;
            view=text("λ(",x.name,":",sig.domain,"). ",body.view);
            value=text("(fun ",x.key," => ",body.lean,")");
            if(body.proof!="rfl")
                proof=text("(congrArg RankedRows.point (funext fun ",x.key," => ",body.proof,"))");
        }
        return Normal("δ(" ~ view ~ ")","RankedRows.point " ~ value,v.proof(proof),value);
    }
}

Normal normalizeFamily(Term t, Signature[] signature, string[] parameters) {
    auto e=Evaluator(4096,signature);
    foreach(p;parameters) e.used[p]=true;
    return e.quote(t,null,0);
}
