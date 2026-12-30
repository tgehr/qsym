// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.walkmean;

import qsym.walk;
import qsym.number : Rational, BigInt;
import std.conv : text;

struct Moment {
    string result, proof, pretty;
}

// Integrate from the innermost clock outwards. Parameters of one draw
// include all earlier clocks, so their products remain correlated when
// those clocks are eliminated in turn.
private struct Contraction {
    Clock clock;
    string[string] evidence;
    Form[string] moments;

    bool depends(Form f) {
        return f.uses(clock.index) || clock.trackHits && f.uses(clock.trial.hits);
    }

    // E[X^n choose(X,2)^t choose(X,k)] has denominator b^(n+2t+k)
    // before reduction. Build the binomial basis row in place. The
    // same recurrence is checked on naturals by PowerTable.exact.
    Rational positive(size_t n,size_t t,size_t s) {
        auto a=clock.q.numerator;
        auto b=clock.q.denominator-a;
        auto degree=n+2*t+s;
        auto row=new BigInt[degree+1];
        row[0]=BigInt(1);
        auto denominator=BigInt(1);
        foreach(k;0..degree) {
            row[k+1]=row[k]*a;
            denominator*=b;
        }
        foreach_reverse(end;2*t+s..degree)
            foreach(k;0..end+1)
                row[k]=b*k*row[k]+(k+1)*row[k+1];
        static size_t choose(size_t k) { return k?k*(k-1)/2:0; }
        foreach_reverse(j;0..t)
            foreach(k;0..2*j+s+1)
                row[k]=b*b*choose(k)*row[k]+b*k*(k+1)*row[k+1]+choose(k+2)*row[k+2];
        // Given X, the expected value of choose(hits,k) is
        // choose(X,k)*p^k. Raise the hit degree in the same basis.
        if(clock.trackHits) {
            auto c=clock.trial.p.numerator;
            auto m=clock.trial.p.denominator;
            auto power=BigInt(1);
            foreach(k;0..s+1) {
                row[k]*=power;
                power*=c;
            }
            foreach_reverse(end;0..s) {
                denominator*=m;
                foreach(k;0..end+1)
                    row[k]=b*m*k*row[k]+(k+1)*row[k+1];
            }
        }
        return Rational(row[0],denominator);
    }

    Form moment(size_t n,size_t t,size_t s,size_t u) {
        auto powers=text(n," ",t);
        if(clock.trackHits) powers~=text(" ",s," ",u);
        if(auto v=powers in moments) return *v;
        // Each factor (time - hits) is one finite difference. On the
        // supported counts, every intermediate moment is nonnegative.
        auto edge=new Rational[u+1];
        foreach(k;0..u+1) edge[k]=positive(n+u-k,t,s+k);
        foreach_reverse(end;0..u)
            foreach(k;0..end+1) edge[k]=edge[k]-edge[k+1];
        auto y=edge[0];
        auto table=clock.trackHits?"TrialMoments":"PowerTable";
        auto args=clock.trackHits?clock.args~" "~clock.trial.args:clock.args;
        auto term=text("(",table,".moment ",args," ",powers,")");
        auto x=Form.symbol(K.moment,term,y.toString);
        x.number=y;
        evidence[term]=text("(",table,".exact ",clock.trackHits?clock.jointArgs:clock.checked," ",powers,")");
        moments[powers]=x;
        return x;
    }

    string factor(Form f) {
        auto rule=clock.trackHits?"TrialRead.Factor":"Factor";
        if(!depends(f)) return text("(",rule,".fixed ",f.asReal,")");
        if(f is clock.index) return rule~".index";
        if(clock.trackHits && f is clock.trial.hits) return rule~".hits";
        if(clock.trackHits && f is clock.trial.misses) return rule~".misses";
        if(f.kind==K.choose && f.l is clock.index) return rule~".choose";
        if(!f.r) throw new OutsideWalk;
        if(f.kind==K.mul && !depends(f.r))
            return text("(",rule,".right ",factor(f.l)," ",f.r.asReal,")");
        return text("(",rule,f.kind==K.add?".add ":".mul ",factor(f.l)," ",factor(f.r),")");
    }

    // Each factor shifts its own degree or leaves a coefficient.
    // Multiplication composes both actions in source order.
    alias Table=Form delegate(size_t,size_t,size_t,size_t);
    Form contract(Form f, size_t n, size_t t, size_t s, size_t u, Table rest) {
        if(!depends(f)) return f.times(rest(n,t,s,u));
        if(f is clock.index) return rest(n+1,t,s,u);
        if(clock.trackHits && f is clock.trial.hits) return rest(n,t,s+1,u);
        if(clock.trackHits && f is clock.trial.misses) return rest(n,t,s,u+1);
        if(f.kind==K.choose && f.l is clock.index) return rest(n,t+1,s,u);
        if(f.kind==K.add) return contract(f.l,n,t,s,u,rest).plus(contract(f.r,n,t,s,u,rest));
        if(f.kind!=K.mul) throw new OutsideWalk;
        if(!depends(f.r)) return contract(f.l,n,t,s,u,rest).times(f.r);
        return contract(f.l,n,t,s,u,(k,w,j,v) => contract(f.r,k,w,j,v,rest));
    }

    // Substitute a stored choice once through the entire polynomial.
    // In particular b*b and two independent choices cannot be conflated.
    Form branch(Form f,Form bit) {
        if(f is clock.index) return bit;
        if(!f.uses(clock.index)) return f;
        if(f.kind==K.opposite) return Form.lit(bit.number.zero?"1":"0");
        if(!f.r) throw new OutsideWalk;
        return Form.binary(f.kind,branch(f.l,bit),branch(f.r,bit));
    }

    Form chance(Rational p) {
        auto args=text(p.numerator," ",p.denominator);
        auto term="(ratio " ~ args ~ ")";
        auto x=Form.symbol(K.moment,term,p.toString);
        x.number=p;
        evidence[term]="(Fraction.rat " ~ args ~ " (of_decide_eq_true rfl))";
        return x;
    }

    // Contract only the part that reads this coin. An independent
    // sum of many bits stays linear in size instead of enumerating
    // every possible outcome. Split a product only when both factors
    // read the bit, substituting the same value throughout.
    Form average(Form f,out string proof) {
        if(!depends(f)) {
            proof=text("(WalkChoice.meanFixed ",clock.checked," ",f.asReal,")");
            return f;
        }
        string x,y;
        if(f.kind==K.add) {
            auto a=average(f.l,x), b=average(f.r,y);
            proof=text("(WalkChoice.meanAdd ",x," ",y,")");
            return a.plus(b);
        }
        if(f.kind==K.mul && !depends(f.l)) {
            auto b=average(f.r,y);
            proof=text("(WalkChoice.meanLeft ",f.l.asReal," ",y,")");
            return f.l.times(b);
        }
        if(f.kind==K.mul && !depends(f.r)) {
            auto a=average(f.l,x);
            proof=text("(WalkChoice.meanRight ",x," ",f.r.asReal,")");
            return a.times(f.r);
        }
        auto value=chance(Rational(1)-clock.q).times(branch(f,Form.lit("0")))
            .plus(chance(clock.q).times(branch(f,Form.lit("1"))));
        proof="(Eq.refl " ~ value.asReal ~ ")";
        return value;
    }

    // Use one fraction witness for each maximal constant subtree. The
    // surrounding equality reconstructs the *printed* symbolic mean.
    struct Scalar {
        string fraction;
        Rational number;
        Form display;
        string eq;

        string witness() {
            return fraction?text("(Fraction.showAs ",fraction," ",number.numerator," ",
                number.denominator," (of_decide_eq_true rfl) rfl)"):eq;
        }
    }

    Scalar closed(string proof,Rational n) {
        auto term=text("(ratio ",n.numerator," ",n.denominator,")");
        return Scalar(proof,n,Form.symbol(K.moment,term,n.toString));
    }

    Scalar evaluate(Form x) {
        if(!x.r) {
            if(x.kind==K.literal) return closed(text("(Fraction.nat ",x.number,")"),x.number);
            if(x.kind==K.moment) return closed(evidence[x.name],x.number);
            if(x.kind!=K.parameter) throw new OutsideWalk;
            return Scalar(null,Rational.init,x,text("(Eq.refl ",x.asReal,")"));
        }
        auto a=evaluate(x.l), b=evaluate(x.r);
        bool add=x.kind==K.add;
        if(a.fraction && b.fraction) {
            auto n=add?a.number+b.number:a.number*b.number;
            auto h=text(add?"(Fraction.add ":"(Fraction.mul ",a.fraction," ",b.fraction,")");
            return closed(h,n);
        }
        auto eq=text(add?"(sumEq ":"(productEq ",a.witness," ",b.witness,")");
        if(a.fraction && a.number.zero || b.fraction && b.number.zero) {
            auto left=!!a.fraction;
            auto side=left?"Left":"Right";
            auto h=text("(Eq.trans ",eq," (",add?"addZero":"mulZero",side," _))");
            if(!add) return closed("(And.intro (of_decide_eq_true rfl) " ~ h ~
                " : Fraction _ 0 1)",Rational(0));
            return Scalar(null,Rational.init,left?b.display:a.display,h);
        }
        if(!add && a.fraction && a.number.one)
            return Scalar(null,Rational.init,b.display,text("(Eq.trans ",eq," (ratioLeft _))"));
        if(!add && b.fraction && b.number.one)
            return Scalar(null,Rational.init,a.display,text("(Eq.trans ",eq," (ratioRight _))"));
        return Scalar(null,Rational.init,Form.binary(x.kind,a.display,b.display),eq);
    }
}

Moment observe(Plan plan,string simple,string test,Form f,string castEq) {
    Contraction work;
    auto point="(some (.dirac " ~ simple ~ "))";
    auto proof=text("(atPoint ",simple," ",test," rfl ",castEq,")");
    foreach_reverse(i,clock;plan.clocks) if(plan.live[i]) {
        work.clock=clock;
        work.moments=null;
        auto binder=text("(fun ",clock.index.name," : ",clock.domain," => ");
        if(!work.depends(f)) {
            proof=clock.fixed(plan.series(point,i+1),test,f.asReal,proof);
            continue;
        }
        if(clock.coin) {
            proof=text("(WalkChoice.reads ",clock.args," ",binder,plan.series(point,i+1),") ",
                test," ",binder,f.asReal,") ",binder,proof,"))");
            string eq;
            f=work.average(f,eq);
            proof=text("(Reads.showAs ",proof," ",eq,")");
            continue;
        }
        auto read="readsPoly " ~ clock.checked;
        if(clock.trackHits) {
            read="TrialRead.readsPoly " ~ clock.jointArgs;
            binder=text("(fun ",clock.index.name," ",clock.trial.hits.name," : ℕ => ");
        }
        proof=text("(",read," ",
            binder,plan.series(point,i+1),") ",test," ",work.factor(f)," ",binder,proof,"))");
        f=work.contract(f,0,0,0,0,&work.moment);
    }
    auto s=work.evaluate(f);
    return Moment(s.display.asReal,text("(Reads.showAs ",proof," ",s.witness,")"),s.display.show);
}
