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

    // E[X^n choose(X,2)^t choose(X,k)] has denominator b^(n+2t+k)
    // before reduction. Build the binomial basis row in place. The
    // same recurrence is checked on naturals by PowerTable.exact.
    Form moment(size_t n,size_t t) {
        auto powers=text(n," ",t);
        if(auto v=powers in moments) return *v;
        auto a=clock.q.numerator;
        auto b=clock.q.denominator-a;
        auto degree=n+2*t;
        auto row=new BigInt[degree+1];
        row[0]=BigInt(1);
        auto denominator=BigInt(1);
        foreach(k;0..degree) {
            row[k+1]=row[k]*a;
            denominator*=b;
        }
        foreach_reverse(end;2*t..degree)
            foreach(k;0..end+1)
                row[k]=b*k*row[k]+(k+1)*row[k+1];
        static size_t choose(size_t k) { return k?k*(k-1)/2:0; }
        foreach_reverse(j;0..t)
            foreach(k;0..2*j+1)
                row[k]=b*b*choose(k)*row[k]+b*k*(k+1)*row[k+1]+choose(k+2)*row[k+2];
        auto y=Rational(row[0],denominator);
        auto term=text("(PowerTable.moment ",clock.args," ",powers,")");
        auto x=Form.symbol(K.moment,term,y.toString);
        x.number=y;
        evidence[term]=text("(PowerTable.exact ",clock.checked," ",powers,")");
        moments[powers]=x;
        return x;
    }

    string factor(Form f) {
        if(!f.uses(clock.index)) return text("(Factor.fixed ",f.asReal,")");
        if(f is clock.index) return "Factor.index";
        if(f.kind==K.choose && f.l is clock.index) return "Factor.choose";
        if(!f.r) throw new OutsideWalk;
        if(f.kind==K.mul && !f.r.uses(clock.index))
            return text("(Factor.right ",factor(f.l)," ",f.r.asReal,")");
        return text(f.kind==K.add?"(Factor.add ":"(Factor.mul ",factor(f.l)," ",factor(f.r),")");
    }

    // Apply the very same factor actions to an expression of the mean.
    // A time factor shifts the degree. Other factors are held fixed,
    // and multiplication composes the two actions in source order.
    alias Table=Form delegate(size_t,size_t);
    Form contract(Form f, size_t n, size_t t, Table rest) {
        if(!f.uses(clock.index)) return f.times(rest(n,t));
        if(f is clock.index) return rest(n+1,t);
        if(f.kind==K.choose && f.l is clock.index) return rest(n,t+1);
        if(f.kind==K.add) return contract(f.l,n,t,rest).plus(contract(f.r,n,t,rest));
        if(f.kind!=K.mul) throw new OutsideWalk;
        if(!f.r.uses(clock.index)) return contract(f.l,n,t,rest).times(f.r);
        return contract(f.l,n,t,(k,u) => contract(f.r,k,u,rest));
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
        auto binder=text("(fun ",clock.index.name," : ℕ => ");
        if(!f.uses(clock.index)) {
            proof=text("(GeometricScope.reads ",clock.checked," ",
                binder,plan.series(point,i+1),") ",test," (Line.fixed _ ",f.asReal,") ",binder,proof,"))");
            continue;
        }
        proof=text("(readsPoly ",clock.checked," ",
            binder,plan.series(point,i+1),") ",test," ",work.factor(f)," ",binder,proof,"))");
        f=work.contract(f,0,0,&work.moment);
    }
    auto s=work.evaluate(f);
    return Moment(s.display.asReal,text("(Reads.showAs ",proof," ",s.witness,")"),s.display.show);
}
