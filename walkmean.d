// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.walkmean;

import qsym.walk;
import qsym.walkrow : Orders;
import qsym.walkcollect : collect;
import qsym.walkchoose : natural, separate;
import qsym.number : Rational;
import qsym.walkbatch : mixedMoment, Column;
import std.array : join;
import std.conv : text;

struct Moment {
    string result, proof, pretty;
}

// Integrate from the innermost clock outwards. Parameters of one draw
// include all earlier clocks, so their products remain correlated when
// those clocks are eliminated in turn.
private struct Contraction {
    Clock clock;
    Trial row;
    Entry[string] conditional;
    string[string] evidence;
    Form[string] moments;
    string[] entries, shifts;
    size_t work;

    bool depends(Form f) {
        if(row) return f.uses(row.hits);
        if(f.uses(clock.index)) return true;
        foreach(t;clock.active) if(f.uses(t.hits)) return true;
        return false;
    }

    string coordinate(Trial t) {
        return text("(",t.p.numerator,",",t.p.denominator-t.p.numerator,")");
    }

    string rates(size_t from=0) {
        string[] ps;
        foreach(t;clock.active[from..$]) ps~=coordinate(t);
        return "[" ~ ps.join(",") ~ "]";
    }

    struct Degree {
        size_t time, triangular;
        Column[] cols;
        Orders orders;
    }

    Form moment(Degree d) {
        auto powers=text(d.time," ",d.triangular);
        string args,checked,table;
        if(clock.tree) {
            powers=clock.tree.spec(d.cols) ~ " " ~ powers;
            table="VisitMoment";
            args=clock.args;
            checked=clock.checked;
        } else if(d.cols.length>1) {
            string[] spec;
            foreach(c;d.cols) spec~=text("⟨",c.p.numerator,",",c.p.denominator-c.p.numerator,
                ",",c.hits,",",c.misses,"⟩");
            powers="[" ~ spec.join(",") ~ "] " ~ powers;
            table="BatchMoment";
            args=clock.args;
            checked=clock.checked;
        } else if(d.cols.length) {
            auto c=d.cols[0];
            powers~=text(" ",c.hits," ",c.misses);
            table="TrialMoments";
            args=clock.args ~ " " ~ clock.counted.args;
            checked=args ~ " (of_decide_eq_true rfl) (of_decide_eq_true rfl)";
        } else {
            table="PowerTable";
            args=clock.args;
            checked=clock.checked;
        }
        if(auto v=powers in moments) return *v;
        auto y=clock.tree?clock.tree.moment(clock.q,d.time,d.triangular,d.cols):
            mixedMoment(clock.q,d.time,d.triangular,d.cols);
        auto term=text("(",table,".moment ",args," ",powers,")");
        auto x=Form.symbol(K.moment,term,y.toString);
        x.number=y;
        auto check=clock.tree || d.cols.length>1?
            text(" ",y.numerator," ",y.denominator," (of_decide_eq_true rfl) rfl"):"";
        evidence[term]=text("(",table,".exact ",checked," ",powers,check,")");
        moments[powers]=x;
        return x;
    }

    string factor(Form f) {
        bool many=clock.tree || clock.active.length>1;
        auto rule=clock.tree?"VisitRead.Factor":many?"BatchRead.Factor":clock.trackHits?"TrialRead.Factor":"Factor";
        auto params=clock.tree?" " ~ clock.tree.term:many?" " ~ rates:"";
        if(row) {
            rule="WalkBinomialMean.Factor";
            params=" " ~ row.misses.control.term;
            auto base=f.kind==K.choose?f.l:f;
            if(base is row.hits || base is row.misses) {
                bool hits=base is row.hits;
                if(f.kind==K.choose)
                    return text("(",rule,hits?".chooseHits":".chooseMisses",params," ",f.order,")");
                return text("(",rule,hits?".hits":".misses",params,")");
            }
        }
        if(!depends(f)) return text("(",rule,".fixed",params," ",f.asReal,")");
        if(f is clock.index || f.kind==K.choose && f.l is clock.index) {
            auto head=rule ~ (f is clock.index?".index":".choose");
            auto witness=many?"(" ~ head ~ params ~ ")":head;
            if(f.kind==K.choose)
                foreach(k;2..f.order) witness=text("(",rule,".next ",k," ",witness,")");
            return witness;
        }
        foreach(i,t;clock.active) if(f is t.hits || f is t.misses) {
            auto side=f is t.hits?".hits":".misses";
            if(clock.tree) return "(VisitRead.Factor.applyShift " ~ clock.tree.shift(i,side) ~ ")";
            if(!many) return rule~side;
            auto h=text("(BatchRead.Shift",side," ",coordinate(t)," ",rates(i+1),")");
            foreach_reverse(prev;clock.active[0..i])
                h=text("(BatchRead.Shift.tail ",coordinate(prev)," ",h,")");
            return "(BatchRead.Factor.applyShift " ~ h ~ ")";
        }
        if(!f.r || f.discrete) throw new OutsideWalk;
        if(f.kind==K.mul && !depends(f.r))
            return text("(",rule,".right ",factor(f.l)," ",f.r.asReal,")");
        return text("(",rule,f.kind==K.add?".add ":".mul ",factor(f.l)," ",factor(f.r),")");
    }

    // A higher binomial factor combines two neighbouring rows of the
    // continuation. Pull shared coefficients through that operation so
    // the subtraction happens only at closed table entries, even when
    // coefficients depend on parameters or on earlier random variables.
    struct Entry {
        Form value;
        string eq;
        string proof() { return eq?eq:text("(Eq.refl ",value.asReal,")"); }
        Entry combine(K op,Entry other) {
            auto v=Form.binary(op,value,other.value);
            if(!eq && !other.eq) return Entry(v);
            return Entry(v,text(op==K.add?"(sumEq ":"(productEq ",proof," ",other.proof,")"));
        }
    }

    private Form ratio(Rational c) {
        auto term=text("(ratio ",c.numerator," ",c.denominator,")");
        auto r=Form.symbol(K.moment,term,c.toString);
        r.number=c;
        evidence[term]=text("(Fraction.rat ",c.numerator," ",c.denominator,
            " (of_decide_eq_true rfl))");
        return r;
    }

    // Emit the row as a polynomial in its (possibly random) length.
    // Rewrite this natural argument before its factors are contracted
    // against earlier rows. Only the observation changes, never the law.
    private Entry binomial(Orders orders) {
        auto key=orders.key;
        if(auto p=key in conditional) return *p;
        string h;
        auto cs=orders.expand(row,h,work);
        auto n=row.misses.control;
        Entry total;
        if(!cs.length) total=Entry(ratio(Rational(1)));
        bool empty=true;
        foreach(i,c;cs) {
            auto raw=i?Form.choose(n,i+1):n;
            auto r=ratio(c);
            Entry next;
            if(c.zero) {
                next=Entry(r,text("(mulZeroRight ((",raw.term," : ℕ) : ℝ))"));
            } else {
                string eq;
                auto clean=raw.reduce(eq);
                auto castEq=text("(WalkVandermonde.replace (Eq.refl ((",raw.term," : ℕ) : ℝ)) ",
                    eq," ",clean.castProof,")");
                auto value=separate(clean,castEq);
                next=Entry(value,castEq).combine(K.mul,Entry(r));
            }
            if(!i) total=next;
            else {
                auto sum=total.combine(K.add,next);
                if(empty) sum=Entry(next.value,text("(Eq.trans ",sum.proof," (addZeroLeft _))"));
                else if(c.zero) sum=Entry(total.value,text("(Eq.trans ",sum.proof," (addZeroRight _))"));
                total=sum;
            }
            empty=empty && c.zero;
        }
        if(total.eq) h=text("(Eq.trans ",h," ",total.eq,")");
        return conditional[key]=Entry(total.value,h);
    }

    Entry shift(size_t k,Form a,Form b) {
        if(a.kind!=b.kind) throw new OutsideWalk;
        if(a.kind==K.add) {
            auto x=shift(k,a.l,b.l), y=shift(k,a.r,b.r);
            return Entry(x.value.plus(y.value),text("(WalkHigher.add ",k," ",x.proof," ",y.proof,")"));
        }
        if(a.kind==K.mul) {
            if(a.l is b.l) {
                auto x=shift(k,a.r,b.r);
                return Entry(a.l.times(x.value),text("(WalkHigher.left ",a.l.asReal," ",x.proof,")"));
            }
            if(a.r is b.r) {
                auto x=shift(k,a.l,b.l);
                return Entry(x.value.times(a.r),text("(WalkHigher.right ",x.proof," ",a.r.asReal,")"));
            }
        }
        if(a.kind!=K.moment) throw new OutsideWalk;
        auto raw=text("(WalkHigher.next ",k," ",a.name," ",b.name,")");
        if(auto prior=raw in moments) return Entry(*prior);
        auto y=(a.number-Rational(k)*b.number)/Rational(k+1);
        if(y<Rational(0)) throw new OutsideWalk;
        auto name=text("entry",entries.length);
        auto x=Form.symbol(K.moment,name,y.toString);
        x.number=y;
        // A table has overlapping neighbours. Name its cells and their
        // fraction proofs once, rather than duplicating a binary tree.
        entries~=text("let ",name," := ",raw,"; let ",name,"Ok : Fraction ",name," ",
            y.numerator," ",y.denominator," := WalkHigher.exact ",k," ",evidence[a.name]," ",
            evidence[b.name]," ",y.numerator," ",y.denominator," (of_decide_eq_true rfl) rfl; ");
        evidence[name]=name ~ "Ok";
        moments[raw]=x;
        return Entry(x);
    }

    Entry advance(size_t k,Entry x,Entry y) {
        if(++work>Form.budget) throw new OutsideWalk;
        auto z=shift(k,x.value,y.value);
        if(x.eq || y.eq)
            z.eq=text("(Eq.trans (WalkHigher.congr ",k," ",x.proof," ",y.proof,") ",z.proof,")");
        if(z.eq) {
            auto name=text("shift",shifts.length);
            shifts~=text("let ",name," := ",z.eq,"; ");
            z.eq=name;
        }
        return z;
    }

    // Every occurrence of a count increments the same degree, even
    // across register boundaries. Sums fork the table without sharing
    // mutable degree vectors between summands.
    alias Table=Entry delegate(Degree);
    Entry contract(Form f,Degree d,Table rest) {
        if(!depends(f)) return Entry(f).combine(K.mul,rest(d));
        if(row) {
            auto base=f.kind==K.choose?f.l:f;
            auto k=f.kind==K.choose?f.order:1;
            if(base is row.hits) { d.orders.hits=[k] ~ d.orders.hits; return rest(d); }
            if(base is row.misses) { d.orders.misses=[k] ~ d.orders.misses; return rest(d); }
        }
        if(f is clock.index) { ++d.time; return rest(d); }
        if(f.kind==K.choose && f.l is clock.index) {
            ++d.triangular;
            if(f.order==2) return rest(d);
            if(f.order<2 || f.order>Form.budget) throw new OutsideWalk;
            auto row=new Entry[f.order-1];
            foreach(ref x;row) { x=rest(d); ++d.time; }
            foreach(k;2..f.order)
                foreach(i;0..f.order-k) row[i]=advance(k,row[i+1],row[i]);
            return row[0];
        }
        foreach(i,t;clock.active) if(f is t.hits || f is t.misses) {
            d.cols=d.cols.dup;
            if(f is t.hits) ++d.cols[i].hits;
            else ++d.cols[i].misses;
            return rest(d);
        }
        if(f.kind==K.add) return contract(f.l,d,rest).combine(K.add,contract(f.r,d,rest));
        if(f.kind!=K.mul) throw new OutsideWalk;
        if(!depends(f.r)) return contract(f.l,d,rest).combine(K.mul,Entry(f.r));
        return contract(f.l,d,k => contract(f.r,k,rest));
    }

    Form integrate(Form f,ref string proof) {
        Degree d;
        foreach(t;clock.active) d.cols~=Column(t.p);
        shifts=null;
        conditional=null;
        auto z=contract(f,d,k => row?binomial(k.orders):Entry(moment(k)));
        if(z.eq) proof=text("(Reads.showAs ",proof," (",shifts.join(""),z.eq,"))");
        return z.value;
    }

    // The joint geometric tables already cover ordinary powers. A
    // binomial in a child coordinate can instead be integrated directly
    // in that row before evaluating the moments of the parent count.
    bool needsRows(Form f) {
        if(f.kind==K.choose) return f.l !is clock.index && depends(f);
        return f.r && (needsRows(f.l) || needsRows(f.r));
    }

    string foldRows(ref Form f,ref string proof,string body,string test) {
        // A tree is already expressed as a sequence of conditional
        // rows. Integrate children first, leaving their parents free.
        foreach_reverse(t;clock.active) {
            row=t;
            auto a=text("(fun ",t.hits.name," : ℕ => ");
            auto n=t.misses.control.term;
            if(depends(f)) {
                try {
                    auto h=text("(WalkBinomialMean.reads ",n," ",t.args," (of_decide_eq_true rfl) ",
                        a,body,") ",test," ",factor(f)," ",a,proof,"))");
                    auto value=integrate(f,h);
                    f=value;
                    proof=h;
                } catch(OutsideWalk) {
                    f=finite(t,f,proof,body,test);
                }
            } else {
                proof=text("(WalkTrials.fixed ",n," ",t.rate," ",a,body,") ",test," ",
                    f.asReal," ",a,proof,"))");
            }
            body=t.series(n,body);
        }
        row=null;
        return body;
    }

    // A remaining clip or quotient need not be polynomial in the
    // parent count. Keep exactly that finite average. The earlier
    // rows still see every dependency of the summand and its bound.
    private Form finite(Trial t,Form f,ref string proof,string body,string test) {
        auto size=t.misses.control;
        auto n=size.term;
        auto a=text("(fun ",t.hits.name," : ℕ => ");
        auto value=evaluate(f,true);
        auto integrand=value.display;
        auto arg=a ~ integrand.asReal ~ ")";
        auto lemma=t.p+t.p==Rational(1)?"fair " ~ n:
            text("weighted ",n," ",t.args," (of_decide_eq_true rfl)");
        proof=text("(WalkFiniteMean.",lemma," ",a,body,") ",test," ",arg," ",a,
            "(Reads.showAs ",proof," ",value.witness,")))");
        auto term=text("(WalkFiniteMean.sum ",n," ",a,t.weightTerm(n),") ",arg,")");
        auto display=text("∑(",t.hits.pretty,":ℕ). ",t.weight(size),"·",integrand.show(2));
        auto result=Form.symbol(K.meanSum,term,display);
        result.l=integrand;
        result.control=size;
        result.cost=integrand.cost+size.cost+1;
        if(result.cost>Form.budget) throw new OutsideWalk;
        return result;
    }

    // Substitute a stored choice once through the entire polynomial.
    // In particular b*b and two independent choices cannot be conflated.
    Form branch(Form f,Form bit) {
        if(f is clock.index) return bit;
        if(!f.uses(clock.index)) return f;
        if(f.kind==K.opposite) return Form.lit(bit.number.zero?"1":"0");
        if(!f.r || f.discrete) throw new OutsideWalk;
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
        auto display=Form.symbol(K.moment,term,n.toString);
        display.number=n;
        return Scalar(proof,n,display);
    }

    Scalar evaluate(Form x,bool localIndices=false) {
        if(!x.r || x.discrete) {
            if(x.kind==K.literal) return closed(text("(Fraction.nat ",x.number,")"),x.number);
            if(x.kind==K.moment) return closed(evidence[x.name],x.number);
            if(!localIndices && x.kind!=K.meanSum && !natural(x)) throw new OutsideWalk;
            return Scalar(null,Rational.init,x,text("(Eq.refl ",x.asReal,")"));
        }
        auto a=evaluate(x.l,localIndices), b=evaluate(x.r,localIndices);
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
    f=separate(f,castEq);
    bool rows;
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
        if(clock.limit || clock.trackHits && work.needsRows(f)) {
            rows=true;
            auto body=work.foldRows(f,proof,plan.series(point,i+1),test);
            if(clock.limit) continue;
            // Only the geometric stopping time remains. The conditional
            // rows, including binomial factors of their hit counts, have
            // been integrated without changing the enclosing law.
            auto time=new Clock(i,clock.q,null,Clock.Source.geometric);
            time.index=clock.index;
            work.clock=time;
            proof=text("(readsPoly ",clock.checked," ",binder,body,") ",test," ",
                work.factor(f)," ",binder,proof,"))");
            f=work.integrate(f,proof);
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
        if(clock.tree) {
            read=text("VisitRead.reads ",clock.checked," ",clock.tree.term);
            binder=clock.tree.binder(clock) ~ " => " ~ clock.tree.unpack("keys" ~ clock.binder);
        } else if(clock.active.length>1) {
            auto ps=work.rates;
            read=text("BatchRead.reads ",clock.checked," ",ps);
            binder=text("(fun ",clock.index.name," (keys",clock.binder," : BatchRead.Keys ",
                ps,") => ",clock.unpack(false,true));
        } else if(clock.trackHits) {
            read=text("TrialRead.readsPoly ",clock.args," ",clock.counted.args,
                " (of_decide_eq_true rfl) (of_decide_eq_true rfl)");
            binder=text("(fun ",clock.index.name," ",clock.counted.hits.name," : ℕ => ");
        }
        proof=text("(",read," ",
            binder,plan.series(point,i+1),") ",test," ",work.factor(f)," ",binder,proof,"))");
        f=work.integrate(f,proof);
    }
    auto s=work.evaluate(f);
    auto h=s.witness;
    if(rows) s.display=collect(s.display,h);
    proof=text("(Reads.showAs ",proof," ",h,")");
    if(work.entries.length) proof="(" ~ work.entries.join("") ~ proof ~ ")";
    return Moment(s.display.asReal,proof,s.display.show);
}
