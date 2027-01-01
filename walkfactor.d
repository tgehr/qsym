// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.walkfactor;

import qsym.walk : Form, K, OutsideWalk;
import qsym.number : BigInt;
import std.algorithm : sort;
import std.array : join;
import std.conv : text;

// Test whether P(x,y) factors through x+y. Necessarily its one-variable
// version is P(z,0) = P(0,z). Substitution retains factored syntax.
// Compare coefficients only for verification, treating other operations
// as opaque variables. The Lean kernel checks the identity separately.
private alias Powers = immutable(uint)[];
private alias Polynomial = BigInt[Powers];

private struct Check {
    uint[string] ids;
    string[] env;
    Form[] atoms;
    size_t work;

    void charge(size_t cost) {
        if(cost>Form.budget-work) throw new OutsideWalk;
        work+=cost;
    }

    Polynomial read(Form f,out string code) {
        Polynomial p;
        charge(1);
        if(f.kind==K.literal) {
            code=text("(.lit ",f.number,")");
            if(!f.number.zero) p[null]=f.number.numerator;
        } else if(f.kind==K.add || f.kind==K.mul) {
            string l,r;
            auto a=read(f.l,l), b=read(f.r,r);
            if(f.kind==K.add) {
                code=text("(.add ",l," ",r,")");
                p=a;
                foreach(xs,v;b) p[xs]=p.get(xs,BigInt(0))+v;
            } else {
                code=text("(.mul ",l," ",r,")");
                foreach(xs,u;a) foreach(ys,v;b) {
                    charge(1+xs.length+ys.length);
                    auto vars=xs.dup;
                    vars~=ys;
                    vars.sort;
                    auto key=vars.idup;
                    p[key]=p.get(key,BigInt(0))+u*v;
                }
            }
        } else {
            auto name=f.term;
            if(name !in ids) {
                ids[name]=cast(uint)env.length;
                env~=name;
                atoms~=f;
            }
            auto id=ids[name];
            code=text("(.var ",id,")");
            p[[id].idup]=BigInt(1);
        }
        return p;
    }

    // For a partition x+y=n even a partial reduction is useful.
    // Try P(x+y,0) or P(0,x+y) and collect a nonnegative remainder.
    // Require the residual terms to use just one side of the partition.
    // Recheck the resulting expression as a whole for the Lean witness.
    Form residual(Form f,Form part,Form unused) {
        string ignored;
        auto p=read(f,ignored), q=read(part,ignored);
        foreach(k,v;q) {
            auto u=k in p;
            if(!u || *u<v) return null;
            *u=*u-v;
        }
        return write(p,part,unused,f.cost);
    }

    // Deterministic ordering makes the same polynomial usable as a
    // subsequent bound, even when its original terms were permuted.
    Form write(Polynomial p,Form result=null,Form unused=null,size_t budget=Form.budget) {
        auto keys=p.keys;
        keys.sort;
        foreach(k;keys) {
            auto c=p[k];
            if(c==0) continue;
            Form term;
            if(c!=1 || !k.length) term=Form.lit(text(c));
            foreach(id;k) {
                auto atom=atoms[id];
                if(atom is unused) return null;
                term=term?term.times(atom):atom;
            }
            result=result?result.plus(term):term;
            if(result.cost>budget) return null;
        }
        return result?result:Form.lit("0");
    }

    string equality(Form f,Form g) {
        string x,y;
        auto a=read(f,x), b=read(g,y);
        if(a.length!=b.length) return null;
        foreach(k,v;a) {
            auto q=k in b;
            if(!q || v!=*q) return null;
        }
        return text("(WalkSemiring.same [",env.join(","),"] ",x," ",y," rfl)");
    }
}

// Cancel only common nonnegative coefficients. No comparison of
// the symbolic endpoints or assumption of a nonempty range is needed.
package Form cancel(Form a,Form b,out string proof) {
    Check terms;
    string ignored;
    auto p=terms.read(a,ignored), q=terms.read(b,ignored);
    Polynomial common;
    foreach(k,ref u;p) if(auto v=k in q) {
        auto c=u<*v?u:*v;
        common[k]=c;
        u=u-c;
        *v=*v-c;
    }
    if(!common.length) return null;
    auto c=terms.write(common), x=terms.write(p), y=terms.write(q);
    if(x.cost+y.cost>a.cost+b.cost) return null;
    Check left,right;
    auto h=left.equality(a,c.plus(x)), g=right.equality(b,c.plus(y));
    if(!h || !g) return null;
    proof=text("(WalkRange.cut ",a.term," ",b.term," ",c.term," ",x.term," ",y.term," ",h," ",g,")");
    return Form.binary(K.cut,x,y);
}

// For division by a positive stride all symbolic coefficients must
// be divisible by the stride. Only the constant can have a remainder.
package Form divide(Form a,Form stride,out string proof) {
    Check terms;
    string ignored;
    auto p=terms.read(a,ignored);
    auto s=stride.number.numerator;
    auto r=p.get(null,BigInt(0))%s;
    foreach(k,ref v;p) {
        if(k.length && v%s!=0) return null;
        v=v/s;
    }
    auto q=terms.write(p);
    if(q.cost>a.cost) return null;
    Check verify;
    auto h=verify.equality(a,stride.times(q).plus(Form.lit(text(r))));
    if(!h) return null;
    proof=text("(WalkRange.split ",a.term," ",stride.term," ",q.term," ",r," ",h," (of_decide_eq_true rfl))");
    return q;
}

// Divide a polynomial by a provably positive polynomial. Its nonzero
// constant term determines each quotient coefficient in increasing
// degree. Check the candidate by multiplication and a remainder bound.
package Form exactDivision(Form a,Form stride,string hs,out string proof) {
    Check check;
    string ignored;
    auto numerator=check.read(a,ignored), s=check.read(stride,ignored);
    auto unit=s.get(null,BigInt(0));
    if(unit==0) return null;
    foreach(roundUp;[false,true]) {
        auto p=numerator.dup;
        Form r=Form.lit("0");
        string rewrite;
        if(roundUp) {
            r=Form.binary(K.cut,stride,Form.lit("1")).reduce(rewrite);
            auto rem=check.read(r,ignored);
            foreach(k,v;rem) p[k]=p.get(k,BigInt(0))-v;
        }
        Polynomial quotient;
        auto keys=p.keys;
        keys.sort!((x,y)=>x.length<y.length);
        bool ok=true;
        foreach(k;keys) {
            auto u=p[k];
            if(u==0) continue;
            if(u<0 || u%unit!=0) { ok=false; break; }
            auto c=u/unit;
            quotient[k]=c;
            foreach(xs,v;s) {
                check.charge(1+k.length+xs.length);
                auto product=(k ~ xs).dup;
                product.sort;
                auto term=product.idup;
                auto w=term in p;
                if(!w || *w<c*v) { ok=false; break; }
                *w=*w-c*v;
            }
            if(!ok) break;
        }
        if(!ok) continue;
        auto q=check.write(quotient);
        auto multiple=stride.times(q);
        Check verify;
        auto h=verify.equality(a,multiple.plus(r));
        if(!h) continue;
        auto small=hs;
        if(roundUp) {
            h=text("(Eq.trans ",h," (congrArg (fun d : ℕ => ",multiple.term,
                   " + d) (Eq.symm ",rewrite,")))");
            r=Form.binary(K.cut,stride,Form.lit("1"));
            small=text("(Nat.sub_lt ",hs," Nat.zero_lt_one)");
        }
        proof=text("(WalkRange.split ",a.term," ",stride.term," ",q.term," ",r.term,
            " ",h," ",small,")");
        return q;
    }
    return null;
}

private Form put(Form f,Form x,Form y,Form sum) {
    if(f is x) return sum;
    if(f is y) return Form.lit("0");
    if(f.kind!=K.add && f.kind!=K.mul) return f;
    if(f is sum) return f;
    auto a=put(f.l,x,y,sum), b=put(f.r,x,y,sum);
    bool add=f.kind==K.add;
    if(a.kind==K.literal && a.number.zero) return add?b:a;
    if(b.kind==K.literal && b.number.zero) return add?a:b;
    if(a.kind==K.literal && b.kind==K.literal)
        return Form.lit(text(add?a.number+b.number:a.number*b.number));
    if(!add && a.kind==K.literal && a.number.one) return b;
    if(!add && b.kind==K.literal && b.number.one) return a;
    return a is f.l && b is f.r ? f : Form.binary(f.kind,a,b);
}

package struct Change {
    Form value;
    string eq;

    string proof() { return eq?eq:text("(Eq.refl ",value.term,")"); }
    void update(Form f,string h) {
        value=f;
        eq=eq?text("(Eq.trans ",eq," ",h,")"):h;
    }
}

package struct Group {
    Form left,right,sum;
    Change[Form] aliases;
    bool changed;
    bool bothOrders, simplify, support;

    this(Form x,Form y,bool symmetric) {
        left=x;
        right=y;
        sum=x.plus(y);
        bothOrders=symmetric;
    }

    // Seed the same transport with a proposed identity, for example
    // regrouping a trial count and several Boolean factors.
    bool reorder(Form before,Form after) {
        Check check;
        auto h=check.equality(before,after);
        if(!h) return false;
        aliases[before]=Change(after,h);
        changed=true;
        return true;
    }

    Change apply(Form f) {
        auto c=visit(f);
        if(simplify) {
            string h;
            auto t=c.value.reduce(h);
            if(t.cost<c.value.cost) {
                c.update(t,h);
                changed=true;
            }
        }
        return c;
    }

    // On this row's support n = hits + misses. If one side of a
    // clipped difference contains k*hits, add k*(hits+misses) to
    // the other side and k*n here. The ordinary cancellation routine
    // then exposes the complementary count. The same argument works
    // for misses and for either order of the endpoints.
    private bool onRow(ref Change result) {
        auto z=result.value, n=right.control;
        if(!z.uses(left)) return false;
        foreach(reverse;[false,true]) {
            Check terms;
            string unused;
            auto p=terms.read(reverse?z.l:z.r,unused);
            Polynomial factors;
            foreach(xs,v;p) foreach(j,id;xs) {
                auto a=terms.atoms[id];
                if(a !is left && a !is right) continue;
                auto key=xs[0..j] ~ xs[j+1..$];
                factors[key]=factors.get(key,BigInt(0))+v;
                break;
            }
            if(!factors.length) continue;
            auto k=terms.write(factors);
            auto x=z.l.plus(k.times(reverse?n:sum));
            auto y=z.r.plus(k.times(reverse?sum:n));
            string eq;
            auto d=cancel(x,y,eq);
            if(!d) continue;
            string clean;
            auto reduced=d.reduce(clean);
            if(reduced.kind==K.cut && reduced.cost>=z.cost) continue;
            auto h=text("(WalkRange.",reverse?"shiftRev ":"shift ",n.term," ",left.term,
                " ",z.l.term," ",z.r.term," ",k.term," withinRow)");
            result.update(reduced,text("(Eq.trans ",h," (Eq.trans ",eq," ",clean,"))"));
            changed=support=true;
            return true;
        }
        return false;
    }

    // Outside a polynomial (a binomial coefficient, for instance),
    // transport the proven equality only through its argument.
    private Change visit(Form f) {
        if(auto p=f in aliases) return *p;
        if(f.kind==K.choose) {
            auto c=visit(f.l);
            if(c.eq) return Change(Form.choose(c.value,f.order),
                text("(congrArg (fun u : ℕ => Nat.choose u ",f.order,") ",c.eq,")"));
            return Change(f);
        }
        if(!f.clipped && f.kind!=K.add && f.kind!=K.mul) return Change(f);
        if(f.kind==K.add && (f.l is left && f.r is right ||
            bothOrders && f.r is left && f.l is right)) return Change(f);
        auto a=visit(f.l), b=visit(f.r);
        auto result=Change(f);
        if(a.eq || b.eq)
            result=Change(Form.binary(f.kind,a.value,b.value),
                text("(congrArg₂ ",f.binaryOp," ",a.proof," ",b.proof,")"));
        if(bothOrders && f.kind==K.cut && onRow(result)) return result;
        auto z=result.value;
        if(left && f.kind==K.add && z.uses(left) && z.uses(right)) {
            auto x=put(z,left,right,sum), y=put(z,right,left,sum);
            auto best=x.cost<=y.cost?x:y;
            if(best.term==z.term) return result;
            Check check;
            auto h=check.equality(z,best);
            if(!h && bothOrders) {
                foreach(part;[x,y]) {
                    if(!part.uses(sum)) continue;
                    Check trial;
                    auto candidate=trial.residual(z,part,part is x?left:right);
                    if(!candidate || candidate.term==z.term) continue;
                    Check verify;
                    h=verify.equality(z,candidate);
                    if(!h) continue;
                    best=candidate;
                    break;
                }
            }
            if(h) {
                result.update(best,h);
                changed=true;
            }
        }
        return result;
    }
}
