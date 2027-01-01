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

// All expressions other than addition and multiplication are atoms,
// including the two different draw tuples in a schedule permutation.
package string polynomialEquality(Form a,Form b) {
    if(a.term==b.term) return "(Eq.refl " ~ a.term ~ ")";
    Check terms;
    return terms.equality(a,b);
}

// Subtract entire summands before distributing products. The equality
// checks below still certify both decompositions independently.
private Form keepProducts(Check terms,Form f,Polynomial p) {
    Form kept;
    void visit(Form t) {
        if(t.kind==K.add) { visit(t.l); visit(t.r); return; }
        if(t.kind!=K.mul) return;
        string ignored;
        auto part=terms.read(t,ignored);
        foreach(k,v;part) if(p.get(k,BigInt(0))<v) return;
        foreach(k,v;part) p[k]=p[k]-v;
        kept=kept?kept.plus(t):t;
    }
    visit(f);
    return terms.write(p,kept);
}

// Recombine coefficients only when doing so removes additions
// without increasing the size of the expression.
package Form collectSum(Form f,out string proof) {
    if(f.kind!=K.add) return null;
    size_t count(Form t) { return t.kind==K.add?count(t.l)+count(t.r):1; }
    Check terms;
    string ignored;
    auto p=terms.read(f,ignored);
    if(p.length>=count(f)) return null;
    auto g=terms.write(p);
    if(g.cost>f.cost) return null;
    Check verify;
    proof=verify.equality(f,g);
    return proof?g:null;
}

// Cancel only common nonnegative coefficients. No comparison of
// the symbolic endpoints or assumption of a nonempty range is needed.
package Form cancel(Form a,Form b,out string proof,Form modulus=null) {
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
    if(x.cost+y.cost>a.cost+b.cost) {
        x=keepProducts(terms,a,p);
        y=keepProducts(terms,b,q);
        // Eliminating the clip can expose an exact quotient, even
        // when a polynomial predecessor takes more space on its own.
        if(x.cost+y.cost>a.cost+b.cost &&
            !(x.kind==K.literal && x.number.zero || y.kind==K.literal && y.number.zero))
            return null;
    }
    Check left,right;
    auto h=left.equality(a,c.plus(x)), g=right.equality(b,c.plus(y));
    if(!h || !g) return null;
    if(modulus) {
        proof=text("(WalkRange.residueCut ",a.term," ",b.term," ",modulus.term," ",
            c.term," ",x.term," ",y.term," ",h," ",g,")");
        return Form.residue(x,y,modulus);
    }
    proof=text("(WalkRange.cut ",a.term," ",b.term," ",c.term," ",x.term," ",y.term," ",h," ",g,")");
    return Form.binary(K.cut,x,y);
}

// Divide in graded lexicographic order. Every nonconstant monomial
// of the quotient contributes a term of degree above the divisor.
// The constant terms then determine the remaining quotient. Verify
// the decomposition by multiplication and by proving r < s.
package Form divide(Form a,Form stride,bool remainder,out string proof,bool exact=false) {
    import qsym.walkrange : positive;
    Check terms;
    string ignored;
    auto p=terms.read(a,ignored), s=terms.read(stride,ignored);
    auto base=s.get(null,BigInt(0));
    if(base==0) return null;
    static bool earlier(Powers x,Powers y) {
        return x.length==y.length?x<y:x.length<y.length;
    }
    auto lead=s.keys.sort!earlier.back;
    Polynomial quotient;
    bool subtract(Powers k,BigInt c) {
        if(c==0) return true;
        quotient[k]=c;
        foreach(xs,v;s) {
            terms.charge(1+k.length+xs.length);
            auto powers=(k ~ xs).dup;
            powers.sort;
            auto u=powers.idup in p;
            if(!u || *u<c*v) return false;
            *u=*u-c*v;
        }
        return true;
    }
    auto keys=p.keys;
    keys.sort!earlier;
    foreach_reverse(k;keys) {
        if(k.length<=lead.length) break;
        if(p[k]==0) continue;
        uint[] q;
        size_t j;
        foreach(id;k) {
            if(j<lead.length && lead[j]==id) ++j;
            else q~=id;
        }
        if(j!=lead.length || p[k]%s[lead]!=0 || !subtract(q.idup,p[k]/s[lead])) return null;
    }
    if(!subtract(null,p.get(null,BigInt(0))/base)) return null;
    auto gap=s.dup;
    foreach(k,v;p) if(v!=0) {
        auto w=k in gap;
        if(!w || *w<v) return null;
        *w=*w-v;
    }
    auto q=terms.write(quotient), r=terms.write(p);
    if((remainder?r:q).cost>a.cost) return null;
    Check verify;
    if(exact) {
        if(r.kind!=K.literal || !r.number.zero) return null;
        proof=verify.equality(a,stride.times(q));
        return proof?q:null;
    }
    auto h=verify.equality(a,stride.times(q).plus(r));
    if(!h) return null;
    string small;
    if(r.kind==K.literal && r.number.zero) small=positive(stride);
    else if(r.kind==K.literal && stride.kind==K.literal)
        small="(of_decide_eq_true rfl)";
    else {
        auto d=terms.write(gap);
        auto hd=positive(d);
        if(!hd) return null;
        Check bound;
        auto e=bound.equality(stride,r.plus(d));
        if(!e) return null;
        small=text("(WalkRange.below ",r.term," ",stride.term," ",d.term," ",e," ",hd,")");
    }
    if(!small) return null;
    proof=text("(WalkRange.",remainder?"remainder ":"split ",a.term," ",stride.term," ",
        q.term," ",r.term," ",h," ",small,")");
    return remainder?r:q;
}

// To discard floor(b/s) from a clipped difference q - floor(b/s),
// prove s = b+d and q ≤ k*d coefficientwise. This covers zero
// stride gaps without assuming any of the captured values positive.
package string dominated(Form q,Form b,Form stride) {
    Check terms;
    string ignored;
    auto gap=terms.read(stride,ignored), p=terms.read(q,ignored);
    foreach(key,c;terms.read(b,ignored)) {
        auto v=key in gap;
        if(!v || *v<c) return null;
        *v=*v-c;
    }
    auto k=BigInt(0);
    foreach(key,c;p) {
        auto v=key in gap;
        if(!v || *v==0) return null;
        auto n=(c+*v-1)/ *v;
        if(n>k) k=n;
    }
    auto d=terms.write(gap);
    foreach(key,ref v;gap) v=k*v-p.get(key,BigInt(0));
    auto f=Form.lit(text(k)), rest=terms.write(gap);
    Check first,second;
    auto h=first.equality(stride,b.plus(d));
    auto g=second.equality(f.times(d),q.plus(rest));
    if(!h || !g) return null;
    return text("(WalkRange.dominated ",q.term," ",b.term," ",stride.term," ",
        f.term," ",d.term," ",rest.term," ",h," ",g,")");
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
        if(!f.discrete && f.kind!=K.add && f.kind!=K.mul) return Change(f);
        if(f.kind==K.add && (f.l is left && f.r is right ||
            bothOrders && f.r is left && f.l is right)) return Change(f);
        auto a=visit(f.l), b=visit(f.r);
        auto result=Change(f);
        if(f.kind==K.residue) {
            auto s=visit(f.control);
            if(a.eq || b.eq || s.eq)
                return Change(Form.residue(a.value,b.value,s.value),
                    text("(WalkRange.congrResidue ",a.proof," ",b.proof," ",s.proof,")"));
            return result;
        }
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
