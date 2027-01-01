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
        auto keys=p.keys;
        keys.sort;
        auto result=part;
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
            result=result.plus(term);
            if(result.cost>f.cost) return null;
        }
        return result;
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
    bool bothOrders, simplify;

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
        if(f.kind!=K.add && f.kind!=K.mul) return Change(f);
        if(f.kind==K.add && (f.l is left && f.r is right ||
            bothOrders && f.r is left && f.l is right)) return Change(f);
        auto a=visit(f.l), b=visit(f.r);
        auto result=Change(f);
        if(a.eq || b.eq)
            result=Change(Form.binary(f.kind,a.value,b.value),
                text("(congrArg₂ Nat.",f.kind==K.add?"add ":"mul ",a.proof," ",b.proof,")"));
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
