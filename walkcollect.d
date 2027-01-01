// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.walkcollect;

import qsym.number : Rational;
import qsym.walk : Form, K, OutsideWalk;
import std.conv : text;
import std.utf : count;

// Work on the real expression after all clocks have been integrated.
// A choice, parameter or undistributed sum is an atom in a product.
// Do not distribute to recover a polynomial from factored input.
private struct Change {
    Form value;
    string eq;

    string proof() { return eq?eq:text("(Eq.refl ",value.asReal,")"); }

    Change after(string h) {
        if(!h) return this;
        return Change(value,eq?text("(Eq.trans ",h," ",eq,")"):h);
    }
}

private Change pair(K op,Change a,Change b) {
    auto z=Form.binary(op,a.value,b.value);
    if(!a.eq && !b.eq) return Change(z);
    return Change(z,text(op==K.add?"(sumEq ":"(productEq ",a.proof," ",b.proof,")"));
}

private string args(Rational q) { return text(q.numerator," ",q.denominator); }

private string rat(Rational q) {
    return text("(Fraction.rat ",args(q)," (of_decide_eq_true rfl))");
}

private Form scalar(Rational q) {
    auto f=Form.symbol(K.moment,text("(ratio ",args(q),")"),q.toString);
    f.number=q;
    return f;
}

private Change combine(K op,Rational a,Rational b) {
    auto q=op==K.add?a+b:a*b;
    return Change(scalar(q),text("(Fraction.showAs (Fraction.",op==K.add?"add ":"mul ",
        rat(a)," ",rat(b),") ",args(q)," (of_decide_eq_true rfl) rfl)"));
}

private bool scaled(Form x) { return x.kind==K.mul && x.l.kind==K.moment; }

private Form base(Form x) { return scaled(x)?x.r:x; }

// Factor a shared symbolic part only after comparing the actual Lean
// terms. The printed names can coincide for distinct binders.
private Change merge(K op,Form a,Form b) {
    if(a.kind==K.moment && b.kind==K.moment)
        return combine(op,a.number,b.number);
    if(a.kind==K.moment || b.kind==K.moment) {
        auto left=a.kind==K.moment;
        auto c=left?a:b, x=left?b:a;
        auto side=left?"Left":"Right";
        if(c.number.zero)
            return Change(op==K.add?x:c,text(op==K.add?"(addZero":"(mulZero",side," ",x.asReal,")"));
        if(op==K.mul && c.number.one)
            return Change(x,text("(ratio",side," ",x.asReal,")"));
        return Change.init;
    }
    if(op!=K.add) return Change.init;
    auto x=base(a), y=base(b);
    if(x.asReal!=y.asReal) return Change.init;
    auto c=scaled(a)?a.l:scalar(Rational(1)), d=scaled(b)?b.l:scalar(Rational(1));
    Change explicitScale(Form t,Form m) {
        if(scaled(t)) return Change(t);
        return Change(m.times(t),text("(Eq.symm (ratioLeft ",t.asReal,"))"));
    }
    auto sum=pair(K.add,explicitScale(a,c),explicitScale(b,d));
    auto h=text("(Eq.symm (add_mul ",c.asReal," ",d.asReal," ",x.asReal,"))");
    auto z=pair(K.mul,combine(K.add,c.number,d.number),Change(x)).after(h).after(sum.eq);
    if(z.value.l.number.one)
        return Change(x,text("(Eq.trans ",z.eq," (ratioLeft _))"));
    return z;
}

private bool later(K op,Form x,Form y) {
    if(x.kind==K.moment || y.kind==K.moment)
        return op==K.mul?y.kind==K.moment:x.kind==K.moment;
    if(op==K.add) { x=base(x); y=base(y); }
    if(x.cost!=y.cost) return x.cost>y.cost;
    if(x.kind==K.choose && y.kind==K.choose && x.order!=y.order) return x.order>y.order;
    return x.asReal>y.asReal;
}

private struct Pass {
    size_t remaining=Form.budget;
    bool useful;

    // Insert the head of one chain into another. Reassociation and
    // commuting a factor past a prefix are separate equality steps.
    Change join(K op,Form a,Form b) {
        if(!remaining) throw new OutsideWalk;
        --remaining;
        auto done=merge(op,a,b);
        if(done.value) {
            useful=true;
            return done;
        }
        auto opName=op==K.add?"add":"mul";
        if(a.kind==op) {
            auto h=text("(",opName,"_assoc ",a.l.asReal," ",a.r.asReal," ",b.asReal,")");
            auto tail=join(op,a.r,b);
            auto step=pair(op,Change(a.l),tail);
            return join(op,a.l,tail.value).after(step.eq).after(h);
        }
        if(b.kind==op) {
            auto head=merge(op,a,b.l);
            if(head.value) {
                useful=true;
                auto h=text("(Eq.symm (",opName,"_assoc ",a.asReal," ",b.l.asReal,
                    " ",b.r.asReal,"))");
                auto step=pair(op,head,Change(b.r));
                return join(op,head.value,b.r).after(step.eq).after(h);
            }
            if(later(op,a,b.l)) {
                auto h=text("(",opName,"_left_comm ",a.asReal," ",b.l.asReal," ",b.r.asReal,")");
                return pair(op,Change(b.l),join(op,a,b.r)).after(h);
            }
        } else if(later(op,a,b)) {
            return Change(Form.binary(op,b,a),text("(",opName,"_comm ",a.asReal," ",b.asReal,")"));
        }
        return Change(Form.binary(op,a,b));
    }

    Change visit(Form x) {
        if(!x.r) {
            if(x.kind==K.moment && x.name!=text("(ratio ",args(x.number),")"))
                throw new OutsideWalk;
            return Change(x);
        }
        if(x.kind!=K.add && x.kind!=K.mul) throw new OutsideWalk;
        auto a=visit(x.l), b=visit(x.r);
        auto z=join(x.kind,a.value,b.value).after(pair(x.kind,a,b).eq);
        if(z.eq.length>Form.budget*64) throw new OutsideWalk;
        return z;
    }
}

package Form collect(Form display,ref string h) {
    try {
        Pass pass;
        auto z=pass.visit(display);
        // Commutativity alone is not a reason to change an answer.
        if(pass.useful && z.eq && z.value.cost<=display.cost && z.value.show.count<=display.show.count) {
            h=text("(Eq.trans ",h," ",z.eq,")");
            return z.value;
        }
    } catch(OutsideWalk) {
        // Optional compaction exceeded the proof or expression budget.
    }
    return display;
}
