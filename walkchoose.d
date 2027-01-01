// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.walkchoose;

import qsym.walk : Form, K, OutsideWalk;
import qsym.walknewton : prefixSum;
import qsym.number : BigInt;
import std.conv : text;
import std.array : join;

// Preserve binomial coefficients of input parameters. They are exact
// natural factors that can move unchanged through all the moment tables.
package bool natural(Form x) {
    if(x.kind==K.parameter || x.kind==K.literal) return true;
    if(x.kind==K.choose) return natural(x.l);
    if(x.kind==K.residue && !natural(x.control)) return false;
    return (x.discrete || x.kind==K.add || x.kind==K.mul) && natural(x.l) && natural(x.r);
}

private struct Piece {
    Form value;
    string eq;
    string proof() { return eq?eq:text("(Eq.refl ",value.term,")"); }
}

private struct Expansion {
    size_t remaining=Form.budget;
    string[] bindings;

    Piece visit(Form f) {
        if(f.kind==K.choose) return split(f.l,f.order);
        if(f.kind!=K.add && f.kind!=K.mul) return Piece(f);
        auto x=visit(f.l), y=visit(f.r);
        if(!x.eq && !y.eq) return Piece(f);
        return Piece(Form.binary(f.kind,x.value,y.value),
            text("(congrArg₂ ",f.binaryOp," ",x.proof," ",y.proof,")"));
    }

    // Choose k elements of an x by y grid. First choose its r nonempty
    // rows, then choose positive row sizes totalling k. Sharing the
    // latter subproblems avoids enumerating the ordered compositions.
    Piece grid(Form x,Form y,size_t k) {
        if(k>=remaining) throw new OutsideWalk;
        remaining-=k+1;
        Piece[size_t] memo;
        auto width=y.term;
        auto zero=Form.lit("0");
        Piece add(string fg,size_t i,Piece s,Piece a,Piece b) {
            return Piece(s.value.plus(a.value.times(b.value)),
                text("(WalkVandermonde.snoc ",fg," ",i," ",s.proof," ",a.proof," ",b.proof,")"));
        }
        Piece cells(size_t r,size_t n) {
            if(!r) return Piece(zero);
            auto key=r*(k+1)+n;
            if(auto v=key in memo) return *v;
            if(n<r || n-r+1>remaining) throw new OutsideWalk;
            remaining-=n-r+1;
            Piece result;
            if(r==1) {
                auto z=split(y,n);
                result=Piece(z.value,text("(Eq.trans (WalkVandermonde.one ",width," ",n-1,") ",z.proof,")"));
            } else {
                auto fg=text("(WalkVandermonde.cells ",width," ",r-1,") (fun i : ℕ => Nat.choose ",
                    width," (",n," - i))");
                result=Piece(zero,text("(WalkVandermonde.initial ",width," ",r-1," ",n,")"));
                foreach(i;r-1..n)
                    result=add(fg,i,result,cells(r-1,i),split(y,n-i));
            }
            auto name=text("cell",bindings.length);
            bindings~=text("let ",name," := ",result.proof,"; ");
            result.eq=name;
            return memo[key]=result;
        }
        auto fg=text("(fun r : ℕ => Nat.choose ",x.term," r) (fun r : ℕ => WalkVandermonde.cells ",
            width," r ",k,")");
        auto sum=Piece(zero,text("(WalkVandermonde.start ",fg,")"));
        foreach(i;0..k+1) sum=add(fg,i,sum,split(x,i),cells(i,k));
        return Piece(sum.value,text("(Eq.trans (WalkVandermonde.grid ",x.term," ",width,
            " ",k,") ",sum.eq,")"));
    }

    // A previous path can itself supply the count. Sample the composition
    // at consecutive integers up to its degree, then read the first entry
    // of each difference row. The library checks the interpolation identity
    // for all n. This only affects the moment calculation.
    Piece compose(Form n,size_t a,size_t b) {
        if(!a || !b || b>remaining/a) throw new OutsideWalk;
        auto d=a*b;
        if(d>remaining/d) throw new OutsideWalk;
        remaining-=d*d;
        auto row=new BigInt[d+1];
        foreach(i,ref v;row) v=Form.binomial(Form.binomial(BigInt(i),a),b);
        Form[] cs;
        string[] terms;
        foreach_reverse(k;1..d+1) {
            foreach(i;0..k) row[i]=row[i+1]-row[i];
            if(row[0]<0) throw new OutsideWalk;
            terms~=text(row[0]);
            cs~=Form.lit(terms[$-1]);
        }
        auto h=text("(WalkCompose.expand ",n.term," ",a," ",b," [",terms.join(","),"] rfl)");
        string clean;
        auto p=prefixSum(cs,n).reduce(clean);
        auto q=visit(p);
        h=text("(Eq.trans ",h," ",clean,")");
        return Piece(q.value,q.eq?text("(Eq.trans ",h," ",q.eq,")"):h);
    }

    // Every occurrence of the same clock in different summands must
    // still feed the same table. In particular choose(i+i,k) is not a
    // convolution of two independent geometric random variables.
    Piece split(Form f,size_t k) {
        if(!k) return Piece(Form.lit("1"),text("(Nat.choose_zero_right ",f.term,")"));
        if(k==1) {
            auto x=visit(f);
            auto one=text("(Nat.choose_one_right ",f.term,")");
            return Piece(x.value,x.eq?text("(Eq.trans ",one," ",x.eq,")"):one);
        }
        if(f.kind==K.bit || f.kind==K.opposite) {
            auto b=f.kind==K.bit?f.name:"(!" ~ f.l.name ~ ")";
            return Piece(Form.lit("0"),text("(WalkVandermonde.bit ",b," ",k-2,")"));
        }
        if(natural(f)) return Piece(Form.choose(f,k));
        if(f.kind==K.choose) return compose(f.l,f.order,k);
        if(f.kind==K.mul) return grid(f.l,f.r,k);
        if(f.kind!=K.add) return Piece(Form.choose(f,k));
        if(k>remaining) throw new OutsideWalk;
        remaining-=k;
        auto x=f.l, y=f.r;
        auto row=split(y,k);
        foreach(i;0..k) {
            auto j=k-i-1;
            auto a=split(x,i+1), b=split(y,j);
            row=Piece(row.value.plus(a.value.times(b.value)),
                text("(WalkVandermonde.step ",x.term," ",y.term," ",i," ",j," ",
                    row.proof," ",a.proof," ",b.proof,")"));
        }
        return Piece(row.value,text("(Eq.trans (WalkVandermonde.expand ",x.term," ",y.term,
            " ",k,") ",row.proof,")"));
    }
}

// The law and the raw probe stay intact. Only the real expression
// consumed by the moment solver needs separate factors per clock.
package Form separate(Form f,ref string castEq) {
    Expansion pass;
    auto x=pass.visit(f);
    if(!x.eq) return f;
    if(pass.bindings.length) x.eq="(" ~ pass.bindings.join("") ~ x.eq ~ ")";
    string clean;
    auto value=x.value.reduce(clean);
    castEq=text("(Eq.trans ",castEq," (WalkVandermonde.replace ",f.castProof,
        " (Eq.trans ",x.eq," ",clean,") ",value.castProof,"))");
    return value;
}
