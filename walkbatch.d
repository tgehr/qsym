// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.walkbatch;

import qsym.number : Rational, BigInt;

struct Column {
    Rational p;
    size_t hits, misses;
}

// Build G[i] = E[X^(n+i) choose(X,2)^t] at every degree required
// by the conditional counts. Row k tracks an extra choose(X,k), with
// denominator b^(degree+k) before reduction, as in PowerTable.
package BigInt[] geometric(Rational q,size_t n,size_t t,size_t extra,out BigInt denominator) {
    auto a=q.numerator;
    auto b=q.denominator-a;
    auto degree=n+2*t+extra;
    auto row=new BigInt[degree+1];
    row[0]=BigInt(1);
    foreach(k;0..degree) row[k+1]=row[k]*a;

    denominator=BigInt(1);
    static size_t choose(size_t k) { return k?k*(k-1)/2:0; }
    foreach(_;0..t) {
        degree-=2;
        denominator*=b*b;
        foreach(k;0..degree+1)
            row[k]=b*b*choose(k)*row[k]+b*k*(k+1)*row[k+1]+choose(k+2)*row[k+2];
    }
    auto result=new BigInt[extra+1];
    while(true) {
        if(degree<=extra) result[extra-degree]=row[0];
        if(!degree) break;
        --degree;
        denominator*=b;
        foreach(k;0..degree+1)
            row[k]=b*k*row[k]+(k+1)*row[k+1];
    }
    // Put every degree over the final common denominator so all
    // further shifts and insertions can use integer arithmetic.
    auto factor=BigInt(1);
    foreach_reverse(i;0..extra) {
        factor*=b;
        result[i]*=factor;
    }
    return result;
}

// For d powers of a count, expand in falling factorials (x)_k.
// Multiplication by x sends (x)_k to k*(x)_k + (x)_(k+1). Weight
// each distinct visit by its probability m/b and clear b^d.
private BigInt[] coefficients(size_t d,BigInt m,BigInt b) {
    auto row=new BigInt[d+1];
    row[0]=BigInt(1);
    foreach(i;0..d) {
        foreach_reverse(k;1..i+2)
            row[k]=k*b*row[k]+m*row[k-1];
        row[0]=BigInt(0);
    }
    return row;
}

// For Y ~ Binomial(X,p), a visit cannot be both a hit and a miss.
// Hence E[(Y)_h (X-Y)_j | X] = (X)_(h+j) p^h (1-p)^j. Convolve
// the two sets of coefficients before multiplying by the common
// time's falling factorial. This needs one row, not a full table.
private BigInt[] insert(BigInt[] g,Column col,ref BigInt denominator) {
    auto d=col.hits+col.misses;
    if(!d) return g;
    auto c=col.p.numerator, m=col.p.denominator;
    auto yes=coefficients(col.hits,c,m);
    auto no=coefficients(col.misses,m-c,m);
    return applyRow(g,combine(yes,no),m,denominator);
}

package BigInt[] combine(BigInt[] yes,BigInt[] no) {
    auto weights=new BigInt[yes.length+no.length-1];
    foreach(h,x;yes) foreach(j,y;no) weights[h+j]+=x*y;
    return weights;
}

// A subtree already contributes a polynomial in the falling factorials
// of the incoming count. Insert any direct reads of this count before
// weighting distinct visits by the probability of reaching the child.
package BigInt[] conditional(BigInt[] child,size_t d,BigInt m,BigInt b) {
    if(child.length==1) return coefficients(d,m,b);
    auto row=new BigInt[child.length+d];
    row[0..child.length]=child[];
    foreach(i;child.length..row.length) {
        foreach_reverse(k;1..i+1) row[k]=k*row[k]+row[k-1];
        row[0]=BigInt(0);
    }
    auto factor=BigInt(1);
    foreach(ref x;row) { x*=factor; factor*=m; }
    factor=BigInt(1);
    foreach_reverse(ref x;row) { x*=factor; factor*=b; }
    return row;
}

package BigInt[] applyRow(BigInt[] g,BigInt[] weights,BigInt m,ref BigInt denominator) {
    auto d=weights.length-1;
    auto result=new BigInt[g.length-d];
    foreach(k,w;weights) {
        if(w!=0) foreach(i,ref v;result) v+=g[i]*w;
        if(k==d) break;
        // The next extra factor is X-k. Advancing i multiplies by X.
        foreach(i;0..g.length-k-1) g[i]=g[i+1]-k*g[i];
        denominator*=m;
    }
    return result;
}

// Contract streams from the last draw back to the first. Earlier
// columns receive the whole sequence, never an independent copy of X.
// BatchMoment.moments proves the transform and BatchMoment.exact checks
// the resulting rational, including for products of hits and misses.
Rational mixedMoment(Rational q,size_t n,size_t t,Column[] cols) {
    size_t extra;
    foreach(col;cols) extra+=col.hits+col.misses;
    BigInt denominator;
    auto g=geometric(q,n,t,extra,denominator);
    foreach_reverse(col;cols) g=insert(g,col,denominator);
    return Rational(g[0],denominator);
}

unittest {
    auto half=Rational(1)/Rational(2);
    // Conditional on X, two separate streams give E[YZ] = E[X²]/4.
    // Two reads of a single stream give E[Y²] = E[X(X+1)]/4.
    auto bit=Column(half,1,0);
    assert(mixedMoment(half,0,0,[bit,bit])==Rational(3)/Rational(4));
    assert(mixedMoment(half,0,0,[Column(half,2,0)])==Rational(1));
    assert(mixedMoment(half,0,0,[Column(half,1,1)])==half);
    assert(mixedMoment(half,0,1,null)==Rational(1));
}
