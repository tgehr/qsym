/// Polynomials in one variable with rational coefficients, from the constant one on.
module qsym.univariate;

import qsym.ir : Rational;
import std.bigint : BigInt, divMod;

@safe:

private alias Q = Rational;

/// Without zeros behind the highest power.
package Q[] trimmed(Q[] c) {
    while (c.length && c[$-1].zero) c = c[0 .. $-1];
    return c;
}
package Q at(const Q[] c, Q x) {
    auto y = Q(0);
    foreach_reverse (a; c) y = y*x+a;
    return y;
}
/// The quotient and the remainder.
package Q[] divided(const Q[] a, const Q[] b, out Q[] rest) {
    rest = a.dup;
    if (a.length < b.length) return null;
    auto q = new Q[a.length-b.length+1];
    foreach_reverse (i; 0 .. q.length) {
        q[i] = rest[i+b.length-1]/b[$-1];
        foreach (j, y; b) rest[i+j] = rest[i+j]-q[i]*y;
    }
    rest = trimmed(rest);
    return q;
}
/// The greatest common divisor, whose highest coefficient is one.
package Q[] common(Q[] a, Q[] b) {
    a = trimmed(a.dup);
    b = trimmed(b.dup);
    while (b.length) {
        Q[] rest;
        divided(a,b,rest);
        a = b;
        b = rest;
        if (b.length) { auto k = b[$-1].inverse; foreach (ref x; b) x = x*k; }
    }
    if (a.length) { auto k = a[$-1].inverse; foreach (ref x; a) x = x*k; }
    return a;
}
/// The rational numbers for which it is zero, if they consist of small ones.
package Q[] roots(const Q[] c) {
    enum most = 1000;
    Q[] all;
    if (c.length < 2) return all;
    size_t least;
    while (least < c.length && c[least].zero) ++least;
    if (least == c.length) return all;
    if (least) all ~= Q(0);
    auto denominator = BigInt(1);
    foreach (x; c) denominator = denominator*(Q(denominator,BigInt(1))*x).denominator;
    BigInt whole(Q x) { auto y = x*Q(denominator,BigInt(1)); return y.numerator < 0 ? -y.numerator : y.numerator; }
    long[] divisors(BigInt n) {
        long[] some;
        foreach (k; 1 .. most+1) if (n%k == 0) some ~= k;
        return some;
    }
    auto above = divisors(whole(c[least])), below = divisors(whole(c[$-1]));
    foreach (q; below) foreach (p; above) {
        auto x = Q(p)/Q(q);
        if (x.denominator != BigInt(q)) continue;
        foreach (y; [x,Q(0)-x]) if (at(c,y).zero) all ~= y;
    }
    return all;
}
/// How many real numbers there are for which it is zero, by Sturm's theorem.
package size_t zeros(const Q[] c) {
    Q[][] all = [trimmed(c.dup)];
    Q[] d;
    foreach (i; 1 .. all[0].length) d ~= all[0][i]*Q(cast(long)i);
    while (d.length) {
        all ~= d;
        Q[] rest;
        divided(all[$-2],d,rest);
        foreach (ref x; rest) x = Q(0)-x;
        d = rest;
    }
    // Changes of the sign on the left and on the right of all of them.
    size_t changes(bool left) {
        size_t n;
        int last;
        foreach (p; all) if (p.length) {
            auto sign = p[$-1] < Q(0) ? -1 : 1;
            if (left && p.length%2 == 0) sign = -sign;
            n += last && sign != last;
            last = sign;
        }
        return n;
    }
    return changes(true)-changes(false);
}
/// The numbers for which it is zero, if all of them are rational.
package bool solved(const Q[] c, out Q[] all) {
    all = roots(c);
    return zeros(c) == all.length;
}

unittest {
    Q[] of(int[] c...) { Q[] x; foreach (a; c) x ~= Q(a); return x; }
    // (x-1)²(x²-3x+3), and 2x²-x-1
    assert(roots(of(3,-9,10,-5,1)) == [Q(1)]);
    assert(roots(of(-1,-1,2)) == [Q(1),Q(-1)/Q(2)] || roots(of(-1,-1,2)) == [Q(1),Q(0)-Q(1)/Q(2)]);
    assert(roots(of(0,0,1,1)) == [Q(0),Q(-1)]);
    assert(!roots(of(-2,0,1)).length);
    assert(common(of(-1,0,1),of(1,2,1)) == of(1,1));
    assert(common(of(3,-9,10,-5,1),of(9,-29,35,-19,4)) == of(1,-2,1));
    assert(common(of(1,1),of(2,1)) == of(1));
    Q[] rest;
    assert(divided(of(-1,0,1),of(1,1),rest) == of(-1,1) && !rest.length);
    assert(zeros(of(3,-9,10,-5,1)) == 1 && zeros(of(-2,0,1)) == 2 && zeros(of(1,0,1)) == 0 && zeros(of(0,-1,0,1)) == 3 && zeros(of(5)) == 0);
    assert(solved(of(3,-9,10,-5,1),rest) && rest == [Q(1)]);
    assert(!solved(of(2,-2,-1,1),rest));
}
