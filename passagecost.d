module qsym.passagecost;

import qsym.number : BigInt, Rational;
import qsym.univariate : at, trimmed;
import std.conv : text;

@safe:

private alias Q = Rational;

private Q whole(BigInt n) { return Q(n,BigInt(1)); }

private void append(ref string sum, Q scale, string term) {
    if (scale.zero) return;
    if (scale < Q(0)) {
        sum ~= "-";
        scale = -scale;
    } else if (sum.length) sum ~= "+";
    if (!term.length) sum ~= scale.toString;
    else sum ~= scale.one ? term : text(scale,"·",term);
}

private string polynomial(Q[] a, string x) {
    string sum;
    foreach (i,q; a) if (!q.zero)
        append(sum,q,!i ? "" : i == 1 ? x : text(x,"^",i));
    return sum.length ? sum : "0";
}

/// Keep the constructor tree for the proof, even when the emitted value
/// simplifies to a constant. Coefficients are ordered by ascending degree.
struct Cost {
    string lean;
    private Q[] terms;
    private enum maxDegree = 24;
    private enum maxSyntax = 4096;

    static Cost variable() { return Cost(".var",[Q(0),Q(1)]); }

    static Cost literal(BigInt n) {
        if (n < 0 || n.uintLength > maxSyntax / 16) return Cost.init;
        return Cost(text("(.lit ",n,")"),trimmed([whole(n)]));
    }

    bool valid() const { return lean.length != 0; }
    bool constant() const { return valid && terms.length < 2; }
    bool identity() const { return lean == ".var"; }

    Cost add(Cost q) {
        if (!valid || !q.valid || lean.length + q.lean.length + 8 > maxSyntax) return Cost.init;
        import std.algorithm : max;
        auto a = new Q[max(terms.length,q.terms.length)];
        a[0..terms.length] = terms[];
        foreach (i,b; q.terms) a[i] = a[i]+b;
        return Cost(text("(.add ",lean," ",q.lean,")"),a);
    }

    Cost mul(Cost q) {
        if (!valid || !q.valid || lean.length + q.lean.length + 8 > maxSyntax ||
            terms.length + q.terms.length > maxDegree + 2) return Cost.init;
        Q[] a;
        if (terms.length && q.terms.length) {
            a = new Q[terms.length+q.terms.length-1];
            foreach (i,x; terms) if (!x.zero)
                foreach (j,y; q.terms) if (!y.zero) a[i+j] = a[i+j] + x*y;
        }
        return Cost(text("(.mul ",lean," ",q.lean,")"),a);
    }

    Cost power(uint n) {
        if (!valid || n > maxDegree) return Cost.init;
        // ClosedArithmetic reduces positive powers with the base as seed.
        if (!n) return literal(BigInt(1));
        auto p = this;
        foreach (i; 1 .. n) p = p.mul(this);
        return p;
    }

    // Horner substitution of start + stride*i for the terminal counter.
    private Q[] affine(BigInt start, BigInt stride) {
        auto a = new Q[terms.length];
        auto c = whole(start), d = whole(stride);
        foreach_reverse (i,q; terms) {
            foreach_reverse (j; 1 .. terms.length-i) a[j] = c*a[j] + d*a[j-1];
            a[0] = c*a[0] + q;
        }
        return trimmed(a);
    }

    string display(BigInt start, BigInt stride, string i) {
        return valid ? polynomial(affine(start,stride),i) : null;
    }

    // For Z of Poisson mean gap-k, keep H(j) = E[f(k+j+Z)] as a polynomial
    // in k. A Horner step f -> a + n*f updates H(j) to
    // a + (k+j)*H(j) + (gap-k)*H(j+1). The final difference is the
    // multiplier of (-1)^k * (gap-k)^k / k! in Cost.factor.
    private Q[] difference(BigInt c, BigInt d, Q gap) {
        auto f = affine(c,d);
        if (f.length < 2) return null;
        auto h = new Q[][f.length+1];
        foreach (ref row; h) row = [f[$-1]];
        foreach_reverse (i,a; f[0..$-1]) {
            foreach (j; 0 .. i+2) {
                auto row = new Q[f.length-i];
                row[0] = a;
                foreach (r,b; h[j]) {
                    auto next = h[j+1][r];
                    row[r] = row[r] + Q(cast(long)j)*b + gap*next;
                    row[r+1] = row[r+1] + b - next;
                }
                h[j] = row;
            }
        }
        foreach (i,ref q; h[1]) q = q-h[0][i];
        return trimmed(h[1]);
    }

    private static Q[] expanded(Q[] delta, Q gap, BigInt offset) {
        Q[] result;
        foreach (k; 0 .. cast(int)offset.toLong) {
            auto y = gap-Q(k);
            auto q = at(delta,Q(k));
            foreach (j; 1 .. k+1) q = -q*y/Q(j);
            result ~= q;
        }
        return result;
    }

    Rational[] coefficients(BigInt c, BigInt d, Rational gap, BigInt offset) {
        // Bound closed kernel reductions. Longer costs use the generic
        // moment theorem directly and keep the same exact display.
        if (!valid || offset <= 0 || offset > 6 || terms.length > 5 || lean.length > 64 ||
            c.uintLength + d.uintLength + gap.words > 8) return null;
        // Multiplication composes Newton actions. Repeated reductions at
        // high basis indices are particularly expensive for a product.
        if (offset > 1 && (terms.length > 3 || lean.length > 32)) return null;
        if (offset > 3 && terms.length > 2) return null;
        return expanded(difference(c,d,gap),gap,offset);
    }

    string expectation(BigInt c, BigInt d, Rational gap, BigInt offset) {
        if (!valid || offset <= 0) return null;
        string sum;
        append(sum,at(terms,whole(c)),"");
        auto delta = difference(c,d,gap);
        if (delta.length) {
            if (offset <= 6) {
                foreach (k,q; expanded(delta,gap,offset))
                    append(sum,q,text("exp(",gap-Q(cast(long)k),")"));
            } else {
                auto factor = polynomial(delta,"k");
                if (delta.length > 1) factor = "(" ~ factor ~ ")";
                if (sum.length) sum ~= "+";
                sum ~= text("∑(k:ℕ). [k<",offset,"]·(-1)^k·(",gap,"-k)^k·",
                    factor == "1" ? "" : factor ~ "·","exp(",gap,"-k)/k!");
            }
        }
        return sum.length ? sum : "0";
    }
}

unittest {
    auto n = Cost.variable();
    auto zero = BigInt(0), one = BigInt(1), two = BigInt(2), three = BigInt(3);
    auto square = n.mul(n), gap = Q(3)/Q(2);
    assert(n.identity && !square.identity && !Cost.init.valid);
    assert(!n.power(25).valid && !n.add(Cost.init).valid);
    assert(n.power(0).lean == "(.lit 1)" && n.power(1).identity);
    assert(n.power(2).lean == square.lean);
    assert(square.display(three,two,"i") == "9+12·i+4·i^2");
    assert(square.expectation(three,two,Q(1)/Q(2),one) == "9+20·exp(1/2)");
    assert(square.coefficients(zero,one,gap,two) == [Q(4),Q(-2)]);
    assert(square.expectation(zero,one,gap,two) == "4·exp(3/2)-2·exp(1/2)");
    assert(square.expectation(three,zero,gap,two) == "9");
    auto cubic = n.power(3);
    assert(cubic.expectation(zero,one,Q(1),one) == "10·exp(1)");
    assert(!cubic.coefficients(three,two,gap,two).length);
    assert(cubic.expectation(three,two,gap,two) == "27+332·exp(3/2)-154·exp(1/2)");
    assert(cubic.expectation(three,two,Q(7),BigInt(7)) ==
        "27+∑(k:ℕ). [k<7]·(-1)^k·(7-k)^k·(2114-24·k)·exp(7-k)/k!");
}
