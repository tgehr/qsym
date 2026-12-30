/// Common factors of exponential polynomials on several intervals.
module qsym.exponentialcontent;

import qsym.formalsum : Part, Sum, Sums;
import qsym.ir : Rational;
import qsym.realdata : Data;
import qsym.univariate : common, divided;
import std.conv : text;

@safe:

private alias Q = Rational;

// Terms with the same powers and exponents differing by rational constants.
// Write the exponent with largest shift as E. With a common step h these
// terms are one polynomial in exp(-h), times the powers and exp(E).
private struct Group {
    size_t cell;
    Part top;
    Part[] terms;
    Q[] coefficients;

    bool append(Part p) {
        Q shift;
        if (top.powers != p.powers || !Sums.minus(Sum(p.exponent),Sum(top.exponent)).number(shift)) return false;
        if (shift > Q(0)) top = p;
        terms ~= p;
        return true;
    }
    Q offset(Part p) {
        Q shift;
        Sums.minus(Sum(top.exponent),Sum(p.exponent)).number(shift);
        return shift;
    }
    // Bound the degree before allocating. Small inputs can have large gaps.
    bool polynomial(Q step) {
        foreach (p; terms) {
            auto n = offset(p)/step;
            if (!n.small || n.integer < 0 || n.integer > 32) return false;
            while (coefficients.length <= n.integer) coefficients ~= Q(0);
            coefficients[n.integer] = p.factor;
        }
        return !coefficients[0].zero;
    }
    Sum expand(Q[] cs, Q step) {
        Sum s;
        foreach (i, c; cs) if (!c.zero) {
            auto e = Sums.minus(Sum(top.exponent),Sums.number(Q(cast(long)i)*step));
            if (!e.known) return Sum.none;
            s = Sums.add(s,Sum([Part(top.powers,c,e.parts)]));
        }
        return s;
    }
}

// Repeated roots at one often come from independent bounded integrals.
private Data factored(Sums a, Q[] cs, Q step) {
    Q[] base = [Q(1),Q(-1)], rest;
    uint count;
    while (cs.length > 1) {
        auto q = divided(cs,base,rest);
        if (rest.length) break;
        cs = q;
        ++count;
    }
    auto term = a.data(Group.init.expand(cs,step),0);
    if (!count) return term;
    auto x = Data(".one").minus(Data.of(".fn",Data(".exp"),Data.number(-step)));
    return term.times(count == 1 ? x : Data.of(".pow",x,Data(text(count))));
}

/// Factor once outside the piecewise sum. The GCD is taken across *all*
/// monomials of *all* nonzero cells, so the same factor applies everywhere.
/// This proposes only an identity by multiplication, with no nonzero
/// obligation. The ordinary grid certificate checks every cell against its
/// integrals, using the new expression including the factor.
package void exponentialContent(Sums a, ref Sum[] values, ref Data apart) {
    Group[] groups;
    Q step;
    foreach (i, v; values) {
        if (v.zero) continue;
        if (!v.known || v.parts.length < 2 || v.parts.length > 128) return;
        auto start = groups.length;
        next: foreach (p; v.parts) {
            foreach (ref g; groups[start .. $]) if (g.append(p)) continue next;
            groups ~= Group(i,p,[p]);
        }
        foreach (ref g; groups[start .. $]) {
            if (g.terms.length == 1) return;
            foreach (p; g.terms) step = Sums.divisor(step,g.offset(p));
        }
    }
    if (groups.length < 2 || step.zero) return;
    Q[] gcd;
    foreach (ref g; groups) {
        if (!g.polynomial(step)) return;
        gcd = common(gcd,g.coefficients);
        if (gcd.length < 2) return;
    }
    auto unit = gcd[0];
    foreach (ref c; gcd) c = c/unit;
    auto reduced = new Sum[values.length];
    Q scale;
    foreach (ref g; groups) {
        Q[] rest;
        auto q = divided(g.coefficients,gcd,rest);
        if (rest.length) return;
        foreach (c; q) scale = Sums.divisor(scale,c < Q(0) ? -c : c);
        reduced[g.cell] = Sums.add(reduced[g.cell],g.expand(q,step));
        if (!reduced[g.cell].known) return;
    }
    auto factor = Group.init.expand(gcd,step);
    if (!factor.known || scale.zero || Sums.size(factor)+Sums.size(reduced) >= Sums.size(values)) return;
    foreach (i, ref s; reduced) {
        if (!Sums.same(a.mul(factor,s),values[i])) return;
        s = Sums.scale(s,scale.inverse);
    }
    apart = apart.times(Data.number(scale)).times(factored(a,gcd,step));
    values = reduced;
}
