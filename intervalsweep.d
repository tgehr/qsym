module qsym.intervalsweep;

import qsym.ir : Rational;
import qsym.realterm : rationalForm;

@safe:

/// A step function has three possibly different heights at a cut: the
/// left limit, the value at the cut, and the right limit. Keep both changes
/// relative to the left limit so even opposite changes at the same point
/// retain their exact endpoint contribution.
package struct IntervalSweep {
    private struct Cut {
        Rational x, jump, at;
    }
    private struct Piece {
        Rational lo, hi, height;
        bool left, right;
    }
    private Cut[] cuts;
    private bool overflow;

    private void event(Rational x, Rational jump, Rational at) {
        if (overflow) return;
        size_t i;
        while (i < cuts.length && cuts[i].x < x) ++i;
        if (i < cuts.length && cuts[i].x == x) {
            cuts[i].jump = cuts[i].jump + jump;
            cuts[i].at = cuts[i].at + at;
        } else {
            if (cuts.length >= 64 || x.words > 64) { overflow = true; return; }
            cuts = cuts[0..i] ~ Cut(x,jump,at) ~ cuts[i..$];
        }
    }

    void add(Rational lo, Rational hi, Rational height, bool leftClosed = true, bool rightClosed = true) {
        if (lo > hi || lo == hi && !(leftClosed && rightClosed)) return;
        event(lo,height,leftClosed ? height : Rational(0));
        event(hi,-height,rightClosed ? Rational(0) : -height);
    }

    void remove(Rational x, Rational height) { event(x,Rational(0),-height); }

    void scale(Rational factor) {
        foreach (ref c; cuts) {
            c.jump = c.jump * factor;
            c.at = c.at * factor;
        }
    }

    private bool pieces(out Piece[] result) {
        if (overflow || !cuts.length) return false;
        Rational before, start;
        bool closed;
        Piece[] corrections;
        foreach (c; cuts) {
            auto after = before + c.jump, here = before + c.at;
            if (after < Rational(0) || here < Rational(0) || after.words > 128 || here.words > 128) return false;
            if (before != after) {
                // Prefer assigning an endpoint to a neighbouring interval
                // over introducing a separate singleton.
                auto left = here == before || here == before + after;
                auto right = here == after || here == before + after;
                if (!before.zero) result ~= Piece(start,c.x,before,closed,left);
                start = c.x;
                closed = right;
                if (left) here = here - before;
                if (right) here = here - after;
            } else here = here - before;
            if (!here.zero) corrections ~= Piece(c.x,c.x,here,true,true);
            before = after;
        }
        result ~= corrections;
        return before.zero;
    }

    string density(string axis) {
        Piece[] terms;
        if (!pieces(terms)) return null;
        if (!terms.length) return "0";
        auto common = terms[0].height;
        foreach (t; terms) if (t.height != common && t.height != -common) common = Rational(1);
        string sum;
        foreach (t; terms) {
            string lo = t.lo.toString, hi = t.hi.toString;
            auto condition = t.lo == t.hi ? axis ~ "=" ~ lo :
                lo ~ (t.left ? "≤" : "<") ~ axis ~ "∧" ~ axis ~ (t.right ? "≤" : "<") ~ hi;
            auto weight = t.height / common;
            if (weight < Rational(0)) {
                sum ~= "-";
                weight = -weight;
            } else if (sum.length) sum ~= "+";
            if (!weight.one) sum ~= weight.toString ~ "·";
            sum ~= "[" ~ condition ~ "]";
        }
        if (terms.length > 1) sum = "(" ~ sum ~ ")";
        return common.one ? sum : common.toString ~ "·" ~ sum;
    }

    /// The numbers where the function changes, in ascending order.
    Rational[] places() const {
        Rational[] x;
        foreach (ref c; cuts) x ~= c.x;
        return x;
    }

    /// The function of `x` as Lean shows it, and as data of `RealTerm.Piece`.
    bool steps(out string expression, out string data) {
        Piece[] terms;
        if (!pieces(terms) || !terms.length) return false;
        foreach (i, t; terms) {
            auto lo = rationalForm(t.lo).term, hi = rationalForm(t.hi).term;
            auto shown = "(if " ~ t.lo.toString ~ (t.left ? " ≤" : " <") ~ " x ∧ x " ~ (t.right ? "≤ " : "< ") ~ t.hi.toString ~
                " then (" ~ t.height.toString ~ " : ℝ) else 0)";
            auto part = "(.mask (.and (" ~ (t.left ? ".le " : ".lt ") ~ lo ~ " (.atom 0)) (" ~ (t.right ? ".le " : ".lt ") ~ "(.atom 0) " ~ hi ~
                ")) (.term " ~ rationalForm(t.height).term ~ "))";
            expression = i ? expression ~ " + " ~ shown : shown;
            data = i ? "(.add " ~ data ~ " " ~ part ~ ")" : part;
        }
        return true;
    }
}

unittest {
    auto zero = Rational(0), one = Rational(1), two = Rational(2), half = two.inverse;
    IntervalSweep joined;
    joined.add(one,two,half);
    joined.add(zero,one,half);
    assert(joined.density("x") == "1/2·([0≤x∧x≤2]+[x=1])");
    joined.remove(one,half);
    assert(joined.density("x") == "1/2·[0≤x∧x≤2]");
    joined.remove(one,half);
    joined.scale(two);
    assert(joined.density("x") == "([0≤x∧x≤2]-[x=1])");
    joined.remove(one,half);
    assert(!joined.density("x").length);

    IntervalSweep open;
    open.add(-one,zero,one,false,true);
    open.add(zero,one,one,false,false);
    assert(open.density("t") == "[-1<t∧t<1]");
    open.add(zero,one,two,false,true);
    assert(open.density("t") == "([-1<t∧t≤0]+3·[0<t∧t<1]+2·[t=1])");

    IntervalSweep point;
    point.add(zero,zero,two);
    point.add(-one,-one,half,true,false);
    assert(point.density("z") == "2·[z=0]");
}
