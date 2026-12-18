module qsym.intervalsweep;

import qsym.ir : Rational;
import std.array : join;
import std.conv : text;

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
            // Bound both the number of cells and the case split in Lean.
            if (cuts.length >= 16 || x.words > 64) { overflow = true; return; }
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

    private string render(string axis, bool lean) {
        Piece[] terms;
        if (!pieces(terms)) return null;
        if (!terms.length) return "0";
        auto common = terms[0].height;
        foreach (t; terms) if (t.height != common && t.height != -common) common = Rational(1);
        string mul = lean ? " * " : "·", sum;
        foreach (t; terms) {
            string condition, lo = t.lo.toString, hi = t.hi.toString;
            if (t.lo == t.hi) condition = axis ~ (lean ? " = " : "=") ~ lo;
            else {
                auto space = lean ? " " : "";
                condition = lo ~ space ~ (t.left ? "≤" : "<") ~ space ~ axis ~ space ~ "∧" ~ space ~
                    axis ~ space ~ (t.right ? "≤" : "<") ~ space ~ hi;
            }
            auto weight = t.height / common;
            if (weight < Rational(0)) {
                sum ~= lean ? " - " : "-";
                weight = -weight;
            } else if (sum.length) sum ~= lean ? " + " : "+";
            if (!weight.one) sum ~= weight.toString ~ mul;
            sum ~= lean ? "(if " ~ condition ~ " then (1 : ℝ) else 0)" : "[" ~ condition ~ "]";
        }
        if (terms.length > 1) sum = "(" ~ sum ~ ")";
        return common.one ? sum : common.toString ~ mul ~ sum;
    }

    string density(string axis) { return render(axis,false); }
    string literal() {
        auto expression = render("x",true);
        return expression.length ? "(fun x : ℝ => " ~ expression ~ ")" : null;
    }

    /// Check every open cell and every cut. The a.e. variant is for laws
    /// whose preceding image theorem already discarded finitely many points.
    string proof(bool ae = false) {
        if (overflow || !cuts.length) return null;
        string arg(size_t i) { return "(" ~ cuts[i].x.toString ~ " : ℝ)"; }
        string proof;
        if (ae) {
            string[] exclusions, names;
            foreach (i; 0..cuts.length) {
                exclusions ~= "(show Filter.Eventually (fun x => x ≠ " ~ arg(i) ~
                    ") (MeasureTheory.ae MeasureTheory.volume) by simp [MeasureTheory.ae_iff])";
                names ~= text("ne",i);
            }
            proof = "filter_upwards [" ~ exclusions.join(", ") ~ "] with x " ~ names.join(" ");
        } else proof = "intro x";
        string solve = "norm_num [Distribution.Uniform.pdf, Set.indicator, Set.mem_Icc";
        foreach (i; 0..cuts.length) {
            if (i) proof ~= text("\n  have edge",i," : ",arg(i-1)," < ",arg(i)," := by norm_num");
        }
        string facts;
        foreach (i; 0..cuts.length) {
            auto name = text("cut",i);
            facts ~= ", " ~ name ~ ", " ~ name ~ ".le, " ~ name ~ ".ne, " ~ name ~ ".ne', " ~
                "not_le_of_gt " ~ name ~ ", not_lt_of_ge " ~ name ~ ".le";
        }
        foreach (i; 0..cuts.length) {
            proof ~= text("\n  rcases lt_trichotomy x ",arg(i)," with cut",i," | heq | cut",i,"\n  · ");
            foreach (j; i+1..cuts.length)
                proof ~= text("have cut",j," := lt_trans cut",j-1," edge",j,"\n    ");
            proof ~= solve ~ facts ~ "]\n  · ";
            proof ~= ae ? text("exact (ne",i," heq).elim") : "subst x\n    " ~ solve ~ "]";
        }
        return proof ~ "\n  " ~ solve ~ facts ~ "]";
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
