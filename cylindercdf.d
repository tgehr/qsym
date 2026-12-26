/// Lower orthants of piecewise constant planar densities. Reuse the
/// integration tree for the displayed law. A vertical strip of constant
/// weight contributes a difference of two integrated positive parts.
module qsym.cylindercdf;

import qsym.cylinder : Cell, Piece, Tree, constant, split;
import qsym.ir : Q = Rational;
import qsym.orbit : LatticeCDF;
import qsym.realterm : Polynomial;
import std.array : join;
import std.conv : text;

@safe:

private struct Edge {
    Q b, k;
    bool read(Polynomial p) {
        Polynomial slope, base;
        return split(p,slope,base) && constant(base,b) && constant(slope,k);
    }
    string data() { return text("⟨",b,", ",k,"⟩"); }
}

private string plus(Q c) { return c.zero ? "" : (c<Q(0) ? "" : "+") ~ c.toString; }
private string ramp(string s) { return "max(0," ~ s ~ ")"; }

/// The displays use the ramp formula from the former joint CDF reader.
/// Here each individual strip can have its own weight. The checked
/// coordinates and weights come from the same traversal as the formula.
package struct Sweep {
    string x, y;
    private string[] charts;
    private string[] terms;
    private Q[string] weights;

    private void add(Q c, string s) {
        if (s !in weights) terms ~= s;
        weights[s] = weights.get(s,Q(0)) + c;
    }
    private void edge(Q l, Q r, Edge e, Q c) {
        if (c.zero) return;
        auto a = ramp(x ~ plus(-l)), b = ramp(x ~ plus(-r));
        auto dx = "(" ~ a ~ "-" ~ b ~ ")";
        if (e.k.zero) {
            add(c,dx ~ "·" ~ ramp(y ~ plus(-e.b)));
            return;
        }
        auto start = plus(-e.b-e.k*l);
        auto step = e.k == Q(-1) ? "+" ~ a ~ "-" ~ b :
            e.k.one ? "-" ~ a ~ "+" ~ b : plus(-e.k) ~ "·" ~ dx;
        auto weight = c / (Q(2)*e.k);
        add(weight,ramp(y ~ start) ~ "^2");
        add(-weight,ramp(y ~ step ~ start) ~ "^2");
    }

    /// Check every interval before offering a cumulative reading.
    /// Never integrate a varying density as a constant.
    bool include(Tree tree, Piece[] factors) {
        alias T = Tree.Kind;
        Q l;
        if (tree.kind != T.start || !constant(tree.at,l)) return false;
        auto start = l, lo = tree.at;
        string[] columns;
        auto rest = tree.parts[0];
        for (; rest.kind == T.next; rest = rest.parts[1]) {
            Q r;
            if (!constant(rest.at,r)) return false;
            auto cell = Cell.init.inside(lo,rest.at);
            auto t = rest.parts[0];
            if (t.kind == T.zero) {
                // An empty vertical column. Both halves of the degenerate
                // profile are checked to vanish.
                columns ~= text("(",r,", ⟨⟨0, 0⟩, []⟩)");
                l = r;
                lo = rest.at;
                continue;
            }
            Edge lower;
            if (t.kind != T.start || !lower.read(t.at)) return false;
            auto first = lower.data(), bottom = t.at;
            string[] strips;
            auto more = t.parts[0];
            for (; more.kind == T.next; more = more.parts[1]) {
                Q c;
                Edge upper;
                if (!upper.read(more.at) ||
                    !constant(cell.inside(bottom,more.at).weight(factors),c)) return false;
                strips ~= text("(",upper.data,", ",c,")");
                edge(l,r,lower,c);
                edge(l,r,upper,-c);
                bottom = more.at;
                lower = upper;
            }
            if (more.kind != T.stop) return false;
            columns ~= text("(",r,", ⟨",first,", [",strips.join(", "),"]⟩)");
            l = r;
            lo = rest.at;
        }
        if (rest.kind != T.stop) return false;
        charts ~= text("⟨",start,", [",columns.join(", "),"]⟩");
        return true;
    }

    LatticeCDF result(bool normalize, bool markers, string trees) {
        string display;
        foreach (s; terms) {
            auto c = weights[s];
            if (c.zero) continue;
            if (c < Q(0)) { display ~= "-"; c = -c; }
            else if (display.length) display ~= "+";
            if (!c.one) display ~= text(c,"·");
            display ~= s;
        }
        if (!display.length || !charts.length) return LatticeCDF.init;
        enum ns = "Distribution.Cylinder.Orthant.";
        auto data = "[" ~ charts.join(",\n        ") ~ "]";
        auto rule = normalize ? "normalized" : "raw";
        auto proof = markers ?
            ns ~ "marked_" ~ rule ~ " (evaluated γ ξ ρ) balanced " ~ data ~ " rfl " ~
                (normalize ? "drawn " ~ trees ~ " " : "") ~ "rfl x y" :
            ns ~ rule ~ " (reported γ ξ ρ) drawn " ~ data ~ " rfl x y";
        return LatticeCDF(display,ns ~ "cumulative " ~ data,null,normalize,null,proof);
    }
}
