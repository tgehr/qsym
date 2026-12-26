/// Rows of numbers that programs of bounded draws return. In every result, the
/// first entries that move independently of each other are coordinates, and
/// the others are affine expressions in them. Results with the same expressions
/// have a joint density in these coordinates. It is found on cells of them, as
/// `cylinder.d` does it for one number, and shown on regions with affine ends.
module qsym.cylinderrow;

import qsym.collected : Collected, outcomeType;
import qsym.cylinder;
import qsym.drawdata : Definitions;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Rational, Sort;
import qsym.realdata : Data;
import qsym.realterm : Polynomial, RealForm, RealTerms, rationalForm;
import qsym.report : ObservedTerms, Report;
import qsym.types : TypeId, TypeKind;
import std.algorithm.mutation : SwapStrategy;
import std.algorithm.sorting : sort;
import std.array : join;
import std.conv : text;

@safe:

private alias Q = Rational;

/// A result in coordinates of which the outer ones are entries of the row, the
/// first one outside of the others.
private struct Slot {
    Leaf leaf;
    Polynomial[] s;       // the variables by the new ones
    Q size;               // of the determinant
    size_t[] drawn;       // the entries that are coordinates
    Polynomial[] entries; // all entries by these coordinates
    Search search;
    size_t kind;

    size_t inner() const { return leaf.k-drawn.length; }
    string coordinates() { return text("(",kind,", ",terms(s),")"); }

    /// An entry that is independent of those before it takes the place of the
    /// innermost draw that moves it still.
    static bool of(Leaf l, out Slot x) {
        static struct Row { Q[] a, by; size_t draw; } // an equation for a draw, by the entries
        Row[] rows;
        Q[][] mixed;
        Q[] constants;
        auto k = l.k;
        x.leaf = l;
        foreach (j, p; l.numbers) {
            Q[] a;
            Q c;
            if (!affine(p,k,a,c)) return false;
            constants ~= c;
            auto by = new Q[rows.length];
            foreach (r; rows) {
                auto q = a[r.draw]/r.a[r.draw];
                if (q.zero) continue;
                foreach (i, y; r.a) a[i] = a[i]-q*y;
                foreach (i, y; r.by) by[i] = by[i]+q*y;
            }
            size_t i;
            while (i < k && a[i].zero) ++i;
            if (i < k) {
                foreach (ref y; by) y = -y;
                rows ~= Row(a,by ~ one,i);
                by = new Q[rows.length];
                by[$-1] = one;
                x.drawn ~= j;
            }
            mixed ~= by;
        }
        auto m = rows.length;
        auto taken = new bool[k];
        foreach (r; rows) taken[r.draw] = true;
        x.s = new Polynomial[k];
        size_t n;
        foreach (i; 0 .. k) if (!taken[i]) x.s[i] = variable(n++);
        // An entry without its constant, where these variables stand outside.
        Polynomial moved(size_t l, size_t outside) { return minus(variable(outside-1-l),Polynomial.number(constants[x.drawn[l]])); }
        auto det = one;
        foreach_reverse (r; rows) {
            auto z = zero;
            foreach (i, q; r.by) if (!q.zero) z = z.plus(moved(i,k),q);
            foreach (i, q; r.a) if (i != r.draw && !q.zero) z = z.plus(x.s[i],-q);
            x.s[r.draw] = z.scaled(r.a[r.draw].inverse);
            det = det*r.a[r.draw];
        }
        x.size = (det < Q(0) ? -det : det).inverse;
        foreach (j, by; mixed) {
            auto z = Polynomial.number(constants[j]);
            foreach (i, q; by) if (!q.zero) z = z.plus(moved(i,m),q);
            x.entries ~= z;
        }
        return Search.of(k,l.factors(x.s),x.search);
    }
}

/// `Cylinder.Grid`: the cells of the coordinates, with trees for the integrals
/// over the other draws on each.
private struct Grid {
    Polynomial[] cuts;
    Grid[] parts; // below, between and above these
    Tree[] trees;

    string data() {
        if (!parts.length) {
            string[] ts;
            foreach (ref t; trees) ts ~= t.data;
            return "(.cell [" ~ ts.join(", ") ~ "])";
        }
        auto s = "(.last " ~ parts[$-1].data ~ ")";
        foreach_reverse (i, p; parts[0 .. $-1]) s = "(.cut " ~ term(cuts[i]) ~ " " ~ p.data ~ "\n    " ~ s ~ ")";
        return s;
    }
}

/// The joint density of some of the entries.
private struct Joint {
    size_t m;
    Slot[] slots;
    Grid grid;
    private static struct Form { size_t level; Polynomial at; }
    private Form[] forms, changes; // the ends of regions, and where a condition can change with a variable
    private static struct Place { Q[] x; Range[] k; Polynomial value; int[] sides; }
    private Place[] places;
    private static struct Region { size_t[] places, above, below; Polynomial value; } // the forms that are its ends
    private Region[] regions;
    private Q[2][] box; // which is larger than the cells with a density
    private size_t budget;

    static bool of(Slot[] slots, size_t budget, out Joint y) {
        y.m = slots[0].drawn.length;
        y.slots = slots;
        y.budget = budget;
        return y.projected && y.cells(y.m,Cell.init,null,null,y.grid) && y.listed(y.grid,y.m,Cell.init,null) && y.gathered;
    }

    /// The places of all slots, and those where two of them meet.
    private bool projected() {
        auto levels = new Polynomial[][m];
        size_t count;
        bool add(size_t j, Polynomial p) {
            foreach (q; levels[j]) if (q.key == p.key) return true;
            levels[j] ~= p;
            return ++count <= 400;
        }
        foreach (ref x; slots) foreach (j; 0 .. m) foreach (p; x.search.bounds[x.inner+j]) if (!add(j,p)) return false;
        foreach (j; 0 .. m) foreach (i; 0 .. levels[j].length) foreach (l; 0 .. i) {
            auto p = minus(levels[j][i],levels[j][l]);
            foreach (n; j+1 .. m) {
                Polynomial slope, rest;
                Q q;
                if (!split(p,slope,rest) || !constant(slope,q)) return false;
                if (q.zero) { p = rest; continue; }
                if (!add(n,rest.scaled(-q.inverse))) return false;
                break;
            }
        }
        foreach (j, ps; levels) foreach (p; ps) changes ~= Form(j,p);
        return true;
    }

    /// The cells of the `n` innermost coordinates on a cell of the others with
    /// the sample `x`. Between two places a cell is found for a sample, and then
    /// taken over as many places as it serves.
    private bool cells(size_t n, Cell k, Q[] x, Piece[] shown, out Grid g) {
        if (!budget) return false;
        --budget;
        if (!n) {
            foreach (ref s; slots) {
                Tree t;
                if (!s.search.tree(s.inner,k,x,t)) return false;
                g.trees ~= t;
            }
            return right(g,0,k,shown);
        }
        static struct Cut { Q value; Polynomial at; }
        Cut[] cuts;
        next: foreach (f; changes) if (f.level == n-1) {
            auto v = at(f.at,x);
            size_t i;
            while (i < cuts.length && cuts[i].value <= v) if (cuts[i++].value == v) continue next;
            cuts = cuts[0 .. i] ~ Cut(v,f.at) ~ cuts[i .. $];
        }
        Polynomial end(size_t i) { return i < cuts.length ? cuts[i].at : Polynomial.init; }
        for (size_t i = 0;;) {
            // In front of the cut `i`, and behind the one before.
            auto lo = i ? cuts[i-1].at : Polynomial.init;
            auto v = !cuts.length ? Q(0) : !i ? cuts[0].value-one : i == cuts.length ? cuts[$-1].value+one : (cuts[i-1].value+cuts[i].value)/Q(2);
            Grid p;
            if (!cells(n-1,k.inside(lo,end(i)),v ~ x,shown,p)) return false;
            bool serves(size_t to) { return right(p,n-1,k.inside(lo,end(to)),shown); }
            size_t good = i, bad = cuts.length+1;
            for (size_t step = 1; good+1 < bad; step *= 2) {
                auto to = good+step < bad ? good+step : bad-1;
                if (serves(to)) good = to; else { bad = to; break; }
            }
            while (good+1 < bad) {
                auto to = (good+bad)/2;
                if (serves(to)) good = to; else bad = to;
            }
            g.parts ~= p;
            if (good == cuts.length) return true;
            g.cuts ~= cuts[good].at;
            i = good+1;
        }
    }
    /// Whether the integrals are right on a cell, as `Grid.balanced` finds
    /// them, and agree with these factors of the density that is shown.
    private bool right(ref Grid g, size_t n, Cell k, Piece[] shown) {
        if (!n) {
            auto value = zero;
            foreach (i, ref s; slots) value = value.plus(worth(g.trees[i],s.search.ws,s.inner,k),s.size);
            if (!value.known || !shown.length) return value.known;
            auto w = k.weight(shown);
            return w.known && value.key == w.key;
        }
        foreach (i, ref p; g.parts) {
            Polynomial lo, hi;
            if (i) lo = g.cuts[i-1];
            if (i < g.cuts.length) hi = g.cuts[i];
            if (lo.known && hi.known && !k.positive(minus(hi,lo)) || !right(p,n-1,k.inside(lo,hi),shown)) return false;
        }
        return true;
    }
    /// The cells of a grid, each with a sample.
    private bool listed(ref Grid g, size_t n, Cell k, Q[] x) {
        if (!n) {
            auto y = Place(x,k.at,zero);
            foreach (i, ref s; slots) y.value = y.value.plus(worth(g.trees[i],s.search.ws,s.inner,k),s.size);
            if (y.value.parts.length) foreach (r; k.at) if (!r.lo.known || !r.hi.known) return false;
            places ~= y;
            return true;
        }
        foreach (i, ref p; g.parts) {
            Polynomial lo, hi;
            if (i) lo = g.cuts[i-1];
            if (i < g.cuts.length) hi = g.cuts[i];
            auto v = lo.known && hi.known ? (at(lo,x)+at(hi,x))/Q(2) : lo.known ? at(lo,x)+one : hi.known ? at(hi,x)-one : Q(0);
            if (!listed(p,n-1,k.inside(lo,hi),v ~ x)) return false;
        }
        return true;
    }

    private Polynomial edge(size_t f) { return behind(forms[f].at,forms[f].level+1); }
    // Not negative on one side of the form.
    private Polynomial gap(size_t f, bool above) {
        auto x = variable(forms[f].level);
        return above ? minus(x,edge(f)) : minus(edge(f),x);
    }
    private static struct Half { Q[] a; Q b; } // a·x ≤ b
    private Half half(Polynomial gap) {
        Half h;
        affine(gap.scaled(Q(-1)),m,h.a,h.b);
        h.b = -h.b;
        return h;
    }
    private Half[] halves(ref Region r) {
        Half[] hs;
        foreach (f; r.above) hs ~= half(gap(f,true));
        foreach (f; r.below) hs ~= half(gap(f,false));
        return hs;
    }
    /// Whether they have more than a boundary in common with a cell.
    private bool meets(Half[] hs, ref Place p) {
        Half[] all;
        void add(Half h) { all ~= Half(h.a ~ one,h.b); }
        foreach (h; hs) add(h);
        foreach (j, r; p.k) {
            auto x = variable(j);
            if (r.lo.known) add(half(minus(x,behind(r.lo,j+1))));
            if (r.hi.known) add(half(minus(behind(r.hi,j+1),x)));
        }
        Q[] x;
        return greatest(all,unit(m,m+1),box ~ [Q(0),one],x) && x[m] > Q(0);
    }
    private static Q[] unit(size_t i, size_t n) {
        auto c = new Q[n];
        c[i] = one;
        return c;
    }
    /// The ends of a union of cells if it is convex: no other cell is on the
    /// sides of the forms where these cells are.
    private bool described(size_t[] all, out Region r) {
        r = Region(all,null,null,places[all[0]].value);
        int[] sides;
        foreach (f; 0 .. forms.length) {
            auto side = places[all[0]].sides[f];
            foreach (i; all) if (places[i].sides[f] != side) side = 0;
            if (side > 0) r.above ~= f;
            if (side < 0) r.below ~= f;
            sides ~= side;
        }
        auto among = new bool[places.length];
        foreach (i; all) among[i] = true;
        Half[] hs;
        next: foreach (i, ref p; places) if (!among[i]) {
            bool inside = true;
            foreach (f, side; sides) if (side) {
                if (p.sides[f] == -side) continue next;
                auto x = p.x[forms[f].level], y = at(forms[f].at,p.x[forms[f].level+1 .. $]);
                inside = inside && (side > 0 ? x > y : x < y);
            }
            if (inside) return false;
            if (!hs.length) hs = halves(r);
            if (meets(hs,p)) return false;
        }
        return true;
    }
    /// Without the ends that follow from the others.
    private void reduced(ref Region r) {
        foreach (above; [true,false]) {
            auto fs = above ? r.above : r.below;
            for (size_t i = fs.length; i--; ) {
                auto h = half(gap(fs[i],above)), rest = fs[0 .. i] ~ fs[i+1 .. $];
                auto other = Region(null,above ? rest : r.above,above ? r.below : rest);
                Q[] x;
                if (!greatest(halves(other),h.a,box,x)) continue;
                Q sum;
                foreach (j, q; h.a) sum = sum+q*x[j];
                if (sum > h.b) continue;
                fs = rest;
                if (above) r.above = fs; else r.below = fs;
            }
        }
    }
    /// A point of a box where all of these hold and `c·x` is greatest.
    private static bool greatest(Half[] hs, Q[] c, Q[2][] box, out Q[] x) {
        auto n = c.length;
        foreach (i, q; c) x ~= q > Q(0) ? box[i][1] : box[i][0];
        foreach (i, h; hs) {
            Q sum;
            foreach (j, q; h.a) if (!q.zero) sum = sum+q*x[j];
            if (sum <= h.b) continue;
            // Now it is greatest on the boundary of this one, or on none.
            size_t k;
            while (k < n && h.a[k].zero) ++k;
            if (k == n) return false;
            auto s = h.a[k].inverse;
            Q[] without(Q[] a) { return a[0 .. k] ~ a[k+1 .. $]; }
            Half reduced(Half g) {
                // x_k = (b - a·x)/a_k
                auto t = g.a[k]*s;
                Half y;
                foreach (j, q; g.a) if (j != k) y.a ~= q-t*h.a[j];
                y.b = g.b-t*h.b;
                return y;
            }
            Half[] less;
            foreach (g; hs[0 .. i]) less ~= reduced(g);
            auto e = unit(k,n);
            less ~= reduced(Half(e,box[k][1]));
            e = unit(k,n);
            e[k] = -one;
            less ~= reduced(Half(e,-box[k][0]));
            Q[] y;
            if (n == 1) {
                foreach (g; less) if (g.b < Q(0)) return false;
            } else if (!greatest(less,reduced(Half(c,Q(0))).a,box[0 .. k] ~ box[k+1 .. $],y)) return false;
            sum = h.b;
            foreach (j, q; without(h.a)) sum = sum-q*y[j];
            x = y[0 .. k] ~ sum*s ~ y[k .. $];
        }
        return true;
    }
    private bool gathered() {
        // The ends of the cells with a density.
        foreach (ref p; places) if (p.value.parts.length) foreach (j, r; p.k) ends_: foreach (y; [r.lo,r.hi]) {
            foreach (f; forms) if (f.level == j && f.at.key == y.key) continue ends_;
            forms ~= Form(j,y);
        }
        if (forms.length) foreach (j; 0 .. m) {
            Q lo, hi;
            range(j,lo,hi);
            box ~= [lo-one,hi+one];
        }
        static struct Value { string key; size_t[] places; }
        Value[] values;
        foreach (ref p; places) foreach (f; 0 .. forms.length) p.sides ~= Cell(p.k).holds(Cond(Cond.Kind.compare,false,gap(f,true))) == 1 ? 1 :
            Cell(p.k).holds(Cond(Cond.Kind.compare,false,gap(f,false))) == 1 ? -1 : 0;
        next: foreach (i, ref p; places) if (p.value.parts.length) {
            foreach (ref v; values) if (v.key == p.value.key) { v.places ~= i; continue next; }
            values ~= Value(p.value.key,[i]);
        }
        foreach (v; values) {
            Region r;
            if (described(v.places,r)) { regions ~= r; continue; }
            Region[] all;
            foreach (i; v.places) {
                if (all.length && described(all[$-1].places ~ i,r)) all[$-1] = r;
                else if (described([i],r)) all ~= r;
                else return false;
            }
            again: if (all.length > 48) return false;
            foreach (i; 0 .. all.length) foreach (j; i+1 .. all.length) if (described(all[i].places ~ all[j].places,r)) {
                all = all[0 .. i] ~ r ~ all[i+1 .. j] ~ all[j+1 .. $];
                goto again;
            }
            regions ~= all;
        }
        foreach (ref r; regions) {
            reduced(r);
            r.places.sort;
            foreach (fs; [&r.above,&r.below]) (*fs).sort!((x,y) => forms[x].level > forms[y].level || forms[x].level == forms[y].level && x < y);
        }
        regions.sort!((x,y) => x.places[0] < y.places[0]);
        return true;
    }

    /// The same cells as a tree for the integral of these factors. It begins
    /// at the range of a draw where the weight is zero for all of the others.
    Tree tree(Piece[] shown) {
        auto ranges = new Q[2][m];
        foreach (j; 1 .. m) range(j,ranges[j][0],ranges[j][1]);
        return tree(grid,m,Cell.init,shown,ranges);
    }
    private static Tree tree(ref Grid g, size_t n, Cell k, Piece[] shown, Q[2][] ranges) {
        if (k.free(n).weight(shown).zero) return Tree(Tree.Kind.zero);
        if (!n) return Tree(Tree.Kind.here);
        bool more(Polynomial lo, Polynomial hi) { return !k.inside(lo,hi).free(n-1).weight(shown).zero; }
        size_t below = !g.cuts.length || more(Polynomial.init,g.cuts[0]), above = !g.cuts.length || more(g.cuts[$-1],Polynomial.init);
        auto cuts = g.cuts, parts = g.parts[1-below .. $-(1-above)];
        if (below) cuts = Polynomial.number(ranges[n-1][0]) ~ cuts;
        if (above) cuts = cuts ~ Polynomial.number(ranges[n-1][1]);
        auto t = Tree(Tree.Kind.stop);
        foreach_reverse (i, ref p; parts) t = Tree(Tree.Kind.next,cuts[i+1],[tree(p,n-1,k.inside(cuts[i],cuts[i+1]),shown,ranges),t]);
        return Tree(Tree.Kind.start,cuts[0],[t]);
    }
    /// Cells that serve the density that is shown, too, which has these factors.
    bool joined(Piece[] shown) {
        budget = 6000;
        return cells(m,Cell.init,null,shown,grid);
    }

    /// The factors of the draws, the innermost one first. That of the last draw
    /// is the density. The others are the ranges of their variables.
    Piece[] factors(Q scale) {
        Piece sum;
        foreach (i, ref r; regions) {
            auto x = Piece(Piece.Kind.mask,zero,condition(r),[Piece(Piece.Kind.term,r.value.scaled(scale))]);
            sum = i ? Piece(Piece.Kind.add,zero,Cond.init,[sum,x]) : x;
        }
        Piece[] ws = [sum];
        foreach (j; 1 .. m) {
            Q lo, hi;
            range(j,lo,hi);
            auto x = variable(0);
            ws ~= Piece.when(Cond(Cond.Kind.and,false,zero,[Cond(Cond.Kind.compare,false,minus(x,Polynomial.number(lo))),
                Cond(Cond.Kind.compare,false,minus(Polynomial.number(hi),x))]));
        }
        return ws;
    }
    /// Where the density is not zero for some values of the others.
    void range(size_t j, out Q lo, out Q hi) {
        // An affine expression is least and greatest at the ends of the draws.
        static Q extreme(Polynomial p, Range[] k, bool least) {
            foreach (r; k) {
                Polynomial slope, rest;
                Q q;
                split(p,slope,rest);
                constant(slope,q);
                p = q.zero ? rest : rest.plus((q > Q(0)) == least ? r.lo : r.hi,q);
            }
            Q q;
            constant(p,q);
            return q;
        }
        bool any;
        foreach (ref p; places) if (p.value.parts.length) {
            auto l = extreme(p.k[j].lo,p.k[j+1 .. $],true), h = extreme(p.k[j].hi,p.k[j+1 .. $],false);
            if (!any || l < lo) lo = l;
            if (!any || h > hi) hi = h;
            any = true;
        }
    }
    /// An upper end is open where another region begins.
    private bool open(ref Region r, size_t f) {
        foreach (ref x; regions) foreach (g; x.above) if (f == g) return true;
        return false;
    }
    private static struct End { size_t form; bool above, open; }
    private End[] ends(ref Region r) {
        End[] all;
        foreach_reverse (j; 0 .. m) {
            foreach (f; r.above) if (forms[f].level == j) all ~= End(f,true);
            foreach (f; r.below) if (forms[f].level == j) all ~= End(f,false,open(r,f));
        }
        return all;
    }
    private Cond condition(ref Region r) {
        Cond c;
        foreach_reverse (i, e; ends(r)) {
            auto one_ = Cond(Cond.Kind.compare,e.open,gap(e.form,e.above));
            c = c.gap.known || c.parts.length ? Cond(Cond.Kind.and,false,zero,[one_,c]) : one_;
        }
        return c;
    }
    /// The density as data and as an expression in Lean, and as it is shown.
    /// The conditions stand as in `factors`.
    void written(Q scale, RealForm[] names, string delegate(Polynomial) @safe show, out string data, out string expression, out string display) {
        foreach (i, ref r; regions) {
            string[] terms, tests, shown;
            string var(size_t j) { return show(variable(j)); }
            auto es = ends(r);
            foreach (e; es) {
                auto x = names[forms[e.form].level], y = .written(edge(e.form),names);
                auto l = e.above ? y : x, h = e.above ? x : y;
                terms ~= "(." ~ (e.open ? "lt " : "le ") ~ l.term ~ " " ~ h.term ~ ")";
                tests ~= l.expression ~ (e.open ? " < " : " ≤ ") ~ h.expression;
                auto v = var(forms[e.form].level), w = show(edge(e.form));
                shown ~= (e.above ? w : v) ~ (e.open ? "<" : "≤") ~ (e.above ? v : w);
            }
            auto all = terms[$-1];
            foreach_reverse (t; terms[0 .. $-1]) all = "(.and " ~ t ~ " " ~ all ~ ")";
            auto value = .written(r.value.scaled(scale),names), formula = show(r.value.scaled(scale));
            auto part = "(.mask " ~ all ~ " (.term " ~ value.term ~ "))";
            data = i ? "(.add " ~ data ~ " " ~ part ~ ")" : part;
            expression ~= (i ? " + " : "") ~ "(if " ~ tests.join(" ∧ ") ~ " then (" ~ value.expression ~ " : ℝ) else 0)";
            display ~= (i ? "+" : "") ~ "[" ~ shown.join("∧") ~ "]" ~ (formula == "1" ? "" : "·" ~ grouped(formula));
        }
    }
}

/// The report on such a program, whose results are rows of real numbers, or
/// successes that are marked.
package Report cylinderRows(Arena a, FunctionResult result, bool markers, bool normalize, string axis = "@axis@") {
    import qsym.ir : Session, Term;
    import qsym.normalreport : named;
    import qsym.simplify : simplify;
    import qsym.spec : Parameter;
    import qsym.text : Syntax;
    auto b = result.bindings;
    auto ty = outcomeType(result,markers);
    if (b is null || ty == TypeId.init || !b.integrateContinuous()) return Report.init;
    auto type = b.typePool.view(ty);
    if (type.kind != TypeKind.vector || !type.dimension.constant || !type.length || type.length > 32 ||
        b.typePool.view(type.fields[0]).kind != TypeKind.real_) return Report.init;
    auto width = cast(size_t)type.length;
    auto axes = named(axis,width);
    if (!axes.length) return Report.init;
    auto r = Reading(a,b);
    auto p = r.rows(result.reduction.output.id,markers,width);
    if (!p.known || !p.leaves.length) return Report.init;

    // The kinds of the results: rows with a density, points, and failures.
    static struct Kind {
        string key;
        size_t[] slots, drawn;
        Polynomial[] entries;
        bool fails;
        Joint joint;
        Tree[] trees; // for the mass of points
        Tree whole;   // for that of the density
        Q mass;
        Q[] moments;
    }
    Slot[] slots;
    Kind[] kinds;
    foreach (l; p.leaves) {
        Slot x;
        if (!Slot.of(l,x)) return Report.init;
        auto key = markers && !l.label.length ? "fails" : text(x.drawn," ",terms(x.entries));
        size_t i;
        while (i < kinds.length && kinds[i].key != key) ++i;
        if (i == kinds.length) kinds ~= Kind(key,null,x.drawn,x.entries,key == "fails");
        kinds[i].slots ~= slots.length;
        slots ~= x;
    }
    // Densities of more draws stand in front, and failures are last.
    kinds.sort!((x,y) => x.fails != y.fails ? y.fails : x.drawn.length > y.drawn.length,SwapStrategy.stable);
    if (markers && (!kinds.length || !kinds[$-1].fails)) kinds ~= Kind("fails",null,null,null,true);
    // Results with the same coordinates and expressions have common cells. If
    // these get too many, the densities of some of them stand side by side.
    Kind[] all;
    foreach (k; kinds) {
        if (!k.drawn.length) { all ~= k; continue; }
        Slot[] xs;
        foreach (i; k.slots) xs ~= slots[i];
        if (Joint.of(xs,xs.length == 1 ? 6000 : 1500,k.joint)) { all ~= k; continue; }
        if (xs.length == 1) return Report.init;
        size_t from = all.length;
        foreach (i, x; xs) {
            Joint y;
            if (all.length > from && Joint.of(all[$-1].joint.slots ~ x,600,y)) {
                all[$-1].joint = y;
                all[$-1].slots ~= k.slots[i];
                continue;
            }
            if (!Joint.of([x],6000,y)) return Report.init;
            all ~= Kind(k.key,[k.slots[i]],k.drawn,k.entries,false,y);
        }
    }
    kinds = all;
    Q mass, failure;
    auto moments = new Q[width];
    foreach (ref k; kinds) {
        Slot[] xs;
        foreach (i; k.slots) xs ~= slots[i];
        k.moments = new Q[width];
        if (!k.drawn.length) {
            foreach (ref x; xs) {
                Tree t;
                Q q;
                if (!x.search.tree(x.leaf.k,Cell.init,null,t) || !constant(worth(t,x.search.ws,x.leaf.k,Cell.init),q)) return Report.init;
                k.trees ~= t;
                k.mass = k.mass+q;
            }
            foreach (i, y; k.entries) { Q c; constant(y,c); k.moments[i] = c*k.mass; }
        } else {
            if (!k.joint.regions.length) continue;
            // The integrals of the density that is shown.
            auto leaf = shownLeaf(k.joint.factors(one));
            auto ws = leaf.factors(identity(leaf.k));
            if (!k.joint.joined(ws)) return Report.init;
            k.whole = k.joint.tree(ws);
            if (!constant(worth(k.whole,ws,leaf.k,Cell.init),k.mass)) return Report.init;
            foreach (i, y; k.entries) if (!constant(worth(k.whole,ws ~ Piece(Piece.Kind.term,y),leaf.k,Cell.init),k.moments[i])) return Report.init;
        }
        if (k.fails) failure = k.mass;
        else {
            mass = mass+k.mass;
            foreach (i, q; k.moments) moments[i] = moments[i]+q;
        }
    }
    auto evidence = mass+failure;
    foreach (q; moments ~ evidence) if (q.words > 128) return Report.init;
    if (normalize && (mass <= Q(0) || failure < Q(0))) return Report.init;
    auto factor = normalize ? evidence.inverse : one;

    // The law that is shown, as it is printed, in Lean, as a program, and the
    // proof that this is its program.
    auto session = Session.open(), arena = session.arena;
    Parameter[] parameters;
    foreach (name; axes) parameters ~= Parameter(name,Sort.real_);
    auto syntax = Syntax(parameters);
    static struct Part { string density, measure, literal, program, proof, coordinates; Tree tree; size_t terms; }
    Part[] parts;
    string[] plans;
    auto label = markers ? "[(false, 0)]" : "[]";
    bool exhausted;
    foreach (n, ref k; kinds) {
        foreach (i; k.slots) slots[i].kind = n;
        auto m = k.drawn.length;
        // The innermost variable is the last entry that is drawn.
        string show(Polynomial q) {
            Term sum = arena.real_(0);
            foreach (t; q.parts) {
                Term x = arena.real_(t.factor);
                foreach (y; t.monomial) x = arena.mul(x,arena.pow(arena.variable(Sort.real_,cast(uint)k.drawn[m-1-y.variable/2]),y.exponent));
                sum = arena.add(sum,x);
            }
            auto y = simplify(arena,sum);
            exhausted = exhausted || y.exhausted;
            return y.exhausted ? null : syntax.format(arena,y.output);
        }
        RealTerms own;
        RealForm[] names;
        foreach (j; 0 .. m) {
            auto name = text("x",k.drawn[m-1-j]+1);
            names ~= own.atom(name,name,null);
        }
        string[] entries, points;
        size_t next;
        foreach (i, y; k.entries) {
            entries ~= written(y,names).expression;
            bool drawn = next < m && k.drawn[next] == i;
            next += drawn;
            points ~= (drawn ? "λ" : "δ(" ~ show(y) ~ ")") ~ "[" ~ axes[i] ~ "]";
        }
        auto point = "(some (.dirac ![" ~ entries.join(", ") ~ "]))";
        enum last = "(" ~ ns ~ "Obs.point_at rfl (" ~ ns ~ "Obs.last ht rfl))";
        bool also; // there is a part of the law of this kind
        if (m) {
            also = k.joint.regions.length != 0;
            if (also) {
                Part x;
                string data, expression, display;
                k.joint.written(factor,names,&show,data,expression,display);
                x.density = display;
                x.measure = points.join("·");
                string literal(string density, string name, string inner) {
                    return "(Distribution.bindValue (Distribution.Convolution.law fun " ~ name ~ " : ℝ => " ~ density ~ ")\n    (some fun " ~ name ~ " => " ~ inner ~ "))";
                }
                string rule(string inner) { return "(" ~ ns ~ "Obs.bind (" ~ ns ~ "Obs.law (fun _ => rfl) fun _ => " ~ inner ~ "))"; }
                x.literal = literal(expression,names[0].expression,point);
                x.program = "(.draw " ~ data ~ " (.point " ~ label ~ " " ~ terms(k.entries) ~ "))";
                x.proof = rule(last);
                foreach (j; 1 .. m) {
                    Q lo, hi;
                    k.joint.range(j,lo,hi);
                    auto l = rationalForm(lo), h = rationalForm(hi), name = names[j].expression;
                    x.literal = literal("(if " ~ l.expression ~ " ≤ " ~ name ~ " ∧ " ~ name ~ " ≤ " ~ h.expression ~ " then (1 : ℝ) else 0)",name,x.literal);
                    x.program = "(.draw (.mask (.and (.le " ~ l.term ~ " (.atom 0)) (.le (.atom 0) " ~ h.term ~ ")) (.term .one)) " ~ x.program ~ ")";
                    x.proof = rule(x.proof);
                }
                x.coordinates = text("(",n,", ",terms(identity(m)),")");
                x.tree = k.whole;
                x.terms = k.joint.regions.length;
                parts ~= x;
            }
        } else if (!k.fails && !k.mass.zero) {
            also = true;
            auto q = factor*k.mass;
            auto w = rationalForm(q);
            auto scaled = "(.scale (.term " ~ w.term ~ ") (.point " ~ label ~ " " ~ terms(k.entries) ~ "))";
            parts ~= Part(null,(q.one ? "" : q.toString ~ "·") ~ points.join("·"),"(Distribution.scaleValue (some (" ~ w.expression ~ " : ℝ)) " ~ point ~ ")",
                scaled,"(" ~ ns ~ "Obs.scale rfl " ~ last ~ ")",text("(",n,", [])"),Tree(Tree.Kind.here));
        } else if (k.fails) also = true;
        if (m && also) foreach_reverse (ref g; [&k.joint.grid]) ended(*g);
        string grid;
        if (m) grid = k.joint.grid.data;
        else {
            string[] ts;
            foreach (t; k.trees) ts ~= t.data;
            if (also) ts ~= ".here";
            grid = "(.cell [" ~ ts.join(", ") ~ "])";
        }
        plans ~= text("⟨",k.fails ? "[]" : label,", ",m,", ",terms(k.entries),", ",grid,"⟩");
    }
    if (exhausted) return Report.init;
    string folded(string delegate(ref Part) @safe f, string sum) {
        auto s = f(parts[$-1]);
        foreach_reverse (ref x; parts[0 .. $-1]) s = "(" ~ sum ~ " " ~ f(x) ~ " " ~ s ~ ")";
        return s;
    }
    if (!parts.length) parts = [Part(null,"0","(some .zero)",".void","rfl")];
    auto literal = folded((ref x) => x.literal,"Distribution.addValue"), shown = folded((ref x) => x.program,".add"),
        proof = folded((ref x) => x.proof,ns ~ "Obs.add");
    string[] news, olds, trees, displays;
    foreach (ref x; slots) news ~= x.coordinates;
    foreach (i, ref x; parts) if (x.coordinates.length) { olds ~= x.coordinates; trees ~= x.tree.data; }
    foreach (i, ref x; parts) {
        // Densities with the same measure are one sum.
        if (i && x.density.length && x.measure == parts[i-1].measure) continue;
        string sum = x.density;
        if (sum.length) foreach (ref y; parts[i+1 .. $]) if (y.measure == x.measure) sum ~= "+" ~ y.density;
        bool single = x.terms == 1 && sum == x.density && sum[$-1] == ']';
        displays ~= (!sum.length ? "" : (single ? sum : "(" ~ sum ~ ")") ~ "·") ~ x.measure;
    }
    auto error = factor*failure, whole = literal;
    if (markers) {
        auto w = rationalForm(error);
        whole = "Distribution.withFailure " ~ literal ~ " (" ~ w.expression ~ ")";
        shown = "(.add " ~ shown ~ " (.scale (.term " ~ w.term ~ ") (.point [] [])))";
        proof = "(" ~ ns ~ "Obs.failing rfl " ~ proof ~ " (ht [] _))";
        olds ~= text("(",kinds.length-1,", [])");
        trees ~= ".here";
    }

    Definitions definitions;
    auto program = definitions.add("program",ns ~ "Program",p.term), other = definitions.add("shown",ns ~ "Program",shown);
    auto plan = definitions.add("plan",ns ~ "Plan","⟨" ~ factor.toString ~ ",\n    [" ~ news.join(", ") ~ "],\n    [" ~ olds.join(", ") ~ "],\n    [" ~ plans.join(",\n    ") ~ "]⟩");
    auto make = text(ns,"row ",width);
    auto reads = ns ~ "Reads (" ~ (markers ? ns ~ "flagged (" ~ make ~ ")" : make) ~ ") ";
    auto terms_ = new ObservedTerms;
    terms_.definitions = definitions.code ~ "theorem balanced : " ~ plan ~ ".same " ~ program ~ " " ~ other ~ " = true := rfl\n" ~
        "theorem drawn : " ~ reads ~ "(" ~ whole ~ ") " ~ other ~ " [] :=\n  fun t F hF ht => " ~ proof ~ "\n";
    terms_.claim = reads ~ "@answer@ " ~ program ~ " []";
    terms_.evaluation = "(fun t F hF ht =>\n    " ~ p.proof ~ ")";
    auto rule = "(" ~ ns ~ (markers ? "marked_" : "");
    auto ts = "[" ~ trees.join(", ") ~ "]";
    enum proved = " (evaluated γ ξ ρ)";
    terms_.law = rule ~ (normalize ? "image_report" : "image_raw") ~ text(" (",ns,"row_measurable ",width,")") ~ proved ~
        " drawn balanced " ~ (normalize ? ts ~ " " : "") ~ "rfl)";
    string[] means, means_;
    foreach (q; moments) {
        auto x = normalize ? q/mass : q;
        means ~= x.toString;
        means_ ~= rationalForm(x).term;
    }
    terms_.mean = rule ~ (normalize ? "means" : "moments") ~ proved ~ " balanced " ~ ts ~ " [" ~ means_.join(", ") ~ "] rfl)";

    Collected law;
    law.display = displays.join("+");
    law.leanType = text("(Fin ",width," → ℝ)");
    law.literal = literal;
    law.mass = evidence.toString;
    law.successMass = mass.toString;
    law.error = error.toString;
    law.score = "fun x => x";
    law.componentMeans = means;
    law.mean = "(" ~ means.join(",") ~ (width == 1 ? ",)" : ")");
    auto report = Report(law,(markers ? "Marked" : "") ~ (normalize ? "ImageNormalized" : "ImageEq"),null,null,true);
    // The successful density is already split at the bounds needed
    // for lower orthants. Keep this projection separate from the law.
    if (width == 2) {
        import qsym.cylindercdf : Sweep;
        auto sweep = Sweep(axes[0],axes[1]);
        bool valid = true;
        foreach (ref k; kinds) {
            if (k.fails || (!k.drawn.length ? k.mass.zero : !k.joint.regions.length)) continue;
            if (k.drawn.length != 2 ||
                !sweep.include(k.whole,shownLeaf(k.joint.factors(factor)).factors(identity(2)))) {
                valid = false;
                break;
            }
        }
        if (valid) report.lowerRay = sweep.result(normalize,markers,ts);
    }
    report.terms = terms_;
    return report;
}

// The coordinates of the shown density are its own variables.
private Polynomial[] identity(size_t n) {
    Polynomial[] s;
    foreach (i; 0 .. n) s ~= variable(i);
    return s;
}
private Leaf shownLeaf(Piece[] ws) {
    Leaf l;
    foreach (w; ws) l = l.drawn(Leaf.Factor(0,Data.init,w));
    return l;
}
// The density that is shown has a tree in every cell, too.
private void ended(ref Grid g) {
    if (!g.parts.length) g.trees ~= Tree(Tree.Kind.here);
    foreach (ref p; g.parts) ended(p);
}

@system unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    enum unit = "[0≤t∧t≤1]";
    string draw(string x, string body, string weight = unit) { return "bindD(weightD(λ(t:ℝ)." ~ weight ~ ",lebesgueD()),λ(" ~ x ~ ":ℝ)." ~ body ~ ")"; }
    string two(string body, string second = unit) { return draw("x",draw("y",body,second)); }
    Report law(string term, bool markers = false, bool normalize = true, string axis = "x,y,z") {
        FunctionSyntax syntax;
        return cylinderRows(a,syntax.run(a,term),markers,normalize,axis);
    }
    void check(string term, string shown, string mean, bool markers = false, bool normalize = true, string error = "0", string axis = "x,y", string file = __FILE__, size_t line = __LINE__) {
        import core.exception : AssertError;
        auto r = law(term,markers,normalize,axis);
        if (r.law.display != shown || r.law.mean != mean || r.law.error != error)
            throw new AssertError(r.law.display ~ " with mean " ~ r.law.mean ~ " and error " ~ r.law.error,file,line);
    }
    // The first entry that moves is a coordinate, and the others follow it.
    check(draw("x","δ((1-x,x))"),"[0≤x∧x≤1]·λ[x]·δ(-x+1)[y]","(1/2,1/2)");
    check(draw("x","δ(((3:ℝ),1-2*x,x))"),"([-1≤y∧y≤1]·(1/2))·δ(3)[x]·λ[y]·δ(-y·(1/2)+1/2)[z]","(3,0,1/2)",false,true,"0","x,y,z");
    check(draw("x","scaleD([2*x≤1],δ((x,1-x)))"),"[0≤x∧x≤1/2]·λ[x]·δ(-x+1)[y]","(1/8,3/8)",false,false);
    // Joint densities, on regions that are as large as possible.
    check(two("δ((x,x+y))"),"[0≤x∧x≤1∧x≤y∧y≤x+1]·λ[x]·λ[y]","(1/2,1)");
    check(two("if x<y then δ((x,y)) else δ((y,x))"),"([0≤x∧x≤y∧y≤1]·2)·λ[x]·λ[y]","(1/3,2/3)");
    check(two("δ((x+y,x-y))"),"([-x≤y∧x-2≤y∧y≤x∧y≤-x+2]·(1/2))·λ[x]·λ[y]","(1,0)");
    check(two("δ((x,y))","[x≤t∧t≤1]*t"),"([0≤x∧x≤y∧y≤1]·3·y)·λ[x]·λ[y]","(3/8,3/4)");
    check(two("δ((x,y))","[0≤t∧t≤2]*([t<x]+1)"),"([x≤1∧0≤y∧y<x]·(4/5)+[0≤x∧x≤1∧x≤y∧y≤2]·(2/5))·λ[x]·λ[y]","(8/15,13/15)");
    check(draw("x",draw("y",draw("z","if x<y∧y<z then δ((x,y,z)) else zeroD(ℝ^3)"))),
        "([0≤x∧x≤y∧y≤z∧z≤1]·6)·λ[x]·λ[y]·λ[z]","(1/4,1/2,3/4)",false,true,"0","x,y,z");
    // One density for branches with the same entries, which stand beside others.
    check(two("if y<1/2 then δ((x,2*x)) else δ((y,x))"),"[1/2≤x∧x≤1∧0≤y∧y≤1]·λ[x]·λ[y]+([0≤x∧x≤1]·(1/2))·λ[x]·δ(2·x)[y]","(5/8,3/4)");
    enum marked = "if x+y<1/2 then δ(zeroD(ℝ^2)) else if x<1/2 then δ(δ((x,y))) else δ(δ(((1:ℝ),(2:ℝ))))";
    enum beside = "[0≤x∧x≤1/2∧-x+1/2≤y∧y≤1]·λ[x]·λ[y]+1/2·δ(1)[x]·δ(2)[y]";
    check(two(marked),beside,"(29/42,59/42)",true,true,"1/8");
    check(two(marked),beside,"(29/48,59/48)",true,false,"1/8");
    // Every result is affine and has a density, and the mass is known.
    assert(!law(two("δ((x*y,x))"),false,true,"x,y").available && !law(two("δ((x,1/y))"),false,true,"x,y").available);
    assert(!law(draw("x","scaleD([2≤x],δ((x,1-x)))"),false,true,"x,y").available && !law(draw("x","δ((x,x))","exp(-t^2)"),false,true,"x,y").available);
    assert(!law(two("δ(x+y)")).available);
    // Project full planar densities only when every cell has constant weight.
    auto square = law(two("δ((x,y))"),false,true,"x,y");
    assert(square.lowerRay.proof.length && square.pointView("x,y",true) ==
        "(max(0,x)-max(0,x-1))·max(0,y)-(max(0,x)-max(0,x-1))·max(0,y-1)");
    assert(!law(two("δ((x,y))","2*t*[0≤t∧t≤1]"),false,true,"x,y").lowerRay.available);
    assert(!law(draw("x","δ((x,1-x))"),false,true,"x,y").lowerRay.available);
}
