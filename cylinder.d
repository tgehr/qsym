/// Programs that draw real numbers with piecewise polynomial weights, test
/// them, and return expressions that are affine in the draws. Their laws are
/// integrated on cells where every draw is between two affine expressions in
/// the draws before it. The program is data in Lean, and Lean repeats the
/// integrals that are made here on the cells that a certificate names.
module qsym.cylinder;

import qsym.binding : Bindings, BoundNode, BoundOp, BoundTerm;
import qsym.collected : Points, outcomeType;
import qsym.drawdata : Definitions;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational, Sort;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.partitionreport : FiniteDraw;
import qsym.realdata : Bound, Data, isParameter, nonnegative, parameter, spelled;
import qsym.realterm : Polynomial, RealForm, RealTerms, rationalForm;
import qsym.report : ObservedTerms, Report;
import qsym.rowvalue : WrittenRows;
import qsym.types : TypeId, TypeKind;
import std.algorithm.searching : any, endsWith, startsWith;
import std.algorithm.sorting : sort;
import std.array : join, replace;
import std.conv : text, to;

@safe:

package enum ns = "Distribution.Cylinder.";
private alias Q = Rational;
package Q one() { return Q(1); }

/* Polynomials in the variables of a program, of which the innermost one is
   the first. */

package Polynomial zero() { return Polynomial(null,true); }
package Polynomial variable(size_t i) { return Polynomial.variable(2*i); }
package Polynomial minus(Polynomial p, Polynomial q) { return p.plus(q,Q(-1)); }
package bool constant(Polynomial p, out Q q) {
    if (!p.known || p.parts.length > 1 || p.parts.length && p.parts[0].monomial.length) return false;
    q = p.parts.length ? p.parts[0].factor : Q(0);
    return true;
}
/// The same behind `j` other variables.
package Polynomial behind(Polynomial p, size_t j) {
    auto q = Polynomial(null,p.known);
    foreach (t; p.parts) {
        Polynomial.Power[] m;
        foreach (x; t.monomial) m ~= Polynomial.Power(x.variable+2*j,x.exponent);
        q.parts ~= Polynomial.Part(m,t.factor);
    }
    return q;
}
/// With polynomials in the place of the first variables.
private Polynomial substituted(Polynomial p, const Polynomial[] s) {
    auto q = zero;
    foreach (t; p.parts) {
        auto x = Polynomial.number(t.factor);
        foreach (m; t.monomial) {
            auto i = m.variable/2;
            Polynomial y = i < s.length ? copy(s[i]) : variable(i);
            if (m.variable & 1) y = y.inverse;
            x = x.times(y.power(m.exponent));
        }
        q = q.plus(x);
    }
    return p.known ? q : p;
}
private Polynomial copy(const Polynomial p) @trusted { return cast(Polynomial)p; }

/// The innermost variable times the first of these, plus the second one, which
/// both are polynomials in the variables behind it.
package bool split(Polynomial p, out Polynomial slope, out Polynomial rest) {
    slope = rest = zero;
    foreach (t; p.parts) {
        Polynomial.Power[] m;
        bool here;
        foreach (x; t.monomial) {
            if (x.variable == 0 && x.exponent == 1) here = true;
            else if (x.variable < 2) return false;
            else m ~= Polynomial.Power(x.variable-2,x.exponent);
        }
        auto part = Polynomial([Polynomial.Part(m,t.factor)],true);
        if (here) slope = slope.plus(part); else rest = rest.plus(part);
    }
    return p.known;
}

/// An affine expression in the first `n` variables, which reads no others.
package bool affine(Polynomial p, size_t n, out Q[] a, out Q c) {
    a = new Q[n];
    foreach (t; p.parts) {
        if (!t.monomial.length) { c = t.factor; continue; }
        auto i = t.monomial[0].variable/2;
        if (t.monomial.length > 1 || t.monomial[0].exponent != 1 || t.monomial[0].variable & 1 || i >= n) return false;
        a[i] = t.factor;
    }
    return p.known;
}
package Q at(Polynomial p, const Q[] x) {
    Q sum;
    foreach (t; p.parts) {
        auto y = t.factor;
        foreach (m; t.monomial) foreach (_; 0 .. m.exponent) y = m.variable & 1 ? y/x[m.variable/2] : y*x[m.variable/2];
        sum = sum+y;
    }
    return sum;
}

/// A polynomial as it is written over the names of the variables.
package RealForm written(Polynomial p, RealForm[] names) {
    RealForm sum;
    foreach (t; p.parts) {
        Q q = t.factor;
        bool negative = sum.term.length && q < Q(0);
        if (negative) q = -q;
        RealForm x;
        foreach (m; t.monomial) {
            auto y = names[m.variable/2];
            if (m.exponent != 1) y = RealTerms.raised(y,m.exponent);
            x = x.term.length ? RealTerms.multiplied(x,y) : y;
        }
        x = !x.term.length ? rationalForm(q) : q.one ? x : RealTerms.multiplied(rationalForm(q),x);
        sum = !sum.term.length ? x : negative ? RealTerms.subtracted(sum,x) : RealTerms.added(sum,x);
    }
    return sum.term.length ? sum : rationalForm(Q(0));
}
private RealForm[] variables(size_t n) {
    RealTerms own;
    RealForm[] x;
    foreach (i; 0 .. n) x ~= own.atom(text("x",i),text("x",i),null);
    return x;
}
package string term(Polynomial p) {
    size_t n;
    foreach (t; p.parts) foreach (m; t.monomial) if (m.variable/2 >= n) n = m.variable/2+1;
    return written(p,variables(n)).term;
}
package string terms(Polynomial[] ps) {
    string[] s;
    foreach (p; ps) s ~= term(p);
    return "[" ~ s.join(", ") ~ "]";
}

/* Conditions and weights. */

package struct Cond {
    enum Kind { truth, compare, not, and, or }
    Kind kind;
    bool flag;      // the truth, or that the comparison is strict
    Polynomial gap; // the right side of a comparison minus the left one
    Cond[] parts;

    Cond each(scope Polynomial delegate(Polynomial) @safe f) {
        auto x = this;
        if (kind == Kind.compare) x.gap = f(gap);
        x.parts = null;
        foreach (p; parts) x.parts ~= p.each(f);
        return x;
    }
    void gaps(ref Polynomial[] all) {
        if (kind == Kind.compare) all ~= gap;
        foreach (p; parts) p.gaps(all);
    }
    /// Whether it bounds the innermost variable, from above or from below, as
    /// `Cylinder.condEnds` finds it.
    bool ended(bool above) {
        final switch (kind) {
            case Kind.compare: return bounds(gap,above);
            case Kind.not: return parts[0].kind == Kind.compare && bounds(parts[0].gap,!above);
            case Kind.and: return parts[0].ended(above) || parts[1].ended(above);
            case Kind.truth, Kind.or: return false;
        }
    }
    private static bool bounds(Polynomial gap, bool above) {
        Polynomial a, b;
        Q q;
        return split(gap,a,b) && constant(a,q) && !q.zero && above == (q < Q(0));
    }
}
package struct Piece {
    enum Kind { term, mask, add, mul }
    Kind kind;
    Polynomial p;
    Cond c;
    Piece[] parts;

    static Piece number(Q q) { return Piece(Kind.term,Polynomial.number(q)); }
    static Piece when(Cond c) { return Piece(Kind.mask,zero,c,[number(one)]); }
    Piece each(scope Polynomial delegate(Polynomial) @safe f) {
        auto x = this;
        if (kind == Kind.term) x.p = f(p);
        if (kind == Kind.mask) x.c = c.each(f);
        x.parts = null;
        foreach (q; parts) x.parts ~= q.each(f);
        return x;
    }
    void gaps(ref Polynomial[] all) {
        if (kind == Kind.mask) c.gaps(all);
        foreach (q; parts) q.gaps(all);
    }
    /// The same as `Cylinder.pieceEnds`.
    bool ended(bool above) {
        final switch (kind) {
            case Kind.term: return false;
            case Kind.mask: return c.ended(above) || parts[0].ended(above);
            case Kind.mul: return parts[0].ended(above) || parts[1].ended(above);
            case Kind.add: return parts[0].ended(above) && parts[1].ended(above);
        }
    }
}

package bool condition(Data t, out Cond c) {
    switch (t.head) {
        case ".truth":
            c = Cond(Cond.Kind.truth,t.args[0].head == "true");
            return true;
        case ".le", ".lt":
            c = Cond(Cond.Kind.compare,t.head == ".lt",minus(t.args[1].polynomial,t.args[0].polynomial));
            return c.gap.known;
        case ".not", ".and", ".or":
            c.kind = t.head == ".not" ? Cond.Kind.not : t.head == ".and" ? Cond.Kind.and : Cond.Kind.or;
            foreach (a; t.args) {
                Cond x;
                if (!a.condition(x)) return false;
                c.parts ~= x;
            }
            return true;
        default: return false;
    }
}
private bool piece(Data t, out Piece x) {
    switch (t.head) {
        case ".term":
            x.p = t.args[0].polynomial;
            return x.p.known;
        case ".mask":
            x.kind = Piece.Kind.mask;
            x.parts = [Piece.init];
            return t.args[0].condition(x.c) && t.args[1].piece(x.parts[0]);
        case ".add", ".mul":
            x.kind = t.head == ".add" ? Piece.Kind.add : Piece.Kind.mul;
            x.parts = [Piece.init,Piece.init];
            return t.args[0].piece(x.parts[0]) && t.args[1].piece(x.parts[1]);
        case ".pow":
            Piece y;
            if (!t.args[0].piece(y)) return false;
            x = Piece.number(one);
            foreach (_; 0 .. t.args[1].head.to!uint) x = Piece(Piece.Kind.mul,zero,Cond.init,[y,x]);
            return true;
        default: return false;
    }
}

/* Cells: every variable is between two polynomials in the variables behind it. */

package struct Range { Polynomial lo, hi; } // where they are known

/// `RealTerm.Decides`: a polynomial that is affine in every variable.
package struct Cell {
    Range[] at;

    private bool sign(Polynomial p, bool strict) {
        foreach (r; at) {
            Polynomial a, b;
            Q q;
            if (!split(p,a,b) || !constant(a,q)) return false;
            if (q.zero) { p = b; continue; }
            auto end = q > Q(0) ? r.lo : r.hi;
            if (!end.known) return false;
            p = b.plus(end,q);
            strict = false; // it stays above the value at the end
        }
        Q q;
        return constant(p,q) && (strict ? q > Q(0) : q >= Q(0));
    }
    bool positive(Polynomial p) { return sign(p,true); }
    /// Whether a condition holds, 1 or 0, or -1 if that is not decided.
    int holds(Cond c) {
        final switch (c.kind) {
            case Cond.Kind.truth: return c.flag;
            case Cond.Kind.compare:
                if (sign(c.gap,c.flag)) return 1;
                return sign(c.gap.scaled(Q(-1)),!c.flag) ? 0 : -1;
            case Cond.Kind.not:
                auto x = holds(c.parts[0]);
                return x < 0 ? x : !x;
            case Cond.Kind.and, Cond.Kind.or:
                int absorbs = c.kind == Cond.Kind.or;
                auto x = holds(c.parts[0]);
                if (x == absorbs) return x;
                auto y = holds(c.parts[1]);
                return y == absorbs || x >= 0 ? y : -1;
        }
    }
    /// The polynomial that a weight is, if all conditions that matter are decided.
    Polynomial weight(Piece w) {
        final switch (w.kind) {
            case Piece.Kind.term: return w.p;
            case Piece.Kind.mask:
                auto x = holds(w.c);
                if (!x) return zero;
                auto y = weight(w.parts[0]);
                return x > 0 || y.zero ? y : Polynomial.init;
            case Piece.Kind.add: return weight(w.parts[0]).plus(weight(w.parts[1]));
            case Piece.Kind.mul: return weight([w.parts[0],w.parts[1]]);
        }
    }
    Polynomial weight(Piece[] ws) {
        auto p = Polynomial.number(one);
        bool open;
        foreach (w; ws) {
            auto q = weight(w);
            if (q.zero) return q;
            if (!q.known) open = true;
            if (!open) p = p.times(q);
        }
        return open ? Polynomial.init : p;
    }
    Cell inside(Polynomial lo, Polynomial hi) { return Cell(Range(lo,hi) ~ at); }
    Cell free(size_t n) { return Cell(new Range[n] ~ at); }
}

/// The integral of a polynomial over the innermost variable.
private Polynomial between(Polynomial lo, Polynomial hi, Polynomial p) {
    auto sum = zero;
    foreach (t; p.parts) {
        uint k;
        Polynomial.Power[] m;
        foreach (x; t.monomial) {
            if (!x.variable) k = x.exponent;
            else if (x.variable < 2) return Polynomial.init;
            else m ~= Polynomial.Power(x.variable-2,x.exponent);
        }
        sum = sum.plus(minus(hi.power(k+1),lo.power(k+1)).times(Polynomial([Polynomial.Part(m,t.factor/Q(k+1))],true)));
    }
    return p.known ? sum : p;
}

/// How the range of a variable is cut, `Cylinder.Tree`.
package struct Tree {
    enum Kind { zero, here, start, next, stop }
    Kind kind;
    Polynomial at;
    Tree[] parts; // inside, and behind

    bool same(Tree x) {
        if (kind != x.kind || at.known && at.key != x.at.key || parts.length != x.parts.length) return false;
        foreach (i, ref p; parts) if (!p.same(x.parts[i])) return false;
        return true;
    }
    string data() {
        final switch (kind) {
            case Kind.zero: return ".zero";
            case Kind.here: return ".here";
            case Kind.stop: return ".stop";
            case Kind.start, Kind.next:
                auto s = (kind == Kind.start ? "(.start " : "(.next ") ~ term(at);
                foreach (ref p; parts) s ~= " " ~ p.data;
                return s ~ ")";
        }
    }
}

/// The integral of these factors over the `n` first variables, as Lean makes
/// it, or a polynomial that is not known.
package Polynomial worth(Tree t, Piece[] ws, size_t n, Cell k, Polynomial lo = Polynomial.init) {
    bool empty(Cell k, size_t n) { return k.free(n).weight(ws).zero; }
    final switch (t.kind) {
        case Tree.Kind.zero: return !lo.known && empty(k,n) ? zero : Polynomial.init;
        case Tree.Kind.here: return !lo.known && !n ? k.weight(ws) : Polynomial.init;
        case Tree.Kind.start:
            if (lo.known || !n || !empty(k.inside(Polynomial.init,t.at),n-1)) return Polynomial.init;
            return worth(t.parts[0],ws,n,k,t.at);
        case Tree.Kind.next:
            auto hi = t.at;
            if (!lo.known || !n || !k.positive(minus(hi,lo))) return Polynomial.init;
            auto p = between(lo,hi,worth(t.parts[0],ws,n-1,k.inside(lo,hi)));
            return p.known ? p.plus(worth(t.parts[1],ws,n,k,hi)) : p;
        case Tree.Kind.stop: return lo.known && n && empty(k.inside(lo,Polynomial.init),n-1) ? zero : Polynomial.init;
    }
}

/// The cells on which the factors of a leaf can be integrated.
package struct Search {
    size_t n;               // the variables of the leaf
    Piece[] ws;             // over all of them
    Polynomial[][] bounds;  // where a condition can change with a variable, by the variables behind it
    private uint budget = 20_000;

    /// All conditions are affine, and there are not too many places.
    static bool of(size_t n, Piece[] ws, out Search s) {
        s.n = n;
        s.ws = ws;
        Polynomial[] forms;
        foreach (w; ws) w.gaps(forms);
        auto levels = new Q[][][n];
        auto constants = new Q[][n];
        size_t count;
        bool add(Q[] a, Q c) {
            size_t i;
            while (i < n && a[i].zero) ++i;
            if (i == n) return true;
            // x_i = -(a_j x_j + c)/a_i
            auto b = new Q[n];
            auto scale = -a[i].inverse;
            foreach (j; i+1 .. n) b[j] = a[j]*scale;
            auto d = c*scale;
            foreach (k, x; levels[i]) if (constants[i][k] == d && x == b) return true;
            levels[i] ~= b;
            constants[i] ~= d;
            return ++count <= 400;
        }
        foreach (f; forms) {
            Q[] a;
            Q c;
            if (!affine(f,n,a,c) || !add(a,c)) return false;
        }
        s.bounds = new Polynomial[][n];
        foreach (i; 0 .. n) {
            foreach (k; 0 .. levels[i].length) {
                foreach (l; 0 .. k) {
                    auto a = new Q[n];
                    foreach (j; i+1 .. n) a[j] = levels[i][k][j]-levels[i][l][j];
                    if (!add(a,constants[i][k]-constants[i][l])) return false;
                }
                auto p = Polynomial.number(constants[i][k]);
                foreach (j; i+1 .. n) if (!levels[i][k][j].zero) p = p.plus(variable(j-i-1),levels[i][k][j]);
                s.bounds[i] ~= p;
            }
        }
        return true;
    }

    /// The tree for the first `m` variables on a cell of the others, which has
    /// the sample `x`. It is right on the whole cell if no condition changes there.
    bool tree(size_t m, Cell k, Q[] x, out Tree t) {
        if (!budget) return false;
        --budget;
        if (k.free(m).weight(ws).zero) { t.kind = Tree.Kind.zero; return true; }
        if (!m) { t.kind = Tree.Kind.here; return true; }
        static struct Cut { Q value; Polynomial at; }
        Cut[] cuts;
        next: foreach (p; bounds[m-1]) {
            auto v = at(p,x);
            size_t i;
            while (i < cuts.length && cuts[i].value <= v) if (cuts[i++].value == v) continue next;
            cuts = cuts[0 .. i] ~ Cut(v,p) ~ cuts[i .. $];
        }
        bool empty(Polynomial lo, Polynomial hi) { return k.inside(lo,hi).free(m-1).weight(ws).zero; }
        // Without mass in front of the first cut that is kept and behind the last.
        size_t from = cuts.length, to;
        while (from && !empty(Polynomial.init,cuts[from-1].at)) --from;
        if (!from) return false;
        cuts = cuts[from-1 .. $];
        while (to < cuts.length && !empty(cuts[to].at,Polynomial.init)) ++to;
        if (to == cuts.length) return false;
        Tree[] parts;
        Polynomial[] ends = [cuts[0].at];
        foreach (i; 0 .. to) {
            Tree y;
            auto lo = cuts[i], hi = cuts[i+1];
            if (!tree(m-1,k.inside(lo.at,hi.at),(lo.value+hi.value)/Q(2) ~ x,y)) return false;
            // One part with the one before, unless a condition changes between them.
            if (parts.length && parts[$-1].same(y) && worth(y,ws,m-1,k.inside(ends[$-2],hi.at)).known) ends[$-1] = hi.at;
            else { parts ~= y; ends ~= hi.at; }
        }
        t = Tree(Tree.Kind.stop);
        foreach_reverse (i, y; parts) t = Tree(Tree.Kind.next,ends[i+1],[y,t]);
        t = Tree(Tree.Kind.start,ends[0],[t]);
        return true;
    }
}

/* Reading a program. */

/// A result of a program, `Cylinder.Leaf`: behind `k` draws, with factors
/// that read the variables behind the first ones.
package struct Leaf {
    static struct Factor { size_t behind; Data data; Piece w; }
    size_t k;
    Factor[] ws;
    string[] label;
    Data[] results;
    Polynomial[] numbers; // the same

    package Leaf times(Factor f) {
        f.behind = k;
        return Leaf(k,f ~ ws,label,results,numbers);
    }
    package Leaf drawn(Factor f) {
        auto x = times(f);
        ++x.k;
        return x;
    }
    /// The factors over all variables, which these polynomials replace.
    Piece[] factors(Polynomial[] s) {
        Piece[] x;
        foreach (f; ws) x ~= f.w.each((p) => substituted(p,f.behind < s.length ? s[f.behind .. $] : null));
        return x;
    }
}

/// A program as a term of `Cylinder.Program`, with the proof that the tests of
/// a law are those of it.
package struct Node {
    string term, proof;
    Leaf[] leaves;
    bool known() const { return term.length != 0; }
}

/// What follows a value, and the proof that the tests of real numbers are
/// defined behind it.
package struct Next {
    Node delegate(OpenValue) @safe run;
    string delegate() @safe total;
    bool last; // There is nothing more behind it.
}

package struct Reading {
    Arena a;
    Bindings b;
    OpenEvaluation e;
    string[] draws; // the names of the variables, the outermost first
    size_t outside; // variables that are drawn outside of this program
    private bool functions;
    private bool provingCompact;
    private uint budget = 2048;
    private enum limit = 64; // of results
    private static struct Case { Data condition; bool holds; string proof; }
    private Case[] cases;
    /// The rules that the proof consists of. Others can have the same names.
    string rules = observed;
    private enum observed = ns ~ "Obs.";
    /// That tests of real numbers are measurable, for draws in front of others.
    string tame = "hF";
    /// What a call of a bound function stands for, with what follows it.
    Node delegate(uint, Next) @safe call;
    /// Told of a condition that is not on the draws, on which something depends.
    void delegate(Data) @safe undecided;
    /// Something that is done with every program from where it begins.
    Node delegate(scope Node delegate() @safe) @safe around;
    /// Truth values can be comparisons of the parameters.
    bool withComparisons;
    /// Numbers of exact sorts can depend on variables.
    bool withNumbers;
    /// Rules by which a test has a value for every real number, if the draws in it do not matter for this.
    string valuedRules;
    /// Noncompact continuations can be total for the particular class
    /// of tests requested by the caller. Its proof sees the bound input.
    string delegate(string, string, size_t) @safe totality;
    bool valued; // They are in use.

    this(Arena a, Bindings b) {
        this.a = a;
        this.b = b;
        e = OpenEvaluation(a,b,new RealTerms,null);
        e.assumed = &assumed;
        e.signs = true;
    }
    /// Read functions in weights, conditions and results, and draws without
    /// bounds. A program can have no value for some values of the parameters.
    void withFunctions() { functions = e.functions = e.partially = true; }
    /// The numbers that are read and not drawn, as Lean writes them.
    string[] parameters;
    /// Whether other numbers are parameters, too.
    bool delegate(string) @safe also;
    private Data parameter(string x) {
        if (!x.startsWith("(ξ.real ") && (also is null || !also(x))) return Data.init;
        size_t i;
        while (i < parameters.length && parameters[i] != x) ++i;
        if (i == parameters.length) parameters ~= x;
        return Data.of(".fn",Data(.parameter(i)),Data(".zero"));
    }
    /// The real numbers that are results, if these are read, too. A label has the place of one.
    Data[] constants;
    bool withConstants;
    private BoundNode node(uint id) { return b.node(b.at(id)); }
    private TypeKind kind(uint id) { return b.typePool.view(b.type(b.at(id))).kind; }

    /// An expression over the atoms as one in the variables, of which the
    /// innermost is the first.
    package Data overDraws(string data) { return overDraws(Data.read(data)); }
    private Data overDraws(Data x) {
        auto y = x.put(&place);
        if (!y.known) depends(x);
        return y;
    }
    private Data place(size_t i) {
        foreach (j, y; draws) if (e.reals.atoms[i].expression == y) return Data.atom(draws.length-1-j);
        if (!functions) return Data.init;
        auto t = spelled(e.reals.atoms[i]);
        return t.known ? overDraws(t) : parameter(e.reals.atoms[i].expression);
    }
    package string list() {
        string[] xs;
        foreach_reverse (x; draws) xs ~= x;
        return "[" ~ xs.join(", ") ~ "]";
    }

    /* The conditions that hold or fail in the case at hand decide others that
       compare the same numbers. */
    private void assume(Data c, bool holds, string proof) {
        if (c.head == ".le" || c.head == ".lt") cases ~= Case(c,holds,proof);
        else if (c.head == ".not") assume(c.args[0],!holds,"(" ~ ns ~ "negated " ~ proof ~ ")");
        else if (c.head == (holds ? ".and" : ".or")) foreach (i; 0 .. 2)
            assume(c.args[i],holds,"(Bool." ~ (holds ? "and_eq_true_iff" : "or_eq_false_iff") ~ ".1 " ~ proof ~ ")." ~ (i ? "2" : "1"));
    }
    private bool assumed(string condition, out bool holds, out string proof) {
        auto c = Data.read(condition);
        Cond x;
        if (!cases.length || !c.condition(x) || !x.gap.parts.length) return false;
        foreach_reverse (k; cases) {
            Cond y;
            if (!k.condition.condition(y) || !y.gap.parts.length) continue;
            auto q = x.gap.parts[0].factor/y.gap.parts[0].factor;
            if (minus(x.gap,y.gap.scaled(q)).parts.length || (x.flag == y.flag) != (q > Q(0))) continue;
            holds = k.holds == (q > Q(0));
            proof = "(" ~ ns ~ "same_condition " ~ e.reals.list ~ " (" ~ q.toString ~ ") " ~ k.condition.toString ~ " " ~ c.toString ~ " rfl " ~ k.proof ~ ")";
            return true;
        }
        return false;
    }
    // In the scope of a condition, whose proof has this name.
    package Node under(Data c, bool holds, string proof, scope Node delegate() @safe f) {
        auto before = cases;
        auto given = e.given;
        assume(c,holds,proof);
        if (functions) e.given ~= OpenEvaluation.Given(c.toString,holds,proof);
        ++depth;
        auto x = f();
        --depth;
        cases = before.dup;
        e.given = given.dup;
        return x;
    }
    package size_t depth; // of the conditions
    /// A condition holds from here on.
    package void know(Data c, string proof) {
        assume(c,true,proof);
        if (functions) e.given ~= OpenEvaluation.Given(c.toString,true,proof);
    }
    // Both cases of a condition. There can be nothing where it does not hold.
    private Node split(Data c, scope Node delegate(string) @safe yes, scope Node delegate(string) @safe no, string rule) {
        auto data = overDraws(c);
        // It is still open where it is known.
        if (depth == 100) return Node.init;
        foreach (k; e.given) if (k.condition == c.toString) return Node.init;
        if (beside && no !is null) {
            auto x = apart(c,yes,no,rule);
            if (x.known) return x;
        }
        if (!data.known) { if (undecided !is null) undecided(c); return Node.init; }
        Leaf.Factor[2] cases_;
        foreach (i, ref x; cases_) if (!factor(when(i ? Data.of(".not",data) : data),x)) return Node.init;
        auto h = text("h",depth);
        Node[2] both;
        foreach (i, ref x; both) {
            x = i && no is null ? Node(".undefined") : under(c,!i,h,() => i ? no(h) : yes(h));
            if (!x.known) return x;
        }
        auto l = both[0], r = both[1];
        Node y;
        foreach (z; l.leaves) y.leaves ~= z.times(cases_[0]);
        foreach (z; r.leaves) y.leaves ~= z.times(cases_[1]);
        if (y.leaves.length > limit) return Node.init;
        y.term = "(.choose " ~ data.toString ~ " " ~ l.term ~ " " ~ r.term ~ ")";
        y.proof = "(" ~ rules ~ rule ~ " (fun " ~ h ~ " => " ~ l.proof ~ ")" ~ (no is null ? "" : " (fun " ~ h ~ " => " ~ r.proof ~ ")") ~ ")";
        return y;
    }
    /// Conditions can read other numbers than the draws and the parameters, if
    /// the program is the same in both cases.
    bool beside;
    private Node apart(Data c, scope Node delegate(string) @safe yes, scope Node delegate(string) @safe no, string rule) {
        auto h = text("h",depth);
        Node[2] both;
        foreach (i, ref x; both) {
            x = under(c,!i,h,() => i ? no(h) : yes(h));
            if (!x.known) return x;
        }
        if (!valued && both[0].term != both[1].term) return Node.init;
        if (!rule.startsWith("choose ")) rule = "split " ~ c.toString ~ " (xs := " ~ e.reals.list ~ ")";
        return Node(both[0].term,"(" ~ rules ~ (valued ? "" : "beside_") ~ rule ~ " (fun " ~ h ~ " => " ~ both[0].proof ~ ") (fun " ~ h ~ " => " ~ both[1].proof ~ "))",both[0].leaves);
    }
    // The cases of a value that depends on a condition.
    package Node either(Data c, scope Node delegate() @safe again) {
        // Only a test says what the draws are.
        return split(c,(h) => again(),(h) => again(),"split " ~ overDraws(c).toString ~ (rules == observed ? "" : " (xs := " ~ list ~ ")"));
    }

    /* Values, as they are written out. */

    package static OpenValue law(string value, string proof, OpenValue[] parts) {
        OpenValue x;
        x.kind = OpenValue.Kind.law;
        x.value = value;
        x.proof = proof;
        x.parts = parts;
        return x;
    }
    // The first condition in this one that is only on the parameters.
    private Data onParameters(Data c) {
        auto over = overDraws(c);
        if (over.known && over.closed) return over.mentions((f) => isParameter(f)) ? c : Data.init;
        if (c.head == ".and" || c.head == ".or" || c.head == ".not") foreach (x; c.args) { auto y = onParameters(x); if (y.known) return y; }
        return Data.init;
    }
    debug(cells) string dumped(uint id, uint depth) {
        if (id == uint.max) return "";
        auto n = node(id);
        if (n.op == BoundOp.scalar) { auto v = a.view(a.at(n.data)); return text("scalar(",v.op," ",v.value,v.arity ? text(" … ",v.arity) : "",")"); }
        if (n.op == BoundOp.variable) return text("#",n.data);
        if (!depth) return "…";
        string x = n.op == BoundOp.primitive ? text(a.view(a.at(n.data)).op == Op.builtin ? text(cast(Builtin)a.view(a.at(n.data)).value) : text(a.view(a.at(n.data)).op)) : text(n.op);
        x ~= "(";
        foreach (i, c; [n.a,n.b,n.c]) if (c != uint.max) x ~= (i ? "," : "") ~ dumped(c,depth-1);
        return x ~ ")";
    }
    // A term, or a condition on which something in it depends. That it has a
    // value can depend on a condition on the parameters.
    package OpenValue term(uint id, ref Data c) {
        e.blocked = e.needed = e.where = null;
        e.budget = 4096; // for every reading of its own
        auto x = e.term(id);
        if (x.known) return x;
        debug(cells) { import std.stdio : stderr; () @trusted { stderr.writeln("not read: ",dumped(id,6)," blocked ",e.blocked," needed ",e.needed," where ",e.where," budget ",e.budget," given ",e.given); }(); }
        auto needed = e.needed.length ? onParameters(Data.read(e.needed)) : Data.init;
        if (needed.known) c = needed;
        else {
            e.needed = null;
            if (e.blocked.length) open(e.blocked,c);
        }
        return x;
    }
    // The value of a term, or a condition that it depends on.
    package bool value(uint id, out OpenValue x, out Data c) {
        auto n = node(id);
        bool both(uint l, uint r, out OpenValue y, out OpenValue z) {
            return value(l,y,c) && (c.head.length || value(r,z,c));
        }
        switch (n.op) {
            case BoundOp.distributionZero:
                x = law("(Distribution.Presentation.zero : (" ~ b.leanType(b.type(b.at(id))) ~ " : Binding.Ty).denote)","rfl",null);
                return true;
            case BoundOp.distributionDirac:
                OpenValue y;
                if (!value(n.a,y,c)) return false;
                // What a loop is does not follow from its proof.
                auto f = node(n.a), rule = e.loops !is null && f.op == BoundOp.apply && node(f.a).op == BoundOp.fixed ? "Distribution.Rows.returns" : "Known.dirac";
                x = y.absent ? OpenValue.missing("(Known.missing Distribution.diracValue " ~ y.proof ~ ")") :
                    law("(Distribution.Presentation.dirac " ~ OpenEvaluation.argument(y.value) ~ ")","(" ~ rule ~ " " ~ y.proof ~ ")",[y]);
                return true;
            case BoundOp.pair:
                if (e.rows !is null) {
                    x = e.rows(id);
                    if (x.known) return true;
                    if (x.data.length) {
                        // It depends on a condition.
                        c = Data.read(x.data);
                        return true;
                    }
                }
                OpenValue y, z;
                if (!both(n.a,n.b,y,z)) return false;
                if (c.head.length) return true;
                if (y.absent || z.absent) {
                    x = OpenValue.missing("(Known.missing_" ~ (y.absent ? "left" : "right") ~ " Tensor.pairValue " ~ (y.absent ? y : z).proof ~ ")");
                    return true;
                }
                x = OpenValue.tuple(y,z);
                x.proof = "(Known.pair " ~ y.proof ~ " " ~ z.proof ~ ")";
                return true;
            case BoundOp.vectorNil:
                x = OpenValue.list(null);
                x.proof = "Known.nil";
                return true;
            case BoundOp.vectorCons:
                OpenValue y, z;
                if (!both(n.a,n.b,y,z)) return false;
                if (c.head.length) return true;
                if (y.absent || z.absent) {
                    x = OpenValue.missing("(Known.missing_" ~ (y.absent ? "left" : "right") ~ " Tensor.consValue " ~ (y.absent ? y : z).proof ~ ")");
                    return true;
                }
                x = OpenValue.list(y ~ z.parts);
                x.proof = "(Known.cons " ~ y.proof ~ " " ~ z.proof ~ ")";
                return true;
            case BoundOp.conditional:
                auto p = term(n.a,c);
                if (p.absent) {
                    x = OpenValue.missing("(Known.missing_condition _ _ " ~ p.proof ~ ")");
                    return true;
                }
                if (p.kind != OpenValue.Kind.truth) return c.head.length != 0;
                if (!p.value.length) return open(p.data,c);
                if (!value(p.holds ? n.b : n.c,x,c)) return false;
                x.proof = "(Known.chosen_" ~ p.value ~ " _ " ~ p.proof ~ " " ~ x.proof ~ ")";
                return true;
            case BoundOp.guard:
                // The value can be a tuple whose parts are read here.
                if (node(n.b).op != BoundOp.pair && node(n.b).op != BoundOp.vectorCons) break;
                auto p = term(n.a,c);
                if (!p.holds) break;
                if (!value(n.b,x,c)) return false;
                if (c.head.length) return true;
                if (x.absent) break;
                x.proof = "(Known.guard " ~ p.proof ~ " " ~ x.proof ~ ")";
                return true;
            default: break;
        }
        x = term(id,c);
        with (OpenValue.Kind) final switch (x.kind) {
            case none, function_: return c.head.length != 0;
            case truth:
                if (!x.value.length && withComparisons) {
                    auto t = overDraws(x.data);
                    if (t.known && t.closed && (t.head == ".le" || t.head == ".lt")) x.value = "(decide (" ~ t.written(null,parameters) ~ "))";
                }
                return x.value.length || open(x.data,c);
            case pair, row, law, missing, other, list, spread: return true;
            case real_:
                if (!x.plain) return open(x.data,c);
                auto form = e.reals.summed(x.form);
                if (!form.term.length) form = x.form;
                x.proof = e.shown(x,form);
                x.form = form;
                x.value = "(" ~ form.expression ~ " : ℝ)";
                return true;
            case exact:
                if (!x.plain) return open(x.data,c);
                Q q;
                Sort s;
                if (!b.typePool.scalarSort(b.type(b.at(id)),s)) return false;
                auto y = constant(x.form.poly,q) ? OpenEvaluation.literal(q,s) : withNumbers || counted.length ? e.written(x.form,s) : OpenValue.init;
                if (!y.known) return false;
                y.proof = "(Known.exactly " ~ OpenEvaluation.castOf(s) ~ "_injective " ~ x.proof ~ " " ~ y.reading ~ " " ~ e.reals.equal(x.form,y.form) ~ ")";
                x = y;
                return true;
        }
    }
    // A comparison in a condition that is not decided yet. A blocked value
    // is read again under each side of it, which cannot refine the reading
    // where the comparison is already in scope.
    private bool open(string data, out Data c) {
        return Data.read(data).comparison(c,(x) {
            foreach_reverse (k; cases) if (k.condition == x) return true;
            foreach (k; e.given) if (k.condition == x.toString) return true;
            return false;
        });
    }

    // A weight. Conditions that others depend on stand in front of its cases,
    // but one that is needed for a value stands before what the weight is for.
    private bool weight(uint id, out Leaf.Factor w, out string proof, ref Data needed) {
        Data c;
        auto x = term(id,c);
        if (c.known && e.needed.length) { needed = c; return false; }
        if (c.known) {
            auto test = overDraws(c);
            if (!test.known && undecided !is null) undecided(c);
            if (!budget || !test.known) return false;
            --budget;
            auto h = text("h",depth);
            Leaf.Factor[2] ws;
            string[2] proofs;
            foreach (i; 0 .. 2) if (!under(c,!i,h,() => Node(weight(id,ws[i],proofs[i],needed) && !missing(ws[i]) ? "-" : null)).known) return false;
            proof = "(Known.either " ~ test.toString ~ " (fun " ~ h ~ " => " ~ proofs[0] ~ ") (fun " ~ h ~ " => " ~ proofs[1] ~ "))";
            return factor(Data.of(".add",Data.of(".mask",test,ws[0].data),Data.of(".mask",Data.of(".not",test),ws[1].data)),w);
        }
        proof = x.proof;
        if (x.absent) { w.data = Data(".undefined"); return true; }
        return x.kind == OpenValue.Kind.real_ && factor(functions ? held(overDraws(x.piece),proof) : overDraws(x.piece),w);
    }
    // A weight that is not negative because of conditions in front of it has
    // these for a mask.
    private Data held(Data w, ref string proof) {
        if (!w.known || nonnegative(null,w)) return w;
        static struct Held { Data c; string proof; }
        Held[] all;
        foreach (k; e.given) {
            auto c = overDraws(Data.read(k.condition));
            if (!c.known || c.reads((i) => false)) continue;
            all ~= Held(k.holds ? c : Data.of(".not",c),"(Known.held" ~ (k.holds ? " " : "_not ") ~ c.toString ~ " " ~ k.proof ~ " ");
        }
        static Data masked(Data w, Held[] ks) {
            foreach (k; ks) w = Data.of(".mask",k.c,w);
            return w;
        }
        Held[] some;
        foreach_reverse (k; all) if (nonnegative(null,masked(w,[k]))) { some = [k]; break; }
        if (!some.length) {
            if (!nonnegative(null,masked(w,all))) {
                // A number that is its own absolute value.
                auto least = w.head == ".term" ? e.noted(Bound.least,w.args[0]) : null;
                if (!least.length) return w;
                proof = "(Known.sized " ~ least ~ " " ~ proof ~ ")";
                return Data.of(".term",Data.of(".fn",Data(".abs"),w.args[0]));
            }
            some = all;
            for (size_t i; i < some.length;) {
                auto less = some[0 .. i] ~ some[i+1 .. $];
                if (nonnegative(null,masked(w,less))) some = less; else ++i;
            }
        }
        foreach (k; some) proof = k.proof ~ proof ~ ")";
        return masked(w,some);
    }
    private static bool missing(ref const Leaf.Factor w) { return w.data.head == ".undefined"; }
    // It is a polynomial on every piece, unless there are functions.
    private bool factor(Data t, out Leaf.Factor w) {
        w.data = t.expanded;
        return t.known && (functions || t.piece(w.w));
    }
    private static Data when(Data c) { return Data.of(".mask",c,Data.of(".term",Data(".one"))); }
    /// A program with a weight.
    package Node scaled(Data t, Node x) {
        Leaf.Factor w;
        if (!x.known || !factor(Data.of(".term",t),w)) return Node.init;
        foreach (ref l; x.leaves) l = l.times(w);
        return Node("(.scale " ~ w.data.toString ~ " " ~ x.term ~ ")",x.proof,x.leaves);
    }

    /* Laws. */

    // A real variable, in whose scope something is read.
    private Node scoped(scope Node delegate(string, OpenValue) @safe f) {
        auto x = text("x",outside+draws.length), atoms = e.reals.atoms.length;
        auto value = e.realVariable(x);
        draws ~= x;
        auto y = f(x,value);
        draws.length--;
        e.reals.forget(atoms);
        return y;
    }

    // Something in it has no value.
    private Node missing(string proof, string rule = "missing ") { return Node(".undefined","(" ~ rules ~ rule ~ proof ~ ")"); }
    // The Dirac measure at the value of a term.
    private Node point(uint id, Next next) {
        OpenValue x;
        Data c;
        if (!value(id,x,c)) return Node.init;
        if (c.head.length) return either(c,() => point(id,next));
        if (x.absent) return missing("(Known.missing Distribution.diracValue " ~ x.proof ~ ")");
        return rule("pass " ~ x.proof,next.run(x));
    }
    // The observation of any constant continuation, including an
    // undefined one, is unchanged under a normalized density.
    private string discard(uint id) {
        import qsym.uniformreport : Interval, interval;
        import qsym.cellproof : Certificate;
        auto n = node(id);
        if (n.op != BoundOp.distributionWeight || node(n.a).op != BoundOp.lambda ||
            node(n.b).op != BoundOp.distributionLebesgue) return null;
        auto body = node(n.a).a;
        Interval box;
        if (interval(a,b,id,box)) {
            auto w = e.uniform(body,box.lo,box.hi), order = box.ordered;
            if (w.length && order.length)
                return "(" ~ observed ~ "discardUniform" ~ box.arguments ~ " " ~ order ~ " " ~ w;
        }
        auto context = list, k = draws.length;
        auto result = scoped((string name, OpenValue v) => within(environment(v),() {
            Leaf.Factor w;
            string proof;
            Data c;
            if (!weight(body,w,proof,c) || missing(w)) return Node.init;
            auto unit = Certificate.unitDraw(w.data,k);
            if (!unit.length) return Node.init;
            return Node("(" ~ observed ~ "discardDraw " ~ w.data.toString ~ " " ~ context ~
                " " ~ unit ~ " rfl rfl rfl (fun " ~ name ~ " => " ~ proof ~ ")");
        }));
        return result.term;
    }
    // A draw from a weight. It has to be defined for all numbers.
    private Node axis(uint id, Next next) {
        Leaf.Factor w;
        string proof;
        Data c, where;
        auto body = node(node(id).a).a;
        bool weighed(OpenValue v) { return within(environment(v),() { return Node(weight(body,w,proof,c) ? "-" : null); }).known; }
        auto x = scoped((string name, OpenValue v) {
            if (!weighed(v)) {
                if (c.known) c = overDraws(c);
                if (e.where.length) where = overDraws(e.where);
                return Node.init;
            }
            if (missing(w)) { where = Data.of(".truth",Data("true")); return Node.init; }
            return drawn(name,"draw",w,w.data.toString,proof,next.run(v));
        });
        if (x.known) return x;
        if (c.known) return either(atoms(c),() => run(id,next));
        if (!where.known) return x;
        // One of those for which it is not.
        foreach (u; witnesses(where)) {
            auto v = OpenValue.number(OpenValue.Kind.real_,u,null);
            v.value = "(" ~ u.expression ~ " : ℝ)";
            if (weighed(OpenEvaluation.bound(v)) && missing(w)) return missing(v.value ~ " " ~ proof,"missing_draw ");
        }
        return x;
    }
    // A condition on the parameters over the atoms that there are now.
    private Data atoms(Data c) {
        foreach (i, x; parameters) if (c.mentions((f) => f == .parameter(i))) c = c.fixed(i,Data.read(e.reals.read(x).term));
        return c;
    }
    // Numbers for which a condition on the next draw can hold: where its sides
    // are equal, between two of these, or beside one.
    private RealForm[] witnesses(Data condition) {
        Data[] ends;
        void visit(Data c) {
            if (c.head != ".le" && c.head != ".lt") { foreach (x; c.args) visit(x); return; }
            Data slope, rest;
            if (!c.args[1].minus(c.args[0]).line(slope,rest) || !slope.known) return;
            auto u = rest.over(slope).negated;
            foreach (x; ends) if (x == u) return;
            ends ~= u;
        }
        visit(condition);
        string[] names;
        foreach_reverse (x; draws) names ~= x;
        auto one = Data(".one"), all = ends.dup;
        foreach (i, x; ends) foreach (y; ends[i+1 .. $]) all ~= x.plus(y).over(Data.number(Q(2)));
        foreach (x; ends) all ~= [x.plus(one),x.minus(one)];
        RealForm[] us;
        foreach (x; all ~ Data(".zero")) us ~= e.reals.read(x.written(names,parameters));
        return us;
    }

    Node run(uint id, Next next) {
        if (!budget) return Node.init;
        --budget;
        return around is null ? step(id,next) : around(() => step(id,next));
    }
    // A finite kernel can have many paths to the same exit. Only the
    // observer is allowed to identify them. Both coefficients have to be
    // defined and sum to one, and both subtrees have to reach one identical
    // subprogram. In particular, a zero weight never hides a missing value.
    private uint copies(uint id, ref uint left, out string proof, uint depth = 0) {
        proof = observed ~ "Copy.same";
        auto n = node(id);
        if (n.op != BoundOp.distributionAdd || !left || depth == 64) return id;
        --left;
        auto x = node(n.a), y = node(n.b);
        if (x.op != BoundOp.distributionScale || y.op != BoundOp.distributionScale) return id;
        Data blocked;
        auto p = term(x.a,blocked), q = term(y.a,blocked);
        if (p.kind != OpenValue.Kind.real_ || q.kind != OpenValue.Kind.real_ || !p.plain || !q.plain)
            return id;
        auto sum = RealTerms.added(p.form,q.form);
        Q value;
        if (!sum.becomes(value) || value != one) return id;
        auto equal = e.reals.equal(sum,rationalForm(one));
        string l, r;
        auto base = copies(x.b,left,l,depth+1);
        // Keep a shared continuation shared. A sequence of n discarded
        // binary choices should emit n observations, not one per path.
        bool sharedChild = x.b == y.b;
        if (!sharedChild && base != copies(y.b,left,r,depth+1)) return id;
        auto combine = sharedChild ? "Copy.shared " : "Copy.mix ";
        proof = "(" ~ observed ~ combine ~ p.proof ~ " " ~ q.proof ~ " " ~ equal ~ " " ~ l
            ~ (sharedChild ? "" : " " ~ r) ~ ")";
        return base;
    }
    private Node step(uint id, Next next) {
        auto n = node(id);
        switch (n.op) {
            case BoundOp.distributionLebesgue:
                if (functions || rules != observed) return Node.init;
                return scoped((string name, OpenValue v) {
                    Leaf.Factor w;
                    if (!factor(Data.of(".term",Data(".one")),w)) return Node.init;
                    return drawn(name,"lebesgue",w,w.data.toString,null,next.run(v));
                });
            case BoundOp.distributionDirac: return point(n.a,next);
            case BoundOp.variable:
                auto x = e.term(id);
                if (x.kind != OpenValue.Kind.law) return Node.init;
                return x.parts.length ? rule("point_at " ~ x.proof,next.run(x.parts[0])) : Node(".void","(" ~ rules ~ "empty_at " ~ x.proof ~ ")");
            case BoundOp.distributionZero: return Node(".void",rules ~ "void");
            case BoundOp.distributionSum: return sum(id,next);
            case BoundOp.distributionAdd:
                if (rules == observed) {
                    string proof;
                    auto left = budget;
                    auto base = copies(id,left,proof);
                    if (base != id) return rule("copied " ~ proof,run(base,next));
                }
                auto x = run(n.a,next), y = x.known ? run(n.b,next) : x;
                if (!y.known || x.leaves.length+y.leaves.length > limit) return Node.init;
                return Node("(.add " ~ x.term ~ " " ~ y.term ~ ")","(" ~ rules ~ "add " ~ x.proof ~ " " ~ y.proof ~ ")",x.leaves ~ y.leaves);
            case BoundOp.distributionScale:
                Leaf.Factor w;
                string proof;
                Data needed;
                if (!weight(n.a,w,proof,needed)) return needed.known ? either(needed,() => run(id,next)) : Node.init;
                if (missing(w)) return missing("(Known.missing_left Distribution.scaleValue " ~ proof ~ ")");
                auto x = rule("scale " ~ proof,run(n.b,next));
                x.term = x.known ? "(.scale " ~ w.data.toString ~ " " ~ x.term ~ ")" : null;
                foreach (ref l; x.leaves) l = l.times(w);
                return x;
            case BoundOp.distributionWeight:
                if (node(n.a).op != BoundOp.lambda) return Node.init;
                if (node(n.b).op == BoundOp.distributionLebesgue) return axis(id,next);
                Node weighted(OpenValue v) @safe {
                    Leaf.Factor w;
                    string proof;
                    Data needed;
                    bool found = within(environment(v),() { return Node(weight(node(n.a).a,w,proof,needed) ? "-" : null); }).known;
                    if (needed.known) return either(needed,() => weighted(v));
                    if (found && missing(w)) return missing(proof,"missing_factor ");
                    auto x = found ? next.run(v) : Node.init;
                    if (!x.known) return x;
                    foreach (ref l; x.leaves) l = l.times(w);
                    return Node("(.scale " ~ w.data.toString ~ " " ~ x.term ~ ")","(" ~ rules ~ "factor " ~ proof ~ " " ~ x.proof ~ ")",x.leaves);
                }
                return rule("weight",run(n.b,after(&weighted)));
            case BoundOp.distributionPushforwardOn:
                if (node(n.a).op != BoundOp.lambda || node(n.b).op != BoundOp.lambda) return Node.init;
                return onAxis(id,"real_push ",next,scoped((string name, OpenValue v) => within(environment(v),() {
                    Data unused;
                    auto p = term(node(n.a).a,unused);
                    if (p.kind != OpenValue.Kind.truth) return Node.init;
                    auto c = overDraws(p.data);
                    Leaf.Factor w;
                    return factor(when(c),w) ? drawn(name,"push",w,"(" ~ ns ~ "when " ~ c.toString ~ ")",p.proof,point(node(n.b).a,next)) : Node.init;
                })));
            case BoundOp.distributionBind:
                auto k = node(n.b);
                string first;
                if (k.op == BoundOp.sequence) {
                    // Something that needs a value before the rest goes on.
                    OpenValue x;
                    Data c;
                    if (!value(k.a,x,c)) return Node.init;
                    if (c.head.length) return either(c,() => run(id,next));
                    if (valued || x.absent || !x.value.length) return Node.init;
                    first = x.proof;
                    k = node(k.b);
                }
                if (k.op != BoundOp.lambda) return Node.init;
                auto here = e.variables;
                // Keep the binder in the source environment but omit its
                // dimension from the observation.  The whole continuation,
                // including any guards and later draws, must ignore it.
                auto omitted = rules == observed && node(n.a).op == BoundOp.distributionWeight &&
                    !b.depends(b.at(k.a),0) ? discard(n.a) : null;
                Node y;
                if (omitted.length) {
                    y = within(here ~ OpenValue.init,() => run(k.a,next));
                    if (y.known) y.proof = omitted ~ " (fun _ => " ~ y.proof ~ "))";
                } else y = run(n.a,after((OpenValue v) => within(here ~ OpenEvaluation.bound(v),() => run(k.a,next))));
                y = onAxis(id,"real ",next,rule("bind",y));
                if (y.known && first.length) y.proof = "(Distribution.Rounds.first" ~ (b.typePool.view(b.type(b.at(id))).fields[0] == b.scalarType(Sort.real_) ? "_real " : " ") ~ first ~ " " ~ y.proof ~ ")";
                return y;
            case BoundOp.apply:
                if (node(n.a).op == BoundOp.lambda) {
                    // A function that is written out.
                    OpenValue x;
                    Data c;
                    if (!value(n.b,x,c)) return Node.init;
                    if (c.head.length) return either(c,() => run(id,next));
                    if (x.absent || !x.value.length) return Node.init;
                    auto y = within(environment(x),() => run(node(n.a).a,next));
                    if (y.known) y.proof = "(Distribution.Rounds.called " ~ x.proof ~ " " ~ y.proof ~ ")";
                    return y;
                }
                return call is null ? Node.init : call(id,next);
            case BoundOp.guard:
                Data c;
                auto p = term(n.a,c);
                if (c.head.length) return either(c,() => run(id,next));
                if (p.holds) return rule("guard " ~ p.proof,run(n.b,next));
                if (!functions) return Node.init;
                if (p.absent) return missing("(Known.missing_left Binding.guardValue " ~ p.proof ~ ")");
                if (p.fails) return missing("(Known.missing_guard _ " ~ p.proof ~ ")");
                if (p.kind == OpenValue.Kind.truth) c = onParameters(Data.read(p.data));
                if (c.known && c.toString != p.data) return either(c,() => run(id,next));
                return p.kind == OpenValue.Kind.truth ? split(Data.read(p.data),(h) => run(n.b,next),null,"guarded " ~ p.proof) : Node.init;
            case BoundOp.conditional:
                Data c;
                auto p = term(n.a,c);
                if (c.head.length) return either(c,() => run(id,next));
                if (p.absent) return missing("(Known.missing_condition _ _ " ~ p.proof ~ ")");
                if (p.kind != OpenValue.Kind.truth) return Node.init;
                if (p.value.length) return rule((p.holds ? "yes " : "no ") ~ p.proof,run(p.holds ? n.b : n.c,next));
                return split(Data.read(p.data),(h) => run(n.b,next),(h) => run(n.c,next),"choose " ~ p.proof);
            default: return Node.init;
        }
    }

    /* Sums of laws over the natural numbers that only compare the number. There
       is a part for every interval on which the comparisons are the same. */

    private static struct Counted { string name, atom; size_t from, to, cut; bool read; }
    private Counted[] counted;
    private bool counting; // The results are looked at, too.
    private enum unbounded = size_t.max;

    // Something that is not over the draws depends on a number. Where it
    // compares the number with a constant, the interval is divided.
    private void depends(Data x) {
        foreach (ref c; counted) {
            size_t n;
            while (n < e.reals.atoms.length && e.reals.atoms[n].expression != c.atom) ++n;
            if (n == e.reals.atoms.length || x.reads((i) => i != n)) continue;
            c.read = true;
            void visit(Data y) @safe {
                if (y.head != ".le" && y.head != ".lt") { foreach (z; y.args) visit(z); return; }
                auto gap = y.args[1].polynomial.plus(y.args[0].polynomial,Q(-1));
                auto slope = Q(0), rest = Q(0);
                if (!gap.known) return;
                foreach (p; gap.parts) {
                    if (!p.monomial.length) rest = p.factor;
                    else if (p.monomial.length == 1 && p.monomial[0].variable == 2*n && p.monomial[0].exponent == 1) slope = p.factor;
                    else return;
                }
                if (slope.zero) return;
                // It holds from the root on, or up to the root.
                auto root = Q(0)-rest/slope;
                if (root < Q(0) || root > Q(1 << 16)) return;
                auto next = cast(size_t)(root.numerator/root.denominator).toLong;
                if ((slope > Q(0)) == (y.head == ".lt") || !root.integral) ++next;
                if (next > c.from && next < c.to && !c.cut) c.cut = next;
            }
            visit(x);
        }
    }
    // A value that is not the same for all numbers.
    private bool counts(OpenValue x, string name) {
        import std.regex : matchFirst;
        return !matchFirst(x.value,`\b` ~ name ~ `\b`).empty || x.parts.any!(y => counts(y,name));
    }
    private Node sum(uint id, Next next) {
        auto f = node(node(id).a);
        if (f.op != BoundOp.lambda || !counting || rules != observed) return Node.init;
        auto x = interval(f.a,0,unbounded,next);
        if (x.known) x.proof = "(" ~ ns ~ "Interval.all " ~ x.proof ~ ")";
        return x;
    }
    private Node interval(uint body, size_t from, size_t to, Next next) {
        if (!budget) return Node.init;
        --budget;
        if (to == from+1) {
            auto x = within(environment(OpenEvaluation.literal(Q(from),Sort.natural)),() => run(body,next));
            if (x.known) x.proof = "(" ~ ns ~ "Interval.alone " ~ x.proof ~ " rfl)";
            return x;
        }
        Counted c;
        auto x = together(body,from,to,next,c);
        if (x.known) return x;
        // One after the other.
        if (!c.cut && c.read && to != unbounded && to-from <= limit) c.cut = from+1;
        if (!c.cut) return x;
        auto y = interval(body,from,c.cut,next), z = y.known ? interval(body,c.cut,to,next) : y;
        if (!z.known || y.leaves.length+z.leaves.length > limit) return Node.init;
        return Node("(.add " ~ y.term ~ " " ~ z.term ~ ")",text("(",ns,"Interval.",to == unbounded ? "parts " : "inner ",c.cut,to == unbounded ? " rfl " : " rfl rfl ",y.proof," ",z.proof,")"),y.leaves ~ z.leaves);
    }
    // An interval whose numbers all have the same law behind their weights.
    private Node together(uint body, size_t from, size_t to, Next next, out Counted found) {
        auto n = node(body);
        if (n.op != BoundOp.distributionScale) return Node.init;
        auto name = text("i",counted.length), least = text("l",counted.length), most = text("m",counted.length), atoms = e.reals.atoms.length;
        auto i = e.exactVariable(name,Sort.natural);
        counted ~= Counted(name,i.form.expression,from,to);
        scope(exit) {
            found = counted[$-1];
            counted.length--;
            e.reals.forget(atoms);
        }
        auto number = Data.read(i.form.term), one = Data(".one");
        Data natural(size_t k) { return Data.of(".nat",Data(text(k))); }
        RealForm k, q;
        string weight;
        bool same;
        Node read() {
            Data c;
            auto w = term(n.a,c);
            if (c.known) { depends(c); return Node.init; }
            if (w.kind != OpenValue.Kind.real_ || !w.plain) return Node.init;
            same = geometric(w,name,k,q,weight);
            if (!same) weight = w.proof;
            return run(n.b,next);
        }
        Node before() {
            return to == unbounded ? read() : under(Data.of(".le",Data.of(".add",number,one),natural(to)),true,"(Distribution.Rows.next_le " ~ most ~ " rfl rfl)",&read);
        }
        auto x = within(environment(i),() => from ? under(Data.of(".le",natural(from),number),true,"(Distribution.Rows.least_le " ~ least ~ " rfl rfl)",&before) : before());
        if (!x.known) return x;
        auto bounded = to != unbounded, numbered = "(fun " ~ name ~ " " ~ least ~ " " ~ (bounded ? most ~ " " : "") ~ "=> " ~ ns ~ "Interval.";
        // There is nothing, whatever the weights are.
        if (x.term == ".void") return Node(x.term,"(" ~ ns ~ "Interval.nothing_" ~ (bounded ? "before " : "from ") ~ numbered ~ "nothing " ~ weight ~ " " ~ x.proof ~ "))");
        if (!same) return Node.init;
        // The mass of the interval. It does not depend on the number.
        e.reals.forget(atoms);
        k = e.reals.read(k.expression);
        q = e.reals.read(q.expression);
        auto numbers = new RealTerms;
        auto K = k.number ? k : numbers.atom(k.expression,k.expression,null), P = numbers.atom(q.expression,q.expression,null), unit = RealForm.numeral("1",".one",Q(1));
        RealForm raised(size_t m) { return RealTerms.raised(P,cast(uint)m); }
        auto low = from ? raised(from) : unit, raw = raised(from);
        if (bounded) { low = RealTerms.subtracted(low,raised(to)); raw = RealTerms.subtracted(raw,raised(to)); }
        raw = RealTerms.multiplied(K,raw);
        if (!k.number || !k.value.one) low = low.number ? K : RealTerms.multiplied(K,low);
        Leaf.Factor w;
        auto data = Data.read(low.term).put((j) => overDraws(j || k.number ? q.term : k.term));
        if (!data.known || !factor(Data.of(".term",data),w)) return Node.init;
        string signs;
        if (!bounded) {
            auto positive = e.surely(Bound.least,q), gap = e.surely(Bound.above,RealTerms.subtracted(unit,q));
            if (!positive.length || !gap.length) return Node.init;
            signs = positive ~ " " ~ gap ~ " ";
        }
        foreach (ref l; x.leaves) l = l.times(w);
        return Node("(.scale " ~ w.data.toString ~ " " ~ x.term ~ ")",text("(",ns,"Interval.geometric_",bounded ? "before " : "from ",OpenEvaluation.argument(k.expression)," ",OpenEvaluation.argument(q.expression)," ",
            bounded ? "rfl " : signs,numbered,"weighed ",weight," ",x.proof,") ",numbers.equal(raw,low),")"),x.leaves);
    }
    // The weights are k·(1-q)·q^i.
    private bool geometric(OpenValue w, string name, out RealForm k, out RealForm q, out string proof) {
        import std.regex : matchFirst;
        auto reals = e.reals;
        if (!w.form.poly.known || !w.form.poly.parts.length) return false;
        bool counts(size_t j) { return !matchFirst(reals.atoms[j].expression,`\b` ~ name ~ `\b`).empty; }
        size_t power = size_t.max;
        Polynomial rest;
        rest.known = true;
        foreach (p; w.form.poly.parts) {
            Polynomial.Power[] others;
            bool found;
            foreach (m; p.monomial) {
                auto j = m.variable/2;
                if (!counts(j)) { others ~= m; continue; }
                if (found || m.variable & 1 || m.exponent != 1 || reals.atoms[j].name != "power" || power != size_t.max && power != j) return false;
                found = true;
                power = j;
            }
            if (!found) return false;
            rest = rest.plus(Polynomial([Polynomial.Part(others,p.factor)],true));
        }
        q = reals.argument(reals.atomForm(power));
        auto unit = RealForm.numeral("1",".one",Q(1)), gap = RealTerms.subtracted(unit,q), c = reals.summed(rest);
        if (!gap.poly.known || !gap.poly.parts.length) return false;
        // The first factor is a multiple of the gap, or the gap is a number.
        auto ratio = rest.parts[0].factor/gap.poly.parts[0].factor;
        if (!minus(rest,gap.poly.scaled(ratio)).parts.length) k = rationalForm(ratio);
        else if (gap.number) k = reals.summed(rest.scaled(Q(1)/gap.value));
        else return false;
        proof = e.shown(w,RealTerms.multiplied(RealTerms.multiplied(k,gap),reals.atomForm(power)));
        return true;
    }

    // Laws of real numbers have their densities on the axis of the results.
    private Node onAxis(uint id, string name, Next next, Node x) {
        if (!x.known || b.typePool.view(b.type(b.at(id))).fields[0] != b.scalarType(Sort.real_)) return x;
        auto defined = next.total();
        return defined.length ? rule(name ~ defined,x) : Node.init;
    }
    package OpenValue[] environment(OpenValue v) { return e.variables ~ OpenEvaluation.bound(v); }
    package Node within(OpenValue[] variables, scope Node delegate() @safe f) {
        auto before = e.variables;
        e.variables = variables;
        auto x = f();
        e.variables = before;
        return x;
    }
    // What follows a value, which is defined for every real number if the
    // draws in it are bounded.
    private Next after(Node delegate(OpenValue) @safe run) {
        return Next(run,() {
            if (valuedRules.length) {
                // The rest only has to have a value.
                auto before = rules;
                rules = valuedRules;
                valued = true;
                scope(exit) { rules = before; valued = false; }
                return scoped((string name, OpenValue v) {
                    auto y = run(v);
                    if (y.known) y.proof = "(fun " ~ name ~ " => " ~ y.proof ~ ")";
                    return y;
                }).proof;
            }
            auto xs = list;
            // A suffix evaluated for totality alone can use the guards of
            // later observations as bounds on an otherwise unbounded draw.
            // Preserve the original weights in the actual integrals.
            auto saved = provingCompact;
            scope(exit) provingCompact = saved;
            provingCompact = functions && totality is null && rules == observed && tame == "hF";
            return scoped((string name, OpenValue v) {
                auto y = run(v);
                if (!y.known) return y;
                import qsym.cellproof : compact;
                if (provingCompact && !compact(y.term)) return Node.init;
                auto args = " (e := " ~ y.term ~ ") (xs := " ~ xs ~ ")";
                auto h = totality is null || rules != observed || tame != "hF" ?
                    rules ~ "defined" ~ args ~ " " ~ tame ~ " rfl" :
                    totality(y.term,args,draws.length);
                if (!h.length) return Node.init;
                y.proof = "(" ~ h ~ " (fun " ~ name ~ " => " ~ y.proof ~ "))";
                return y;
            }).proof;
        });
    }
    private Node drawn(string name, string rule, Leaf.Factor w, string data, string proof, Node x) {
        if (!x.known) return Node.init;
        auto weight = rule == "lebesgue" ? "" : " (fun " ~ name ~ " => " ~ proof ~ ")";
        auto read = "(" ~ rules ~ rule ~ weight ~ " (fun " ~ name ~ " => " ~ x.proof ~ "))";
        import qsym.cellproof : hasEnd;
        bool ended(bool upper) {
            return functions ? !provingCompact || hasEnd(w.data,upper) : w.w.ended(upper);
        }
        auto lower = ended(false), upper = ended(true);
        if (!lower || !upper) {
            import qsym.cylindersupport : confine;
            Data c;
            string zero;
            if (rules != observed || tame != "hF" ||
                !confine(x.term,lower,upper,c,zero)) return Node.init;
            auto masked = Data.of(".mask",c,w.data);
            if (!factor(masked,w)) return Node.init;
            data = w.data.toString;
            read = "(" ~ observed ~ "confine " ~ c.toString ~ " " ~ read ~ " (fun " ~ name ~ " hz => " ~ zero ~ "))";
        }
        foreach (ref l; x.leaves) l = l.drawn(w);
        return Node("(.draw " ~ data ~ " " ~ x.term ~ ")",read,x.leaves);
    }
    private Node rule(string name, Node x) {
        if (x.known) x.proof = "(" ~ rules ~ name ~ " " ~ x.proof ~ ")";
        return x;
    }

    /// The whole program, whose results are numbers, perhaps marked.
    Node program(uint id, bool marked) {
        return whole(id,marked,(OpenValue x, ref Leaf l, ref string[] rs) {
            return number(x,l,rs);
        },["(false, 0)"],() => "(fun y => ⟨_, ht [] (fun _ => y)⟩)");
    }
    /// The same for rows of numbers.
    Node rows(uint id, bool marked, size_t width) {
        return whole(id,marked,(OpenValue x, ref Leaf l, ref string[] rs) {
            if (x.kind != OpenValue.Kind.row || x.parts.length != width) return false;
            foreach (y; x.parts) if (!number(y,l,rs)) return false;
            return true;
        },["(false, 0)"],() => string.init);
    }
    private bool number(OpenValue x, ref Leaf l, ref string[] rs) {
        if (x.kind != OpenValue.Kind.real_) return false;
        auto t = overDraws(x.form.term);
        if (!t.known) return false;
        l.results ~= t;
        l.numbers ~= t.polynomial;
        rs ~= t.toString;
        return true;
    }
    /// The same with results that consist of truth values, numbers of exact
    /// sorts and constants. They are kept for their labels, which say what they
    /// are, or their places in the list of all results.
    Node finite(uint id, bool marked, ref OpenValue[string] values, WrittenRows* rows = null) {
        return whole(id,marked,(OpenValue x, ref Leaf l, ref string[] rs) {
            if (!digits(x,l.label)) return false;
            if (rows !is null) {
                size_t i;
                while (i < rows.results.length && rows.results[i].value != x.value) ++i;
                if (i == rows.results.length) rows.results ~= x;
                l.label = [text("(true, ",i,")")];
            }
            values[l.label.join(", ")] = x;
            return l.label.length != 0;
        },null,() => withConstants && !marked ? "hy" : null);
    }
    private Node whole(uint id, bool marked, bool delegate(OpenValue, ref Leaf, ref string[]) @safe result, string[] success, string delegate() @safe total) {
        counting = true;
        scope(exit) counting = false;
        return run(id,Next((OpenValue x) {
            // No result depends on the number of a sum.
            foreach (ref c; counted) if (counts(x,c.name)) { c.read = true; return Node.init; }
            Leaf l;
            string[] rs;
            if (marked) {
                if (x.kind != OpenValue.Kind.law) return Node.init;
                l.label = x.parts.length ? success : null;
            }
            bool failure = marked && !x.parts.length;
            if (!failure && !result(marked ? x.parts[0] : x,l,rs)) return Node.init;
            return Node("(.point [" ~ l.label.join(", ") ~ "] [" ~ rs.join(", ") ~ "])","(" ~ ns ~ "Obs.last ht rfl)",[l]);
        },total));
    }
    private bool digits(ref OpenValue x, ref string[] label) {
        with (OpenValue.Kind) switch (x.kind) {
            case real_:
                auto t = withConstants ? overDraws(x.form.term) : Data.init;
                if (!t.known || !t.closed) return false;
                x.data = t.toString;
                size_t i;
                while (i < constants.length && constants[i] != t) ++i;
                if (i == constants.length) constants ~= t;
                label ~= text("(false, ",i,")");
                return true;
            case truth:
                label ~= "(" ~ x.value ~ ", 0)";
                return true;
            case exact:
                if (!x.form.number) return false;
                auto q = x.form.value;
                label ~= "(false, " ~ q.numerator.to!string ~ ")";
                if (rational(x)) label ~= "(false, " ~ q.denominator.to!string ~ ")";
                return true;
            case pair, row, list, spread:
                x.parts = x.parts.dup;
                foreach (ref y; x.parts) if (!digits(y,label)) return false;
                return true;
            default: return false;
        }
    }
    private static bool rational(OpenValue x) { return x.value.endsWith(" : ℚ)"); }
    /// In which order such values are listed: truth first, and then from below.
    /// If they are shown as numbers, zero comes before one.
    static int order(OpenValue x, OpenValue y, scope real delegate(Data) @safe value = null, bool numbers = false) {
        if (x.kind == OpenValue.Kind.truth) return numbers ? x.holds-y.holds : y.holds-x.holds;
        auto depends = x.kind == OpenValue.Kind.exact && (x.data.length || y.data.length);
        if (x.kind == OpenValue.Kind.exact && !depends) return x.form.value < y.form.value ? -1 : y.form.value < x.form.value;
        if (depends || x.kind == OpenValue.Kind.real_) { auto p = value(Data.read(x.data)), q = value(Data.read(y.data)); return p < q ? -1 : p > q; }
        // Short rows before longer ones.
        if (x.parts.length != y.parts.length) return x.parts.length < y.parts.length ? -1 : 1;
        numbers = numbers || x.kind == OpenValue.Kind.list || x.kind == OpenValue.Kind.spread;
        foreach (i, z; x.parts) if (auto r = order(z,y.parts[i],value,numbers)) return r;
        return 0;
    }
    /// The value with a label `v`, which has the form of this one.
    string made(OpenValue x, ref uint i) {
        string digit(string part) { return text("(v.getD ",i++," (false, 0))",part); }
        with (OpenValue.Kind) switch (x.kind) {
            case truth: return digit(".1");
            case real_:
                string[] ts;
                foreach (t; constants) ts ~= t.toString;
                return "(RealTerm.Term.denote [] ([" ~ ts.join(", ") ~ "].getD " ~ digit(".2.toNat") ~ " .zero))";
            case exact:
                if (rational(x)) { auto n = digit(".2"); return "((" ~ n ~ " : ℚ) / (" ~ digit(".2") ~ " : ℚ))"; }
                return x.value.endsWith(" : ℕ)") ? digit(".2.toNat") : digit(".2");
            case pair:
                auto y = made(x.parts[0],i);
                return "(" ~ y ~ ", " ~ made(x.parts[1],i) ~ ")";
            default:
                string[] ys;
                foreach (y; x.parts) ys ~= made(y,i);
                return "![" ~ ys.join(", ") ~ "]";
        }
    }
    /// Such a value as a term of the type `t`.
    BoundTerm literal(TypeId t, OpenValue x, scope BoundTerm delegate(Data) @safe real_ = null) {
        import qsym.ir : Number;
        auto ctx = b.empty();
        auto v = b.typePool.view(t);
        Sort s;
        if (x.kind == OpenValue.Kind.truth) return b.scalar(ctx,a.boolean(x.holds));
        if (x.kind == OpenValue.Kind.real_) return real_(Data.read(x.data));
        if (b.typePool.scalarSort(t,s)) return b.scalar(ctx,a.number(Number(x.form.value),s));
        BoundTerm[] fields;
        OpenValue[] parts;
        for (; x.kind == OpenValue.Kind.pair; x = x.parts[1]) parts ~= x.parts[0];
        parts ~= x.parts;
        foreach (i, y; parts) fields ~= literal(v.kind == TypeKind.vector ? v.fields[0] : v.fields[i],y,real_);
        return b.tuple(ctx,fields,t);
    }
}

/* The law. */

/// A result in coordinates of which the outer ones are its numbers.
private struct Slot {
    Leaf leaf;
    Polynomial[] s; // the variables by the new ones
    Q size;         // of the determinant
    Search search;
    size_t kind;

    string coordinates() { return text("(",kind,", ",terms(s),")"); }
    /// A number that moves with a draw becomes the outermost coordinate, in
    /// place of the innermost one of these draws: the others stay behind the
    /// draws that bound them.
    static bool of(Leaf l, out Slot x, out bool moves, out Q point) {
        x.leaf = l;
        x.size = one;
        Q[] a;
        Q c;
        if (l.numbers.length && !affine(l.numbers[0],l.k,a,c)) return false;
        size_t pivot;
        while (pivot < a.length && a[pivot].zero) ++pivot;
        moves = pivot < a.length;
        point = c;
        if (moves) {
            auto z = minus(variable(l.k-1),Polynomial.number(c)), b = a[pivot].inverse;
            foreach (i; pivot+1 .. l.k) if (!a[i].zero) z = z.plus(variable(i-1),-a[i]);
            foreach (i; 0 .. l.k) x.s ~= i < pivot ? variable(i) : i == pivot ? z.scaled(b) : variable(i-1);
            x.size = b < Q(0) ? -b : b;
        } else foreach (i; 0 .. l.k) x.s ~= variable(i);
        return Search.of(l.k,l.factors(x.s),x.search);
    }
}

/// The parts of the axis on which a density is one polynomial.
private struct Part {
    Q lo, hi;
    bool below, above; // without such an end
    Tree[] trees;      // for the results
    Polynomial value;

    Cell cell() { return Cell([Range(below ? Polynomial.init : Polynomial.number(lo),above ? Polynomial.init : Polynomial.number(hi))]); }
    Q[] sample() { return [below ? hi-one : above ? lo+one : (lo+hi)/Q(2)]; }
}
private bool density(Slot[] xs, out Part[] parts) {
    Q[] cuts;
    foreach (x; xs) next: foreach (p; x.search.bounds[$-1]) {
        Q q;
        if (!constant(p,q)) return false;
        size_t i;
        while (i < cuts.length && cuts[i] <= q) if (cuts[i++] == q) continue next;
        cuts = cuts[0 .. i] ~ q ~ cuts[i .. $];
    }
    foreach (i; 0 .. cuts.length+1) {
        Part y;
        y.below = !i;
        y.above = i == cuts.length;
        if (y.below && y.above) return false;
        if (!y.below) y.lo = cuts[i-1];
        if (!y.above) y.hi = cuts[i];
        y.value = zero;
        foreach (ref x; xs) {
            Tree t;
            if (!x.search.tree(x.leaf.k-1,y.cell,y.sample,t)) return false;
            y.trees ~= t;
        }
        bool measured(ref Part z) {
            z.value = zero;
            foreach (j, ref x; xs) z.value = z.value.plus(worth(z.trees[j],x.search.ws,x.leaf.k-1,z.cell),x.size);
            return z.value.known;
        }
        if (!measured(y)) return false;
        // Together with the part before, where the same trees serve.
        if (parts.length) {
            auto z = parts[$-1];
            bool same = z.value.key == y.value.key;
            foreach (j, ref t; y.trees) same = same && t.same(z.trees[j]);
            z.hi = y.hi;
            z.above = y.above;
            if (same && measured(z)) { parts[$-1] = z; continue; }
        }
        parts ~= y;
    }
    foreach (y; parts) if ((y.below || y.above) && y.value.parts.length) return false;
    return true;
}

private Q integral(Polynomial p, Q lo, Q hi) {
    Q q;
    constant(between(Polynomial.number(lo),Polynomial.number(hi),p),q);
    return q;
}

/// A polynomial in the output between two numbers, as it is shown. It is a
/// product of powers if these numbers, zero or a single one are its roots.
private bool shown(Polynomial p, Q lo, Q hi, Q[] ends, RealForm x, out RealForm form, out string display) {
    import qsym.ir : Session, Term;
    import qsym.simplify : simplify;
    import qsym.spec : Parameter;
    import qsym.text : Syntax;
    auto session = Session.open(), s = session.arena;
    auto syntax = Syntax([Parameter("@axis@",Sort.real_)]);
    auto axis = s.variable(Sort.real_,0);
    Q[] c; // the coefficients, that of the lowest power first
    foreach (t; p.parts) {
        auto k = t.monomial.length ? t.monomial[0].exponent : 0;
        while (c.length <= k) c ~= Q(0);
        c[k] = t.factor;
    }
    Term sum;
    if (c.length > 2) {
        static struct Power { Q root; uint exponent; }
        Power[] powers;
        void divide(Q r) {
            uint k;
            while (c.length > 1) {
                // By x-r, from the highest power on.
                auto q = new Q[c.length-1];
                Q rest;
                foreach_reverse (i, y; c) { rest = rest*r+y; if (i) q[i-1] = rest; }
                if (!rest.zero) break;
                c = q;
                ++k;
            }
            if (k) powers ~= Power(r,k);
        }
        auto whole = c;
        divide(Q(0));
        foreach (r; ends) divide(r);
        if (c.length > 2) divide(-c[$-2]/(c[$-1]*Q(cast(long)c.length-1))); // a power of another factor
        if (c.length == 1) {
            auto factor = c[0];
            RealForm[] fs;
            Term[] ts;
            foreach (y; powers) {
                bool below = y.root >= hi; // then the factor is r-x
                if (below && y.exponent & 1) factor = -factor;
                auto f = y.root.zero && !below ? x : below ? RealTerms.subtracted(rationalForm(y.root),x) :
                    y.root < Q(0) ? RealTerms.added(x,rationalForm(-y.root)) : RealTerms.subtracted(x,rationalForm(y.root));
                auto t = below ? s.sub(s.real_(y.root),axis) : s.add(axis,s.real_(-y.root));
                fs ~= y.exponent == 1 ? f : RealTerms.raised(f,y.exponent);
                ts ~= s.pow(t,y.exponent);
            }
            form = rationalForm(factor);
            sum = s.real_(factor);
            foreach (i, f; fs) form = !i && factor.one ? f : RealTerms.multiplied(form,f);
            foreach (t; ts) sum = s.mul(sum,t);
        }
    }
    if (sum == Term.init) {
        form = written(p,[x]);
        sum = s.real_(0);
        foreach (t; p.parts) sum = s.add(sum,s.mul(s.real_(t.factor),s.pow(axis,t.monomial.length ? t.monomial[0].exponent : 0)));
    }
    auto y = simplify(s,sum);
    if (y.exhausted) return false;
    display = syntax.format(s,y.output);
    return true;
}

// The cylinder reader has already followed the continuations through
// intermediate success tests. A single affine image of independent uniform
// draws can now use the spline model without expanding its integration cells.
private Report uniformImage(Node p, bool normalize) {
    import qsym.drawdata : splineNames;
    import qsym.splinereport : UniformTree, finishSpline;
    import qsym.uniformreport : Interval;
    if (p.leaves.length != 1) return Report.init;
    auto l = p.leaves[0];
    if (l.k < 2 || l.ws.length != l.k || !l.label.length || l.results.length != 1) return Report.init;

    // Line.of requires affine subexpressions even when a nonlinear term
    // would cancel in the final polynomial.
    bool linear(Data x) {
        switch (x.head) {
            case ".atom": return x.index < l.k;
            case ".zero", ".one", ".nat", ".int", ".rat": return true;
            case ".neg": return linear(x.args[0]);
            case ".add", ".sub": return linear(x.args[0]) && linear(x.args[1]);
            case ".inv", ".pow": return x.args[0].closed && linear(x.args[0]);
            case ".div": return x.args[1].closed && linear(x.args[0]) && linear(x.args[1]);
            case ".mul": return (x.args[0].closed || x.args[1].closed) && linear(x.args[0]) && linear(x.args[1]);
            default: return false;
        }
    }
    auto t = l.results[0], poly = l.numbers[0];
    if (!linear(t) || !poly.known) return Report.init;
    auto slopes = new Q[l.k];
    Q shift;
    foreach (part; poly.parts) {
        if (!part.monomial.length) { shift = part.factor; continue; }
        auto m = part.monomial[0];
        if (part.monomial.length != 1 || m.exponent != 1 || m.variable%2 || m.variable/2 >= l.k)
            return Report.init;
        slopes[m.variable/2] = part.factor;
    }

    UniformTree tree;
    string[] steps;
    // Inspect the actual program constructors too. One surviving leaf
    // alone does not rule out a choice with a rejected branch.
    auto spine = Data.read(p.term);
    foreach (i, f; l.ws) {
        if (spine.head != ".draw" || spine.args.length != 2) return Report.init;
        spine = spine.args[1];
        auto w = f.data;
        if (w.head != ".mask" || w.args[0].head != ".and" || w.args[1].head != ".term") return Report.init;
        auto a = w.args[0].args[0], b = w.args[0].args[1];
        if (a.head != ".le" || a.args[1] != Data.atom(0) || b.head != ".le" || b.args[0] != Data.atom(0))
            return Report.init;
        auto lo = a.args[0], hi = b.args[1], height = w.args[1].args[0];
        Q u, v, h;
        if (!lo.closed || !hi.closed || !height.closed || !linear(lo) || !linear(hi) || !linear(height) ||
            !constant(lo.polynomial,u) ||
            !constant(hi.polynomial,v) || !constant(height.polynomial,h) || v <= u || h*(v-u) != one)
            return Report.init;
        steps ~= "(.bind (.draw (" ~ lo.toString ~ ", " ~ hi.toString ~ ")) ";
        auto c = slopes[l.k-i-1];
        if (c.zero) continue;
        auto box = c > Q(0) ? Interval(c*u+shift,c*v+shift) : Interval(c*v+shift,c*u+shift);
        tree.boxes ~= box;
        tree.args ~= "(" ~ box.lo.toString ~ "," ~ box.hi.toString ~ ")";
        shift = Q(0);
    }
    if (spine.head != ".point" || tree.boxes.length < 2) return Report.init;
    import std.array : replicate;
    auto data = steps.join("") ~ "(.point " ~ t.toString ~ ")" ~ ")".replicate(steps.length);
    Definitions definitions;
    auto program = definitions.add("program",ns ~ "Program",p.term);
    auto draws = definitions.add("draws",splineNames ~ "Draws",data);
    auto terms = new ObservedTerms;
    terms.definitions = definitions.code;
    terms.claim = ns ~ "Reads (" ~ ns ~ "flagged " ~ ns ~ "number) @answer@ " ~ program ~ " []";
    terms.evaluation = "(fun t F hF ht =>\n    " ~ p.proof ~ ")";
    auto spline = finishSpline(tree,draws,terms,true,false,"@axis@");
    auto link = " " ~ draws ~ " (evaluated γ ξ ρ) rfl ";
    terms.mean = normalize ? "(" ~ ns ~ "spline_mean" ~ link ~ terms.mean ~ ")" :
        "(" ~ ns ~ "spline_moment" ~ link ~ terms.mean ~ " " ~ terms.law ~ " " ~ terms.unit ~ ")";
    // The raw proof establishes unit mass after projecting successes.
    // The generic mean conversion expects an unmarked law of mass one.
    if (!normalize) terms.unit = null;
    terms.law = "(" ~ ns ~ "spline_raw" ~ link ~ terms.law ~ ")";
    auto report = Report(spline.law,"MarkedBoundedEq",null,null,true);
    report.terms = terms;
    return report;
}

/// The report on such a program whose results are numbers, or successes that
/// are marked.
package Report cylinderReport(Arena a, FunctionResult result, bool markers, bool normalize) {
    auto b = result.bindings;
    if (b is null || !b.integrateContinuous() || outcomeType(result,markers) != b.scalarType(Sort.real_)) return Report.init;
    auto r = Reading(a,b);
    auto p = r.program(result.reduction.output.id,markers);
    if (!p.known || !p.leaves.length) return Report.init;

    if (markers) {
        auto spline = uniformImage(p,normalize);
        if (spline.available) return spline;
    }
    // The kinds of the results: numbers with a density, points, and failures.
    Slot[] slots;
    size_t[] moving, failing;
    static struct Point { Q at; size_t[] slots; Q mass; }
    Point[] points;
    foreach (l; p.leaves) {
        Slot x;
        bool moves;
        Q c;
        if (!Slot.of(l,x,moves,c)) return Report.init;
        auto i = slots.length;
        slots ~= x;
        if (moves) moving ~= i;
        else if (markers && !l.label.length) failing ~= i;
        else {
            size_t j;
            while (j < points.length && points[j].at < c) ++j;
            if (j == points.length || points[j].at != c) points = points[0 .. j] ~ Point(c) ~ points[j .. $];
            points[j].slots ~= i;
        }
    }
    Tree[] trees = new Tree[slots.length];
    bool measured(size_t[] all, out Q mass) {
        foreach (i; all) {
            Q q;
            if (!slots[i].search.tree(slots[i].leaf.k,Cell.init,null,trees[i]) ||
                !constant(worth(trees[i],slots[i].search.ws,slots[i].leaf.k,Cell.init),q)) return false;
            mass = mass+q;
        }
        return true;
    }
    Part[] parts;
    if (moving.length) {
        Slot[] xs;
        foreach (i; moving) xs ~= slots[i];
        if (!density(xs,parts)) return Report.init;
    }
    Q mass, failure, moment;
    foreach (ref x; points) {
        if (!measured(x.slots,x.mass)) return Report.init;
        mass = mass+x.mass;
        moment = moment+x.mass*x.at;
    }
    if (!measured(failing,failure)) return Report.init;
    foreach (x; parts) if (x.value.parts.length) {
        mass = mass+integral(x.value,x.lo,x.hi);
        moment = moment+integral(x.value.times(variable(0)),x.lo,x.hi);
    }
    auto evidence = mass+failure;
    if (evidence.words > 128 || moment.words > 128 || normalize && (mass <= Q(0) || failure < Q(0))) return Report.init;
    auto factor = normalize ? evidence.inverse : one;

    // The density that is shown, whose parts are left-closed.
    string pdf, expression, piece;
    Tree whole = Tree(Tree.Kind.stop);
    {
        static struct Shown { Q lo, hi; Polynomial value; }
        Shown[] all;
        foreach (x; parts) if (x.value.parts.length) {
            auto v = x.value.scaled(factor);
            if (all.length && all[$-1].hi == x.lo && all[$-1].value.key == v.key) all[$-1].hi = x.hi;
            else all ~= Shown(x.lo,x.hi,v);
        }
        auto name = RealTerms.init;
        auto x = name.atom("x","x",null);
        Q[] ends;
        foreach (y; all) foreach (q; [y.lo,y.hi]) if (!q.zero && (!ends.length || ends[$-1] != q)) ends ~= q;
        foreach (i, y; all) {
            bool closed = i+1 == all.length || all[i+1].lo != y.hi;
            RealForm f;
            string formula;
            if (!shown(y.value,y.lo,y.hi,ends,x,f,formula)) return Report.init;
            expression ~= (i ? " + " : "") ~ "(if " ~ y.lo.toString ~ " ≤ x ∧ x " ~ (closed ? "≤ " : "< ") ~ y.hi.toString ~ " then (" ~ f.expression ~ " : ℝ) else 0)";
            auto part = "(.mask (.and (.le " ~ rationalForm(y.lo).term ~ " (.atom 0)) (" ~ (closed ? ".le" : ".lt") ~ " (.atom 0) " ~ rationalForm(y.hi).term ~
                ")) (.term " ~ f.term ~ "))";
            piece = i ? "(.add " ~ piece ~ " " ~ part ~ ")" : part;
            auto one_ = formula == "1";
            pdf ~= (i ? "+" : "") ~ "[" ~ y.lo.toString ~ "≤@axis@∧@axis@" ~ (closed ? "≤" : "<") ~ y.hi.toString ~ "]" ~ (one_ ? "" : "·" ~ grouped(formula));
        }
        if (all.length > 1 || all.length && !(all[0].value.key == Polynomial.number(one).key)) pdf = "(" ~ pdf ~ ")";
        // Its mass is found on these parts.
        foreach_reverse (i, y; all) {
            whole = Tree(Tree.Kind.next,Polynomial.number(y.hi),[Tree(Tree.Kind.here),whole]);
            if (i && all[i-1].hi != y.lo) whole = Tree(Tree.Kind.next,Polynomial.number(y.lo),[Tree(Tree.Kind.zero),whole]);
        }
        if (all.length) whole = Tree(Tree.Kind.start,Polynomial.number(all[0].lo),[whole]);
    }

    // The kinds, each with its cells, on which the integrals agree.
    string[] kinds, olds, atoms, masses;
    auto label = markers ? "[(false, 0)]" : "[]";
    if (moving.length) {
        foreach (i; moving) slots[i].kind = 0;
        if (pdf.length) olds ~= "(0, [.atom 0])";
        string grid;
        foreach_reverse (x; parts) {
            string[] ts;
            foreach (t; x.trees) ts ~= t.data;
            if (pdf.length) ts ~= ".here";
            auto cell = "(.cell [" ~ ts.join(", ") ~ "])";
            grid = x.above ? "(.last " ~ cell ~ ")" : "(.cut " ~ rationalForm(x.hi).term ~ " " ~ cell ~ "\n    " ~ grid ~ ")";
        }
        kinds ~= "⟨" ~ label ~ ", 1, [.atom 0], " ~ grid ~ "⟩";
    }
    string cell(size_t[] all, bool also) {
        string[] ts;
        foreach (i; all) {
            slots[i].kind = kinds.length;
            ts ~= trees[i].data;
        }
        if (also) ts ~= ".here";
        return "(.cell [" ~ ts.join(", ") ~ "])";
    }
    Points displayed;
    if (pdf.length) masses ~= whole.data;
    string literal;
    foreach (x; points) {
        auto q = factor*x.mass;
        auto at = rationalForm(x.at).term;
        auto grid = cell(x.slots,!q.zero);
        if (!q.zero) {
            olds ~= text("(",kinds.length,", [])");
            atoms ~= "(" ~ rationalForm(q).term ~ ", " ~ at ~ ")";
            masses ~= ".here";
            displayed.add("(" ~ x.at.toString ~ ")","(" ~ x.at.toString ~ ")",q);
        }
        kinds ~= "⟨" ~ label ~ ", 0, [" ~ at ~ "], " ~ grid ~ "⟩";
    }
    foreach_reverse (x; points) if (!x.mass.zero) {
        auto one_ = "(Distribution.Uniform.Partition.atom (" ~ (factor*x.mass).toString ~ ") (" ~ x.at.toString ~ "))";
        literal = literal.length ? "(.add " ~ one_ ~ " " ~ literal ~ ")" : one_;
    }
    if (markers) {
        olds ~= text("(",kinds.length,", [])");
        kinds ~= "⟨[], 0, [], " ~ cell(failing,true) ~ "⟩";
        masses ~= ".here";
    }

    auto error = factor*failure, mean = normalize ? moment/mass : moment;
    auto law = displayed.render("ℝ",factor*evidence,error,false);
    if (pdf.length) {
        literal = !atoms.length ? "Distribution.Convolution.law (fun x : ℝ => " ~ expression ~ ")" :
            "some (.add (.density (fun x : ℝ => some (" ~ expression ~ ")) some) " ~ literal ~ ")";
        law.display = pdf ~ "·λ[@axis@]";
        foreach (atom; law.atoms) law.display ~= "+" ~ atom ~ "[@axis@]";
        // A mixture with points admits neither a pure PMF nor a pure PDF.
        if (!atoms.length) law.density = pdf;
        law.factors = law.values = law.atoms = null;
    } else literal = literal.length ? "some " ~ literal : "some .zero";
    law.literal = literal;
    law.mass = evidence.toString;
    law.successMass = mass.toString;
    law.error = error.toString;
    law.score = "fun x => (x : ℝ)";
    law.mean = mean.toString;

    string[] news;
    foreach (ref x; slots) news ~= x.coordinates;
    Definitions definitions;
    auto program = definitions.add("program",ns ~ "Program",p.term);
    auto y = pdf.length ? "(some " ~ definitions.add("density","RealTerm.Piece",piece) ~ ")" : "none";
    auto plan = definitions.add("plan",ns ~ "Plan","⟨" ~ factor.toString ~ ",\n    [" ~ news.join(", ") ~ "],\n    [" ~ olds.join(", ") ~ "],\n    [" ~ kinds.join(",\n    ") ~ "]⟩");
    auto points_ = "[" ~ atoms.join(", ") ~ "]", fails = rationalForm(error).term;
    auto other = "(" ~ ns ~ (markers ? "shownFailing " ~ y ~ " " ~ points_ ~ " " ~ fails : "shown [] " ~ y ~ " " ~ points_) ~ ")";
    auto terms = new ObservedTerms;
    terms.definitions = definitions.code ~ "theorem balanced : " ~ plan ~ ".same " ~ program ~ " " ~ other ~ " = true := rfl\n";
    terms.claim = ns ~ "Reads (" ~ ns ~ (markers ? "flagged " ~ ns ~ "number" : "number") ~ ") @answer@ " ~ program ~ " []";
    terms.evaluation = "(fun t F hF ht =>\n    " ~ p.proof ~ ")";
    auto rule = "(" ~ ns ~ (markers ? "marked_" : "");
    auto ts = " [" ~ masses.join(", ") ~ "]";
    enum proved = " (evaluated γ ξ ρ) balanced";
    terms.law = rule ~ (normalize ? "report" : "raw") ~ (markers ? " " ~ fails : "") ~ proved ~ (normalize ? ts : "") ~ " rfl)";
    terms.mean = rule ~ (normalize ? "mean" : "moment") ~ proved ~ ts ~ " " ~ rationalForm(mean).term ~ " rfl)";
    auto report = Report(law,(markers ? "Marked" : "") ~ (normalize ? "BoundedNormalized" : "BoundedEq"),null,null,pdf.length != 0);
    report.terms = terms;
    if (!markers && !normalize && !pdf.length) {
        // Supply the ordinary outcome printer with exactly the atoms used
        // in the cylinder proof, preserving the scalar type of each point.
        import qsym.cutproof : FiniteImage;
        auto image = FiniteImage(a,b,false);
        foreach (x; points) if (!x.mass.zero)
            image.add(x.mass,b.scalar(b.empty(),a.real_(x.at)),null);
        report.probedTree = image.program(b.type(result.reduction.output));
    }
    return report;
}

/// A program of bounded draws whose results are finitely many points. Tests of
/// these do not tell it from the program that adds them one after the other.
package FiniteDraw cylinderFinite(Arena a, Bindings b, uint id, bool marks) {
    import qsym.cutproof : FiniteImage;
    auto type = b.typePool.view(b.type(b.at(id))).fields[0];
    if (marks) type = b.typePool.view(type).fields[0];
    auto r = Reading(a,b);
    OpenValue[string] values;
    auto p = r.finite(id,marks,values);
    if (!p.known || !values.length) return FiniteDraw.init;
    static struct Kind { string label; Q mass; string[] trees; }
    Kind[] kinds;
    foreach (l; p.leaves) if (!kinds.any!(k => k.label == l.label.join(", "))) kinds ~= Kind(l.label.join(", "));
    kinds.sort!((x,y) => y.label.length ? x.label.length && Reading.order(values[x.label],values[y.label]) < 0 : x.label.length != 0);
    string[] news, olds, entries;
    foreach (l; p.leaves) {
        Slot x;
        bool moves;
        Q at, mass;
        Tree t;
        if (!Slot.of(l,x,moves,at) || !x.search.tree(l.k,Cell.init,null,t) || !constant(worth(t,x.search.ws,l.k,Cell.init),mass)) return FiniteDraw.init;
        auto label = l.label.join(", ");
        while (kinds[x.kind].label != label) ++x.kind;
        kinds[x.kind].mass = kinds[x.kind].mass+mass;
        kinds[x.kind].trees ~= t.data;
        news ~= x.coordinates;
    }
    auto image = FiniteImage(a,b,marks);
    string[] cells;
    foreach (i, ref k; kinds) {
        if (k.mass < Q(0) || k.mass.words > 128) return FiniteDraw.init;
        if (!k.mass.zero) {
            image.add(k.mass,k.label.length ? r.literal(type,values[k.label]) : BoundTerm.init,null);
            olds ~= text("(",i,", [])");
            entries ~= "(" ~ rationalForm(k.mass).term ~ ", [" ~ k.label ~ "])";
            k.trees ~= ".here";
        }
        cells ~= "⟨[" ~ k.label ~ "], 0, [], .cell [" ~ k.trees.join(", ") ~ "]⟩";
    }
    uint digit;
    auto make = "(fun v => " ~ r.made(values.byValue.front,digit) ~ ")";
    return FiniteDraw(image.program(b.type(b.at(id))),"(" ~ ns ~ (marks ? "pruneMarks" : "prune") ~ " (d := (answer γ).evalDirect ξ ρ) " ~ make ~ "\n    (e := " ~ p.term ~
        ")\n    ⟨1, [" ~ news.join(", ") ~ "], [" ~ olds.join(", ") ~ "],\n    [" ~ cells.join(", ") ~ "]⟩\n    [" ~ entries.join(", ") ~ "]\n    (fun t F hF ht => " ~ p.proof ~
        ") rfl\n    " ~ image.proof ~ ")");
}

// An expression as a factor of a product.
package string grouped(string s) {
    uint open;
    foreach (i, c; s) {
        if (c == '(' || c == '[') ++open;
        else if (c == ')' || c == ']') --open;
        else if ((c == '+' || c == '-' || c == '/') && !open) return "(" ~ s ~ ")";
    }
    return s;
}

unittest {
    // A blocked arithmetic term may expose exactly the same comparison
    // even after the evaluator has received its proof. Neither outcome
    // should request a second split. Unrelated tests remain available.
    foreach (holds; [true,false]) {
        Reading reader;
        Data test, retry;
        enum data = "(.le (.add (.atom 0) .one) .zero)";
        assert(reader.open(data,test));
        reader.assume(test,holds,"h");
        assert(!reader.open("(.mask " ~ data ~ " (.term .one))",retry));
        assert(!retry.known);
        assert(reader.open("(.lt (.atom 1) .zero)",retry));
    }
}

@system unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report law(string term, bool markers = false, bool normalize = true) {
        FunctionSyntax syntax;
        return cylinderReport(a,syntax.run(a,term),markers,normalize);
    }
    string draw(string x, string body, string weight = "[0≤t∧t≤1]") { return "bindD(weightD(λ(t:ℝ)." ~ weight ~ ",lebesgueD()),λ(" ~ x ~ ":ℝ)." ~ body ~ ")"; }
    string two(string body, string second = "[0≤t∧t≤1]") { return draw("x",draw("y",body,second)); }
    void check(string term, string shown, string mean, bool markers = false, bool normalize = true, string error = "0", string file = __FILE__, size_t line = __LINE__) {
        import core.exception : AssertError;
        auto r = law(term,markers,normalize);
        if (r.law.display != shown || r.law.mean != mean || r.law.error != error)
            throw new AssertError(r.law.display ~ " with mean " ~ r.law.mean ~ " and error " ~ r.law.error,file,line);
    }
    // Sums, orders and distances.
    check(two("δ(x+y)"),"([0≤@axis@∧@axis@<1]·@axis@+[1≤@axis@∧@axis@≤2]·(-@axis@+2))·λ[@axis@]","1");
    check(two("if x<y then δ(y) else δ(x)"),"([0≤@axis@∧@axis@≤1]·2·@axis@)·λ[@axis@]","2/3");
    check(two("δ(abs(x-y))"),"([0≤@axis@∧@axis@≤1]·(-2·@axis@+2))·λ[@axis@]","1/3");
    check(two("δ(max(x,y))"),"([0≤@axis@∧@axis@≤1]·2·@axis@)·λ[@axis@]","2/3");
    check(two("δ(min(x,y))"),"([0≤@axis@∧@axis@≤1]·(-2·@axis@+2))·λ[@axis@]","1/3");
    check(draw("z",two("δ(x+y-2*z)")),"([-2≤@axis@∧@axis@<-1]·(1/4·(@axis@+2)^2)+[-1≤@axis@∧@axis@<1]·(-1/4·@axis@^2+1/2)+[1≤@axis@∧@axis@≤2]·(1/4·(-@axis@+2)^2))·λ[@axis@]","0");
    // Draws that others bound, and weights of a higher degree.
    check(two("δ(y)","[0≤t∧t≤x]"),"([0≤@axis@∧@axis@≤1]·(-2·@axis@+2))·λ[@axis@]","1/3");
    check(two("δ(x)","[x≤t∧t≤1]*t",),"([0≤@axis@∧@axis@≤1]·(-3/2·@axis@^2+3/2))·λ[@axis@]","3/8");
    check(draw("x","δ(x)","[abs(t)≤1]*abs(t)"),"([-1≤@axis@∧@axis@<0]·(-@axis@)+[0≤@axis@∧@axis@≤1]·@axis@)·λ[@axis@]","0");
    // Branches with points beside a density. A law in front of a draw is read, too.
    check(two("if y<1/2 then δ(x+1) else δ((3:ℝ))"),"([1≤@axis@∧@axis@≤2]·(1/2))·λ[@axis@]+1/2·δ(3)[@axis@]","9/4");
    check(draw("x","bindD(" ~ draw("y","δ(x+y)") ~ ",λ(z:ℝ).if z<1 then δ(z) else zeroD(ℝ))"),"([0≤@axis@∧@axis@≤1]·2·@axis@)·λ[@axis@]","2/3");
    check(draw("x","bindD(δ(x<1/2),λ(b:𝔹).if b then δ(x) else δ(1-x))"),"([0≤@axis@∧@axis@≤1/2]·2)·λ[@axis@]","1/4");
    // Failures and the raw law.
    check(two("if x+y<1/2 then δ(zeroD(ℝ)) else δ(δ(x-y))"),"([-1≤@axis@∧@axis@<-1/2]·(@axis@+1)+[-1/2≤@axis@∧@axis@<0]·(@axis@·(1/2)+3/4)+[0≤@axis@∧@axis@<1/2]·(-@axis@·(1/2)+3/4)+[1/2≤@axis@∧@axis@≤1]·(-@axis@+1))·λ[@axis@]","0",true,true,"1/8");
    check(two("scaleD([x<y],δ(x))"),"([0≤@axis@∧@axis@≤1]·(-@axis@+1))·λ[@axis@]","1/6",false,false);
    check(draw("x","if x<0 then δ(x) else zeroD(ℝ)"),"0","0",false,false);
    // The mass is not zero, the draws are bounded, and every result is affine and defined.
    assert(!law(draw("x","if x<0 then δ(x) else zeroD(ℝ)")).available);
    assert(!law(draw("x",draw("y","δ(x)","[0≤t]*[x≤1/2]"))).available);
    assert(!law(two("δ(x*y)")).available && !law(two("if x*y<1/2 then δ(x) else δ(y)")).available);
    assert(!law(two("if x<y then δ(x) else δ(1/y)")).available && !law(draw("x","δ(x)","[0≤t∧t≤1]*exp(t)")).available);

    // Truth values and numbers of exact sorts, which make a finite law.
    import qsym.zerodensity : nullPruning, zeroDensityCollected;
    void finite(string term, string shown, string mean, bool markers = false, string error = "0", string file = __FILE__, size_t line = __LINE__) {
        import core.exception : AssertError;
        FunctionSyntax syntax;
        BoundTerm kept;
        auto result = syntax.run(a,term);
        auto x = zeroDensityCollected(a,result,markers,true,kept);
        if (x.display != shown || x.mean != mean || x.error != error || !nullPruning(a,result,markers).length)
            throw new AssertError(x.display ~ " with mean " ~ x.mean ~ " and error " ~ x.error,file,line);
    }
    finite(two("δ(x+y<1/2)"),"1/8·δ(true)+7/8·δ(false)","1/8");
    finite(two("δ((x<y,x+y<1))"),"1/4·δ(true,true)+1/4·δ(true,false)+1/4·δ(false,true)+1/4·δ(false,false)","(1/2,1/2)");
    finite(two("if x+y<1/3 then δ(zeroD(ℤ)) else δ(δ(([x<y]:ℤ)-3))"),"17/36·δ(-3)+17/36·δ(-2)","-5/2",true,"1/18");
}
