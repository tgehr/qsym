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
import qsym.ir : Arena, Rational, Sort;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.partitionreport : FiniteDraw;
import qsym.realterm : Polynomial, RealForm, RealTerms, rationalForm;
import qsym.report : ObservedTerms, Report;
import qsym.types : TypeId, TypeKind;
import std.algorithm.searching : any, endsWith;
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

/// The data of `RealTerm` that the evaluation of a term returns, as a tree.
private struct Data {
    string head; // a constructor or a number
    Data[] args;

    static Data read(string s) {
        size_t i;
        return read(s,i);
    }
    private static Data read(string s, ref size_t i) {
        while (i < s.length && s[i] == ' ') ++i;
        if (i < s.length && s[i] == '(') {
            ++i;
            auto x = read(s,i);
            for (;;) {
                while (i < s.length && s[i] == ' ') ++i;
                if (i >= s.length || s[i] == ')') break;
                x.args ~= read(s,i);
            }
            ++i;
            return x;
        }
        auto from = i;
        while (i < s.length && s[i] != ' ' && s[i] != ')' && s[i] != '(') ++i;
        return Data(s[from .. i]);
    }
    /// With other numbers of the atoms. The last ones are not variables.
    Data renamed(size_t[] to) {
        Data x = Data(head);
        if (head == ".atom") {
            auto i = args[0].head.to!size_t;
            return i >= to.length || to[i] == size_t.max ? Data.init : Data(head,[Data(text(to[i]))]);
        }
        foreach (a; args) {
            auto y = a.renamed(to);
            if (!y.head.length) return y;
            x.args ~= y;
        }
        return x;
    }
    string toString() {
        if (!args.length) return head.length && (head[0] == '-' || slash) ? "(" ~ head ~ ")" : head;
        auto s = "(" ~ head;
        foreach (a; args) s ~= " " ~ a.toString;
        return s ~ ")";
    }
    private bool slash() {
        foreach (c; head) if (c == '/') return true;
        return false;
    }

    Polynomial polynomial() {
        switch (head) {
            case ".zero": return zero;
            case ".one": return Polynomial.number(one);
            case ".nat", ".int", ".rat": return Polynomial.number(Q(BigInt(numerator),BigInt(denominator)));
            case ".atom": return variable(args[0].head.to!size_t);
            case ".neg": return args[0].polynomial.scaled(Q(-1));
            case ".inv": return args[0].polynomial.inverse;
            case ".add": return args[0].polynomial.plus(args[1].polynomial);
            case ".sub": return minus(args[0].polynomial,args[1].polynomial);
            case ".mul": return args[0].polynomial.times(args[1].polynomial);
            case ".div": return args[0].polynomial.times(args[1].polynomial.inverse);
            case ".pow": return args[0].polynomial.power(args[1].head.to!uint);
            default: return Polynomial.init;
        }
    }
    import std.bigint : BigInt;
    private string numerator() {
        foreach (i, c; args[0].head) if (c == '/') return args[0].head[0 .. i];
        return args[0].head;
    }
    private string denominator() {
        foreach (i, c; args[0].head) if (c == '/') return args[0].head[i+1 .. $];
        return "1";
    }
    bool condition(out Cond c) {
        switch (head) {
            case ".truth":
                c = Cond(Cond.Kind.truth,args[0].head == "true");
                return true;
            case ".le", ".lt":
                c = Cond(Cond.Kind.compare,head == ".lt",minus(args[1].polynomial,args[0].polynomial));
                return c.gap.known;
            case ".not", ".and", ".or":
                c.kind = head == ".not" ? Cond.Kind.not : head == ".and" ? Cond.Kind.and : Cond.Kind.or;
                foreach (a; args) {
                    Cond x;
                    if (!a.condition(x)) return false;
                    c.parts ~= x;
                }
                return true;
            default: return false;
        }
    }
    bool piece(out Piece x) {
        switch (head) {
            case ".term":
                x.p = args[0].polynomial;
                return x.p.known;
            case ".mask":
                x.kind = Piece.Kind.mask;
                x.parts = [Piece.init];
                return args[0].condition(x.c) && args[1].piece(x.parts[0]);
            case ".add", ".mul":
                x.kind = head == ".add" ? Piece.Kind.add : Piece.Kind.mul;
                x.parts = [Piece.init,Piece.init];
                return args[0].piece(x.parts[0]) && args[1].piece(x.parts[1]);
            case ".pow":
                Piece y;
                if (!args[0].piece(y)) return false;
                x = Piece.number(one);
                foreach (_; 0 .. args[1].head.to!uint) x = Piece(Piece.Kind.mul,zero,Cond.init,[y,x]);
                return true;
            default: return false;
        }
    }
    /// The first comparison in it.
    bool comparison(out Data c) {
        if (head == ".le" || head == ".lt") { c = this; return true; }
        foreach (a; args) if (a.comparison(c)) return true;
        return false;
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
    static struct Factor { size_t behind; Piece w; }
    size_t k;
    Factor[] ws;
    string[] label;
    Polynomial[] numbers;

    Leaf times(Piece w) { return Leaf(k,Factor(k,w) ~ ws,label,numbers); }
    Leaf drawn(Piece w) { return Leaf(k+1,Factor(k,w) ~ ws,label,numbers); }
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
private struct Next {
    Node delegate(OpenValue) @safe run;
    string delegate() @safe total;
}

package struct Reading {
    Arena a;
    Bindings b;
    OpenEvaluation e;
    string[] draws; // the names of the variables, the outermost first
    private uint budget = 2048;
    private enum limit = 64; // of results
    private static struct Case { Data condition; bool holds; string proof; }
    private Case[] cases;

    this(Arena a, Bindings b) {
        this.a = a;
        this.b = b;
        e = OpenEvaluation(a,b,new RealTerms,null);
        e.assumed = &assumed;
        e.signs = true;
    }
    private BoundNode node(uint id) { return b.node(b.at(id)); }
    private TypeKind kind(uint id) { return b.typePool.view(b.type(b.at(id))).kind; }

    /// The numbers of the atoms as variables, of which the innermost is the first.
    private size_t[] numbers() {
        auto to = new size_t[e.reals.atoms.length];
        to[] = size_t.max;
        foreach (i, ref x; e.reals.atoms) foreach (j, y; draws) if (x.expression == y) to[i] = draws.length-1-j;
        return to;
    }
    private string list() {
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
    // Both cases of a condition.
    private Node split(Data c, scope Node delegate(string) @safe yes, scope Node delegate(string) @safe no, string rule) {
        auto data = c.renamed(numbers);
        Cond x;
        if (!data.head.length || !data.condition(x)) return Node.init;
        auto h = text("h",cases.length), first = cases.length;
        assume(c,true,h);
        auto l = yes(h);
        cases = cases[0 .. first].dup;
        if (!l.known) return l;
        assume(c,false,h);
        auto r = no(h);
        cases = cases[0 .. first].dup;
        if (!r.known) return r;
        Node y;
        foreach (z; l.leaves) y.leaves ~= z.times(Piece.when(x));
        foreach (z; r.leaves) y.leaves ~= z.times(Piece.when(Cond(Cond.Kind.not,false,Polynomial.init,[x])));
        if (y.leaves.length > limit) return Node.init;
        y.term = "(.choose " ~ data.toString ~ " " ~ l.term ~ " " ~ r.term ~ ")";
        y.proof = "(" ~ ns ~ "Obs." ~ rule ~ " (fun " ~ h ~ " => " ~ l.proof ~ ") (fun " ~ h ~ " => " ~ r.proof ~ "))";
        return y;
    }
    // The cases of a value that depends on a condition.
    private Node either(Data c, scope Node delegate() @safe again) {
        return split(c,(h) => again(),(h) => again(),"split " ~ c.renamed(numbers).toString);
    }

    /* Values, as they are written out. */

    private static OpenValue law(string value, string proof, OpenValue[] parts) {
        OpenValue x;
        x.kind = OpenValue.Kind.law;
        x.value = value;
        x.proof = proof;
        x.parts = parts;
        return x;
    }
    // A term, or a condition on which something in it depends.
    private OpenValue term(uint id, ref Data c) {
        e.blocked = null;
        e.budget = 4096; // for every reading of its own
        auto x = e.term(id);
        if (!x.known && e.blocked.length) open(e.blocked,c);
        return x;
    }
    // The value of a term, or a condition that it depends on.
    private bool value(uint id, out OpenValue x, out Data c) {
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
                x = law("(Distribution.Presentation.dirac " ~ y.value ~ ")","(Known.dirac " ~ y.proof ~ ")",[y]);
                return true;
            case BoundOp.pair:
                OpenValue y, z;
                if (!both(n.a,n.b,y,z)) return false;
                if (c.head.length) return true;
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
                x = OpenValue.list(y ~ z.parts);
                x.proof = "(Known.cons " ~ y.proof ~ " " ~ z.proof ~ ")";
                return true;
            case BoundOp.conditional:
                auto p = term(n.a,c);
                if (p.kind != OpenValue.Kind.truth) return c.head.length != 0;
                if (!p.value.length) return open(p.data,c);
                if (!value(p.holds ? n.b : n.c,x,c)) return false;
                x.proof = "(Known.chosen_" ~ p.value ~ " _ " ~ p.proof ~ " " ~ x.proof ~ ")";
                return true;
            default: break;
        }
        x = term(id,c);
        with (OpenValue.Kind) final switch (x.kind) {
            case none, function_: return c.head.length != 0;
            case truth: return x.value.length || open(x.data,c);
            case pair, row, law: return true;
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
                if (!constant(x.form.poly,q) || !b.typePool.scalarSort(b.type(b.at(id)),s)) return false;
                auto y = OpenEvaluation.literal(q,s);
                y.proof = "(Known.exactly " ~ OpenEvaluation.castOf(s) ~ "_injective " ~ x.proof ~ " rfl " ~ e.reals.equal(x.form,y.form) ~ ")";
                x = y;
                return true;
        }
    }
    private static bool open(string data, out Data c) {
        auto all = Data.read(data);
        return all.comparison(c);
    }

    // A weight. Conditions that others depend on stand in front of its cases.
    private bool weight(uint id, out Piece w, out string data, out string proof) {
        Data c;
        auto x = term(id,c);
        if (c.head.length) {
            auto test = c.renamed(numbers);
            Cond k;
            if (!budget || !test.head.length || !test.condition(k)) return false;
            --budget;
            auto h = text("h",cases.length), first = cases.length;
            Piece[2] ws;
            string[2] terms, proofs;
            foreach (i; 0 .. 2) {
                assume(c,!i,h);
                bool found = weight(id,ws[i],terms[i],proofs[i]);
                cases = cases[0 .. first].dup;
                if (!found) return false;
            }
            w = Piece(Piece.Kind.add,zero,Cond.init,[Piece(Piece.Kind.mask,zero,k,[ws[0]]),Piece(Piece.Kind.mask,zero,Cond(Cond.Kind.not,false,Polynomial.init,[k]),[ws[1]])]);
            data = "(.add (.mask " ~ test.toString ~ " " ~ terms[0] ~ ") (.mask (.not " ~ test.toString ~ ") " ~ terms[1] ~ "))";
            proof = "(Known.either " ~ test.toString ~ " (fun " ~ h ~ " => " ~ proofs[0] ~ ") (fun " ~ h ~ " => " ~ proofs[1] ~ "))";
            return true;
        }
        if (x.kind != OpenValue.Kind.real_) return false;
        auto y = Data.read(x.piece).renamed(numbers);
        if (!y.head.length || !y.piece(w)) return false;
        data = y.toString;
        proof = x.proof;
        return true;
    }

    /* Laws. */

    // A real variable, in whose scope something is read.
    private Node scoped(scope Node delegate(string, OpenValue) @safe f) {
        auto x = text("x",draws.length), atoms = e.reals.atoms.length;
        auto value = e.realVariable(x);
        draws ~= x;
        auto y = f(x,value);
        draws.length--;
        e.reals.forget(atoms);
        return y;
    }

    // The Dirac measure at the value of a term.
    private Node point(uint id, Next next) {
        OpenValue x;
        Data c;
        if (!value(id,x,c)) return Node.init;
        if (c.head.length) return either(c,() => point(id,next));
        return rule("pass " ~ x.proof,next.run(x));
    }

    Node run(uint id, Next next) {
        if (!budget) return Node.init;
        --budget;
        auto n = node(id);
        switch (n.op) {
            case BoundOp.distributionDirac: return point(n.a,next);
            case BoundOp.variable:
                auto x = e.term(id);
                if (x.kind != OpenValue.Kind.law) return Node.init;
                return x.parts.length ? rule("point_at " ~ x.proof,next.run(x.parts[0])) : Node(".void","(" ~ ns ~ "Obs.empty_at " ~ x.proof ~ ")");
            case BoundOp.distributionZero: return Node(".void",ns ~ "Obs.void");
            case BoundOp.distributionAdd:
                auto x = run(n.a,next), y = x.known ? run(n.b,next) : x;
                if (!y.known || x.leaves.length+y.leaves.length > limit) return Node.init;
                return Node("(.add " ~ x.term ~ " " ~ y.term ~ ")","(" ~ ns ~ "Obs.add " ~ x.proof ~ " " ~ y.proof ~ ")",x.leaves ~ y.leaves);
            case BoundOp.distributionScale:
                Piece w;
                string data, proof;
                if (!weight(n.a,w,data,proof)) return Node.init;
                auto x = rule("scale " ~ proof,run(n.b,next));
                x.term = x.known ? "(.scale " ~ data ~ " " ~ x.term ~ ")" : null;
                foreach (ref l; x.leaves) l = l.times(w);
                return x;
            case BoundOp.distributionWeight:
                if (node(n.a).op != BoundOp.lambda) return Node.init;
                Piece w;
                string data, proof;
                bool weighed(OpenValue v) {
                    return within(environment(v),() { return Node(weight(node(n.a).a,w,data,proof) ? "-" : null); }).known;
                }
                if (node(n.b).op != BoundOp.distributionLebesgue) return rule("weight",run(n.b,after((OpenValue v) {
                    auto x = weighed(v) ? next.run(v) : Node.init;
                    if (!x.known) return x;
                    foreach (ref l; x.leaves) l = l.times(w);
                    return Node("(.scale " ~ data ~ " " ~ x.term ~ ")","(" ~ ns ~ "Obs.factor " ~ proof ~ " " ~ x.proof ~ ")",x.leaves);
                })));
                return scoped((string name, OpenValue v) => weighed(v) ? drawn(name,"draw",w,data,proof,next.run(v)) : Node.init);
            case BoundOp.distributionPushforwardOn:
                if (node(n.a).op != BoundOp.lambda || node(n.b).op != BoundOp.lambda) return Node.init;
                return onAxis(id,"real_push ",next,scoped((string name, OpenValue v) => within(environment(v),() {
                    Data unused;
                    auto p = term(node(n.a).a,unused);
                    if (p.kind != OpenValue.Kind.truth) return Node.init;
                    auto c = Data.read(p.data).renamed(numbers);
                    Cond x;
                    if (!c.head.length || !c.condition(x)) return Node.init;
                    auto y = point(node(n.b).a,next);
                    y = drawn(name,"push",Piece.when(x),c.toString,p.proof,y);
                    if (y.known) y.term = y.term.replace("(.draw " ~ c.toString,"(.draw (" ~ ns ~ "when " ~ c.toString ~ ")");
                    return y;
                })));
            case BoundOp.distributionBind:
                auto k = node(n.b);
                if (k.op != BoundOp.lambda) return Node.init;
                auto here = e.variables;
                return onAxis(id,"real ",next,rule("bind",run(n.a,after((OpenValue v) => within(here ~ OpenEvaluation.bound(v),() => run(k.a,next))))));
            case BoundOp.guard:
                Data c;
                auto p = term(n.a,c);
                if (c.head.length) return either(c,() => run(id,next));
                return p.holds ? rule("guard " ~ p.proof,run(n.b,next)) : Node.init;
            case BoundOp.conditional:
                Data c;
                auto p = term(n.a,c);
                if (c.head.length) return either(c,() => run(id,next));
                if (p.kind != OpenValue.Kind.truth) return Node.init;
                if (p.value.length) return rule((p.holds ? "yes " : "no ") ~ p.proof,run(p.holds ? n.b : n.c,next));
                return split(Data.read(p.data),(h) => run(n.b,next),(h) => run(n.c,next),"choose " ~ p.proof);
            default: return Node.init;
        }
    }
    // Laws of real numbers have their densities on the axis of the results.
    private Node onAxis(uint id, string name, Next next, Node x) {
        if (!x.known || b.typePool.view(b.type(b.at(id))).fields[0] != b.scalarType(Sort.real_)) return x;
        auto defined = next.total();
        return defined.length ? rule(name ~ defined,x) : Node.init;
    }
    private OpenValue[] environment(OpenValue v) { return e.variables ~ OpenEvaluation.bound(v); }
    private Node within(OpenValue[] variables, scope Node delegate() @safe f) {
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
            auto xs = list;
            return scoped((string name, OpenValue v) {
                auto y = run(v);
                if (y.known) y.proof = "(" ~ ns ~ "Obs.defined (e := " ~ y.term ~ ") (xs := " ~ xs ~ ") hF rfl (fun " ~ name ~ " => " ~ y.proof ~ "))";
                return y;
            }).proof;
        });
    }
    private static Node drawn(string name, string rule, Piece w, string data, string proof, Node x) {
        if (!x.known || !w.ended(false) || !w.ended(true)) return Node.init;
        foreach (ref l; x.leaves) l = l.drawn(w);
        return Node("(.draw " ~ data ~ " " ~ x.term ~ ")","(" ~ ns ~ "Obs." ~ rule ~ " (fun " ~ name ~ " => " ~ proof ~ ") (fun " ~ name ~ " => " ~ x.proof ~ "))",x.leaves);
    }
    private static Node rule(string name, Node x) {
        if (x.known) x.proof = "(" ~ ns ~ "Obs." ~ name ~ " " ~ x.proof ~ ")";
        return x;
    }

    /// The whole program, whose results are numbers, perhaps marked.
    Node program(uint id, bool marked) {
        return whole(id,marked,(OpenValue x, ref Leaf l, ref string[] rs) {
            if (x.kind != OpenValue.Kind.real_) return false;
            auto t = Data.read(x.form.term).renamed(numbers);
            if (!t.head.length) return false;
            l.numbers = [t.polynomial];
            rs = [t.toString];
            return true;
        },["(false, 0)"],() => "(fun y => ⟨_, ht [] (fun _ => y)⟩)");
    }
    /// The same for rows of numbers.
    Node rows(uint id, bool marked, size_t width) {
        return whole(id,marked,(OpenValue x, ref Leaf l, ref string[] rs) {
            if (x.kind != OpenValue.Kind.row || x.parts.length != width) return false;
            foreach (y; x.parts) {
                if (y.kind != OpenValue.Kind.real_) return false;
                auto t = Data.read(y.form.term).renamed(numbers);
                if (!t.head.length) return false;
                l.numbers ~= t.polynomial;
                rs ~= t.toString;
            }
            return true;
        },["(false, 0)"],() => string.init);
    }
    /// The same with results that consist of truth values and numbers of exact
    /// sorts. They are kept for their labels.
    Node finite(uint id, bool marked, ref OpenValue[string] values) {
        return whole(id,marked,(OpenValue x, ref Leaf l, ref string[] rs) {
            if (!digits(x,l.label)) return false;
            values[l.label.join(", ")] = x;
            return l.label.length != 0;
        },null,() => string.init);
    }
    private Node whole(uint id, bool marked, bool delegate(OpenValue, ref Leaf, ref string[]) @safe result, string[] success, string delegate() @safe total) {
        return run(id,Next((OpenValue x) {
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
    private static bool digits(OpenValue x, ref string[] label) {
        with (OpenValue.Kind) switch (x.kind) {
            case truth:
                label ~= "(" ~ x.value ~ ", 0)";
                return true;
            case exact:
                auto q = x.form.value;
                label ~= "(false, " ~ q.numerator.to!string ~ ")";
                if (rational(x)) label ~= "(false, " ~ q.denominator.to!string ~ ")";
                return true;
            case pair, row:
                foreach (y; x.parts) if (!digits(y,label)) return false;
                return true;
            default: return false;
        }
    }
    private static bool rational(OpenValue x) { return x.value.endsWith(" : ℚ)"); }
    /// In which order such values are listed: truth first, and then from below.
    static int order(OpenValue x, OpenValue y) {
        if (x.kind == OpenValue.Kind.truth) return y.holds-x.holds;
        if (x.kind == OpenValue.Kind.exact) return x.form.value < y.form.value ? -1 : y.form.value < x.form.value;
        foreach (i, z; x.parts) if (auto r = order(z,y.parts[i])) return r;
        return 0;
    }
    /// The value with a label `v`, which has the form of this one.
    static string made(OpenValue x, ref uint i) {
        string digit(string part) { return text("(v.getD ",i++," (false, 0))",part); }
        with (OpenValue.Kind) switch (x.kind) {
            case truth: return digit(".1");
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
    BoundTerm literal(TypeId t, OpenValue x) {
        import qsym.ir : Number;
        auto ctx = b.empty();
        auto v = b.typePool.view(t);
        Sort s;
        if (x.kind == OpenValue.Kind.truth) return b.scalar(ctx,a.boolean(x.holds));
        if (b.typePool.scalarSort(t,s)) return b.scalar(ctx,a.number(Number(x.form.value),s));
        BoundTerm[] fields;
        OpenValue[] parts;
        for (; x.kind == OpenValue.Kind.pair; x = x.parts[1]) parts ~= x.parts[0];
        parts ~= x.parts;
        foreach (i, y; parts) fields ~= literal(v.kind == TypeKind.vector ? v.fields[0] : v.fields[i],y);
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

/// The report on such a program whose results are numbers, or successes that
/// are marked.
package Report cylinderReport(Arena a, FunctionResult result, bool markers, bool normalize) {
    auto b = result.bindings;
    if (b is null || !b.integrateContinuous() || outcomeType(result,markers) != b.scalarType(Sort.real_)) return Report.init;
    auto r = Reading(a,b);
    auto p = r.program(result.reduction.output.id,markers);
    if (!p.known || !p.leaves.length) return Report.init;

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

    auto error = factor*failure, mean = mass.zero ? Q(0) : normalize ? moment/mass : moment;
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
    auto make = "(fun v => " ~ Reading.made(values.byValue.front,digit) ~ ")";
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
