/// Certificates for integrals: trees that `Distribution.Cells.Tree.value` reads in
/// Lean. What Lean computes from the antiderivatives is computed here, too, so
/// that every step gets the facts that it needs.
module qsym.celltree;

import qsym.drawdata : Definitions;
import qsym.cellintegral : Tree;
import qsym.evidence : End, Range, Reasons, Stated, fn, nat, one, pow, zero;
import qsym.formalsum : Atom, Part, Power, Sum, Sums;
import qsym.ir : Rational;
import qsym.realdata : Bound, Data;
import std.algorithm : canFind;
import std.array : join;
import std.conv : text, to;

@safe:

private alias Q = Rational;

/* Expressions as Lean computes them, in `SlopeTerm.lean` and `LimitTerm.lean`. */

private bool still(Data t) { return t.reads((i) => i != 0); }
package Data up(Data t) { return t.put((i) => Data.atom(i+1)); }

private Data applied(string f, Data a) {
    if (a.head == ".zero") {
        if ([".log",".sqrt",".sin",".sinh",".tanh",".atan",".erf",".erfi",".abs"].canFind(f)) return zero;
        if ([".exp",".cos",".cosh",".erfc"].canFind(f)) return one;
    }
    if (a.head == ".one") {
        if (f == ".log") return zero;
        if (f == ".sqrt" || f == ".abs") return one;
    }
    return fn(f,a);
}
private Data raised(Data a, uint n) { return a.head == ".zero" && n || a.head == ".one" ? a : pow(a,n); }
/// With a value for the first variable.
private Data at(Data t, Data e) {
    Data x(size_t i) { return at(t.args[i],e); }
    switch (t.head) {
        case ".atom": return t.index ? Data.atom(t.index-1) : e;
        case ".neg": return x(0).negated;
        case ".inv": return Data.of(".inv",x(0));
        case ".add": return x(0).plus(x(1));
        case ".sub": return x(0).minus(x(1));
        case ".mul": return x(0).times(x(1));
        case ".div": return x(0).over(x(1));
        case ".pow": return raised(x(0),t.args[1].head.to!uint);
        case ".fn": return applied(t.args[0].head,x(1));
        default: return t;
    }
}

private Data slope(string f, Data a) {
    auto error = Data.of(".div",nat(2),fn(".sqrt",fn(".pi",zero)));
    switch (f) {
        case ".exp": return fn(".exp",a);
        case ".log": return Data.of(".inv",a);
        case ".sqrt": return Data.of(".inv",Data.of(".mul",nat(2),fn(".sqrt",a)));
        case ".sin": return fn(".cos",a);
        case ".cos": return Data.of(".neg",fn(".sin",a));
        case ".sinh": return fn(".cosh",a);
        case ".cosh": return fn(".sinh",a);
        case ".tanh": return Data.of(".sub",one,pow(fn(".tanh",a),2));
        case ".atan": return Data.of(".inv",Data.of(".add",one,pow(a,2)));
        case ".erf": return Data.of(".mul",error,fn(".exp",Data.of(".neg",pow(a,2))));
        case ".pi": return zero;
        default: assert(0,"no derivative of " ~ f);
    }
}
private Data diff(Data t) {
    Data x(size_t i) { return t.args[i]; }
    switch (t.head) {
        case ".atom": return t.index ? zero : one;
        case ".neg": return diff(x(0)).negated;
        case ".inv": return diff(x(0)).over(pow(x(0),2)).negated;
        case ".add": return diff(x(0)).plus(diff(x(1)));
        case ".sub": return diff(x(0)).minus(diff(x(1)));
        case ".mul": return diff(x(0)).times(x(1)).plus(x(0).times(diff(x(1))));
        case ".div": return diff(x(0)).over(x(1)).minus(x(0).times(diff(x(1))).over(pow(x(1),2)));
        case ".pow":
            auto n = x(1).head.to!uint;
            return nat(n).times(pow(x(0),n ? n-1 : 0)).times(diff(x(0)));
        case ".fn": return slope(x(0).head,x(1)).times(diff(x(1)));
        default: return zero;
    }
}
private bool pointed(string f) { return f == ".log" || f == ".sqrt" || f == ".abs"; }
private Data[] poles(Data t) {
    switch (t.head) {
        case ".neg", ".pow": return poles(t.args[0]);
        case ".inv": return t.args[0] ~ poles(t.args[0]);
        case ".add", ".sub", ".mul": return poles(t.args[0]) ~ poles(t.args[1]);
        case ".div": return t.args[1] ~ poles(t.args[0]) ~ poles(t.args[1]);
        case ".fn": return pointed(t.args[0].head) && !still(t.args[1]) ? t.args[1] ~ poles(t.args[1]) : poles(t.args[1]);
        default: return null;
    }
}
private Data[] breaks(Data t) {
    switch (t.head) {
        case ".neg", ".pow": return breaks(t.args[0]);
        case ".inv": return still(t.args[0]) ? null : t.args[0] ~ breaks(t.args[0]);
        case ".mul": if (t.args[1] == fn(".log",t.args[0])) return breaks(t.args[0]); goto case;
        case ".add", ".sub": return breaks(t.args[0]) ~ breaks(t.args[1]);
        case ".div": return still(t.args[1]) ? breaks(t.args[0]) : t.args[1] ~ breaks(t.args[0]) ~ breaks(t.args[1]);
        case ".fn": return still(t.args[1]) ? null : t.args[0].head == ".log" ? t.args[1] ~ breaks(t.args[1]) : breaks(t.args[1]);
        default: return null;
    }
}
private bool tempered(Data t) {
    if (still(t)) return true;
    switch (t.head) {
        case ".atom": return true;
        case ".neg", ".pow": return tempered(t.args[0]);
        case ".add", ".sub", ".mul": return tempered(t.args[0]) && tempered(t.args[1]);
        case ".div": return tempered(t.args[0]) && still(t.args[1]);
        case ".fn": return [".sin",".cos",".tanh",".atan",".erf",".erfc",".pi"].canFind(t.args[0].head);
        default: return false;
    }
}

/// The certificate for the integral of a function over its last variables.
package final class Writer {
    Sums a;
    Data w;
    size_t total;
    string failure;
    /// Long parts of trees have names.
    Definitions definitions;
    /// `Tree.live`: there has to be a cell where the function is evidently
    /// positive, which is not found yet.
    bool seeking;

    this(Sums a, Data w, size_t total, Definitions definitions) { this.a = a; this.w = w; this.total = total; this.definitions = definitions; }

    /// A tree with the value that it has in Lean.
    static struct Written {
        string tree;
        Data value;
    }

    private Data fail(string s) { if (!failure.length) failure = s; return zero; }

    /// What holds of a variable in a range.
    package Stated[] within(Range r, size_t depth) {
        Stated[] all;
        auto x = Data.atom(0);
        if (!r.lo.infinite) all ~= Stated(Bound.above,x.minus(up(a.data(r.lo.at,depth))));
        if (!r.hi.infinite) all ~= Stated(Bound.above,up(a.data(r.hi.at,depth)).minus(x));
        return all;
    }
    private Reasons inside(Reasons n, Tree.Cell c) {
        auto hs = within(c.range,n.depth);
        foreach (h; n.hs) hs ~= Stated(h.bound,up(h.t));
        return new Reasons(a,n.ranges ~ c.range,hs);
    }
    private void needed(Reasons n) { if (n.failure.length) fail(n.failure); }

    /* The function, where its conditions are decided. */

    // The choices for `Cond.tells`.
    private string[] decided(Reasons n, Data c, bool holds) {
        Data low(Data t) { return t.put((i) => Data.atom(i-(total-n.depth))); }
        switch (c.head) {
            case ".truth": return null;
            case ".le", ".lt":
                auto x = low(c.args[0]), y = low(c.args[1]);
                n.need((c.head == ".le") == holds ? Bound.least : Bound.above,holds ? y.minus(x) : x.minus(y));
                return null;
            case ".not": return decided(n,c.args[0],!holds);
            default:
                if ((c.head == ".and") == holds) return decided(n,c.args[0],holds) ~ decided(n,c.args[1],holds);
                foreach (i, x; c.args) if (truth(x,n.depth) == holds) return [i ? "false" : "true"] ~ decided(n,x,holds);
                fail("an open condition");
                return null;
        }
    }
    private int truth(Data c, size_t depth) {
        switch (c.head) {
            case ".truth": return c.args[0].head == "true";
            case ".le", ".lt":
                if (!c.reads((i) => total-1-i < depth)) return -1;
                auto s = a.minus(a.read(c.args[1],total),a.read(c.args[0],total));
                auto k = a.sign(s);
                return s.zero ? c.head == ".le" : k ? k > 0 : -1;
            case ".not": auto k = truth(c.args[0],depth); return k < 0 ? k : 1-k;
            default:
                auto decisive = c.head == ".or";
                bool open;
                foreach (x; c.args) { auto k = truth(x,depth); if (k == decisive) return decisive; if (k < 0) open = true; }
                return open ? -1 : !decisive;
        }
    }
    private bool dead(Data w, size_t depth) {
        switch (w.head) {
            case ".mask": return truth(w.args[0],depth) == 0 || dead(w.args[1],depth);
            case ".mul": return dead(w.args[0],depth) || dead(w.args[1],depth);
            case ".add": return dead(w.args[0],depth) && dead(w.args[1],depth);
            default: return w.args[0].head == ".zero";
        }
    }
    // No factor is zero, and all conditions hold.
    private bool alive(Data w, size_t depth) {
        switch (w.head) {
            case ".mask": return truth(w.args[0],depth) == 1 && alive(w.args[1],depth);
            case ".mul", ".add": return alive(w.args[0],depth) && alive(w.args[1],depth);
            default: return w.args[0].head != ".zero";
        }
    }
    /// The value where the facts hold, and the way to it for `Piece.along`. One reason for zero is enough.
    package Data along(Reasons n, Data w, out string way) {
        auto value = part(n,w,way);
        if (alive(w,n.depth)) way = ".all";
        return value;
    }
    private Data part(Reasons n, Data w, out string way) {
        string y, z;
        string choices(string[] c) { return "[" ~ c.join(", ") ~ "]"; }
        switch (w.head) {
            case ".mask":
                auto k = truth(w.args[0],n.depth);
                if (k == 0) { way = "(.fails " ~ choices(decided(n,w.args[0],false)) ~ ")"; return zero; }
                if (dead(w.args[1],n.depth)) {
                    part(n,w.args[1],y);
                    way = "(.inside " ~ y ~ ")";
                    return zero;
                }
                if (k < 0) return fail("an open condition");
                auto c = choices(decided(n,w.args[0],true));
                auto value = part(n,w.args[1],y);
                way = "(.holds " ~ c ~ " " ~ y ~ ")";
                return value;
            case ".mul":
                foreach (i, x; w.args) if (dead(x,n.depth)) {
                    part(n,x,y);
                    way = (i ? "(.second " : "(.first ") ~ y ~ ")";
                    return zero;
                }
                goto case;
            case ".add":
                auto a = part(n,w.args[0],y), b = part(n,w.args[1],z);
                way = "(.both " ~ y ~ " " ~ z ~ ")";
                return w.head == ".add" ? a.plus(b) : a.times(b);
            default:
                way = ".all";
                return w.args[0];
        }
    }

    /* The limits of an antiderivative. */

    private Data atEnd(Reasons n, Data f, End e) {
        if (e.infinite) return limit(n,f,e.value > 0);
        auto x = a.data(e.at,n.depth);
        foreach (b; breaks(f)) n.need(Bound.apart,at(b,x));
        return at(f,x);
    }
    // 1 or -1 for an expression that rises or falls like a line, or 0.
    private int steep(Reasons n, bool upwards, Data t) {
        int factor(Data k, Data x) {
            auto s = steep(n,upwards,x);
            if (!s) return 0;
            k = at(k,zero);
            auto sign = a.sign(a.read(k,n.depth));
            if (!sign) return 0;
            n.need(Bound.above,sign > 0 ? k : k.negated);
            return sign*s;
        }
        switch (t.head) {
            case ".atom": return t.index ? 0 : upwards ? 1 : -1;
            case ".neg": return -steep(n,upwards,t.args[0]);
            case ".add", ".sub":
                auto k = t.head == ".sub" ? -1 : 1;
                if (still(t.args[1])) return steep(n,upwards,t.args[0]);
                auto y = k*steep(n,upwards,t.args[1]);
                if (still(t.args[0])) return y;
                return steep(n,upwards,t.args[0]) == y ? y : 0;
            case ".mul": return still(t.args[0]) ? factor(t.args[0],t.args[1]) : still(t.args[1]) ? factor(t.args[1],t.args[0]) : 0;
            case ".div": return still(t.args[1]) ? factor(t.args[1],t.args[0]) : 0;
            case ".pow":
                auto k = t.args[1].head.to!uint, s = steep(n,upwards,t.args[0]);
                return !k || !s ? 0 : s > 0 || k%2 == 0 ? 1 : -1;
            default: return 0;
        }
    }
    private bool fades(Reasons n, bool upwards, Data t) {
        switch (t.head) {
            case ".neg": return fades(n,upwards,t.args[0]);
            case ".add", ".sub": return fades(n,upwards,t.args[0]) && fades(n,upwards,t.args[1]);
            case ".mul": return tempered(t.args[0]) && fades(n,upwards,t.args[1]) || tempered(t.args[1]) && fades(n,upwards,t.args[0]);
            case ".div": return still(t.args[1]) && fades(n,upwards,t.args[0]);
            case ".fn": return t.args[0].head == ".exp" && steep(n,upwards,t.args[1]) < 0;
            default: return false;
        }
    }
    private Data limit(Reasons n, Data t, bool upwards) {
        if (still(t)) return at(t,zero);
        if (fades(n,upwards,t)) return zero;
        Data x(size_t i) { return limit(n,t.args[i],upwards); }
        switch (t.head) {
            case ".neg": return x(0).negated;
            case ".add": return x(0).plus(x(1));
            case ".sub": return x(0).minus(x(1));
            case ".mul": return x(0).times(x(1));
            case ".div": if (still(t.args[1])) return x(0).over(at(t.args[1],zero)); if (steep(n,upwards,t.args[1])) { x(0); return zero; } break;
            case ".inv": if (steep(n,upwards,t.args[0])) return zero; break;
            case ".pow": return Data.of(".pow",x(0),t.args[1]);
            case ".fn":
                auto s = steep(n,upwards,t.args[1]);
                auto half = Data.of(".div",fn(".pi",zero),nat(2));
                switch (t.args[0].head) {
                    case ".exp": if (s < 0) return zero; break;
                    case ".erf", ".tanh": if (s) return s > 0 ? one : Data.of(".neg",one); break;
                    case ".atan": if (s) return s > 0 ? half : Data.of(".neg",half); break;
                    default: break;
                }
                break;
            default: break;
        }
        return fail("no limit of " ~ t.toString);
    }

    /* Trees. */

    // An antiderivative with a logarithm beside its argument, where this is zero at an end.
    private Data primitive(ref Tree.Cell c, size_t depth) {
        auto f = c.primitive;
        size_t[] logs;
        foreach (i, t; a.atoms) if (t.kind == Atom.Kind.function_ && t.name == ".log" && a.has(i,depth))
            foreach (e; [c.range.lo,c.range.hi]) if (!e.infinite && a.put(t.argument,depth,e.at).zero && !logs.canFind(i)) logs ~= i;
        auto all = zero;
        foreach (i; logs) {
            auto k = Sum.init, rest = Sum.init;
            foreach (p; f.parts) {
                Power[] others;
                int n;
                foreach (g; p.powers) if (g.atom == i) n = g.n; else others ~= g;
                if (n == 1) k = a.add(k,Sum([Part(others,p.factor,p.exponent)])); else rest = a.add(rest,Sum([p]));
            }
            if (k.zero) continue;
            auto w = a.atoms[i].argument;
            // The factor without the argument.
            Sum[] cs, ws;
            Sum q;
            if (!a.polynomial(k,depth,cs) || !a.polynomial(w,depth,ws) || ws.length != 2) return fail("a logarithm at an end");
            auto r = a.negated(a.over(ws[0],ws[1]));
            Sum carry;
            foreach_reverse (j; 1 .. cs.length) {
                carry = a.add(cs[j],a.mul(r,carry));
                q = a.add(q,a.mul(carry,a.pow(a.variable(depth),cast(int)j-1)));
            }
            auto y = a.data(w,depth+1);
            all = all.plus(a.data(a.over(q,ws[1]),depth+1).times(Data.of(".mul",y,fn(".log",y))));
            f = rest;
        }
        return all.plus(a.data(f,depth+1,true));
    }

    private string tree(string t) { return definitions.brief("tree","Distribution.Cells.Tree",t); }
    private Written written(Tree t, Reasons n) {
        string way;
        if (t.leaf) {
            auto value = along(n,w,way);
            if (seeking && value.head != ".zero" && n.tries(Bound.above,value)) seeking = false;
            return Written("(.leaf " ~ way ~ ")",value);
        }
        if (t.dead) { fail("nothing to integrate"); return Written(null,zero); }
        Data[] ends;
        foreach (i, c; t.cells) {
            ends ~= c.range.hi.infinite ? Data.init : a.data(c.range.hi.at,n.depth);
            if (i && !c.range.hi.infinite) n.need(Bound.above,ends[i].minus(ends[i-1]));
        }
        string[] parts;
        Data[] values;
        foreach (i, ref c; t.cells) {
            a.at = a.at[0 .. n.depth] ~ c.at;
            auto m = inside(n,c);
            scope(exit) needed(m);
            if (c.inner.dead) {
                if (along(m,w,way).head != ".zero") fail("a function that is not zero");
                parts ~= "(.void " ~ m.shown ~ " " ~ way ~ ")";
                values ~= zero;
                continue;
            }
            auto x = written(c.inner,m);
            auto f = primitive(c,n.depth);
            foreach (p; poles(f)) m.need(Bound.apart,p);
            auto names = m.same(diff(f),x.value);
            a.at = a.at[0 .. n.depth];
            auto lo = atEnd(n,f,c.range.lo), hi = atEnd(n,f,c.range.hi);
            values ~= hi.minus(lo);
            parts ~= tree("(.whole " ~ definitions.brief("notes","List RealTerm.Note",m.shown) ~ " " ~ definitions.brief("primitive","RealTerm.Term",f.toString) ~ " " ~
                definitions.brief("names","Option RealTerm.Names",names) ~ " " ~ x.tree ~ ")");
        }
        a.at = a.at[0 .. n.depth];
        auto r = Written(parts[$-1],values[$-1]);
        foreach_reverse (i; 0 .. parts.length-1) r = Written(tree("(.cut " ~ ends[i].toString ~ " " ~ parts[i] ~ " " ~ r.tree ~ ")"),values[i].plus(r.value));
        needed(n);
        return r;
    }

    private static Tree leaf() { auto t = new Tree; t.leaf = true; return t; }

    /// The tree at the sample values of the first variables. It can use the
    /// facts, and more notes are added to them.
    Written write(Tree t, Reasons n) {
        if (n.depth == total) t = leaf;
        if (!t.dead) return written(t,n);
        // The function is zero whatever the other variables are.
        string way;
        if (along(n,w,way).head != ".zero") fail("a function that is not zero");
        needed(n);
        return Written("(.void [] " ~ way ~ ")",zero);
    }
}
