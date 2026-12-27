/// Integrals of functions that are given piece by piece, one variable after the
/// other. The range of a variable is cut where a condition of the function or
/// the form of an inner integral changes. Every part has an antiderivative.
/// The parts around a sample point are found first, and the others from there.
module qsym.cellintegral;

import qsym.branches : Branches;
import qsym.definite : Definite;
import qsym.evidence : End, Range, denominators;
import qsym.formalsum : Atom, Part, Power, Sum, Sums;
import qsym.ir : Rational;
import qsym.primitive : Primitive;
import qsym.realdata : Data, isBessel;
import std.algorithm : any, canFind, countUntil;
import std.conv : text;
import std.math : abs, isNaN;

@safe:

private alias Q = Rational;

/// How an integral over some variables is found.
package final class Tree {
    bool leaf; // no variable is left
    bool dead; // the function is zero
    static struct Cell {
        Range range;
        real at;
        Sum primitive;
        /// Known integrals beside this, in a range that is infinite in one direction.
        Definite[] definite;
        Tree inner;
        private Sum[] needed; // positive in the whole range
    }
    Cell[] cells;
}

/* Parts of the ranges. */

/// What is found around a sample point: a tree for the integral, its value, and
/// sums that are positive there. The tree is right wherever they are.
package struct Found {
    Tree tree;
    Sum value;
    Sum[] signs;
    bool ok() const { return tree !is null; }
}

/// Ranges of a variable that is cut where a sign changes.
package abstract class Cutting {
    Sums a;
    private bool boundary; // a sign could not be told at the sample point
    /// What was not possible.
    string trouble;
    this(Sums a) { this.a = a; }

    private static struct Piece {
        Tree.Cell cell;
        Sum value;   // of the integral over the other variables
        Found[] found;
        Sum[] signs; // for the variables outside
        bool ok, dead;
    }
    /// What is found around a number for the variable `v`, for the present values of the ones before it.
    protected abstract Piece around(size_t v, real x);

    /* Signs. */

    // These have no value at zero, and are positive for positive numbers.
    private static bool special(string name) { return name == ".expint" || isBessel(name); }
    // The sums in it that are positive, or the other way around, where it is a
    // smooth function of the variable.
    private void singular(const Part[] parts, size_t v, ref Sum[] all) {
        void visit(size_t i, int n) {
            auto t = a.atoms[i];
            if (!a.has(i,v)) return;
            auto y = Sum([Part([Power(i,1)],Q(1))]);
            if (t.kind == Atom.Kind.variable) { if (n < 0) all ~= y; return; }
            if (t.kind == Atom.Kind.inverse || t.name == ".log" || t.name == ".sqrt" || special(t.name)) all ~= t.argument;
            else if (n < 0) all ~= y;
            singular(t.argument.parts,v,all);
        }
        foreach (ref p; parts) {
            foreach (f; p.powers) visit(f.atom,f.n);
            singular(p.exponent,v,all);
        }
    }
    // Polynomials whose signs decide the sign of the sum. All are positive at the sample point.
    private bool split(Sum s, ref Sum[] all) {
        Sum[] below;
        auto n = a.numerator(s,below);
        if (!n.known) return false;
        foreach (d; below ~ n) {
            Q q;
            if (d.number(q)) { if (q.zero) return false; continue; }
            // Parameters of the program have the same sign everywhere.
            if (a.parametric(d)) { if (!a.sign(d)) return false; continue; }
            if (d.parts.length == 1) {
                foreach (f; d.parts[0].powers) {
                    auto t = a.atoms[f.atom];
                    auto y = Sum([Part([Power(f.atom,1)],Q(1))]);
                    if (t.kind == Atom.Kind.function_) switch (t.name) {
                        case ".pi", ".sqrt", ".cosh": continue;
                        case ".log": y = a.minus(t.argument,a.number(1)); break;
                        case ".erf", ".erfi", ".atan", ".sinh", ".tanh": y = t.argument; break;
                        default:
                            if (!special(t.name)) break;
                            if (a.sign(t.argument) <= 0) return false;
                            y = t.argument;
                            break;
                    }
                    if (t.kind == Atom.Kind.variable) add(all,y);
                    else if (!split(y,all)) return false;
                }
                continue;
            }
            // Two values of an increasing function, or a sum of logarithms.
            Sum less;
            if (a.level(d,less)) { if (!split(less,all)) return false; continue; }
            // The sign of w·√r + u is that of w²·r - u², if w and u have different ones.
            Sum w, r, u;
            if (a.root(d,w,r,u)) {
                if (!split(w,all) || !split(u,all)) return false;
                if (a.sign(w) != a.sign(u) && !split(a.minus(a.mul(a.mul(w,w),r),a.mul(u,u)),all)) return false;
            } else if (!add(all,d)) return false;
        }
        return true;
    }
    private bool add(ref Sum[] all, Sum s) {
        auto k = a.sign(s);
        if (!k) { boundary = true; return false; }
        if (k < 0) s = a.negated(s);
        foreach (x; all) if (a.same(x,s)) return true;
        all ~= s;
        return true;
    }

    private bool roots(Sum[] c, ref End[] all, ref Sum[] signs) {
        void root(Sum s) { all ~= End(false,s,a.value(s)); }
        if (c.length == 2) { root(a.negated(a.over(c[0],c[1]))); return true; }
        if (c.length != 3) return false;
        auto d = a.minus(a.mul(c[1],c[1]),a.scale(a.mul(c[2],c[0]),Q(4)));
        auto k = a.sign(d);
        if (d.zero) { root(a.negated(a.over(c[1],a.scale(c[2],Q(2))))); return split(c[2],signs); }
        if (!split(d,signs) || !split(c[2],signs)) return false;
        if (k < 0) return true;
        a.signs = null;
        auto r = c[1].zero ? a.sqrt(a.negated(a.over(c[0],c[2]))) : a.over(a.sqrt(d),a.scale(c[2],Q(2)));
        auto m = a.negated(a.over(c[1],a.scale(c[2],Q(2))));
        foreach (s; a.signs) if (!split(s,signs)) return false;
        root(a.minus(m,r));
        root(a.add(m,r));
        return true;
    }

    // The same for an expression with functions that have an inverse.
    private bool roots(Sum s, size_t v, ref End[] all, ref Sum[] signs) {
        bool good = true;
        int sign(Sum x) {
            auto k = a.sign(x);
            if (!k) boundary = true;
            if (!k || !split(x,signs)) good = false;
            return k;
        }
        End[] ends;
        auto parts = new Branches(a,v,&sign);
        if (!parts.roots(s,ends) || !good) return false;
        all ~= ends;
        return true;
    }

    // The range around the sample point where these signs do not change.
    private void cut(ref Piece p, size_t v, Sum[] all) {
        auto x = p.cell.at;
        Sum[] ps;
        foreach (s; all) if (!split(s,ps)) { trouble = "the sign of " ~ (s.known ? a.data(s,v+1).toString : "something") ~ (boundary ? " at " ~ text(a.at) : ""); return; }
        // The nearest numbers where one of the signs changes.
        End[] ends;
        foreach (s; ps) {
            Sum[] c;
            if (!a.has(s,v)) { add(p.signs,s); continue; }
            if (!(a.polynomial(s,v,c) && roots(c,ends,p.signs)) && !roots(s,v,ends,p.signs)) { trouble = "the sign of " ~ a.data(s,v+1).toString; return; }
            p.cell.needed ~= s;
        }
        p.cell.range.lo.value = -real.infinity;
        foreach (e; ends) {
            if (isNaN(e.value) || abs(e.value-x) <= 1e-12L*(1+abs(x))) { boundary = true; return; }
            if (e.value < x && e.value > p.cell.range.lo.value) p.cell.range.lo = e;
            if (e.value > x && e.value < p.cell.range.hi.value) p.cell.range.hi = e;
        }
        p.ok = true;
    }
    // The signs are right on the whole range if they are at its ends.
    private bool bounded(ref Piece p, size_t v, Sum[] ps) {
        foreach (s; ps) {
            Sum[] c;
            if (!a.has(s,v)) continue;
            auto plain = a.polynomial(s,v,c);
            foreach (e; [p.cell.range.lo,p.cell.range.hi]) {
                if (plain && c.length == 2) {
                    auto y = e.infinite ? (e.value > 0 ? c[1] : a.negated(c[1])) : a.put(s,v,e.at);
                    if (!y.zero && !split(y,p.signs)) return false;
                } else {
                    End[] others;
                    Sum[] more;
                    if (!(plain && roots(c,others,more)) && !roots(s,v,others,more)) return false;
                    foreach (o; others) {
                        if (e.infinite) continue;
                        auto d = a.minus(o.at,e.at);
                        if (abs(o.value-e.value) > 1e-9L*(1+abs(e.value)) && !split(d,p.signs)) return false;
                    }
                }
            }
        }
        return true;
    }

    /* All of them. */

    // The ranges from the left to the right.
    private Piece[] ranges(size_t v) {
        Piece[] all;
        foreach (x; [0.36787944117L,-0.69314718056L,1.57721566490L,3.14159265359L,-2.71828182846L]) {
            auto p = around(v,x*(1+0.0917L*v)); // another number for every variable
            if (p.ok) { all = [p]; break; }
            if (!boundary) return null;
        }
        if (!all.length) return null;
        // The next one, on the other side of an end.
        bool beyond(real end, int side, out Piece p) {
            auto t = 1e-3L*(1+abs(end))*(1+0.37L*v);
            foreach (_; 0 .. 7) {
                p = around(v,end+side*t);
                auto near = side > 0 ? p.cell.range.lo.value <= end+1e-12L*(1+abs(end)) : p.cell.range.hi.value >= end-1e-12L*(1+abs(end));
                if (p.ok && near) return true;
                if (!p.ok && !boundary) return false;
                t *= 0.05L;
            }
            return false;
        }
        while (!all[$-1].cell.range.hi.infinite) {
            Piece p;
            if (all.length > 32 || !beyond(all[$-1].cell.range.hi.value,1,p)) return null;
            p.cell.range.lo = all[$-1].cell.range.hi;
            all ~= p;
        }
        while (!all[0].cell.range.lo.infinite) {
            Piece p;
            if (all.length > 32 || !beyond(all[0].cell.range.lo.value,-1,p)) return null;
            p.cell.range.hi = all[0].cell.range.lo;
            all = p ~ all;
        }
        foreach (ref p; all) {
            // The signs once more, for the ends that the range has now.
            Sum[] ps;
            a.at = a.at[0 .. v] ~ p.cell.at;
            foreach (s; p.cell.needed) if (!split(s,ps)) return null;
            if (!bounded(p,v,ps)) return null;
        }
        a.at = a.at[0 .. v];
        return all;
    }
}

/// The integral of a function over its last variables.
package final class Integral : Cutting {
    Data w;
    size_t total; // variables, with those that are fixed
    private uint fuel = 400;

    this(Sums a, Data w, size_t total) { super(a); this.w = w; this.total = total; }

    /* The function. */

    // Whether a condition holds: 1, 0, or -1 where this depends on other
    // variables than the first ones. What decides it is added to `why`.
    private int truth(Data c, size_t depth, ref Sum[] why) {
        switch (c.head) {
            case ".truth": return c.args[0].head == "true";
            case ".le", ".lt":
                if (!c.reads((i) => total-1-i < depth)) return -1;
                a.signs = null;
                auto s = a.minus(a.read(c.args[1],total),a.read(c.args[0],total));
                Q q;
                if (s.number(q)) return c.head == ".le" ? q >= Q(0) : q > Q(0);
                auto k = s.known ? a.sign(s) : 0;
                if (!k) { boundary = true; return -1; }
                why ~= a.signs ~ (k > 0 ? s : a.negated(s));
                // Something that cancels is not zero, either.
                Data[] below;
                denominators(c,below);
                foreach (d; below) {
                    auto y = a.read(d,total);
                    Q r;
                    if (!y.number(r)) why ~= a.sign(y) < 0 ? a.negated(y) : y;
                }
                return k > 0;
            case ".not":
                auto k = truth(c.args[0],depth,why);
                return k < 0 ? k : 1-k;
            default:
                // One part can decide a conjunction that does not hold.
                auto decisive = c.head == ".or";
                Sum[][2] parts;
                int[2] k;
                foreach (i; 0 .. 2) {
                    k[i] = truth(c.args[i],depth,parts[i]);
                    if (k[i] == decisive) { why ~= parts[i]; return decisive; }
                }
                if (k[0] < 0 || k[1] < 0) return -1;
                why ~= parts[0] ~ parts[1];
                return !decisive;
        }
    }
    private bool dead(Data w, size_t depth, ref Sum[] why) {
        Sum[] x, y;
        switch (w.head) {
            case ".mask":
                if (truth(w.args[0],depth,x) == 0) { why ~= x; return true; }
                if (!dead(w.args[1],depth,y)) return false;
                why ~= y;
                return true;
            case ".mul":
                foreach (f; w.args) { x = null; if (dead(f,depth,x)) { why ~= x; return true; } }
                return false;
            case ".add":
                if (!dead(w.args[0],depth,x) || !dead(w.args[1],depth,y)) return false;
                why ~= x ~ y;
                return true;
            default: return w.args[0].head == ".zero";
        }
    }
    private Sum value(Data w, ref Sum[] why) {
        switch (w.head) {
            case ".mask": return truth(w.args[0],total,why) == 1 ? value(w.args[1],why) : Sum.init;
            case ".mul": auto x = value(w.args[0],why); return x.zero ? x : a.mul(x,value(w.args[1],why));
            case ".add": auto x = value(w.args[0],why); return a.add(x,value(w.args[1],why));
            default:
                a.signs = null;
                auto x = a.read(w.args[0],total);
                why ~= a.signs;
                return x;
        }
    }

    /* One part of a range. */

    protected override Piece around(size_t v, real x) {
        a.at = a.at[0 .. v] ~ x;
        auto r = solve(v+1);
        a.at = a.at[0 .. v] ~ x;
        Piece p;
        if (!r.ok) return p;
        boundary = false;
        auto all = r.signs;
        p.value = r.value;
        p.cell.at = x;
        p.cell.inner = r.tree;
        if (!r.value.zero) {
            singular(r.value.parts,v,all);
            a.signs = null;
            auto way = new Primitive(a,v);
            way.partial = true;
            p.cell.primitive = way.of(r.value);
            all ~= a.signs;
            Remaining[] rest;
            if (p.cell.primitive.known) {
                rest = remaining(p.cell.primitive,way.left);
                singular(p.cell.primitive.parts,v,all);
            }
            if (rest.length) cut(p,v,all);
            if (!p.cell.primitive.known || rest.length && p.ok && !definite(p,v,rest)) {
                trouble = "no antiderivative of " ~ a.data(r.value,v+1).toString;
                p.ok = false;
            }
            if (rest.length || !p.cell.primitive.known) return p;
        }
        cut(p,v,all);
        return p;
    }

    // Functions without an antiderivative, with a factor that does not depend on the variable.
    private static struct Remaining { Sum factor, derivative; }
    // These parts of an antiderivative are taken out of it.
    private Remaining[] remaining(ref Sum f, Sum[] left) {
        Remaining[] all;
        auto rest = Sum.init;
        foreach (p; f.parts) {
            size_t i;
            auto n = p.powers.countUntil!(g => Sums.isUnknown(a.atoms[g.atom].name,i));
            if (n < 0) rest = a.add(rest,Sum([p]));
            else all ~= Remaining(Sum([Part(p.powers[0 .. n] ~ p.powers[n+1 .. $],p.factor,p.exponent)]),left[i]);
        }
        f = rest;
        return all;
    }
    // Whether the integrals of these are known, over a range that is infinite in one direction.
    private bool definite(ref Piece p, size_t v, Remaining[] rest) {
        auto r = &p.cell.range;
        if (r.lo.infinite && r.hi.infinite) {
            // One side of the middle of an exponential function.
            Sum[] c;
            if (!a.polynomial(Sum(rest[0].derivative.parts[0].exponent),v,c) || c.length != 3) return false;
            auto m = a.negated(a.over(c[1],a.scale(c[2],Q(2))));
            auto e = End(false,m,a.value(m));
            if (abs(e.value-a.at[v]) <= 1e-12L*(1+abs(e.value))) { boundary = true; return false; }
            if (e.value < a.at[v]) r.lo = e; else r.hi = e;
        }
        if (r.lo.infinite == r.hi.infinite) return false;
        // As functions of the distance from the end.
        auto at = a.at, x = a.variable(v), e = r.lo.infinite ? r.hi : r.lo;
        a.at = at[0 .. v] ~ abs(at[v]-e.value);
        scope(exit) a.at = at;
        foreach (s; rest) {
            auto ds = Definite.of(a,a.put(s.derivative,v,r.lo.infinite ? a.minus(e.at,x) : a.add(e.at,x)),v);
            if (!ds.length || a.has(s.factor,v)) return false;
            foreach (ref d; ds) {
                d.c = a.mul(s.factor,d.c);
                foreach (y; d.positive) if (!split(y,p.signs)) return false;
            }
            p.cell.definite ~= ds;
        }
        return true;
    }

    // The sign of an expression that grows beyond all bounds at an end, or zero. This one is for a number in the range.
    private int bursts(Sum s, size_t v, End e, real x) {
        // All parts have the same denominator.
        Data denominator;
        auto above = Sum.init;
        foreach (p; s.parts) {
            auto t = a.data(Sum([Part(p.powers,Q(1),p.exponent)]),v+1);
            if (t.head != ".div" || denominator.known && t.args[1] != denominator) return 0;
            denominator = t.args[1];
            above = a.add(above,a.scale(a.read(t.args[0],v+1),p.factor));
        }
        if (!denominator.known) return 0;
        above = a.put(above,v,e.at);
        auto below = a.read(denominator,v+1);
        if (!a.put(below,v,e.at).zero || !above.known) return 0;
        auto side = a.sign(above), old = a.at;
        Q q;
        if (side && !above.number(q)) a.signs ~= side > 0 ? above : a.negated(above);
        a.at = old[0 .. v] ~ x;
        side *= a.sign(below);
        a.at = old;
        return side;
    }
    // There is a limit if this is positive, which can be a condition on parameters.
    private bool falls(Sum s) {
        if (a.sign(s) > 0) { a.signs ~= s; return true; }
        if (a.parametric(s)) a.open ~= s;
        return false;
    }
    // 1 or -1 for an expression that grows or falls beyond all bounds at
    // infinity, as all of its parts do, or 0. There can be roots in it.
    private int grows(Sum s, size_t v, End e) {
        int all;
        foreach (p; s.parts) {
            if (!a.has(Sum([p]),v)) continue;
            if (a.has(p.exponent,v)) return 0;
            auto side = 1;
            auto rest = Sum([Part(null,p.factor,p.exponent)]);
            foreach (g; p.powers) {
                auto t = a.atoms[g.atom];
                if (!a.has(g.atom,v)) { rest = a.mul(rest,Sum([Part([g],Q(1))])); continue; }
                auto way = t.kind == Atom.Kind.variable ? (e.value > 0 ? 1 : -1) : t.kind == Atom.Kind.function_ && t.name == ".sqrt" && grows(t.argument,v,e) > 0 ? 1 : 0;
                if (!way || g.n < 0) return 0;
                if (way < 0 && g.n%2) side = -side;
            }
            auto sign = a.sign(rest);
            Q number;
            if (sign && !rest.number(number)) a.signs ~= sign > 0 ? rest : a.negated(rest);
            side *= sign;
            if (!side || all && side != all) return 0;
            all = side;
        }
        return all;
    }
    // The limit of an antiderivative at an end.
    private Sum limit(Sum f, size_t v, End e, real inside) {
        // Powers with any exponents.
        Sums.Tail[] ts;
        Sum ordinary;
        if (a.tails(f,v,ts,ordinary) && ts.length) {
            foreach (t; ts) {
                if (!e.infinite && !a.put(t.w,v,e.at).zero) { ordinary = a.add(ordinary,a.whole(t)); continue; }
                if (!falls(e.infinite ? a.negated(t.e) : t.e)) return Sum.none;
            }
            f = ordinary;
        }
        if (e.infinite) {
            auto all = Sum.init;
            foreach (p; f.parts) {
                auto s = Sum([p]);
                if (!a.has(s,v)) { all = a.add(all,s); continue; }
                Sum[] c;
                if (a.has(p.exponent,v)) {
                    if (!a.polynomial(Sum(p.exponent),v,c)) {
                        // Beside a power of the variable this is not enough.
                        if (p.powers.any!(g => a.has(g.atom,v)) || grows(Sum(p.exponent),v,e) >= 0) return Sum.none;
                        continue;
                    }
                    auto top = c.length%2 ? c[$-1] : a.scale(c[$-1],Q(e.value > 0 ? 1 : -1));
                    if (!falls(a.negated(top))) return Sum.none;
                    continue;
                }
                auto rest = Sum([Part(null,p.factor,p.exponent)]);
                foreach (g; p.powers) {
                    auto t = a.atoms[g.atom];
                    if (!a.has(g.atom,v)) { rest = a.mul(rest,Sum([Part([g],Q(1))])); continue; }
                    auto sigmoid = t.kind == Atom.Kind.function_ && (t.name == ".erf" || t.name == ".atan" || t.name == ".tanh");
                    if (sigmoid && g.n > 0) {
                        int k;
                        if (a.polynomial(t.argument,v,c) && c.length == 2) {
                            k = a.sign(c[1]);
                            a.signs ~= k > 0 ? c[1] : a.negated(c[1]);
                            if (e.value < 0) k = -k;
                        } else if ((k = grows(t.argument,v,e)) == 0) return Sum.none;
                        if (k < 0 && g.n%2) rest = a.negated(rest);
                        if (t.name == ".atan") rest = a.mul(rest,a.pow(a.scale(a.pi,Q(1)/Q(2)),g.n));
                    } else if (t.name == ".expint" && a.polynomial(t.argument,v,c) && g.n > 0) {
                        auto top = c.length%2 ? c[$-1] : a.scale(c[$-1],Q(e.value > 0 ? 1 : -1));
                        if (a.sign(top) <= 0) return Sum.none;
                        a.signs ~= top;
                        rest = Sum.init;
                    } else if (t.kind == Atom.Kind.variable ? g.n < 0 : t.kind == Atom.Kind.inverse && g.n > 0) rest = Sum.init;
                    else return Sum.none;
                }
                all = a.add(all,rest);
            }
            return all;
        }
        // A logarithm of what is zero there is beside a factor that is zero, too.
        auto left = f;
        foreach (i, t; a.atoms) {
            if (t.kind != Atom.Kind.function_ || t.name != ".log" || !a.has(i,v) || !occurs(left,i)) continue;
            if (!a.put(t.argument,v,e.at).zero) continue;
            auto k = Sum.init, rest = Sum.init;
            foreach (p; left.parts) {
                Power[] others;
                int n;
                foreach (g; p.powers) if (g.atom == i) n = g.n; else others ~= g;
                if (n > 1) return Sum.none;
                if (n) k = a.add(k,Sum([Part(others,p.factor,p.exponent)])); else rest = a.add(rest,Sum([p]));
            }
            if (!a.put(k,v,e.at).zero) return Sum.none;
            left = rest;
        }
        foreach (i, t; a.atoms) {
            if (t.kind != Atom.Kind.function_ || ![".atan",".erf",".expint",".tanh"].canFind(t.name) || !a.has(i,v) || !occurs(left,i)) continue;
            auto k = bursts(t.argument,v,e,inside);
            if (!k) continue;
            if (t.name == ".expint" && k < 0) return Sum.none;
            auto c = t.name == ".atan" ? a.scale(a.pi,Q(k)/Q(2)) : a.number(t.name == ".expint" ? 0 : k), rest = Sum.init;
            foreach (p; left.parts) {
                Power[] others;
                int n;
                foreach (g; p.powers) if (g.atom == i) n = g.n; else others ~= g;
                if (n < 0) return Sum.none;
                rest = a.add(rest,a.mul(Sum([Part(others,p.factor,p.exponent)]),a.pow(c,n)));
            }
            left = rest;
        }
        // An exponential function of a number that falls beyond all bounds.
        auto rest = Sum.init;
        foreach (p; left.parts) {
            if (a.has(p.exponent,v) && bursts(Sum(p.exponent),v,e,inside) < 0) {
                if (!a.put(Sum([Part(p.powers,p.factor)]),v,e.at).known) return Sum.none;
            } else rest = a.add(rest,Sum([p]));
        }
        return a.put(rest,v,e.at);
    }
    private bool occurs(Sum s, size_t atom) {
        foreach (p; s.parts) foreach (g; p.powers) if (g.atom == atom) return true;
        return false;
    }

    /// Around the values of the first variables that the sums have.
    Found solve(size_t depth) {
        Found none, r;
        if (!fuel) return none;
        --fuel;
        boundary = false;
        a.at = a.at[0 .. depth];
        Sum[] why;
        if (dead(w,depth,why)) {
            r.tree = new Tree;
            r.tree.dead = true;
            r.signs = why;
            return r;
        }
        if (boundary) return none;
        if (depth == total) {
            r.value = value(w,why);
            if (boundary || !r.value.known) return none;
            r.tree = new Tree;
            r.tree.leaf = true;
            r.signs = why;
            return r;
        }
        r.tree = new Tree;
        foreach (p; ranges(depth)) {
            r.signs ~= p.signs;
            if (!p.cell.range.lo.infinite && !p.cell.range.hi.infinite) r.signs ~= a.minus(p.cell.range.hi.at,p.cell.range.lo.at);
            r.tree.cells ~= p.cell;
            if (p.value.zero) continue;
            a.signs = null;
            foreach (d; p.cell.definite) r.value = a.add(r.value,d.total(a));
            auto x = limit(p.cell.primitive,depth,p.cell.range.hi,p.cell.at), y = limit(p.cell.primitive,depth,p.cell.range.lo,p.cell.at);
            r.signs ~= a.signs;
            r.value = a.shortened(a.add(r.value,a.minus(x,y)));
            if (!r.value.known) {
                auto e = x.known ? p.cell.range.lo : p.cell.range.hi;
                trouble = "the limit of " ~ a.data(p.cell.primitive,depth+1).toString ~ " at " ~ (e.infinite ? "infinity" : a.data(e.at,depth).toString);
                return none;
            }
        }
        return r.tree.cells.length ? r : none;
    }
}

/// The ranges of the last variable on which all conditions of a function are
/// decided and an expression has one form, at the present values of the others.
package final class Choices : Cutting {
    static struct Cell {
        Range range;
        real at;
        bool dead; // the function is zero
    }
    Cell[] cells;
    private Integral f;
    private Data r;

    this(Sums a, Data w, Data r, size_t total) {
        super(a);
        f = new Integral(a,w,total);
        this.r = r;
        foreach (p; ranges(total-1)) cells ~= Cell(p.cell.range,p.cell.at,p.dead);
    }
    protected override Piece around(size_t v, real x) {
        Piece p;
        Sum[] all;
        a.at = a.at[0 .. v] ~ x;
        p.cell.at = x;
        f.boundary = boundary = false;
        p.dead = f.dead(f.w,v+1,all);
        if (!p.dead) {
            all = null;
            f.boundary = false;
            if (!f.value(f.w,all).known) trouble = "a value of " ~ f.w.toString;
        }
        if (!p.dead && r.known) form(r,all);
        if (f.boundary || boundary || trouble.length) { boundary |= f.boundary; return p; }
        cut(p,v,all);
        return p;
    }
    // The signs of what is below a root or inside of a logarithm or an absolute value.
    private void form(Data t, ref Sum[] all) {
        foreach (x; t.args) form(x,all);
        if (t.head != ".fn" || ![".abs",".log",".sqrt"].canFind(t.args[0].head)) return;
        auto s = a.read(t.args[1],f.total);
        Q q;
        if (!s.known || s.number(q)) return;
        auto k = a.sign(s);
        if (k) all ~= k > 0 ? s : a.negated(s); else boundary = true;
    }
}

/// Several integrals at every value of the first variable.
package final class Cells : Cutting {
    static struct Cell {
        Range range;
        real at;
        Found[] found;
    }
    Cell[] cells;
    private Integral[] ds;

    // Include branch cuts of a proposed expression even when the
    // source integral has no boundary there.
    private Sum[] comparisons;
    this(Sums a, Integral[] ds, Sum[] comparisons = null) {
        super(a);
        this.comparisons = comparisons;
        this.ds = ds;
        foreach (p; ranges(0)) cells ~= Cell(p.cell.range,p.cell.at,p.found);
    }
    protected override Piece around(size_t v, real x) {
        assert(v == 0);
        Piece p;
        Sum[] all;
        p.cell.at = x;
        foreach (d; ds) {
            a.at = [x];
            auto r = d.solve(1);
            boundary = d.boundary;
            if (!r.ok) { trouble = d.trouble; return p; }
            all ~= r.signs;
            p.found ~= r;
        }
        a.at = [x];
        boundary = false;
        cut(p,0,all ~ comparisons);
        return p;
    }
}

unittest {
    import std.conv : text;
    import std.exception : enforce;
    string between(string x, string lo, string hi) { return "(.and (.le " ~ lo ~ " " ~ x ~ ") (.le " ~ x ~ " " ~ hi ~ "))"; }
    // An integral over all variables behind the ones with values.
    void check(string w, size_t total, real[] at, string value, size_t line = __LINE__) {
        auto a = new Sums;
        a.at = at.dup;
        auto i = new Integral(a,Data.read(w),total);
        auto r = i.solve(at.length);
        a.at = at.dup;
        enforce(r.ok || !value.length,text("no integral in line ",line,": ",i.trouble));
        auto shown = r.ok ? a.data(r.value,at.length).written(["x","y"][0 .. at.length]) : null;
        enforce(shown == value,text(shown," in line ",line));
    }
    enum a0 = "(.atom 0)", a1 = "(.atom 1)";
    string mask(string c, string w) { return "(.mask " ~ c ~ " " ~ w ~ ")"; }
    enum one = "(.term .one)";
    // The area of a square, and of a triangle.
    auto unit = (string x) => between(x,".zero",".one");
    check(mask(unit(a1),mask(unit(a0),one)),2,null,"1");
    check(mask(unit(a1),mask(between(a0,".zero",a1),one)),2,null,"1 / 2");
    // x·y + z for uniform numbers, at two values of the sum.
    auto w = mask(unit(a1),mask(unit(a0),mask(unit("(.sub (.atom 2) (.mul (.atom 1) (.atom 0)))"),one)));
    check(w,3,[0.4L],"x - (x * (Real.log x))");
    check(w,3,[1.4L],"((2 - x) + (x * (Real.log ((-1) + x)))) - (Real.log ((-1) + x))");
    check(w,3,[2.4L],"0");
    // A normal number, and one with a uniform number added.
    auto normal = (string x) => "(.term (.div (.fn .exp (.neg (.div (.pow " ~ x ~ " 2) (.nat 2)))) (.fn .sqrt (.mul (.nat 2) (.fn .pi .zero)))))";
    check(normal("(.sub (.atom 0) (.atom 1))"),2,[0.4L],"1");
    check(mask(unit(a0),normal("(.sub (.atom 1) (.atom 0))")),2,[0.4L],
        "(-((Functions.erfR.value ((x / (Real.sqrt 2)) - (1 / (Real.sqrt 2)))) / 2)) + ((Functions.erfR.value (x / (Real.sqrt 2))) / 2)");
    // With roots at the ends, and an exponential function.
    check(mask(unit(a1),mask(unit(a0),"(.mask (.le (.add (.pow (.atom 0) 2) (.atom 1)) (.atom 2)) (.term .one))")),3,[0.4L],"((2 * x) * (Real.sqrt x)) / 3");
    check(mask("(.le .zero (.atom 0))","(.term (.mul (.atom 0) (.fn .exp (.neg (.mul (.atom 1) (.atom 0))))))"),2,[0.4L],"1 / (x ^ 2)");
    // Half of a circle, and an end where an exponential function has a value.
    check(mask("(.lt (.pow (.atom 0) 2) (.atom 1))","(.term (.div .one (.fn .sqrt (.sub (.atom 1) (.pow (.atom 0) 2)))))"),2,[0.4L],"Real.pi");
    check(mask(unit(a0),mask("(.le (.fn .exp (.atom 0)) (.atom 1))",one)),2,[1.4L],"Real.log x");
    // Not an elementary function.
    check(mask("(.le .zero (.atom 0))","(.term (.div (.fn .exp (.neg (.atom 0))) (.add (.atom 0) .one)))"),1,null,null);
}
