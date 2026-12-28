/// Real expressions as sums of products, for finding integrals. A product has
/// a rational factor, powers of atoms with integer exponents, and an
/// exponential function of another such sum. The atoms are variables,
/// functions of a sum, and inverses of sums. Signs are read off at a sample
/// point, and every sum whose sign was used is remembered.
module qsym.formalsum;

import qsym.ir : Rational;
import qsym.realdata : Data, Fact, besselIndex, isBessel, isParameter, parameterIndex;
import std.algorithm : all, canFind, max, min, sort;
import std.bigint : BigInt;
import std.conv : text, to;
import std.math : abs, isFinite, isNaN;

@safe:

private alias Q = Rational;
private Q numerator(Q q) { return Q(q.numerator.to!string); }
private Q denominator(Q q) { return Q(q.denominator.to!string); }

// By its series, whose terms have the same sign.
private real erfi(real x) {
    import std.math : PI, sqrt;
    if (!(abs(x) < 40)) return x*real.infinity;
    auto t = x, all = x;
    foreach (k; 1 .. 8000) {
        t *= x*x/k;
        all += t/(2*k+1);
        if (abs(t) <= 1e-22L*abs(all)) break;
    }
    return all*2/sqrt(PI);
}

// The exponential integral, and its principal value for a negative number.
private real expint(real x) {
    import std.math : exp, log;
    if (x > 2) {
        // A continued fraction, from the end.
        real t = 0;
        foreach_reverse (k; 1 .. 400) t = k*cast(real)k/(x+2*k+1-t);
        return exp(-x)/(x+1-t);
    }
    enum γ = 0.57721566490153286060651209L;
    auto t = 1.0L, all = -γ-log(abs(x));
    foreach (k; 1 .. 20_000) {
        t *= -x/k;
        all -= t/k;
        if (abs(t) <= 1e-22L*abs(all)) break;
    }
    return all;
}
// The modified Bessel function of the second kind, by a sum in the place of the integral that defines it.
private real besselK(uint n, real x) {
    import std.math : cosh, exp;
    if (!(x > 0)) return x <= 0 ? 0 : x;
    enum step = 0.125L;
    auto all = exp(-x)/2;
    foreach (k; 1 .. 400_000) {
        auto t = exp(-x*cosh(k*step))*cosh(n*k*step);
        all += t;
        if (t <= 1e-24L*all && x*cosh(k*step) > n) break;
    }
    return all*step;
}

package struct Power {
    size_t atom;
    int n;
}
package struct Part {
    Power[] powers; // by their atoms
    Q factor;
    Part[] exponent; // in the order of their keys
}
package struct Sum {
    Part[] parts; // in the order of their keys, without zeros
    bool known = true;

    bool zero() const { return known && !parts.length; }
    /// A rational number.
    bool number(out Q q) const {
        q = Q(0);
        if (!known || parts.length > 1) return false;
        if (!parts.length) return true;
        q = parts[0].factor;
        return !parts[0].powers.length && !parts[0].exponent.length;
    }
    bool one() const { Q q; return number(q) && q.one; }
    static Sum none() { return Sum(null,false); }
}

/// What the atoms are.
package struct Atom {
    enum Kind { variable, function_, inverse }
    Kind kind;
    size_t variable; // the outermost one is the first
    string name;     // of the function, as in `RealTerm.Fun`
    Sum argument;
    private real probe;
}

package final class Sums {
    Atom[] atoms;
    private size_t[string] places;
    /// Values of the variables.
    real[] at;
    /// Values of the parameters, and what is known of these.
    real[] parameters;
    Fact[] known;
    /// Numbers with parameters whose signs were needed, but do not follow from this.
    Sum[] open;
    /// Sums that were used as positive ones.
    Sum[] signs;
    /// Whether roots of numbers are written above. Comparisons are shorter then.
    bool rootsAbove;
    /// More parts than this are too many.
    enum limit = 400;
    /// The products of parts up to now, of which there is a limit.
    size_t work;
    private enum most = 1_000_000;

    static string key(const Part[] parts) {
        string s;
        foreach (ref p; parts) s ~= p.factor.toString ~ "*" ~ key(p) ~ "+";
        return s;
    }
    /// Without the factor.
    static string key(ref const Part p) {
        string s;
        foreach (x; p.powers) s ~= text(x.atom,"^",x.n,".");
        return p.exponent.length ? s ~ "e(" ~ key(p.exponent) ~ ")" : s;
    }
    static bool alike(ref const Part a, ref const Part b) { return key(a) == key(b); }
    static bool same(const Sum a, const Sum b) { return a.known && b.known && key(a.parts) == key(b.parts); }

    /* Arithmetic. */

    static Sum number(Q q) { return q.zero ? Sum.init : Sum([Part(null,q)]); }
    static Sum number(long n) { return number(Q(n)); }
    private size_t place(string name, Atom x) {
        if (auto i = name in places) return *i;
        // The same number can be written in different ways if there are denominators.
        if (x.kind != Atom.Kind.variable && divided(x.argument)) {
            auto y = probed(x.argument);
            foreach (i, t; atoms) if (t.kind == x.kind && t.name == x.name && equal(t.argument,x.argument,t.probe,y)) { places[name] = i; return i; }
            x.probe = y;
        } else x.probe = real.nan;
        places[name] = atoms.length;
        atoms ~= x;
        return atoms.length-1;
    }
    private bool divided(Sum s) const {
        foreach (ref p; s.parts) foreach (x; p.powers) if (x.n < 0 || atoms[x.atom].kind == Atom.Kind.inverse) return true;
        return false;
    }
    /// The value for parameters that do not depend on the case.
    real usual(Sum s) {
        auto before = parameters;
        foreach (i, ref x; parameters = parameters.dup) x = 0.73105857863L+i;
        auto y = value(s);
        parameters = before;
        return y;
    }
    // The value for some other numbers.
    private real probed(Sum s, size_t k = 0) {
        static immutable real[] some = [0.73105857863L,1.61803398875L,0.41421356237L,2.23606797750L,0.87758256189L,1.32471795724L,0.58578643763L];
        auto before = at;
        at = null;
        foreach (i; 0 .. 16) at ~= some[(i+3*k)%$]*(1+0.13L*(i/some.length));
        auto y = value(s);
        at = before;
        return y;
    }
    private bool equal(Sum a, Sum b, real x, real y) {
        if (!isNaN(x) && !isNaN(y) && abs(x-y) > 1e-12L*(1+abs(x))) return false;
        Sum[] below;
        return numerator(minus(a,b),below).zero;
    }
    // One of all exponents that differ in a rational number, and this number.
    private static struct Exponent { Sum s; real[2] probes; }
    private Exponent[] exponents;
    private Sum like(Sum s) {
        s = rationalized(s);
        if (!s.known || !divided(s)) return s;
        foreach (ref e; exponents) if (same(e.s,s)) return e.s;
        real[2] y = [probed(s),probed(s,1)];
        if (!exponents.length) exponents ~= Exponent(Sum.init,[0,0]);
        foreach (ref e; exponents) {
            auto d = y[0]-e.probes[0], f = y[1]-e.probes[1];
            if (!isNaN(d) && !isNaN(f) && abs(d-f) > 1e-12L*(1+abs(d)+abs(y[0])+abs(y[1]))) continue;
            Sum[] below;
            auto n = numerator(minus(s,e.s),below), all = number(1);
            if (n.zero) return e.s;
            foreach (x; below) all = mul(all,x);
            Q q;
            if (n.number(q) && all.number(q)) return add(e.s,over(n,all));
            if (multiple(n,all,q)) return add(e.s,number(q));
        }
        s = cancelled(s);
        exponents ~= Exponent(s,y);
        return s;
    }
    private static Sum power(size_t atom, int n) { return Sum([Part([Power(atom,n)],Q(1))]); }
    Sum variable(size_t i) { return power(place(text("v",i),Atom(Atom.Kind.variable,i)),1); }

    private static Sum collected(Part[] parts) {
        if (parts.length > 8*limit) return Sum.none;
        string[] names;
        Part[string] all;
        foreach (ref p; parts) {
            auto k = key(p);
            if (auto x = k in all) x.factor = x.factor+p.factor;
            else { all[k] = p; names ~= k; }
        }
        sort(names);
        Sum s;
        foreach (k; names) if (!all[k].factor.zero) s.parts ~= all[k];
        return s.parts.length > limit ? Sum.none : s;
    }
    static Sum add(Sum a, Sum b) { return a.known && b.known ? collected(a.parts ~ b.parts) : Sum.none; }
    static Sum scale(Sum a, Q q) {
        if (!a.known || q.zero) return a.known ? Sum.init : a;
        Sum s;
        foreach (p; a.parts) s.parts ~= Part(p.powers,p.factor*q,p.exponent);
        return s;
    }
    static Sum negated(Sum a) { return scale(a,Q(-1)); }
    static Sum minus(Sum a, Sum b) { return add(a,negated(b)); }
    private static Power[] product(Power[] a, Power[] b) {
        Power[] c;
        size_t i, j;
        while (i < a.length || j < b.length) {
            if (j == b.length || i < a.length && a[i].atom < b[j].atom) c ~= a[i++];
            else if (i == a.length || b[j].atom < a[i].atom) c ~= b[j++];
            else {
                auto n = a[i].n+b[j].n;
                if (n) c ~= Power(a[i].atom,n);
                ++i, ++j;
            }
        }
        return c;
    }
    private Part product(Part a, Part b) {
        auto e = !a.exponent.length ? b.exponent : !b.exponent.length ? a.exponent : like(add(Sum(a.exponent),Sum(b.exponent))).parts;
        return Part(product(a.powers,b.powers),a.factor*b.factor,e);
    }
    Sum mul(Sum a, Sum b) {
        auto n = a.parts.length*b.parts.length;
        if (!a.known || !b.known || n > 8*limit || work > most) return Sum.none;
        work += n;
        Part[] all;
        auto others = Sum.init;
        foreach (ref x; a.parts) foreach (ref y; b.parts) {
            auto p = product(x,y);
            Sum q;
            if (p.exponent.length && powered(p,q)) others = add(others,q); else all ~= p;
        }
        return add(reduced(collected(all)),others);
    }
    // A power with a fractional exponent is the exponential function of a multiple of a logarithm that
    // is less than one. The other powers of the number and its root are taken together with it.
    private bool powered(Part p, out Sum whole_) {
        foreach (i, x; p.exponent) {
            if (x.powers.length != 1 || x.powers[0].n != 1 || x.exponent.length) continue;
            auto t = atoms[x.powers[0].atom];
            if (t.kind != Atom.Kind.function_ || t.name != ".log") continue;
            int before, halves;
            auto factor = p.factor;
            Power[] rest;
            foreach (f; p.powers) {
                auto g = atoms[f.atom];
                Q q;
                // A multiple of the number, or its inverse.
                auto itself = multiple(power(f.atom,1),t.argument,q);
                if (itself || g.kind == Atom.Kind.inverse && multiple(g.argument,t.argument,q)) {
                    auto n = itself ? f.n : -f.n;
                    before += n;
                    foreach (_; 0 .. abs(n)) factor = n > 0 ? factor*q : factor/q;
                } else if (g.kind == Atom.Kind.function_ && g.name == ".sqrt" && same(g.argument,t.argument)) halves = f.n;
                else rest ~= f;
            }
            // The whole part of the exponent is the one towards zero.
            auto c = x.factor+Q(before)+Q(halves)/Q(2);
            auto n = toward(c), left = c-Q(n);
            if (!halves && n == before && !whole(left*Q(2))) continue;
            auto others = Sum([Part(rest,factor,p.exponent[0 .. i] ~ p.exponent[i+1 .. $])]);
            whole_ = mul(mul(others,pow(t.argument,n)),exp(scale(Sum([Part(x.powers,Q(1))]),left)));
            return true;
        }
        return false;
    }
    private static int toward(Q c) {
        return (BigInt(c.numerator.to!string)/BigInt(c.denominator.to!string)).to!string.to!int;
    }
    Sum pow(Sum a, int n) {
        if (n < 0) return pow(inverse(a),-n);
        // A monic indeterminate is already a single canonical power.
        // Constructing all intermediate powers makes sparse polynomial
        // division quadratic in the highest degree.
        if (n > 0 && a.known && a.parts.length == 1) {
            auto p = a.parts[0];
            if (p.powers.length == 1 && p.powers[0].n == 1 && !p.exponent.length &&
                p.factor.one && atoms[p.powers[0].atom].kind == Atom.Kind.variable)
                return power(p.powers[0].atom,n);
        }
        auto s = number(1);
        foreach (_; 0 .. n) s = mul(s,a);
        return s;
    }
    // Squares of roots, and inverses beside their sums, are written out.
    private Sum reduced(Sum s) {
        if (!s.known) return s;
        foreach (i, ref p; s.parts) foreach (j, x; p.powers) {
            auto a = atoms[x.atom];
            if (a.kind == Atom.Kind.function_ && a.name == ".sqrt" && (x.n > 1 || x.n < 0)) {
                // y⁻¹ is y over its square.
                auto k = x.n > 0 ? x.n/2 : (x.n-1)/2;
                Part rest = Part(p.powers[0 .. j] ~ (x.n-2*k ? [Power(x.atom,x.n-2*k)] : null) ~ p.powers[j+1 .. $],p.factor,p.exponent);
                auto others = Sum(s.parts[0 .. i] ~ s.parts[i+1 .. $]);
                return reduced(add(others,mul(Sum([rest]),pow(a.argument,k))));
            }
        }
        return s;
    }

    /// How much there is to read in it.
    static size_t size(Sum[] all...) {
        size_t n;
        foreach (s; all) foreach (ref p; s.parts) n += p.powers.length + p.exponent.length + !p.factor.one;
        return n;
    }
    /// The number in a sum that stands below others, if there is less to read without it.
    static Q content(Sum below, Sum[] above...) {
        static Q size_(Q q) { return q < Q(0) ? -q : q; }
        auto q = size_(below.parts[0].factor);
        foreach (ref p; below.parts[1 .. $]) q = divisor(q,size_(p.factor));
        auto before = size(below)+size(above), after = size(scale(below,q.inverse));
        foreach (x; above) after += size(scale(x,q.inverse));
        return after < before ? q : Q(1);
    }
    /// The greatest common divisor of two positive numbers.
    static Q divisor(Q x, Q y) {
        while (!y.zero) {
            auto q = x/y, n = Q((BigInt(q.numerator.to!string)/BigInt(q.denominator.to!string)).to!string), r = x-n*y;
            x = y;
            y = r;
        }
        return x;
    }

    /// Two sums whose quotient is a number.
    static bool multiple(Sum a, Sum b, out Q q) {
        if (!a.known || !b.known || !a.parts.length || a.parts.length != b.parts.length) return false;
        q = a.parts[0].factor/b.parts[0].factor;
        return same(a,scale(b,q));
    }
    Sum inverse(Sum a) {
        if (!a.known || !a.parts.length) return Sum.none;
        if (a.parts.length == 1) {
            auto p = a.parts[0];
            Power[] fs;
            auto s = number(p.factor.inverse);
            foreach (x; p.powers) {
                auto y = atoms[x.atom];
                if (y.kind == Atom.Kind.inverse) s = mul(s,pow(y.argument,x.n));
                else fs ~= Power(x.atom,-x.n);
            }
            return mul(s,Sum([Part(fs,Q(1),negated(Sum(p.exponent)).parts)]));
        }
        // Without denominators in it.
        foreach (ref p; a.parts) foreach (x; p.powers) if (x.n < 0 || atoms[x.atom].kind == Atom.Kind.inverse) {
            Sum[] below;
            auto s = inverse(numerator(a,below));
            foreach (d; below) s = mul(s,d);
            return s;
        }
        auto same_ = factor(a);
        if (same_.parts[0].powers.length || same_.parts[0].exponent.length) {
            auto i = inverse(same_), rest = mul(a,i);
            if (rest.known && rest.parts.length <= a.parts.length && factor(rest).one) return mul(inverse(rest),i);
        }
        Sum c, w;
        if (auto m = lines(a,c,w)) return over(pow(inverse(w),m),c);
        // No exponential function of a negative multiple.
        Part[] e;
        auto least = Q(0);
        bool alone = true;
        foreach (ref p; a.parts) if (p.exponent.length) {
            if (!e.length) e = (p.exponent[0].factor < Q(0) ? negated(Sum(p.exponent)) : Sum(p.exponent)).parts;
            Q k;
            if (!multiple(Sum(p.exponent),Sum(e),k)) { alone = false; break; }
            if (k < least) least = k;
        }
        if (alone && !least.zero) {
            auto s = Sum([Part(null,Q(1),scale(Sum(e),-least).parts)]);
            return mul(inverse(mul(a,s)),s);
        }
        auto q = a.parts[0].factor;
        auto b = scale(a,q.inverse);
        return scale(power(place("i(" ~ key(b.parts) ~ ")",Atom(Atom.Kind.inverse,0,null,b)),1),q.inverse);
    }
    Sum over(Sum a, Sum b) { return mul(a,inverse(b)); }
    // What is a factor of all parts, without the variables.
    private Sum factor(Sum a) {
        Power[] some;
        foreach (f; common(a,true).parts[0].powers) if (atoms[f.atom].kind == Atom.Kind.function_ && closed(atoms[f.atom].argument)) some ~= f;
        auto e = a.parts[0].exponent;
        foreach (ref p; a.parts) if (!same(Sum(p.exponent),Sum(e))) e = null;
        return Sum([Part(some,Q(1),e)]);
    }
    /// The factors that all parts of a sum of closed numbers have, above or below, are taken out of it.
    Sum taken(ref Sum a) {
        Power[] some;
        foreach (f; a.parts[0].powers) {
            foreach (ref p; a.parts) {
                int k;
                foreach (g; p.powers) if (g.atom == f.atom) k = g.n;
                f.n = (k < 0) != (f.n < 0) ? 0 : k < 0 ? max(k,f.n) : min(k,f.n);
            }
            if (f.n) some ~= f;
        }
        auto e = a.parts[0].exponent;
        foreach (ref p; a.parts) if (!same(Sum(p.exponent),Sum(e))) e = null;
        Sum rest;
        foreach (p; a.parts) {
            Power[] others;
            foreach (f; p.powers) {
                foreach (g; some) if (g.atom == f.atom) f.n -= g.n;
                if (f.n) others ~= f;
            }
            rest = add(rest,Sum([Part(others,p.factor,minus(Sum(p.exponent),Sum(e)).parts)]));
        }
        a = rest;
        return Sum([Part(some,Q(1),e)]);
    }
    private bool closed(const Sum s) const {
        foreach (ref p; s.parts) {
            foreach (f; p.powers) if (atoms[f.atom].kind == Atom.Kind.variable || !closed(atoms[f.atom].argument)) return false;
            if (!closed(const Sum(p.exponent))) return false;
        }
        return true;
    }
    // The inverse of a sum of roots of numbers with only a number below: 1/(p + q·√n) = (p - q·√n)/(p² - q²·n).
    private Sum rational(Sum a) {
        size_t root = size_t.max;
        Q n;
        foreach (ref p; a.parts) {
            if (p.exponent.length) return Sum.none;
            foreach (f; p.powers) {
                auto t = &atoms[f.atom];
                if (f.n != 1 || t.kind != Atom.Kind.function_ || t.name != ".sqrt" || !t.argument.number(n)) return Sum.none;
                root = f.atom;
            }
        }
        if (root == size_t.max) return inverse(a);
        Sum p, q;
        foreach (ref x; a.parts) {
            Power[] others;
            foreach (f; x.powers) if (f.atom != root) others ~= f;
            auto y = Sum([Part(others,x.factor)]);
            if (others.length < x.powers.length) q = add(q,y); else p = add(p,y);
        }
        atoms[root].argument.number(n);
        auto below = minus(mul(p,p),scale(mul(q,q),n));
        if (!below.known || below.zero) return Sum.none;
        auto r = rational(below);
        return r.known ? mul(minus(p,mul(q,power(root,1))),r) : r;
    }
    // Without inverses of such sums.
    private Sum rationalized(Sum s) {
        if (!s.known || !divided(s)) return s;
        auto all = Sum.init;
        foreach (ref p; s.parts) {
            Power[] others;
            auto x = number(p.factor);
            foreach (f; p.powers) {
                auto r = atoms[f.atom].kind == Atom.Kind.inverse ? rational(atoms[f.atom].argument) : Sum.none;
                if (r.known) x = mul(x,pow(r,f.n)); else others ~= f;
            }
            all = add(all,mul(x,Sum([Part(others,Q(1),p.exponent)])));
        }
        return all;
    }
    /// The exponential function. That of a multiple of a logarithm is a power.
    Sum exp(Sum q) {
        q = like(q);
        if (!q.known) return q;
        auto powers = number(1);
        Part[] rest;
        foreach (p; q.parts) {
            auto a = p.powers.length == 1 && p.powers[0].n == 1 && !p.exponent.length ? atoms[p.powers[0].atom] : Atom.init;
            auto twice = p.factor*Q(2);
            if (a.kind != Atom.Kind.function_ || a.name != ".log" || !whole(twice)) { rest ~= p; continue; }
            auto n = twice.numerator.to!string.to!int, half = n >= 0 ? n/2 : (n-1)/2;
            powers = mul(powers,pow(a.argument,half));
            if (n != 2*half) powers = mul(powers,sqrt(a.argument));
        }
        return rest.length < q.parts.length ? mul(powers,Sum([Part(null,Q(1),rest)])) : Sum([Part(null,Q(1),q.parts)]);
    }

    /* Values and signs. */

    private real value(ref const Part p) const {
        import std.math : exp;
        real x = real_(p.factor);
        foreach (f; p.powers) x *= value(f.atom)^^f.n;
        return p.exponent.length ? x*exp(value(p.exponent)) : x;
    }
    real value(const Part[] parts) const {
        real s = 0;
        foreach (ref p; parts) s += value(p);
        return s;
    }
    real value(const Sum s) const { return s.known ? value(s.parts) : real.nan; }
    private static real real_(Q q) {
        auto n = q.numerator.to!string, d = q.denominator.to!string;
        enum many = 4000;
        if (n.length < many && d.length < many) return n.to!real/d.to!real;
        // Numbers with so many digits are too large for this type.
        auto first(string s) { return s[0 .. min(s.length,30)].to!real; }
        return first(n)/first(d)*10.0L^^(cast(int)(n.length-min(n.length,30))-cast(int)(d.length-min(d.length,30)));
    }
    private real value(size_t i) const {
        import std.math : PI, atan, cos, cosh, log, sin, sinh, sqrt, tanh;
        import std.mathspecial : erf;
        auto a = &atoms[i];
        final switch (a.kind) {
            case Atom.Kind.variable: return a.variable < at.length ? at[a.variable] : real.nan;
            case Atom.Kind.inverse: return 1/value(a.argument.parts);
            case Atom.Kind.function_:
                auto x = value(a.argument.parts);
                switch (a.name) {
                    case ".pi": return PI;
                    case ".log": return x > 0 ? log(x) : x < 0 ? log(-x) : -real.infinity;
                    case ".sqrt": return sqrt(x);
                    case ".erf": return erf(cast(double)x);
                    case ".erfi": return erfi(x);
                    case ".sin": return sin(x);
                    case ".cos": return cos(x);
                    case ".sinh": return sinh(x);
                    case ".cosh": return cosh(x);
                    case ".tanh": return tanh(x);
                    case ".atan": return atan(x);
                    case ".expint": return expint(x);
                    default:
                        if (isBessel(a.name)) return besselK(besselIndex(a.name),x);
                        if (!isParameter(a.name)) return real.nan;
                        auto n = parameterIndex(a.name);
                        return n < parameters.length ? parameters[n] : real.nan;
                }
        }
    }
    /// The sign at the sample point, or zero for a number that is or may be zero.
    int sign(const Sum s) const {
        Q q;
        if (s.number(q)) return q > Q(0) ? 1 : q < Q(0) ? -1 : 0;
        auto x = value(s);
        real scale = 0;
        foreach (ref p; s.parts) scale += abs(value(p));
        return isNaN(x) || abs(x) <= 1e-13L*scale ? 0 : x > 0 ? 1 : -1;
    }
    /// The same, remembered.
    private int used(Sum s) {
        auto k = sign(s);
        Q q;
        if (k && !s.number(q)) signs ~= k > 0 ? s : negated(s);
        return k;
    }

    /* Functions. */

    private Sum atom(string name, Sum a) { return power(place(name ~ "(" ~ key(a.parts) ~ ")",Atom(Atom.Kind.function_,0,name,a)),1); }
    Sum pi() { return atom(".pi",Sum.init); }
    private static uint[] smallFactors(Q q, out bool known) {
        uint[] fs;
        known = false;
        if (!(q < Q(1L << 40))) return null;
        auto n = q.toString.to!ulong;
        foreach (d; 2 .. 1024) while (n%d == 0 && n > 1) { fs ~= d; n /= d; }
        known = n < 1024*1024;
        if (n > 1 && known) fs ~= cast(uint)n;
        return fs;
    }
    private Sum log(Q q) {
        if (q.one) return Sum.init;
        auto s = Sum.init;
        foreach (k; 0 .. 2) {
            bool known;
            auto fs = smallFactors(k ? .denominator(q) : .numerator(q),known);
            if (!known) return Sum.none;
            foreach (f; fs) s = add(s,scale(atom(".log",number(f)),Q(k ? -1 : 1)));
        }
        return s;
    }
    private Sum root(Q q) {
        auto s = number(1);
        foreach (k; 0 .. 2) {
            bool known;
            auto fs = smallFactors(k ? .denominator(q) : .numerator(q),known);
            if (!known) return Sum.none;
            foreach (f; fs) s = mul(s,pow(atom(".sqrt",number(f)),k ? -1 : 1));
        }
        return s;
    }
    // A polynomial in a function, by its powers.
    private static bool polynomialIn(size_t i, Sum s, out Sum[] cs) {
        foreach (ref p; s.parts) {
            int n;
            Power[] rest;
            foreach (f; p.powers) if (f.atom == i) n = f.n; else rest ~= f;
            if (n < 0 || n > 32) return false;
            if (cs.length <= n) cs.length = n+1;
            cs[n] = add(cs[n],Sum([Part(rest,p.factor,p.exponent)]));
        }
        return true;
    }
    // The degree m for which `a = c·wᵐ` with a line w in one of the variables or of the logarithms, or zero.
    private int lines(Sum a, out Sum c, out Sum w) {
        if (a.parts.length < 3) return 0;
        size_t[] some;
        foreach (i, t; atoms) if (t.kind == Atom.Kind.variable) some ~= i;
        foreach (f; a.parts[0].powers) if (atoms[f.atom].kind == Atom.Kind.function_ && atoms[f.atom].name == ".log") some ~= f.atom;
        foreach (i; some) {
            auto t = atoms[i];
            Sum[] cs;
            if (!(t.kind == Atom.Kind.variable ? polynomial(a,t.variable,cs) : polynomialIn(i,a,cs)) || cs.length < 3 || cs.length > 33 || !sign(cs[$-1])) continue;
            auto m = cast(int)cs.length-1;
            c = cs[m];
            if (m == 2) {
                if (!minus(mul(cs[1],cs[1]),scale(mul(cs[0],cs[2]),Q(4))).zero) continue;
                w = add(power(i,1),over(cs[1],scale(cs[2],Q(2))));
                return m;
            }
            auto h = over(cs[m-1],scale(c,Q(m))), x = c;
            auto all = true;
            foreach_reverse (j; 0 .. m) {
                x = scale(mul(x,h),Q(j+1)/Q(m-j));
                if (j+1 < m && !minus(x,cs[j]).zero) { all = false; break; }
            }
            if (!all) continue;
            w = add(power(i,1),h);
            return m;
        }
        return 0;
    }
    // An argument of the same function of which this one is a positive multiple.
    private bool similar(string name, Sum a, out Sum b, out Q q) {
        foreach (t; atoms) if (t.kind == Atom.Kind.function_ && t.name == name && multiple(a,t.argument,q) && q > Q(0)) { b = t.argument; return true; }
        q = Q(1);
        b = a;
        return false;
    }
    Sum log(Sum a) {
        if (!a.known || !a.parts.length) return Sum.none;
        if (a.parts.length > 1) {
            Sum e, w;
            if (auto m = lines(a,e,w)) {
                if (sign(a) <= 0) return Sum.none;
                if (used(w) < 0) { w = negated(w); if (m&1) e = negated(e); }
                return add(log(e),scale(log(w),Q(m)));
            }
            if (divided(a)) {
                // The logarithm of a quotient.
                Sum[] below;
                auto n = numerator(a,below);
                if (!n.known || sign(a) <= 0) return Sum.none;
                Sum s;
                foreach (d; below) { Sum q; if (divided(n,d,q)) n = q; else s = minus(s,log(used(d) < 0 ? negated(d) : d)); }
                return add(log(used(n) < 0 ? negated(n) : n),s);
            }
            Sum b;
            Q q;
            return similar(".log",a,b,q) ? add(log(q),atom(".log",b)) : atom(".log",a);
        }
        auto p = a.parts[0];
        if (sign(a) <= 0) return Sum.none;
        auto s = add(log(p.factor < Q(0) ? -p.factor : p.factor),Sum(p.exponent));
        foreach (x; p.powers) {
            auto y = power(x.atom,1);
            auto t = atoms[x.atom];
            if (t.kind == Atom.Kind.inverse) s = add(s,scale(log(used(y) < 0 ? negated(t.argument) : t.argument),Q(-x.n)));
            else if (t.kind == Atom.Kind.function_ && t.name == ".sqrt") s = add(s,scale(log(t.argument),Q(x.n)/Q(2)));
            else s = add(s,scale(atom(".log",used(y) < 0 ? negated(y) : y),Q(x.n)));
        }
        return s;
    }
    Sum sqrt(Sum a) {
        if (!a.known || !a.parts.length) return a;
        if (a.parts.length > 1) {
            // The denominators, of which only the odd powers are in a root.
            Sum[] below;
            auto n = numerator(a,below), rest = number(1);
            if (!n.known) return n;
            if (below.length) {
                bool[string] seen;
                foreach (d; below) if (key(d.parts) !in seen) {
                    seen[key(d.parts)] = true;
                    int k;
                    foreach (y; below) k += same(d,y);
                    if (used(d) < 0) { d = negated(d); if (k&1) n = negated(n); }
                    rest = mul(rest,pow(inverse(d),k/2));
                    if (k&1) rest = over(rest,sqrt(d));
                }
                return mul(sqrt(n),rest);
            }
            Sum e, w;
            if (auto m = lines(a,e,w)) {
                if (used(w) < 0) { w = negated(w); if (m&1) e = negated(e); }
                return mul(m&1 ? sqrt(mul(e,w)) : sqrt(e),pow(w,m/2));
            }
            Sum b;
            Q q;
            return similar(".sqrt",a,b,q) ? mul(root(q),atom(".sqrt",b)) : atom(".sqrt",a);
        }
        auto p = a.parts[0];
        if (sign(a) <= 0) return Sum.none;
        auto s = mul(root(p.factor < Q(0) ? -p.factor : p.factor),exp(scale(Sum(p.exponent),Q(1)/Q(2))));
        foreach (x; p.powers) {
            auto t = atoms[x.atom];
            if (t.kind == Atom.Kind.inverse) {
                auto d = used(t.argument) < 0 ? negated(t.argument) : t.argument;
                s = mul(s,pow(inverse(d),x.n/2));
                if (x.n&1) s = over(s,sqrt(d));
                continue;
            }
            auto y = power(x.atom,1), k = x.n >= 0 ? x.n/2 : (x.n-1)/2;
            if (used(y) < 0) y = negated(y);
            s = mul(s,pow(y,k));
            if (x.n-2*k) s = mul(s,atom(".sqrt",y));
        }
        return s;
    }
    Sum function_(string name, Sum a) {
        if (!a.known) return a;
        if (divided(a)) a = cancelled(a);
        switch (name) {
            case ".exp": return exp(a);
            case ".log": return log(a);
            case ".sqrt": return sqrt(a);
            case ".pi": return pi;
            case ".abs":
                auto k = used(a);
                return k > 0 ? a : k < 0 ? negated(a) : a.zero ? a : Sum.none;
            case ".erfc": return minus(number(1),function_(".erf",a));
            case ".erf", ".erfi", ".sin", ".sinh", ".tanh", ".atan":
                if (!a.parts.length) return a;
                if (name == ".atan" && a.parts.length == 1) {
                    // The angles of these tangents.
                    Q q;
                    if (mul(a,a).number(q)) foreach (n; [3,4,6]) if (q == (n == 6 ? Q(1)/Q(3) : Q(n == 4 ? 1 : 3)))
                        return scale(pi,(a.parts[0].factor < Q(0) ? Q(-1) : Q(1))/Q(n));
                }
                auto first = a.parts[0];
                lowered(first); // as it is written
                if (divided(a) && text(name,"(",key(a.parts),")") !in places) {
                    // It can be known of the number with the other sign.
                    auto less = negated(a);
                    auto y = probed(less);
                    foreach (i, t; atoms) if (t.kind == Atom.Kind.function_ && t.name == name && equal(t.argument,less,t.probe,y)) return negated(power(i,1));
                }
                return first.factor < Q(0) ? negated(atom(name,negated(a))) : atom(name,a);
            case ".cos", ".cosh":
                if (!a.parts.length) return number(1);
                return atom(name,a.parts[0].factor < Q(0) ? negated(a) : a);
            case ".expint": return a.zero ? Sum.none : atom(name,a);
            default: return isParameter(name) ? atom(name,Sum.init) : isBessel(name) && !a.zero ? atom(name,a) : Sum.none;
        }
    }

    /// An expression whose innermost variable is the last one of `depth`.
    Sum read(Data t, size_t depth) {
        Sum x(size_t i) { return read(t.args[i],depth); }
        switch (t.head) {
            case ".zero": return Sum.init;
            case ".one": return number(1);
            case ".nat", ".int", ".rat": return number(t.numeral);
            case ".atom": return variable(depth-1-t.index);
            case ".neg": return negated(x(0));
            case ".inv": return inverted(t.args[0],depth);
            case ".add": return add(x(0),x(1));
            case ".sub": return minus(x(0),x(1));
            case ".mul": return mul(x(0),x(1));
            case ".div": return mul(x(0),inverted(t.args[1],depth));
            case ".pow": return pow(x(0),t.args[1].head.to!int);
            case ".fn": return t.args[0].args.length ? Sum.none : function_(t.args[0].head,t.args[0].head == ".pi" ? Sum.init : x(1));
            default: return Sum.none;
        }
    }

    // The inverse of a product by those of its factors.
    private Sum inverted(Data t, size_t depth) {
        switch (t.head) {
            case ".mul": return mul(inverted(t.args[0],depth),inverted(t.args[1],depth));
            case ".div": return mul(inverted(t.args[0],depth),read(t.args[1],depth));
            case ".inv": return read(t.args[0],depth);
            case ".neg": return negated(inverted(t.args[0],depth));
            case ".pow": return pow(inverted(t.args[0],depth),t.args[1].head.to!int);
            default: return inverse(read(t,depth));
        }
    }

    /* Variables. */

    /// A function of which only the derivative in a variable is known. It has a number.
    Sum unknown(size_t i, size_t v) { return atom(text(".unknown ",i),variable(v)); }
    static bool isUnknown(string name, out size_t i) {
        enum start = ".unknown ";
        if (name.length <= start.length || name[0 .. start.length] != start) return false;
        i = name[start.length .. $].to!size_t;
        return true;
    }

    bool has(const Part[] parts, size_t variable) const {
        foreach (ref p; parts) {
            foreach (x; p.powers) if (has(x.atom,variable)) return true;
            if (has(p.exponent,variable)) return true;
        }
        return false;
    }
    bool has(const Sum s, size_t variable) const { return has(s.parts,variable); }
    /// A number that depends on parameters.
    bool parametric(const Sum s) const {
        bool variables, some;
        void visit(const Part[] parts) @safe {
            foreach (ref p; parts) {
                foreach (x; p.powers) {
                    auto a = &atoms[x.atom];
                    if (a.kind == Atom.Kind.variable) variables = true;
                    else if (a.kind == Atom.Kind.function_ && isParameter(a.name)) some = true;
                    else visit(a.argument.parts);
                }
                visit(p.exponent);
            }
        }
        if (s.known && parameters.length) visit(s.parts);
        return some && !variables;
    }
    /// What the parts with the same powers of variables have for a factor. An
    /// exponential function is positive, and does not matter here.
    Sum[] coefficients(const Sum s) const {
        bool free(const Part[] parts) @safe {
            foreach (ref p; parts) {
                foreach (x; p.powers) if (atoms[x.atom].kind == Atom.Kind.variable || !free(atoms[x.atom].argument.parts)) return false;
                if (!free(p.exponent)) return false;
            }
            return true;
        }
        string[] keys;
        Sum[] all;
        next: foreach (ref p; s.parts) {
            Power[] here, there;
            foreach (x; p.powers) if (atoms[x.atom].kind != Atom.Kind.variable && free(atoms[x.atom].argument.parts)) here ~= x; else there ~= x;
            auto rest = Part(there,Q(1),(() @trusted => cast(Part[])p.exponent)()), k = key(rest), c = Sum([Part(here,p.factor)]);
            foreach (i, l; keys) if (l == k) { all[i] = add(all[i],c); continue next; }
            keys ~= k;
            all ~= c;
        }
        return all;
    }
    bool has(size_t atom, size_t variable) const {
        auto a = &atoms[atom];
        return a.kind == Atom.Kind.variable ? a.variable == variable : has(a.argument.parts,variable);
    }
    /// With another value for the variable.
    Sum put(Sum s, size_t variable, Sum e) { return has(s,variable) ? together(instead(s,variable,e)) : s; }
    /// Over a common denominator, if this has fewer parts.
    private Sum together(Sum s) {
        if (!s.known || s.parts.length < 2) return s;
        bool inverses;
        foreach (ref p; s.parts) foreach (x; p.powers) if (atoms[x.atom].kind == Atom.Kind.inverse) inverses = true;
        if (!inverses) return s;
        Sum[] below;
        auto n = numerator(s,below);
        if (!n.known || n.parts.length >= s.parts.length) return s;
        foreach (d; below) n = over(n,d);
        return n.known && n.parts.length < s.parts.length ? n : s;
    }
    /// Whether there are sums below.
    bool divides(Sum s) const {
        foreach (ref p; s.parts) foreach (x; p.powers) if (atoms[x.atom].kind == Atom.Kind.inverse) return true;
        return false;
    }
    /// Without factors that are above and below, if this is simpler.
    Sum cancelled(Sum s) {
        static size_t length(Sum s) {
            size_t k;
            foreach (ref p; s.parts) { ++k; foreach (x; p.powers) k += abs(x.n); }
            return k;
        }
        Sum[] below;
        auto n = numerator(s,below), rest = number(1);
        if (!n.known || !below.length) return s;
        foreach (d; below) {
            Sum q;
            auto c = common(d);
            Sum less;
            if (divided(n,over(d,c),q)) { n = q; rest = over(rest,c); }
            else if (reduced(n,d,q,less)) { n = q; rest = over(rest,less); }
            else rest = over(rest,d);
        }
        n = mul(n,rest);
        auto r = rationalized(n);
        if (r.known && length(r) <= length(n)) n = r;
        return n.known && length(n) < length(s) ? n : s;
    }
    /// The same for numbers, and where there are parameters, so that sums below are frequent.
    Sum shortened(Sum s) { return s.known && divides(s) && (parameters.length || closed(s)) ? cancelled(s) : s; }
    /// The product of the atoms that are factors of all parts, perhaps with
    /// inverses of these.
    static Sum common(Sum s, bool inverses = false) {
        Power[] all;
        foreach (x; s.parts[0].powers) {
            foreach (ref p; s.parts[1 .. $]) {
                int k;
                foreach (y; p.powers) if (y.atom == x.atom) k = y.n;
                x.n = min(x.n,k);
            }
            if (x.n > 0 || inverses && x.n) all ~= x;
        }
        return Sum([Part(all,Q(1))]);
    }
    // Whether the first atom with different powers has the larger one here.
    private static bool larger(const Power[] a, const Power[] b) {
        foreach (i, x; a) {
            if (i == b.length || x.atom < b[i].atom) return x.n > 0;
            if (b[i].atom < x.atom) return b[i].n < 0;
            if (x.n != b[i].n) return x.n > b[i].n;
        }
        return a.length < b.length && b[a.length].n < 0;
    }
    // The first part in this order. Larger exponential functions come before.
    private Part first(Sum s) {
        auto p = s.parts[0];
        real e = p.exponent.length ? probed(Sum(p.exponent)) : 0;
        foreach (x; s.parts[1 .. $]) {
            real f = x.exponent.length ? probed(Sum(x.exponent)) : 0;
            if (f > e+1e-9L || abs(f-e) <= 1e-9L && larger(x.powers,p.powers)) { p = x; e = f; }
        }
        return p;
    }
    // Whether these powers are all below, and what is left.
    private static bool divisible(const Power[] t, const Power[] u, out Power[] rest) {
        size_t found;
        foreach (Power x; t) {
            foreach (y; u) if (y.atom == x.atom) { if (x.n < y.n) return false; ++found; x.n -= y.n; }
            if (x.n) rest ~= x;
        }
        return found == u.length;
    }
    // The coefficients of a polynomial in one atom.
    private static bool inOneAtom(Sum s, out size_t atom, out Rational[] c) {
        bool found;
        foreach (ref p; s.parts) {
            if (p.exponent.length || p.powers.length > 1) return false;
            auto n = p.powers.length ? p.powers[0].n : 0;
            if (n < 0 || n > 1000 || n && found && atom != p.powers[0].atom) return false;
            if (n) { found = true; atom = p.powers[0].atom; }
            while (c.length <= n) c ~= Rational(0);
            c[n] = p.factor;
        }
        return found;
    }
    // Two polynomials in one atom without their common factor, if there is one.
    private bool reduced(Sum n, Sum d, out Sum x, out Sum y) {
        import qsym.univariate : commonFactor = common, quotient = divided;
        size_t i, j;
        Rational[] a, b, rest;
        if (!inOneAtom(n,i,a) || !inOneAtom(d,j,b) || i != j) return false;
        auto g = commonFactor(a,b);
        if (g.length < 2) return false;
        Sum of(Rational[] c) {
            auto s = Sum.init;
            foreach (k, q; c) if (!q.zero) s = add(s,scale(power(i,cast(int)k),q));
            return s;
        }
        x = of(quotient(a,g,rest));
        y = of(quotient(b,g,rest));
        return x.known && y.known;
    }
    // The quotient of two polynomials, also in exponential functions, if nothing is left.
    private bool divided(Sum n, Sum d, out Sum q) {
        auto u = first(d);
        bool plain = true;
        foreach (p; d.parts) if (p.exponent.length) plain = false;
        foreach (_; 0 .. plain ? limit : 40) {
            if (!n.known || n.zero) return n.known;
            auto t = first(n);
            Power[] rest;
            if (!divisible(t.powers,u.powers,rest)) return false;
            auto x = Sum([Part(rest,t.factor/u.factor,minus(Sum(t.exponent),Sum(u.exponent)).parts)]);
            q = add(q,x);
            n = minus(n,mul(x,d));
        }
        return false;
    }
    private Sum instead(Sum s, size_t variable, Sum e) {
        if (!s.known || !has(s,variable)) return s;
        auto all = Sum.init;
        foreach (ref p; s.parts) {
            auto x = scale(exp(put(Sum(p.exponent),variable,e)),p.factor);
            foreach (f; p.powers) x = mul(x,!has(f.atom,variable) ? power(f.atom,f.n) : pow(instead(f.atom,variable,e),f.n));
            all = add(all,x);
            if (!all.known) return all;
        }
        return all;
    }
    private Sum instead(size_t atom, size_t variable, Sum e) {
        auto a = atoms[atom];
        final switch (a.kind) {
            case Atom.Kind.variable: return e;
            case Atom.Kind.inverse: return inverse(put(a.argument,variable,e));
            case Atom.Kind.function_:
                size_t i;
                return isUnknown(a.name,i) ? power(atom,1) : function_(a.name,put(a.argument,variable,e));
        }
    }

    /// As a polynomial in the variable, where it does not occur in other atoms
    /// and has no negative powers. The coefficients begin with the constant one.
    bool polynomial(Sum s, size_t variable, out Sum[] all) {
        if (!s.known) return false;
        foreach (ref p; s.parts) {
            size_t n;
            Part rest = Part(null,p.factor,p.exponent);
            if (has(p.exponent,variable)) return false;
            foreach (x; p.powers) {
                if (atoms[x.atom].kind == Atom.Kind.variable && atoms[x.atom].variable == variable) {
                    if (x.n < 0) return false;
                    n = x.n;
                } else if (has(x.atom,variable)) return false;
                else rest.powers ~= x;
            }
            if (all.length <= n) all.length = n+1;
            all[n] = add(all[n],Sum([rest]));
        }
        if (!all.length) all = [Sum.init];
        return true;
    }
    /// `c·wᵉ·log(w)ⁿ·exp(r)` for a line w in the variable, on which the others do not depend.
    static struct Tail { Sum w, c, e, r; int n; size_t log; }
    /// The parts whose exponents have a logarithm that depends on the variable in this form.
    bool tails(Sum s, size_t variable, out Tail[] all, out Sum rest) {
        Tail[] raw;
        foreach (ref p; s.parts) {
            if (!has(p.exponent,variable)) { rest = add(rest,Sum([p])); continue; }
            Tail t;
            auto log = size_t.max;
            foreach (ref q; p.exponent) {
                Power[] others;
                bool some;
                foreach (f; q.powers) if (f.n == 1 && atoms[f.atom].name == ".log" && has(f.atom,variable) && (log == size_t.max || log == f.atom)) { log = f.atom; some = true; } else others ~= f;
                auto y = Sum([Part(others,q.factor,q.exponent)]);
                if (some) t.e = add(t.e,y); else t.r = add(t.r,y);
            }
            Sum[] cs;
            if (log == size_t.max || has(t.e,variable) || has(t.r,variable) || !polynomial(atoms[log].argument,variable,cs) || cs.length != 2) return false;
            t.w = atoms[log].argument;
            t.log = log;
            Power[] others;
            foreach (f; p.powers) if (f.atom == log && f.n > 0) t.n = f.n; else others ~= f;
            // The variable is (w - r)/m.
            t.c = put(Sum([Part(others,p.factor)]),variable,over(minus(this.variable(variable),cs[0]),cs[1]));
            size_t i;
            while (i < raw.length && !(raw[i].log == log && raw[i].n == t.n && same(raw[i].e,t.e) && same(raw[i].r,t.r))) ++i;
            if (i < raw.length) raw[i].c = add(raw[i].c,t.c); else raw ~= t;
        }
        foreach (t; raw) foreach (ref p; t.c.parts) {
            Power[] others;
            int j;
            foreach (f; p.powers) if (atoms[f.atom].kind == Atom.Kind.variable && atoms[f.atom].variable == variable) j = f.n; else if (has(f.atom,variable)) return false; else others ~= f;
            all ~= Tail(t.w,Sum([Part(others,p.factor)]),add(t.e,number(j)),t.r,t.n,t.log);
        }
        return true;
    }
    Sum whole(Tail t) {
        auto l = power(t.log,1);
        return mul(mul(t.c,pow(l,t.n)),exp(add(mul(t.e,l),t.r)));
    }
    /// For a sum of logarithms, or a difference of exponential functions, a sum that has the same sign.
    bool level(Sum s, out Sum other) {
        if (!s.known || s.parts.length < 2) return false;
        if (s.parts.length == 2 && !s.parts[0].powers.length && !s.parts[1].powers.length && (s.parts[0].factor+s.parts[1].factor).zero) {
            auto first = s.parts[0].factor > Q(0) ? 0 : 1;
            other = minus(Sum(s.parts[first].exponent),Sum(s.parts[1-first].exponent));
            return other.known;
        }
        Q least;
        Sum above, below;
        if (!logarithms(s,least,above,below)) return false;
        other = minus(above,below);
        return other.known;
    }
    /// A sum of logarithms is `least·log(above/below)`.
    bool logarithms(Sum s, out Q least, out Sum above, out Sum below) {
        foreach (p; s.parts) {
            if (p.powers.length != 1 || p.powers[0].n != 1 || p.exponent.length) return false;
            auto t = atoms[p.powers[0].atom], f = p.factor < Q(0) ? -p.factor : p.factor;
            if (t.kind != Atom.Kind.function_ || t.name != ".log") return false;
            if (least.zero || f < least) least = f;
        }
        above = below = number(1);
        foreach (p; s.parts) {
            auto f = p.factor/least, k = f < Q(0) ? -f : f, w = atoms[p.powers[0].atom].argument;
            if (!whole(k) || k > Q(8)) return false;
            auto n = k.toString.to!int;
            if (f > Q(0)) above = mul(above,pow(w,n)); else below = mul(below,pow(w,n));
        }
        return s.parts.length && above.known && below.known;
    }
    /// `s = factor·√square + rest` for the root of a sum that occurs in some parts of `s`.
    bool root(Sum s, out Sum factor, out Sum square, out Sum rest) {
        foreach (i, t; atoms) if (t.kind == Atom.Kind.function_ && t.name == ".sqrt") {
            Part[] with_, others;
            foreach (p; s.parts) {
                Power[] less;
                foreach (x; p.powers) if (x.atom != i) less ~= x;
                if (less.length < p.powers.length) with_ ~= Part(less,p.factor,p.exponent); else others ~= p;
            }
            if (!with_.length || !others.length) continue;
            factor = Sum(with_);
            square = t.argument;
            rest = Sum(others);
            return true;
        }
        return false;
    }
    // Powers of a number with positive fractional exponents, and beside these its inverses.
    private Sum above(Sum s) {
        bool lower(ref Part x) {
            return x.factor < Q(0) && !whole(x.factor) && x.powers.length == 1 && x.powers[0].n == 1 && !x.exponent.length &&
                atoms[x.powers[0].atom].kind == Atom.Kind.function_ && atoms[x.powers[0].atom].name == ".log";
        }
        bool some;
        foreach (ref p; s.parts) foreach (ref x; p.exponent) if (lower(x)) some = true;
        if (!some) return s;
        Part[] all;
        foreach (p; s.parts) {
            auto e = Sum.init;
            foreach (x; p.exponent) {
                if (lower(x)) {
                    auto n = 1-toward(x.factor), q = inverse(atoms[x.powers[0].atom].argument);
                    x.factor = x.factor+Q(n);
                    if (!q.known || q.parts.length != 1 || q.parts[0].exponent.length) return s;
                    foreach (_; 0 .. n) { p.powers = product(p.powers,q.parts[0].powers); p.factor = p.factor*q.parts[0].factor; }
                }
                e = add(e,Sum([x]));
            }
            all ~= Part(p.powers,p.factor,e.parts);
        }
        return collected(all);
    }
    /// The denominators that occur, and what is left if they are multiplied out.
    Sum numerator(Sum s, out Sum[] denominators) {
        s = above(s);
        if (!s.known) return s;
        for (;;) {
            size_t atom = size_t.max;
            int n;
            foreach (ref p; s.parts) foreach (x; p.powers) {
                auto inverted = atoms[x.atom].kind == Atom.Kind.inverse;
                if (atom != size_t.max && x.atom != atom) continue;
                auto k = inverted ? x.n : -x.n;
                if (k > n) { atom = x.atom; n = k; }
            }
            if (atom == size_t.max) return s;
            auto d = atoms[atom].kind == Atom.Kind.inverse ? atoms[atom].argument : power(atom,1);
            denominators ~= d;
            auto all = Sum.init;
            foreach (ref p; s.parts) {
                int k;
                Power[] rest;
                foreach (x; p.powers) if (x.atom == atom) k = atoms[atom].kind == Atom.Kind.inverse ? x.n : -x.n; else rest ~= x;
                all = add(all,mul(Sum([Part(rest,p.factor,p.exponent)]),pow(d,n-k)));
            }
            foreach (_; 1 .. n) denominators ~= d;
            s = all;
            if (!s.known) return s;
        }
    }

    /* As trees. */

    /// The tree of a sum in the first `depth` variables. The exponents that
    /// are quadratic in the last one of them are written as squares if `squares` is set.
    Data data(Sum s, size_t depth, bool squares = false) {
        assert(s.known);
        Data all = Data(".zero");
        foreach (p; s.parts) {
            lowered(p); // This can change the sign.
            auto x = data(p,depth,squares);
            auto negative = p.factor < Q(0);
            all = all.head == ".zero" ? (negative ? x.negated : x) : Data.of(negative ? ".sub" : ".add",all,x);
        }
        return all;
    }
    /// The same, where long sums have polynomials as the factors of the
    /// functions, and those with the same function everywhere.
    Data collected(Sum s, size_t depth) {
        Part[] fs;
        Sum[] ps;
        foreach (p; s.parts) {
            Power[] xs, gs;
            foreach (x; p.powers) if (atoms[x.atom].kind == Atom.Kind.variable) xs ~= x; else gs ~= x;
            size_t i;
            while (i < fs.length && !(fs[i].powers == gs && same(Sum(fs[i].exponent),Sum(p.exponent)))) ++i;
            if (i == fs.length) { fs ~= Part(gs,Q(1),p.exponent); ps ~= Sum.init; }
            ps[i] = add(ps[i],Sum([Part(xs,p.factor)]));
        }
        if (s.parts.length <= 12 && !(fs.length == 1 && s.parts.length > 1 && (fs[0].powers.length || fs[0].exponent.length))) return data(s,depth,true);
        Data[] above, below;
        foreach (i, p; ps) {
            lowered(fs[i]);
            if (fs[i].factor < Q(0)) p = negated(p);
            // The highest power has no sign, if there are others.
            auto degree = (ref Part x) { int n; foreach (y; x.powers) n += y.n; return n; };
            size_t top;
            foreach (j, ref x; p.parts) if (degree(x) > degree(p.parts[top])) top = j;
            auto negative = fs.length > 1 ? p.parts[top].factor < Q(0) : p.parts.all!(y => y.factor < Q(0));
            auto x = data(negative ? negated(p) : p,depth);
            if (fs[i].powers.length || fs[i].exponent.length) {
                auto f = data(fs[i],depth,true);
                x = x.head == ".one" ? f : Data.of(".mul",x,f);
            }
            if (negative) below ~= x; else above ~= x;
        }
        auto all = above.length ? above[0] : below[0].negated;
        foreach (x; above.length ? above[1 .. $] : null) all = Data.of(".add",all,x);
        foreach (x; above.length ? below : below[1 .. $]) all = Data.of(".sub",all,x);
        return all;
    }
    // Without its sign.
    private Data data(Part p, size_t depth, bool squares) {
        Data above, below;
        void times(ref Data all, Data x) { all = all.known ? Data.of(".mul",all,x) : x; }
        auto q = p.factor < Q(0) ? -p.factor : p.factor;
        if (!.numerator(q).one) times(above,Data.number(.numerator(q)));
        if (!.denominator(q).one) times(below,Data.number(.denominator(q)));
        foreach (x; p.powers) {
            auto inverted = atoms[x.atom].kind == Atom.Kind.inverse;
            auto y = inverted ? data(atoms[x.atom].argument,depth) : data(x.atom,depth);
            auto n = x.n < 0 ? -x.n : x.n;
            times((x.n < 0) == inverted ? above : below,n == 1 ? y : Data.of(".pow",y,Data(text(n))));
        }
        if (p.exponent.length) times(above,Data.of(".fn",Data(".exp"),squares ? squared(Sum(p.exponent),depth) : data(Sum(p.exponent),depth)));
        if (!above.known) above = Data(".one");
        return below.known ? Data.of(".div",above,below) : above;
    }
    // A root over its square is one over the root, and the reciprocal of a difference has no sign in front.
    private void lowered(ref Part p) {
        p.powers = p.powers.dup;
        if (p.factor < Q(0)) foreach (ref x; p.powers) {
            auto t = atoms[x.atom];
            if (t.kind != Atom.Kind.inverse || x.n%2 == 0 || t.argument.parts.length < 2) continue;
            auto less = negated(t.argument);
            if (less.parts[$-1].factor < Q(0)) continue;
            x.atom = place("i(" ~ key(less.parts) ~ ")",Atom(Atom.Kind.inverse,0,null,less));
            p.factor = -p.factor;
            break;
        }
        foreach (ref x; p.powers) {
            auto r = atoms[x.atom];
            if (r.kind != Atom.Kind.function_ || r.name != ".sqrt" || x.n != 1) continue;
            Q q;
            if (r.argument.number(q)) {
                if (rootsAbove || whole(p.factor/q) || !whole(Q(p.factor.denominator.to!string)/q)) continue;
                p.factor = p.factor*q;
                x.n = -1;
            } else if (r.argument.parts.length == 1) {
                // One atom.
                auto y = r.argument.parts[0].powers;
                if (y.length != 1 || y[0].n != 1 || r.argument.parts[0].exponent.length) continue;
                foreach (ref z; p.powers) if (z.atom == y[0].atom && z.n < 0) { ++z.n; x.n = -1; p.factor = p.factor*r.argument.parts[0].factor; break; }
            } else {
                foreach (ref z; p.powers) if (atoms[z.atom].kind == Atom.Kind.inverse && z.n > 0 && multiple(r.argument,atoms[z.atom].argument,q)) {
                    --z.n;
                    x.n = -1;
                    p.factor = p.factor*q;
                    break;
                }
            }
        }
        Power[] rest;
        foreach (x; p.powers) if (x.n) rest ~= x;
        p.powers = rest;
    }
    private static bool whole(Q q) { return Q(q.denominator.to!string).one; }
    private Data data(size_t atom, size_t depth) {
        auto a = atoms[atom];
        if (a.kind == Atom.Kind.variable) return Data.atom(depth-1-a.variable);
        if (a.name == ".pi") return Data.of(".fn",Data(a.name),Data(".zero"));
        return Data.of(".fn",Data(a.name),a.name == ".atan" ? quotient(a.argument,depth) : a.name == ".erf" ? fraction(a.argument,depth) : a.name == ".expint" ? squared(a.argument,depth) : data(a.argument,depth));
    }
    // A function that all parts have as a factor or as a denominator is written once.
    private Data quotient(Sum s, size_t depth) {
        if (s.parts.length < 2) return data(s,depth);
        Power[] common;
        foreach (x; s.parts[0].powers) if (atoms[x.atom].kind != Atom.Kind.variable || x.n < 0) common ~= x;
        Sum rest;
        foreach (p; s.parts) {
            Power[] others;
            size_t found;
            foreach (x; p.powers) if (common.canFind(x)) ++found; else others ~= x;
            if (found < common.length) return data(s,depth);
            rest.parts ~= Part(others,p.factor,p.exponent);
        }
        if (!common.length) return data(s,depth);
        auto x = data(rest,depth), y = data(Sum([Part(common,Q(1))]),depth);
        return y.head == ".div" && y.args[0].head == ".one" ? Data.of(".div",x,y.args[1]) : Data.of(".mul",x,y);
    }
    // The same if there is a variable in a denominator of all parts, so that the sign where this is zero is that of the numerator.
    private Data fraction(Sum s, size_t depth) {
        if (s.parts.length > 1) foreach (x; s.parts[0].powers) {
            auto t = atoms[x.atom];
            if (t.kind != Atom.Kind.inverse && (t.kind != Atom.Kind.variable || x.n > 0)) continue;
            bool all = true;
            foreach (p; s.parts[1 .. $]) all &= p.powers.canFind(x);
            if (all) return quotient(s,depth);
        }
        return data(s,depth);
    }
    // An exponent as a line, or as a square and a constant.
    private Data squared(Sum q, size_t depth) {
        Sum[] c;
        if (!depth || !polynomial(q,depth-1,c) || c.length < 2 || c.length > 3) return fraction(q,depth);
        auto x = Data.atom(0);
        Data times(Sum k, Data y) { return k.one ? y : same(k,number(-1)) ? y.negated : Data.of(".mul",data(k,depth),y); }
        Data plus(Data a, Sum b) { return b.zero ? a : Data.of(".add",a,data(b,depth)); }
        if (c.length == 2) return plus(times(c[1],x),c[0]);
        auto s = rationalized(shortened(over(c[1],scale(c[2],Q(-2))))), rest = shortened(minus(c[0],mul(c[2],mul(s,s))));
        if (!rest.known) return data(q,depth);
        return plus(times(shortened(c[2]),Data.of(".pow",s.zero ? x : Data.of(".sub",x,data(s,depth)),Data("2"))),rest);
    }
}
