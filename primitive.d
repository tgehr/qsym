/// Antiderivatives of sums of products, for `cellintegral.d`.
module qsym.primitive;

import qsym.formalsum : Atom, Part, Power, Sum, Sums;
import qsym.ir : Rational;
import qsym.realdata : bessel, besselIndex, isBessel;

@safe:

private alias Q = Rational;

/// Integrals over one variable.
package final class Primitive {
    Sums a;
    size_t v;
    Sum x;
    uint fuel = 600;
    /// Whether functions without an antiderivative stand in the result, as
    /// `Sums.unknown`. These are their derivatives.
    bool partial;
    Sum[] left;
    private size_t old; // the ones before this belong to another variable

    this(Sums a, size_t v) { this.a = a; this.v = v; x = a.variable(v); }

    /// The derivative.
    Sum slope(Sum s) {
        if (!s.known || !a.has(s,v)) return s.known ? Sum.init : s;
        auto all = Sum.init;
        foreach (ref p; s.parts) {
            auto whole = Sum([p]);
            if (a.has(p.exponent,v)) all = a.add(all,a.mul(whole,slope(Sum(p.exponent))));
            foreach (f; p.powers) if (a.has(f.atom,v))
                all = a.add(all,a.scale(a.mul(a.mul(whole,Sum([Part([Power(f.atom,-1)],Q(1))])),slope(f.atom)),Q(f.n)));
        }
        return all;
    }
    private Sum slope(size_t i) {
        auto t = a.atoms[i];
        auto u = t.argument, y = Sum([Part([Power(i,1)],Q(1))]);
        if (t.kind == Atom.Kind.variable) return a.number(1);
        auto d = slope(u);
        if (t.kind == Atom.Kind.inverse) return a.negated(a.mul(d,a.mul(y,y)));
        switch (t.name) {
            case ".log": return a.over(d,u);
            case ".sqrt": return a.scale(a.mul(d,a.inverse(y)),Q(1)/Q(2));
            case ".erf": return a.mul(d,a.mul(a.over(a.number(2),a.sqrt(a.pi)),a.exp(a.negated(a.mul(u,u)))));
            case ".erfi": return a.mul(d,a.mul(a.over(a.number(2),a.sqrt(a.pi)),a.exp(a.mul(u,u))));
            case ".sin": return a.mul(d,a.function_(".cos",u));
            case ".cos": return a.negated(a.mul(d,a.function_(".sin",u)));
            case ".sinh": return a.mul(d,a.function_(".cosh",u));
            case ".cosh": return a.mul(d,a.function_(".sinh",u));
            case ".tanh": return a.mul(d,a.minus(a.number(1),a.mul(y,y)));
            case ".atan": return a.over(d,a.add(a.number(1),a.mul(u,u)));
            case ".expint": return a.negated(a.mul(d,a.over(a.exp(a.negated(u)),u)));
            default:
                if (!isBessel(t.name)) return Sum.none;
                auto n = besselIndex(t.name);
                auto next = a.function_(bessel(n+1),u);
                return a.negated(a.mul(d,n ? a.scale(a.add(a.function_(bessel(n-1),u),next),Q(1)/Q(2)) : next));
        }
    }

    /// `s = slope·x + rest`, where neither depends on the variable.
    bool line(Sum s, out Sum slope, out Sum rest) {
        Sum[] c;
        if (!a.polynomial(s,v,c) || c.length != 2) return false;
        slope = c[1];
        rest = c[0];
        return true;
    }

    // Partial fractions: products of several denominators that are lines are
    // sums over each of them, and only numbers are above a power of one.
    Sum fractions(Sum s) {
        for (;;) {
            if (!s.known || !fuel) return Sum.none;
            bool changed;
            foreach (i, ref p; s.parts) {
                // The denominators, of which the variable itself can be one.
                Sum[] ws;
                size_t[] at;
                int over;
                foreach (j, f; p.powers) {
                    auto t = a.atoms[f.atom];
                    if (t.kind == Atom.Kind.variable && t.variable == v) {
                        if (f.n < 0) { ws ~= x; at ~= j; } else over = f.n;
                    } else if (t.kind == Atom.Kind.inverse && a.has(t.argument,v)) {
                        Sum k, r;
                        if (!line(t.argument,k,r)) continue;
                        ws ~= t.argument;
                        at ~= j;
                    }
                }
                Sum other;
                Part drop(Part q, size_t j, int by) {
                    q.powers = q.powers.dup;
                    q.powers[j].n -= by;
                    if (!q.powers[j].n) q.powers = q.powers[0 .. j] ~ q.powers[j+1 .. $];
                    return q;
                }
                if (ws.length > 1) {
                    // 1/(w·u) = (a/w - c/u)/(a·d - c·b) for w = a·x + b and u = c·x + d.
                    Sum k, r, m, q;
                    line(ws[0],k,r);
                    line(ws[1],m,q);
                    auto d = a.inverse(a.minus(a.mul(k,q),a.mul(m,r)));
                    auto sign = (size_t n) => p.powers[at[n]].n > 0 ? 1 : -1;
                    other = a.mul(d,a.minus(a.mul(k,Sum([drop(p,at[1],sign(1))])),a.mul(m,Sum([drop(p,at[0],sign(0))]))));
                } else if (ws.length == 1 && over) {
                    // x/w = (1 - b/w)/a
                    Sum k, r;
                    line(ws[0],k,r);
                    auto j = at[0];
                    size_t place;
                    foreach (n, f; p.powers) if (a.atoms[f.atom].kind == Atom.Kind.variable && a.atoms[f.atom].variable == v) place = n;
                    auto less = drop(p,place,1);
                    size_t moved = less.powers.length < p.powers.length && place < j ? j-1 : j;
                    other = a.over(a.minus(Sum([drop(less,moved,1)]),a.mul(r,Sum([less]))),k);
                } else continue;
                --fuel;
                s = a.add(Sum(s.parts[0 .. i] ~ s.parts[i+1 .. $]),other);
                changed = true;
                break;
            }
            if (!changed) return s;
        }
    }

    Sum of(Sum s) {
        s = fractions(s);
        auto all = Sum.init;
        if (!s.known) return s;
        foreach (ref p; s.parts) {
            all = a.add(all,of(p));
            if (!all.known) return all;
        }
        return all;
    }
    private Sum of(Part p) {
        if (!fuel) return Sum.none;
        --fuel;
        // What does not depend on the variable stands in front.
        Part front = Part(null,p.factor), rest = Part(null,Q(1));
        int k;
        Power[] fs;
        foreach (f; p.powers) {
            auto t = a.atoms[f.atom];
            if (!a.has(f.atom,v)) front.powers ~= f;
            else if (t.kind == Atom.Kind.variable) { k = f.n; rest.powers ~= f; }
            else { fs ~= f; rest.powers ~= f; }
        }
        Sum[] e;
        auto done(Sum s) { return a.mul(Sum([front]),s); }
        Sum[] ofKind(string name, out Power f) {
            foreach (g; fs) if (a.atoms[g.atom].kind == Atom.Kind.function_ && a.atoms[g.atom].name == name) { f = g; return [a.atoms[g.atom].argument]; }
            return null;
        }
        Power f;
        // Without an antiderivative.
        Sum missing() {
            if (!partial) return Sum.none;
            auto s = Sum([rest]);
            auto i = old;
            while (i < left.length && !Sums.same(left[i],s)) ++i;
            if (i == left.length) left ~= s;
            return done(a.unknown(i,v));
        }
        if (a.has(p.exponent,v)) {
            Sum base, c, d;
            if (logarithm(p.exponent,base,c,d)) {
                rest.exponent = p.exponent;
                auto s = power(k,fs,base,c);
                return s.known ? done(a.mul(a.exp(d),s)) : missing;
            }
            // The zero of what is below becomes that of the variable.
            foreach (ref y; p.exponent) foreach (g; y.powers) {
                Sum m, r;
                auto t = a.atoms[g.atom];
                if (t.kind == Atom.Kind.inverse && line(t.argument,m,r)) return moved(p,a.over(r,m));
            }
            auto whole = a.polynomial(Sum(p.exponent),v,e);
            rest.exponent = p.exponent;
            if (!fs.length && (!whole || k < 0)) {
                auto s = single(k,Sum(p.exponent));
                return s.known ? done(s) : missing;
            }
            if (auto w = ofKind(".sqrt",f)) {
                // The root of a line becomes the variable.
                Sum m, r;
                return line(w[0],m,r) ? rooted(p,w[0],m,r) : missing;
            }
            if (!whole) return Sum.none;
        } else front.exponent = p.exponent;
        Part without(Power f) {
            Part q = Part(null,Q(1),rest.exponent);
            foreach (g; rest.powers) if (g.atom != f.atom) q.powers ~= g;
            return q;
        }
        if (!fs.length) {
            if (!e.length) return done(k == -1 ? a.log(a.sign(x) < 0 ? a.negated(x) : x) : a.scale(a.pow(x,k+1),Q(1)/Q(k+1)));
            return done(exponential(k,e));
        }
        auto u = ofKind(".erf",f);
        auto growing = !u.length;
        if (growing) u = ofKind(".erfi",f);
        if (u.length) {
            Sum c, b;
            auto y = Sum([Part([Power(f.atom,1)],Q(1))]);
            // The argument can have the root of a line, which becomes the variable.
            foreach (q; u[0].parts) foreach (g; q.powers) {
                Sum m, r;
                auto t = a.atoms[g.atom];
                if (t.name == ".sqrt" && line(t.argument,m,r)) return rooted(p,t.argument,m,r);
            }
            if (f.n < 0 || k < 0 || fs.length > 1 || !line(u[0],c,b)) return Sum.none;
            auto high = a.pow(y,f.n);
            // Of a function times the derivative of the power.
            auto beside = (Sum q) => of(a.scale(a.mul(q,a.mul(a.pow(y,f.n-1),slope(f.atom))),Q(f.n)));
            if (e.length < 3) {
                // By parts.
                auto q = e.length ? exponential(k,e) : a.scale(a.pow(x,k+1),Q(1)/Q(k+1));
                return done(a.minus(a.mul(q,high),beside(q)));
            }
            auto z = a.exp(Sum(rest.exponent));
            if (!k) {
                // The derivative of a power of erf or erfi.
                auto h = a.mul(u[0],u[0]), d = a.add(Sum(rest.exponent),growing ? a.negated(h) : h);
                if (a.has(d,v)) return missing;
                return done(a.mul(a.over(a.sqrt(a.pi),a.scale(c,Q(2*(f.n+1)))),a.mul(a.exp(d),a.pow(y,f.n+1))));
            }
            if (e.length > 3) return Sum.none;
            // For z = exp(c₀ + c₁·x + c₂·x²) the derivative of t = xᵏ⁻¹·z is 2·c₂·xᵏ·z + c₁·t + (k-1)·xᵏ⁻²·z.
            auto t = a.mul(a.pow(x,k-1),z);
            auto all = a.minus(a.mul(t,high),beside(t));
            if (!e[1].zero) all = a.minus(all,a.mul(e[1],of(a.mul(t,high))));
            if (k > 1) all = a.minus(all,a.scale(of(a.mul(a.mul(a.pow(x,k-2),z),high)),Q(k-1)));
            return done(a.over(all,a.scale(e[2],Q(2))));
        }
        if (ofKind(".atan",f).length) {
            // By parts.
            if (f.n != 1 || k < 0 || fs.length > 1 || e.length) return Sum.none;
            auto y = Sum([Part([Power(f.atom,1)],Q(1))]), q = a.scale(a.pow(x,k+1),Q(1)/Q(k+1));
            return done(a.minus(a.mul(q,y),of(a.mul(q,slope(f.atom)))));
        }
        if (auto w = ofKind(".log",f)) {
            if (f.n < 0 || e.length) return Sum.none;
            auto y = Sum([Part([Power(f.atom,1)],Q(1))]);
            auto d = fractions(a.over(slope(w[0]),w[0])), other = Sum([without(f)]);
            // A multiple of the derivative of the logarithm.
            if (d.known && d.parts.length == 1) {
                auto c = a.over(other,d);
                if (c.known && !a.has(c,v)) return done(a.scale(a.mul(c,a.pow(y,f.n+1)),Q(1)/Q(f.n+1)));
            }
            auto q = of(other);
            Sum m, r;
            Sum[] cs;
            if (!q.known) return q;
            // The integral that is zero where the argument is.
            if (line(w[0],m,r) && a.polynomial(q,v,cs)) q = a.minus(q,a.put(q,v,a.negated(a.over(r,m))));
            return done(a.minus(a.mul(q,a.pow(y,f.n)),of(a.scale(a.mul(fractions(a.mul(q,d)),a.pow(y,f.n-1)),Q(f.n)))));
        }
        if (auto w = ofKind(".sqrt",f)) {
            Sum m, r;
            if (e.length || f.n != 1) return Sum.none;
            // Powers of the argument, times its root.
            int j;
            foreach (g; fs) if (g.atom != f.atom) {
                auto t = a.atoms[g.atom];
                Q c;
                if (t.kind != Atom.Kind.inverse || !Sums.multiple(t.argument,w[0],c)) return Sum.none;
                foreach (_; 0 .. g.n) front.factor = front.factor*c.inverse;
                j -= g.n;
            }
            if (!line(w[0],m,r)) return done(radical(k,j,w[0]));
            if (k < 0) {
                Q c;
                if (!r.zero) return Sum.none;
                j += k;
                front = a.mul(Sum([front]),a.pow(m,-k)).parts[0];
                k = 0;
            }
            auto y = Sum([Part([Power(f.atom,1)],Q(1))]), all = Sum.init;
            // x = (w - r)/m
            Q choose = Q(1);
            foreach (i; 0 .. k+1) {
                auto c = a.scale(a.mul(a.pow(a.negated(r),k-i),a.pow(a.inverse(m),k)),choose);
                auto n = Q(2*(i+j)+3)/Q(2);
                all = a.add(all,a.scale(a.mul(a.over(c,m),a.mul(a.pow(w[0],i+j+1),y)),n.inverse));
                choose = choose*Q(k-i)/Q(i+1);
            }
            return done(all);
        }
        if (fs.length == 1 && a.atoms[fs[0].atom].kind == Atom.Kind.inverse && !e.length) {
            auto w = a.atoms[fs[0].atom].argument;
            auto n = fs[0].n;
            Sum m, r;
            if (line(w,m,r)) {
                if (k) return Sum.none;
                if (n == 1) return done(a.over(a.log(a.sign(w) < 0 ? a.negated(w) : w),m));
                return done(a.negated(a.over(a.pow(a.inverse(w),n-1),a.scale(m,Q(n-1)))));
            }
            Sum[] c;
            if (!a.polynomial(w,v,c) || c.length != 3) return Sum.none;
            return done(quotient(k,n,w,c));
        }
        return Sum.none;
    }

    // `e = c·log(w) + d` for a line w, where c and d do not depend on the variable.
    private bool logarithm(Part[] e, out Sum w, out Sum c, out Sum d) {
        size_t atom = size_t.max;
        foreach (ref p; e) {
            Power[] others;
            bool some;
            foreach (f; p.powers) {
                if (!a.has(f.atom,v)) { others ~= f; continue; }
                auto t = a.atoms[f.atom];
                Sum m, r;
                if (some || f.n != 1 || t.name != ".log" || atom != size_t.max && atom != f.atom || !line(t.argument,m,r)) return false;
                atom = f.atom;
                w = t.argument;
                some = true;
            }
            if (a.has(p.exponent,v)) return false;
            auto s = Sum([Part(others,p.factor,p.exponent)]);
            if (some) c = a.add(c,s); else d = a.add(d,s);
        }
        return atom != size_t.max;
    }
    // Of xᵏ·wᶜ with other powers of w and of its logarithm, for w = m·x + r
    private Sum power(int k, Power[] fs, Sum w, Sum c) {
        Sum m, r;
        line(w,m,r);
        auto front = a.inverse(m), log = a.log(w);
        int n;
        foreach (g; fs) {
            auto t = a.atoms[g.atom];
            Q q;
            if (t.kind == Atom.Kind.inverse && Sums.multiple(t.argument,w,q)) {
                foreach (_; 0 .. g.n) front = a.scale(front,q.inverse);
                c = a.minus(c,a.number(g.n));
            } else if (t.name == ".log" && Sums.same(t.argument,w) && g.n > 0) n = g.n;
            else return Sum.none;
        }
        if (k < 0) {
            if (!r.zero) return Sum.none;
            front = a.mul(front,a.pow(m,-k));
            c = a.add(c,a.number(k));
            k = 0;
        }
        front = a.mul(front,a.pow(a.inverse(m),k));
        // x = (w - r)/m
        auto all = Sum.init, choose = Q(1);
        foreach (i; 0 .. k+1) {
            auto e = a.add(c,a.number(i+1)), part = Sum.init;
            if (e.zero) part = a.scale(a.pow(log,n+1),Q(1)/Q(n+1));
            else {
                // By parts, for the powers of the logarithm.
                auto t = a.over(a.exp(a.mul(e,log)),e);
                foreach_reverse (l; 0 .. n+1) {
                    part = a.add(part,a.mul(t,a.pow(log,l)));
                    t = a.negated(a.scale(a.over(t,e),Q(l)));
                }
            }
            all = a.add(all,a.scale(a.mul(a.pow(a.negated(r),k-i),part),choose));
            choose = choose*Q(k-i)/Q(i+1);
        }
        return a.mul(front,all);
    }

    // Of xᵏ/wⁿ for w = c₀ + c₁·x + c₂·x²
    private Sum quotient(int k, int n, Sum w, Sum[] c) {
        if (!fuel) return Sum.none;
        --fuel;
        if (!n) return k < -1 ? Sum.none : k == -1 ? a.log(a.sign(x) < 0 ? a.negated(x) : x) : a.scale(a.pow(x,k+1),Q(1)/Q(k+1));
        // With other powers of x or w.
        auto less = (int k, int n) => quotient(k,n,w,c);
        if (k > 1) return a.over(a.minus(less(k-2,n-1),a.add(a.mul(c[1],less(k-1,n)),a.mul(c[0],less(k-2,n)))),c[2]);
        if (k < 0) return c[0].zero ? Sum.none : a.over(a.minus(less(k,n-1),a.add(a.mul(c[1],less(k+1,n)),a.mul(c[2],less(k+2,n)))),c[0]);
        auto twice = a.scale(c[2],Q(2));
        if (k) {
            auto s = n > 1 ? a.negated(a.scale(a.pow(a.inverse(w),n-1),Q(1)/Q(n-1))) : a.log(a.sign(w) < 0 ? a.negated(w) : w);
            return a.over(c[1].zero ? s : a.minus(s,a.mul(c[1],less(0,n))),twice);
        }
        auto y = a.add(a.mul(twice,x),c[1]), d = a.minus(a.scale(a.mul(c[0],c[2]),Q(4)),a.mul(c[1],c[1]));
        if (n > 1) return d.zero ? Sum.none : a.over(a.add(a.mul(y,a.pow(a.inverse(w),n-1)),a.scale(a.mul(c[2],less(0,n-1)),Q(4*n-6))),a.scale(d,Q(n-1)));
        // c₂·((x + h)² + r²), or the product of two lines
        auto side = a.sign(d);
        if (!side) return Sum.none;
        auto root = a.sqrt(side > 0 ? d : a.negated(d));
        if (side > 0) return a.over(a.scale(a.function_(".atan",a.over(y,root)),Q(2)),root);
        auto t = a.over(a.minus(y,root),a.add(y,root));
        return a.over(a.log(a.sign(t) < 0 ? a.negated(t) : t),root);
    }

    // Of xᵏ·qʲ·√q for a polynomial q of degree two
    private Sum radical(int k, int j, Sum q) {
        Sum[] c;
        if (k < 0 || !a.polynomial(q,v,c) || c.length != 3) return Sum.none;
        auto y = a.sqrt(q);
        if (j == -2) {
            // The derivative of (α·x + β)/√q is 1/(q·√q) or x/(q·√q). Other powers have q as a factor.
            if (k > 1) return a.over(a.minus(radical(k-2,-1,q),a.add(a.mul(c[1],radical(k-1,j,q)),a.mul(c[0],radical(k-2,j,q)))),c[2]);
            auto d = a.minus(a.scale(a.mul(c[0],c[2]),Q(4)),a.mul(c[1],c[1]));
            auto top = k ? a.negated(a.add(a.mul(c[1],x),a.scale(c[0],Q(2)))) : a.add(a.scale(a.mul(c[2],x),Q(2)),c[1]);
            return a.scale(a.over(top,a.mul(d,y)),Q(2));
        }
        if (j < -2) return Sum.none;
        // The integrals of xⁿ/√q, one after the other.
        Sum[] all;
        auto next() {
            auto n = cast(int)all.length;
            if (!n) return reciprocal(c,y);
            auto s = a.minus(a.mul(a.pow(x,n-1),y),a.scale(a.mul(c[1],all[n-1]),Q(2*n-1)/Q(2)));
            if (n > 1) s = a.minus(s,a.scale(a.mul(c[0],all[n-2]),Q(n-1)));
            return a.over(s,a.scale(c[2],Q(n)));
        }
        Sum[] cs;
        auto sum = Sum.init;
        if (!a.polynomial(a.mul(a.pow(x,k),a.pow(q,j+1)),v,cs)) return Sum.none;
        foreach (d; cs) {
            all ~= next();
            sum = a.add(sum,a.mul(d,all[$-1]));
        }
        return sum;
    }
    // Of 1/√q
    private Sum reciprocal(Sum[] c, Sum y) {
        auto k = a.sign(c[2]);
        if (k > 0) {
            // The derivative of log(s·x + c₁/(2·s) + √q) is s/√q for s = √c₂.
            auto s = a.sqrt(c[2]);
            auto t = a.add(a.add(a.mul(s,x),a.over(c[1],a.scale(s,Q(2)))),y);
            return a.over(a.log(a.sign(t) < 0 ? a.negated(t) : t),s);
        }
        if (!k) return Sum.none;
        // The derivative of atan(s·(x - h)/√q) is s/√q for s = √-c₂ and the maximum of q at h.
        auto s = a.sqrt(a.negated(c[2]));
        return a.over(a.function_(".atan",a.over(a.mul(s,a.add(x,a.over(c[1],a.scale(c[2],Q(2))))),y)),s);
    }

    // Of a function of x + h
    private Sum moved(Part p, Sum h) { return changed(a.add(x,h),() => a.put(Sum([p]),v,a.minus(x,h))); }
    // Of a function of √w for w = m·x + r
    private Sum rooted(Part p, Sum w, Sum m, Sum r) {
        return changed(a.sqrt(w),() => a.mul(a.put(Sum([p]),v,a.over(a.minus(a.mul(x,x),r),m)),a.scale(a.over(x,m),Q(2))));
    }
    // By another function that has the new variable for the first one, which is `to` before.
    private Sum changed(Sum to, scope Sum delegate() @safe other) {
        auto at = a.at, signs = a.signs, before = old, d = slope(to);
        a.at = at[0 .. v] ~ a.value(to) ~ at[v+1 .. $];
        a.signs = null;
        old = left.length;
        auto s = of(other());
        auto some = a.signs;
        a.at = at;
        a.signs = signs;
        foreach (y; some) a.signs ~= a.put(y,v,to);
        foreach (ref y; left[old .. $]) y = a.mul(d,a.put(y,v,to));
        old = before;
        return a.put(s,v,to);
    }

    // Of xᵏ·exp(c + g·xⁿ), where both powers can be negative
    private Sum single(int k, Sum e) {
        int m, n;
        foreach (ref p; e.parts) foreach (f; p.powers) if (a.atoms[f.atom].kind == Atom.Kind.variable && a.atoms[f.atom].variable == v && f.n < -m) m = -f.n;
        Sum[] c;
        Sum g;
        if (!a.polynomial(a.mul(e,a.pow(x,m)),v,c)) return Sum.none;
        foreach (i, y; c) if (i != m && !y.zero) {
            if (n) return Sum.none;
            n = cast(int)i-m;
            g = y;
        }
        auto front = a.exp(c.length > m ? c[m] : Sum.init), y = a.exp(e);
        // The integral of xʲ⁻¹·y. The derivative of xʲ·y is j·xʲ⁻¹·y + n·g·xʲ⁺ⁿ⁻¹·y.
        Sum by(int j) {
            if (!fuel) return Sum.none;
            --fuel;
            if (!j) return a.scale(a.mul(front,a.function_(".expint",a.negated(a.mul(g,a.pow(x,n))))),Q(-1)/Q(n));
            if (j == n) return a.over(y,a.scale(g,Q(n)));
            if (2*j == n && (n == 2 || n == -2)) {
                auto up = a.sign(g);
                if (!up) return Sum.none;
                auto root = a.sqrt(up > 0 ? g : a.negated(g));
                return a.mul(a.over(a.sqrt(a.pi),a.scale(root,Q(n))),a.mul(front,a.function_(up > 0 ? ".erfi" : ".erf",a.mul(root,a.pow(x,j)))));
            }
            if (j%n && (n != 2 && n != -2)) return Sum.none;
            // The other side of these is reached from one of the integrals above.
            if (n > 0 ? j > 0 : j < 0) return a.over(a.minus(a.mul(a.pow(x,j-n),y),a.scale(by(j-n),Q(j-n))),a.scale(g,Q(n)));
            return a.scale(a.minus(a.mul(a.pow(x,j),y),a.mul(a.scale(g,Q(n)),by(j+n))),Q(1)/Q(j));
        }
        return n ? by(k+1) : Sum.none;
    }

    // Of xᵏ·exp(c₀ + c₁·x + c₂·x²), or with only one power of x beside c₀
    private Sum exponential(int k, Sum[] c) {
        auto e = c[0];
        foreach (i; 1 .. c.length) e = a.add(e,a.mul(c[i],a.pow(x,cast(int)i)));
        auto y = a.exp(e);
        if (c.length > 3) {
            auto m = cast(int)c.length-1;
            foreach (d; c[1 .. $-1]) if (!d.zero) return Sum.none;
            if ((k+1)%m) return Sum.none;
            // The derivative of xʲ·y is j·xʲ⁻¹·y + m·cₘ·xʲ⁺ᵐ⁻¹·y.
            auto all = Sum.init, t = a.over(y,a.scale(c[$-1],Q(m)));
            for (auto j = k+1-m; j >= 0; j -= m) {
                all = a.add(all,a.mul(t,a.pow(x,j)));
                t = a.negated(a.scale(a.over(t,a.scale(c[$-1],Q(m))),Q(j)));
            }
            return all;
        }
        if (c.length == 2) {
            auto all = Sum.init, t = a.over(y,c[1]);
            foreach (i; 0 .. k+1) {
                all = a.add(all,a.mul(t,a.pow(x,k-i)));
                t = a.negated(a.scale(a.over(t,c[1]),Q(k-i)));
            }
            return all;
        }
        // c₂·(x-s)² is the exponent without a number.
        auto up = a.sign(c[2]);
        if (!up) return Sum.none;
        auto root = a.sqrt(up > 0 ? c[2] : a.negated(c[2])), s = a.negated(a.over(c[1],a.scale(c[2],Q(2))));
        auto first = a.mul(a.over(a.sqrt(a.pi),a.scale(root,Q(2))),a.mul(a.exp(a.minus(c[0],a.mul(c[2],a.mul(s,s)))),a.function_(up > 0 ? ".erfi" : ".erf",a.mul(root,a.minus(x,s)))));
        // The derivative of xⁱ⁻¹·y is (i-1)·xⁱ⁻²·y + (c₁+2·c₂·x)·xⁱ⁻¹·y.
        auto before = Sum.init, now = first;
        foreach (i; 1 .. k+1) {
            auto next = a.over(a.minus(a.minus(a.mul(a.pow(x,i-1),y),a.mul(c[1],now)),a.scale(before,Q(i-1))),a.scale(c[2],Q(2)));
            before = now;
            now = next;
        }
        return now;
    }
}

unittest {
    import qsym.realdata : Data;
    import std.conv : text;
    import std.exception : enforce;
    import std.math : abs;
    // Two variables: the innermost one is integrated.
    void check(string s, real y = 0.7L, real x = 0.3L) {
        auto a = new Sums;
        a.at = [y,x];
        auto w = a.read(Data.read(s),2);
        auto p = new Primitive(a,1);
        auto f = p.of(w);
        enforce(w.known && f.known,"no antiderivative of " ~ s);
        foreach (at; [x,x*1.01L]) {
            a.at = [y,at];
            auto d = a.value(p.slope(f)), e = a.value(w);
            enforce(abs(d-e) <= 1e-9L*(1+abs(e)),text("wrong antiderivative of ",s,": ",d," for ",e));
        }
        a.at = [y,x];
        // The tree has the same value.
        auto g = a.read(a.data(f,2,true),2);
        enforce(abs(a.value(g)-a.value(f)) <= 1e-9L*(1+abs(a.value(f))),"wrong tree of the antiderivative of " ~ s);
    }
    enum x = "(.atom 0)", y = "(.atom 1)";
    check("(.pow (.atom 0) 3)");
    check("(.inv " ~ x ~ ")");
    check("(.inv " ~ x ~ ")",0.7L,-0.4L);
    check("(.div (.pow " ~ y ~ " 2) (.mul " ~ x ~ " (.add " ~ x ~ " " ~ y ~ ")))");
    check("(.div (.pow " ~ x ~ " 3) (.pow (.add (.mul (.nat 2) " ~ x ~ ") .one) 2))");
    check("(.fn .log " ~ x ~ ")");
    check("(.mul " ~ x ~ " (.fn .log (.add " ~ x ~ " " ~ y ~ ")))");
    check("(.div (.fn .log (.div " ~ y ~ " " ~ x ~ ")) " ~ x ~ ")");
    check("(.div (.pow (.fn .log " ~ x ~ ") 2) " ~ x ~ ")");
    check("(.mul " ~ x ~ " (.pow (.fn .log " ~ x ~ ") 2))");
    check("(.fn .sqrt (.sub " ~ y ~ " " ~ x ~ "))");
    foreach (c; ["(.div .one (.nat 3))","(.div (.neg (.nat 4)) (.nat 5))",y,"(.neg .one)"]) foreach (w; [x,"(.sub (.nat 2) (.mul " ~ y ~ " " ~ x ~ "))"]) {
        enum power = (string c, string w) => "(.fn .exp (.add (.mul " ~ c ~ " (.fn .log " ~ w ~ ")) " ~ y ~ "))";
        check(power(c,w));
        check("(.mul (.pow " ~ x ~ " 2) " ~ power(c,w) ~ ")");
        check("(.mul (.div " ~ x ~ " (.pow " ~ w ~ " 2)) (.mul (.pow (.fn .log " ~ w ~ ") 2) " ~ power(c,w) ~ "))");
    }
    check("(.mul (.pow " ~ x ~ " 2) (.fn .sqrt (.add " ~ y ~ " (.mul (.nat 3) " ~ x ~ "))))");
    check("(.div (.add .one " ~ x ~ ") (.fn .sqrt " ~ x ~ "))");
    foreach (w; ["(.sub " ~ y ~ " (.pow " ~ x ~ " 2))","(.add (.pow " ~ x ~ " 2) (.sub " ~ x ~ " (.div " ~ y ~ " (.nat 4))))","(.sub (.add .one " ~ x ~ ") (.mul (.nat 3) (.pow " ~ x ~ " 2)))"]) {
        check("(.div .one (.fn .sqrt " ~ w ~ "))");
        check("(.fn .sqrt " ~ w ~ ")");
        check("(.div (.add (.pow " ~ x ~ " 3) .one) (.fn .sqrt " ~ w ~ "))");
        check("(.div (.add (.pow " ~ x ~ " 2) .one) (.mul " ~ w ~ " (.fn .sqrt " ~ w ~ ")))");
    }
    check("(.fn .exp (.sub " ~ y ~ " (.mul (.nat 2) " ~ x ~ ")))");
    check("(.mul (.pow " ~ x ~ " 2) (.fn .exp (.mul " ~ y ~ " " ~ x ~ ")))");
    check("(.fn .exp (.neg (.div (.pow (.sub " ~ x ~ " " ~ y ~ ") 2) (.nat 2))))");
    check("(.mul (.pow " ~ x ~ " 3) (.fn .exp (.neg (.pow (.sub (.mul " ~ x ~ " " ~ y ~ ") .one) 2))))");
    check("(.fn .erf (.sub (.mul (.nat 3) " ~ x ~ ") " ~ y ~ "))");
    check("(.mul " ~ x ~ " (.fn .erfc (.sub " ~ y ~ " " ~ x ~ ")))");
    check("(.mul (.pow " ~ x ~ " 3) (.fn .exp (.add (.pow " ~ x ~ " 2) (.sub " ~ x ~ " " ~ y ~ "))))");
    check("(.mul " ~ x ~ " (.fn .erfi (.sub (.mul (.nat 2) " ~ x ~ ") " ~ y ~ ")))");
    check("(.mul (.fn .erfi " ~ x ~ ") (.fn .exp (.pow " ~ x ~ " 2)))");
    check("(.mul (.pow " ~ x ~ " 2) (.fn .atan (.sub (.mul (.nat 2) " ~ x ~ ") " ~ y ~ ")))");
    check("(.mul " ~ x ~ " (.fn .log (.add .one (.pow (.sub " ~ x ~ " " ~ y ~ ") 2))))");
    check("(.mul (.fn .erf (.div " ~ x ~ " (.nat 2))) (.fn .exp (.neg (.div (.pow " ~ x ~ " 2) (.nat 4)))))");
    enum bell = "(.fn .exp (.neg (.div (.pow " ~ x ~ " 2) (.nat 2))))", step = "(.fn .erf (.div " ~ x ~ " (.fn .sqrt (.nat 2))))";
    check("(.mul (.pow " ~ x ~ " 2) (.mul " ~ bell ~ " (.pow " ~ step ~ " 2)))");
    check("(.mul (.pow " ~ x ~ " 3) (.mul " ~ bell ~ " (.fn .erf (.add " ~ x ~ " " ~ y ~ "))))");
    check("(.mul " ~ x ~ " (.pow " ~ step ~ " 2))");
    check("(.mul (.fn .exp (.mul " ~ y ~ " " ~ x ~ ")) (.fn .erf (.sub " ~ x ~ " " ~ y ~ ")))");
    check("(.mul (.pow " ~ x ~ " 5) (.fn .exp (.sub " ~ y ~ " (.pow " ~ x ~ " 3))))");
    foreach (n; 1 .. 4) foreach (top; ["(.pow " ~ x ~ " 2)",".one"]) foreach (e; ["(.div (.neg " ~ y ~ ") (.pow " ~ x ~ " 2))","(.sub " ~ y ~ " (.mul (.nat 3) (.pow " ~ x ~ " 2)))","(.div (.neg " ~ y ~ ") " ~ x ~ ")","(.add " ~ y ~ " " ~ x ~ ")"])
        check("(.mul (.div " ~ top ~ " (.pow " ~ x ~ (n == 1 ? " 1" : n == 2 ? " 2" : " 3") ~ ")) (.fn .exp " ~ e ~ "))");
    check("(.div (.fn .exp (.neg (.div " ~ y ~ " (.pow " ~ x ~ " 3)))) " ~ x ~ ")");
    check("(.div (.fn .exp (.neg (.div " ~ y ~ " " ~ x ~ "))) (.fn .sqrt " ~ x ~ "))");
    check("(.div (.fn .erf (.fn .sqrt (.mul " ~ y ~ " " ~ x ~ "))) (.fn .sqrt " ~ x ~ "))");
    check("(.mul (.fn .sqrt (.add (.mul (.nat 2) " ~ x ~ ") " ~ y ~ ")) (.fn .exp (.sub " ~ y ~ " (.mul (.nat 3) " ~ x ~ "))))");
    check("(.div (.fn .exp (.neg (.div " ~ y ~ " (.pow (.sub " ~ x ~ " (.nat 2)) 2)))) (.sub " ~ x ~ " (.nat 2)))");
    check("(.div .one (.add (.pow " ~ x ~ " 2) (.add " ~ x ~ " (.nat 5))))");
    check("(.div " ~ x ~ " (.add (.mul (.nat 3) (.pow " ~ x ~ " 2)) .one))");
    foreach (w; ["(.add .one (.pow " ~ x ~ " 2))","(.sub (.pow " ~ x ~ " 2) (.add " ~ x ~ " " ~ y ~ "))"]) {
        check("(.div (.pow " ~ x ~ " 4) " ~ w ~ ")");
        check("(.div .one (.pow " ~ w ~ " 3))");
        check("(.div (.add " ~ x ~ " " ~ y ~ ") (.pow " ~ w ~ " 2))");
        check("(.div .one (.mul " ~ x ~ " " ~ w ~ "))");
    }
}
