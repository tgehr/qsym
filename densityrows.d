module qsym.densityrows;

import qsym.binding : Bindings, BoundOp;
import qsym.budget : Budget, Limit;
import qsym.elementary : Elementary;
import qsym.ir : Arena, Builtin, Rational, Term;
import qsym.openvalue : OpenEvaluation, pointProof;
import qsym.realterm : RealTerms, rationalForm;
import qsym.uniformreport : Interval, interval;
import std.array : join;
import std.conv : text;

@safe:

private enum ns = "Distribution.DensityRows.";

private string rat(Rational q) { return text("(",q.toString," : ℚ)"); }

/// The rational arguments of a pointwise observation. The regularity proof
/// refers to the actual row in the source, not an almost-everywhere density.
private struct Draw {
    Interval range;
    uint weight;

    string segment() const { return "(" ~ rat(range.lo) ~ ", " ~ rat(range.hi) ~ ")"; }

    string proof(Arena a, Bindings b, string[] names) {
        auto hp = OpenEvaluation(a,b,new RealTerms,names).uniform(weight,range.lo,range.hi);
        return hp.length ? "(" ~ ns ~ "weight " ~ segment ~ " " ~ rationalForm(range.lo).term ~ " " ~ rationalForm(range.hi).term ~ " rfl rfl " ~ hp ~ ")" : null;
    }
}

struct RowDensity {
    Rational value;
    string proof;
    Rational logarithm;
    bool missing;

    Term result(Arena a) {
        auto v = a.real_(value);
        return logarithm.zero ? v : a.mul(v,a.call(Builtin.logR,[a.real_(logarithm)]),true);
    }

    string witness(Arena a) {
        string literal(Rational q) {
            return text("(Numeric.calculate_sound ξ n",a.real_(q).id," ",rat(q)," rfl)");
        }
        if (missing) return "rfl";
        if (logarithm.zero) return literal(value);
        return "(" ~ ns ~ "scaledLog " ~ rat(value) ~ " " ~ rat(logarithm) ~
            " rfl " ~ literal(value) ~ " " ~ literal(logarithm) ~ ")";
    }
}

/// Bounded expansion of the finite difference in Uniform.Spline. Only make
/// a rewrite if we can build all witnesses of the row decomposition.
bool densityRows(Arena a, Bindings b, uint id, uint query, out RowDensity row) {
    auto input = b.node(b.at(query));
    if (input.op != BoundOp.scalar || !a.isNumber(a.at(input.data))) return false;
    auto z = a.number(a.at(input.data)).re;
    if (z.words > 32) return false;
    Draw[] draws;
    string[] segments, names;
    while (true) {
        auto d = b.node(b.at(id));
        if (d.op != BoundOp.distributionBind) break;
        Interval w;
        if (draws.length >= 8 || !interval(a,b,d.a,w)) return false;
        auto k = b.node(b.at(d.b));
        if (k.op != BoundOp.lambda) return false;
        auto rowWeight = b.node(b.at(d.a)).a;
        draws ~= Draw(w,b.node(b.at(rowWeight)).a);
        segments ~= draws[$-1].segment;
        names ~= text("u",names.length);
        id = k.a;
    }
    if (!draws.length || b.node(b.at(id)).op != BoundOp.distributionDirac) return false;
    auto hy = text(" (Numeric.calculate_sound ξ n",input.data," ",rat(z)," rfl)");
    auto first = draws[0].range;
    if (draws.length == 1) {
        auto hk = pointProof(a,b,id,names,"u0^2");
        if (!hk.length) return false;
        auto hp = draws[0].proof(a,b,null);
        if (!hp.length) return false;
        Rational root;
        if (z > Rational(0)) {
            try {
                if (!(new Elementary(a,new Budget(8192,16,128))).root(z,2,root)) return false;
            } catch (Limit) { return false; }
            Rational height(Rational x) {
                return first.lo <= x && x <= first.hi ? first.width.inverse : Rational(0);
            }
            row.value = (height(-root) + height(root)) / (Rational(2)*root);
        } else row.missing = z.zero && first.lo <= z && z <= first.hi;
        row.proof = ns ~ "squareAt " ~ segments[0] ~ " " ~ rat(z) ~ " " ~ rat(root) ~
            " rfl " ~ hp ~ " (fun u0 => " ~ hk ~ ")" ~ hy;
        return true;
    }
    if (draws.length == 2 && first.lo.zero) {
        auto second = draws[1].range;
        bool neg = second.hi.zero;
        auto hk = neg || second.lo.zero ? pointProof(a,b,id,names,"u0 * u1") : null;
        if (hk.length) {
            auto hp = draws[0].proof(a,b,null), hq = draws[1].proof(a,b,names[0..1]);
            if (!hp.length || !hq.length) return false;
            auto limit = first.width * second.width;
            auto t = neg ? -z : z;
            row.missing = z.zero;
            if (Rational(0) < t && t < limit) {
                row.value = limit.inverse;
                row.logarithm = limit / t;
            }
            row.proof = ns ~ "productAt " ~ rat(first.width) ~ " " ~ rat(second.width) ~
                (neg ? " true " : " false ") ~ rat(z) ~ " rfl rfl " ~ hp ~ " (fun u0 => " ~
                hq ~ ") (fun u0 u1 => " ~ hk ~ ")" ~ hy;
            return true;
        }
    }
    string[] sums = ["0"];
    foreach (x; names) sums ~= "(" ~ sums[$-1] ~ " + " ~ x ~ ")";
    auto hd = pointProof(a,b,id,names,sums[$-1]);
    if (!hd.length) return false;
    foreach_reverse (i,d; draws) {
        auto hp = d.proof(a,b,names[0..i]);
        if (!hp.length) return false;
        hd = "(" ~ ns ~ "draw " ~ segments[i] ~ " [" ~ segments[i+1..$].join(",") ~ "] " ~ sums[i] ~
            " " ~ hp ~ " (fun " ~ names[i] ~ " => " ~ hd ~ "))";
    }
    Rational difference(size_t i, Rational x) {
        if (i == draws.length) {
            if (x <= Rational(0)) return Rational(0);
            Rational v = Rational(1);
            foreach (j; 1 .. draws.length) v = v * x / Rational(j);
            return v;
        }
        auto w = draws[i].range;
        return (difference(i+1,x-w.lo) - difference(i+1,x-w.hi)) / w.width;
    }
    row.value = difference(0,z);
    row.proof = ns ~ "value [" ~ segments[0..$-2].join(",") ~ "] " ~ segments[$-2] ~ " " ~ segments[$-1] ~
        " " ~ rat(z) ~ " " ~ rat(row.value) ~ " rfl rfl " ~ hd ~ hy;
    return true;
}
