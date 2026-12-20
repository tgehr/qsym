module qsym.splinereport;

import qsym.binding : BoundOp;
import qsym.gaussianreport : returnsSum;
import qsym.collected : Collected;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Rational, Term;
import qsym.types : TypeKind;
import qsym.uniformreport : Interval, interval;

@safe:

struct SplineReport {
    Collected law;
    string tactic;
    string massTactic = "qsym_spline_mass";
    Interval box; // exact support for a single affine image
}

private struct Knot { Rational x, coefficient; }

/// Bound only the size of the *expanded display*. A large polynomial
/// stays in the exact finite-difference basis used by Uniform.Spline.
/// In particular no number of integration variables or knots disqualifies
/// a density, and distinct widths need not enumerate all endpoint subsets.
private enum expandedBytes = 32*1024;

package string fresh(string name, string used) {
    import std.string : indexOf;
    while (used.indexOf(name) >= 0) name ~= "'";
    return name;
}

private string displacement(Rational x) {
    return x.zero ? "" : x < Rational(0) ? "+" ~ (-x).toString : "-" ~ x.toString;
}

/// The binomial expansion of n equal-width differences. At the upper
/// endpoint the omitted last power is zero (degree ≥ 1).
package string equalWidths(string n, string degree, string lower, string upper,
                           Rational width, string used) {
    auto k = fresh("k",used);
    auto shift = lower == "0" ? "" : "-(" ~ lower ~ ")";
    auto step = width.one ? k : width.toString ~ "·" ~ k;
    auto factor = width.one ? degree ~ "!" : "(" ~ degree ~ "!·(" ~ width.toString ~ ")^" ~ n ~ ")";
    return "([" ~ lower ~ "≤@axis@∧@axis@≤" ~ upper ~ "]·(∑(" ~ k ~ ":ℕ). [" ~ k ~ "<" ~ n ~
        "]·(-1)^" ~ k ~ "·choose(" ~ n ~ "," ~ k ~ ")·max(@axis@" ~ shift ~ "-" ~ step ~
        ",0)^" ~ degree ~ ")/" ~ factor ~ ")";
}

private string endpoints(string n, string degree, string origin, string widths, string factor,
                         string used, Interval[] extra = null) {
    auto bit = fresh("b",used), i = fresh("i",used);
    auto sum = "(∑(" ~ i ~ ":ℕ). [" ~ i ~ "<" ~ n ~ "]·" ~ bit ~ "[" ~ i ~ "]";
    import std.string : replace;
    auto shift = origin == "0" ? "" : "-(" ~ origin ~ ")";
    auto z = "@axis@" ~ shift ~ "-" ~ sum ~ "·" ~ widths.replace("@i@",i) ~ ")";
    auto body = differences(z,degree,extra,used ~ bit ~ i);
    auto volume = Rational(1);
    foreach (w; extra) volume = volume*w.width;
    if (!volume.one) factor ~= "·" ~ volume.toString;
    return "((∑(" ~ bit ~ ":𝔹^" ~ n ~ "). (-1)^" ~ sum ~ ")·" ~ body ~ ")/(" ~ degree ~ "!·" ~ factor ~ "))";
}

/// Merge a signed set of endpoints with a copy shifted by the next
/// interval. A null result asks the caller to keep the differences factored.
private Knot[] difference(Knot[] knots, Interval box) {
    Knot[] next;
    size_t l, r;
    while (l < knots.length || r < knots.length) {
        if (next.length > expandedBytes/16) return null;
        if (r == knots.length || (l < knots.length && knots[l].x+box.lo < knots[r].x+box.hi)) {
            next ~= Knot(knots[l].x+box.lo,knots[l].coefficient);
            ++l;
        } else if (l == knots.length || knots[r].x+box.hi < knots[l].x+box.lo) {
            next ~= Knot(knots[r].x+box.hi,-knots[r].coefficient);
            ++r;
        } else {
            auto c = knots[l].coefficient - knots[r].coefficient;
            if (!c.zero) next ~= Knot(knots[l].x+box.lo,c);
            ++l;
            ++r;
        }
    }
    return next;
}

/// Apply a finite collection of additional endpoint differences to a
/// truncated power. Keep the inner polynomial small even when none of
/// the shifts coincide. The lower endpoint is already in the argument.
private string differences(string z, string degree, Interval[] extra, string used) {
    import std.array : appender;
    if (!extra.length) return "max(" ~ z ~ ",0)^" ~ degree;
    auto knots = [Knot(Rational(0),Rational(1))];
    foreach (w; extra) {
        knots = difference(knots,Interval(Rational(0),w.width));
        if (!knots.length) break;
    }
    auto outp = appender!string();
    foreach (k; knots) {
        auto c = k.coefficient;
        if (c < Rational(0)) { outp.put("-"); c = -c; }
        else if (outp.data.length) outp.put("+");
        if (!c.one) outp.put(c.toString ~ "·");
        outp.put("max(" ~ z ~ displacement(k.x) ~ ",0)^" ~ degree);
        if (outp.data.length > expandedBytes) break;
    }
    if (outp.data.length && outp.data.length <= expandedBytes)
        return "(" ~ outp.data ~ ")";
    return vertexSum(z,extra,used,x => "max(" ~ x ~ ",0)^" ~ degree);
}

/// Evaluate a signed difference at the upper vertices. The caller
/// includes the lower endpoints in z and supplies the primitive.
package string vertexSum(string z, Interval[] boxes, string used,
                         scope string delegate(string) @safe kernel) {
    import std.array : join;
    import std.conv : text;
    import std.algorithm : all;
    auto n = boxes.length;
    if (!n) return kernel(z);
    auto width = boxes[0].width;
    if (boxes.all!(w => w.width == width)) {
        auto k = fresh("k",used);
        auto step = width.one ? k : width.toString ~ "·" ~ k;
        return text("(∑(",k,":ℕ). [",k,"≤",n,"]·(-1)^",k,"·choose(",n,",",k,")·",
                    kernel(z ~ "-" ~ step),")");
    }
    string[] widths;
    foreach (w; boxes) widths ~= w.width.toString;
    auto b = fresh("b",used), i = fresh("i",used);
    auto sum = text("(∑(",i,":ℕ). [",i,"<",n,"]·",b,"[",i,"]");
    auto delta = text(sum,"·[",widths.join(","),"][",i,"])");
    return text("(∑(",b,":𝔹^",n,"). (-1)^",sum,")·",kernel(z ~ "-" ~ delta),")");
}

/// The repeated width contributes one binomial sum. Its last term
/// vanishes at the upper endpoint only if no other widths remain.
private string grouped(string n, string degree, string lo, string hi,
                       Rational width, Interval[] extra, string used) {
    if (!extra.length) return equalWidths(n,degree,lo,hi,width,used);
    auto k = fresh("k",used);
    auto shift = lo == "0" ? "" : "-(" ~ lo ~ ")";
    auto step = width.one ? k : width.toString ~ "·" ~ k;
    auto z = "@axis@" ~ shift ~ "-" ~ step;
    auto body = differences(z,degree,extra,used ~ k);
    auto volume = Rational(1);
    foreach (w; extra) volume = volume*w.width;
    auto factor = degree ~ "!";
    if (!width.one) factor ~= "·(" ~ width.toString ~ ")^" ~ n;
    if (!volume.one) factor ~= "·" ~ volume.toString;
    if (factor != degree ~ "!") factor = "(" ~ factor ~ ")";
    return "([" ~ lo ~ "≤@axis@∧@axis@≤" ~ hi ~ "]·(∑(" ~ k ~ ":ℕ). [" ~ k ~ "≤" ~ n ~
        "]·(-1)^" ~ k ~ "·choose(" ~ n ~ "," ~ k ~ ")·" ~ body ~ ")/" ~ factor ~ ")";
}

private string factored(Interval[] boxes, Rational origin, string used) {
    import std.conv : text;
    import std.array : join;
    // Select the largest equal-width family without expanding the
    // polynomial. Identical widths can have different lower endpoints.
    size_t[string] copies;
    size_t best;
    Rational common;
    auto upper = origin;
    string[] widths;
    auto volume = Rational(1);
    foreach (box; boxes) {
        origin = origin + box.lo;
        upper = upper+box.hi;
        auto name = box.width.toString;
        widths ~= name;
        auto copiesOfWidth = ++copies[name];
        if (copiesOfWidth > best) { best = copiesOfWidth; common = box.width; }
        volume = volume * box.width;
    }
    if (best > 1) {
        Interval[] extra;
        foreach (box; boxes) if (box.width != common) extra ~= box;
        return grouped(text(best),text(boxes.length-1),origin.toString,upper.toString,common,extra,used);
    }
    return endpoints(text(boxes.length),text(boxes.length-1),origin.toString,
                     "[" ~ widths.join(",") ~ "][@i@]",volume.toString,used);
}

/// Translate and merge sorted lists of truncated powers. Coalesce equal
/// widths by Pascal's identity in a single pass, even for shifted boxes.
package string density(Interval[] boxes, Rational origin, string used, bool expandedLinear = false) {
    import std.conv : to, text;
    import std.array : appender;
    auto lower = origin, upper = origin;
    auto width = boxes[0].width;
    bool equal = true;
    foreach (box; boxes) {
        lower = lower + box.lo;
        upper = upper + box.hi;
        equal &= width == box.width;
    }
    auto count = boxes.length;
    string compact() {
        if (equal) return equalWidths(text(count),text(count-1),lower.toString,upper.toString,width,used);
        return factored(boxes,origin,used);
    }
    if (count > expandedBytes/count) return compact();
    auto denominator = Rational(1);
    Knot[] knots;
    if (equal) {
        auto c = Rational(1), knot = lower;
        foreach (i; 0..count) {
            knots ~= Knot(knot,c);
            knot = knot + width;
            denominator = denominator * width;
            if (i) denominator = denominator * Rational(cast(long)i);
            c = -c * Rational(cast(long)(count-i)) / Rational(cast(long)(i+1));
        }
    } else {
        knots = [Knot(origin,Rational(1))];
        foreach (i, box; boxes) {
            denominator = denominator * box.width;
            if (i) denominator = denominator * Rational(cast(long)i);
            knots = difference(knots,box);
            if (!knots.length) return compact();
        }
        knots.length--;
    }
    auto outp = appender!string();
    auto hi = upper.toString;
    // A conditioned sum is commonly displayed in linear pieces. List
    // integer breakpoints before the fractional ones, and otherwise
    // retain the increasing order of the finite differences.
    if (expandedLinear) {
        import std.algorithm : sort;
        knots.sort!((u,v) => u.x.integral != v.x.integral ? u.x.integral : u.x < v.x);
    }
    foreach (k; knots) {
        auto c = k.coefficient / denominator;
        auto z = k.x.zero ? "@axis@" : "(@axis@" ~ displacement(k.x) ~ ")";
        auto power = count == 2 ? z : z ~ "^" ~ to!string(count-1);
        if (expandedLinear && count == 2) {
            auto d = -c*k.x;
            auto u = c < Rational(0) ? -c : c;
            auto term = u.one ? "@axis@" : u.integral ? u.toString ~ "·@axis@" : "@axis@·(" ~ u.toString ~ ")";
            if (c < Rational(0)) term = "-" ~ term;
            if (!d.zero) term ~= (d < Rational(0) ? "" : "+") ~ d.toString;
            power = "(" ~ term ~ ")";
        } else if (!c.one) power = "(" ~ c.toString ~ "·" ~ power ~ ")";
        if (outp.data.length) outp.put("+");
        outp.put("[" ~ k.x.toString ~ "≤@axis@∧@axis@≤" ~ hi ~ "]·" ~ power);
        if (outp.data.length > expandedBytes) return compact();
    }
    return "(" ~ outp.data ~ ")";
}

/// A real computation with an affine location and independent uniform
/// increments. Read the location backwards through bind, substituting each
/// source exactly once, then propagate the final coefficients forwards.
/// The optional last coordinate is the state at the stopping rank.
package struct UniformTree {
    Interval[] boxes;
    string[] args;
    string proof;
    Rational coefficient, offset;
    bool projected;

    bool read(Arena a, FunctionResult result, uint root, bool state, bool localState = false) {
        import std.algorithm : min, max;
        import std.array : join;
        import std.conv : text;
        import qsym.orbit : Reader;
        import qsym.randomwalkchecked : Walk;
        auto b = result.bindings;
        auto reader = Reader(a,b);
        auto w = Walk(a,b);
        alias Form = Reader.AffineForm!0;
        struct Row {
            Form location;
            Interval draw;
            size_t source = size_t.max, body;
            bool random;
        }
        Row[] rows;
        bool visit(uint id, uint depth, out size_t index) {
            Row r;
            auto n = reader.node(id);
            if (n.op == BoundOp.distributionDirac) {
                if (b.typePool.view(b.type(b.at(n.a))).kind != TypeKind.real_) return false;
                uint slot(uint i) {
                    if (state && (localState ? w.variable(i,depth) : w.parameter(i,depth))) return depth;
                    auto t = reader.node(i);
                    return t.op == BoundOp.variable && t.data < depth ? t.data : uint.max;
                }
                if (!reader.affine(n.a,depth+state,r.location,false,&slot)) return false;
            } else if (n.op == BoundOp.distributionBind) {
                auto k = reader.node(n.b);
                if (k.op != BoundOp.lambda || !visit(k.a,depth+1,r.body)) return false;
                auto inner = rows[r.body].location;
                auto c = inner.slope[0];
                // A vanishing coefficient still needs a normalized source.
                // In particular, never skip an unknown or failing draw.
                if (!visit(n.a,depth,r.source)) return false;
                r.random = (!c.zero && rows[r.source].random) || rows[r.body].random;
                auto outer = rows[r.source].location;
                r.location.offset = inner.offset + c*outer.offset;
                r.location.slope = new Rational[depth+state];
                foreach (i,ref v; r.location.slope) v = inner.slope[i+1]+c*outer.slope[i];
            } else {
                if (!interval(a,b,id,r.draw)) return false;
                r.random = true;
                r.location.slope = new Rational[depth+state];
            }
            index = rows.length;
            rows ~= r;
            return true;
        }
        size_t rootRow;
        if (!visit(root,0,rootRow)) return false;
        auto location = rows[rootRow].location;
        if (state) coefficient = location.slope[0];
        offset = location.offset;
        void emit(size_t index, Rational scale, Rational carry, out string steps) {
            auto r = rows[index];
            if (r.source != size_t.max) {
                auto c = scale * rows[r.body].location.slope[0];
                auto s = rows[r.source].location;
                // Center the source in the continuation's coordinates.
                // Its dependence on earlier values stays in the location.
                // Only a surviving interval can absorb a translation.
                // Otherwise carry it forward to the next active coordinate.
                bool active = !c.zero && rows[r.source].random;
                auto shift = active ? carry : Rational(0);
                auto bias = (shift-c*s.offset).toString;
                foreach (i,q; s.slope)
                    if (!c.zero && !q.zero) bias ~= text("+(",(-c*q).toString,")*u",s.slope.length-i-1);
                string left, right;
                auto start = args.length;
                emit(r.source,c,shift,left);
                auto xs = args[start..$].join(",");
                emit(r.body,scale,carry-shift,right);
                steps = text("\n  qsym_tree_bind_as u",s.slope.length," [",xs,"] (",c.toString,") (",bias,")",left,right);
            } else if (r.draw.lo < r.draw.hi && scale.zero) {
                projected = true;
                steps = "\n  qsym_tree_discard" ~ r.draw.arguments;
            } else if (r.draw.lo < r.draw.hi) {
                auto u = scale*r.draw.lo+carry, v = scale*r.draw.hi+carry;
                auto box = Interval(min(u,v),max(u,v));
                boxes ~= box;
                args ~= "(" ~ box.lo.toString ~ "," ~ box.hi.toString ~ ")";
                steps = index == rootRow ? "\n  qsym_tree_uniform" ~ r.draw.arguments :
                    "\n  qsym_tree_draw" ~ r.draw.arguments ~ text(" (",scale.toString,") (",carry.toString,")");
            } else steps = "\n  qsym_tree_point";
        }
        string steps;
        emit(rootRow,Rational(1),state ? Rational(0) : offset,steps);
        proof = steps;
        return true;
    }
}

/// An iteration of x ↦ m·x+c·U+d. When every random coefficient
/// cancels, retain a proof of the whole transition, including the
/// normalization of each discarded draw. The exit is independent of
/// the choice of transition model.
private struct UniformWalk {
    import qsym.ir : Term;
    Term count;
    UniformTree terminal, transition;
    bool upward;
    Interval source;
    Rational seed, scale, slope = Rational(1), offset;
    Rational seedSlope = Rational(1), seedShift;
    bool mapped, nested;

    // The next state may be delivered under several binders. Replace
    // the validated call with its argument to read the update as a
    // kernel. The proof checks the original continuation at every leaf.
    private bool kernel(Arena a, FunctionResult result, uint root, out uint input,
                        out uint step, out uint stop) {
        import qsym.orderedpath : CountedPath;
        import qsym.randomwalkchecked : Walk;
        auto b = result.bindings;
        auto w = Walk(a,b);
        CountedPath path;
        if (path.read(a,b,root)) {
            input = path.initial;
            step = path.transition;
        } else {
            if (!path.readRows(a,b,root) || path.vector || path.count == Term.init) return false;
            uint counter;
            if (!w.pair(w.node(root).b,counter,input)) return false;
            uint kernelOf(uint id) {
                auto v = w.node(id);
                auto ctx = b.context(b.at(id));
                if (v.op == BoundOp.apply) {
                    uint next;
                    if (!w.pair(v.b,counter,next)) return Walk.absent;
                    return b.distribution(ctx,BoundOp.distributionDirac,[b.at(next)]).id;
                }
                if (v.op != BoundOp.distributionBind ||
                    b.typePool.view(b.typePool.view(b.type(b.at(v.b))).fields[0]).kind != TypeKind.real_)
                    return Walk.absent;
                auto body = kernelOf(w.node(v.b).a);
                if (body == Walk.absent) return body;
                return b.distribution(ctx,v.op,[b.at(v.a),b.lambda(b.at(body))]).id;
            }
            step = kernelOf(path.row);
            if (step == Walk.absent) return false;
            nested = true;
        }
        if (b.typePool.view(b.type(b.at(input))).kind != TypeKind.real_) return false;
        count = path.count;
        upward = path.upward;
        stop = path.stop;
        return true;
    }

    bool read(Arena a, FunctionResult result) {
        import qsym.randomwalkchecked : Walk;
        uint stop;
        if (!readStep(a,result,result.reduction.output.id,stop) || slope.zero) return false;
        auto w = Walk(a,result.bindings);
        return (!transition.boxes.length && w.parameter(w.inside(stop,BoundOp.distributionDirac),0)) ||
            terminal.read(a,result,stop,true);
    }

    bool readStep(Arena a, FunctionResult result, uint root, out uint stop, bool draw = false) {
        import qsym.randomwalkchecked : Walk;
        import qsym.orbit : Reader;
        auto b = result.bindings;
        auto w = Walk(a,b);
        auto reader = Reader(a,b);
        uint initial, step;
        if (!kernel(a,result,root,initial,step,stop)) return false;
        if (draw) {
            Reader.AffineForm!1 input;
            if (!reader.affine(initial,1,input) || input.slope[0].zero) return false;
            seedSlope = input.slope[0];
            seedShift = input.offset;
            mapped = !w.variable(initial,0);
        } else if (!reader.constant(initial,seed)) return false;
        // Compose the deterministic images from outside in. No
        // dependence on the loop index or another draw is admitted.
        auto id = step;
        uint coordinate(uint i) {
            return w.variable(i,0) ? 0 : w.parameter(i,1) ? 1 : uint.max;
        }
        while (!nested) {
            if (interval(a,b,id,source)) return true;
            auto image = w.node(id);
            if (image.op != BoundOp.distributionBind) break;
            auto value = w.inside(w.inside(image.b,BoundOp.lambda),BoundOp.distributionDirac);
            Reader.AffineForm!2 form;
            if (value == Walk.absent || !reader.affine(value,2,form,false,&coordinate) ||
                form.slope[0].zero) break;
            offset = offset + slope*form.offset;
            scale = scale + slope*form.slope[1];
            slope = slope*form.slope[0];
            id = image.a;
        }
        // Analyse the entire affine bind tree, since cancellation need
        // not be local to the outermost map or even to a single draw.
        if (!transition.read(a,result,step,true)) return false;
        scale = transition.coefficient;
        offset = transition.offset;
        if (transition.boxes.length) return scale.one;
        slope = Rational(0);
        return true;
    }

    Interval innovation() {
        import std.algorithm : min, max;
        auto u = slope*source.lo + offset, v = slope*source.hi + offset;
        return Interval(min(u,v),max(u,v));
    }
}

/// Large and symbolic counts use the same endpoint differences as the
/// expanded polynomial. With equal widths, group the subsets by cardinality.
/// With geometric widths retain a sum over subsets instead of materializing
/// exponentially many distinct knots.
private string walkDensity(UniformWalk walk, Interval box, Rational count, string n,
                           bool symbolic, string used, out string mean, bool compact = false) {
    import std.conv : text;
    import std.string : indexOf;
    auto m = walk.scale;
    auto mag = m < Rational(0) ? -m : m;
    auto center = (box.lo+box.hi)/Rational(2);
    if (symbolic && (n.indexOf('+') >= 0 || n.indexOf('·') >= 0 || n.indexOf('^') >= 0)) n = "(" ~ n ~ ")";
    string length(long extra) {
        if (!symbolic) return (count+Rational(extra)).toString;
        if (!extra) return n;
        return text("(",n,extra > 0 ? "+" : "",extra,")");
    }
    auto rest = walk.terminal.boxes;
    auto degree = length(cast(long)rest.length-1);
    auto d = box.width;
    // Even the powers and their coefficients can be larger than the
    // requested presentation. Leave them factored when necessary.
    // For non-unit rational scales, all 2^n subset shifts differ:
    // equality would give a polynomial with coefficients 0,±1 and
    // a nonzero rational root of magnitude other than one. Use the
    // factored formula directly if the shifts alone exceed the layout.
    bool small = !compact && !symbolic && count <= Rational(expandedBytes/16);
    if (small && !mag.one) {
        size_t terms = 1;
        foreach (_; 0..count.integer)
            if ((terms *= 2) > expandedBytes/16) { small = false; break; }
    }
    auto step = Rational(1);
    if (small) {
        Interval[] boxes;
        Rational average;
        foreach (j; 0..count.integer) {
            boxes ~= step < Rational(0) ? Interval(step*box.hi,step*box.lo) :
                Interval(step*box.lo,step*box.hi);
            average = average+step*center;
            step = step*m;
            if (!mag.one && step.words > expandedBytes/16) {
                small = false;
                break;
            }
        }
        if (small) {
            auto origin = step*walk.seed + walk.terminal.offset;
            foreach (w; walk.terminal.boxes) average = average+(w.lo+w.hi)/Rational(2);
            boxes ~= walk.terminal.boxes;
            mean = (average+origin).toString;
            return density(boxes,origin,used);
        }
    }
    string multiple(Rational c, string x) {
        if (c.zero) return "0";
        return c.one ? x : c.toString ~ "·" ~ x;
    }
    string plus(string term, Rational c, string x) {
        if (c.zero) return term;
        bool negative = c < Rational(0);
        auto sign = negative ? "-" : term == "0" ? "" : "+";
        return (term == "0" ? "" : term) ~ sign ~ multiple(negative ? -c : c,x);
    }
    auto left = walk.terminal.offset, right = left;
    foreach (w; rest) {
        left = left+w.lo;
        right = right+w.hi;
    }
    auto shift = (left+right)/Rational(2);
    // Equal widths, including reflected increments, share a binomial
    // coefficient. Only the other widths act on the truncated power.
    string binomial(string lo,string hi) {
        Interval[] extra;
        foreach (w; rest) if (w.width != d) extra ~= w;
        return grouped(length(cast(long)(rest.length-extra.length)),degree,lo,hi,d,extra,used);
    }
    if (m.one) {
        string translate(Rational v, Rational bias) {
            auto start = walk.seed+bias;
            return symbolic ? plus(start.toString,v,n) : (start+count*v).toString;
        }
        mean = translate(center,shift);
        return binomial(translate(box.lo,left),translate(box.hi,right));
    }

    // A scalar affine iteration at a constant input v has fixed point
    // v/(1-m). Evaluate the displacement from it once. For m>0 this
    // also gives each endpoint directly, even when it stays fixed.
    string base(Rational v) {
        return v.integral && v > Rational(0) ? v.toString : "(" ~ v.toString ~ ")";
    }
    auto p = base(m) ~ "^" ~ n;
    bool numeric = !symbolic && (mag.one || (count.small && count <= Rational(expandedBytes/16)));
    auto power = Rational(1);
    if (numeric) {
        if (mag.one) {
            if (count.numerator%2 != 0) power = m;
        } else {
            auto t = m;
            for (auto k = count.integer; k > 0; k >>= 1) {
                if (k&1) power = power*t;
                if (power.words > expandedBytes/16 || t.words > expandedBytes/16) {
                    numeric = false;
                    break;
                }
                if (k > 1) t = t*t;
            }
        }
    }
    Rational fixed(Rational v) { return v/(Rational(1)-m); }
    string orbit(Rational v, Rational bias) {
        auto f = fixed(v);
        return numeric ? (f+bias+(walk.seed-f)*power).toString : plus((f+bias).toString,walk.seed-f,p);
    }
    mean = orbit(center,shift);
    auto halfWidth = d/Rational(2);
    if (mag.one) {
        string endpoint(Rational sign, Rational bias) {
            if (symbolic) return plus(orbit(center,bias),sign*halfWidth,n);
            auto f = fixed(center);
            return (f+bias+(walk.seed-f)*power+sign*count*halfWidth).toString;
        }
        return binomial(endpoint(Rational(-1),left),endpoint(Rational(1),right));
    }
    auto r = base(mag);
    string lower;
    if (m > Rational(0)) lower = orbit(box.lo,left);
    else {
        auto f = fixed(center), radius = halfWidth/(mag-Rational(1));
        if (numeric) {
            auto absPower = power < Rational(0) ? -power : power;
            lower = (f+left+(walk.seed-f)*power-radius*(absPower-Rational(1))).toString;
        } else {
            auto start = plus((f+left+radius).toString,walk.seed-f,p);
            lower = plus(start,-radius,r ~ "^" ~ n);
        }
    }
    auto scale = (d.one ? "" : base(d) ~ "^" ~ n ~ "·") ~ r ~ "^(" ~ n ~ "·" ~ length(-1) ~ "/2)";
    return endpoints(n,degree,lower,multiple(d,r ~ "^@i@"),scale,used,rest);
}

private string terminalDisplay(UniformWalk walk, Rational count, string n,
        bool symbolic, string axis, out string mean, out string pdf, out string[] exceptions, bool compact = false, bool collect = false) {
    import std.algorithm : min, max;
    import std.conv : text;
    import qsym.uniformreport : uniformLaw;
    auto tail = walk.terminal, box = walk.innovation();
    auto c = tail.coefficient, shift = tail.offset;
    string display;
    // Apply the final linear map to the initial state and the
    // innovations. Its translation only occurs once, after iteration.
    walk.seed = walk.seed*c;
    auto u = c*box.lo, v = c*box.hi;
    auto scaled = Interval(min(u,v),max(u,v));
    // Empty products and resets can leave no continuous component.
    string atRank(bool positive, out string average, out string densityText) {
        auto x = (positive ? walk.scale*walk.seed : walk.seed)+shift;
        auto xs = tail.boxes;
        if (positive && !c.zero) xs = [scaled] ~ xs;
        auto mu = x;
        foreach (w; xs) mu = mu+(w.lo+w.hi)/Rational(2);
        average = mu.toString;
        if (!xs.length) return "δ(" ~ x.toString ~ ")[@axis@]";
        if (xs.length == 1)
            densityText = uniformLaw(Interval(x+xs[0].lo,x+xs[0].hi)).density;
        else densityText = density(xs,x,axis ~ n);
        return densityText ~ "·λ[@axis@]";
    }
    if (!symbolic && (count.zero || count.one))
        return atRank(count.one,mean,pdf);
    if (walk.scale.zero || c.zero) {
        display = atRank(true,mean,pdf);
        if (symbolic && !c.zero) {
            string first, unused;
            auto zero = atRank(false,first,unused);
            if (collect) exceptions = [zero];
            else display = text("if ",n,"=0 then ",zero," else ",display);
            if (mean != first) mean = text("if ",n,"=0 then ",first," else ",mean);
        }
    } else {
        pdf = walkDensity(walk,scaled,count,n,symbolic,axis ~ n,mean,compact);
        display = pdf ~ "·λ[@axis@]";
        if (symbolic && tail.boxes.length < 2) {
            string ignored, unused;
            auto zero = atRank(false,ignored,unused);
            auto one = tail.boxes.length ? null : atRank(true,ignored,unused);
            if (collect) exceptions = one.length ? [zero,one] : [zero];
            else {
                if (one.length) display = text("if ",n,"=1 then ",one," else ",display);
                display = text("if ",n,"=0 then ",zero," else ",display);
            }
        }
    }
    return display;
}

/// Render an affine exit after a deterministic orbit. Any independent
/// intervals in the exit translate with the point, also at rank zero.
private string orbitDisplay(UniformWalk walk, string n, Rational count, bool symbolic, string axis) {
    import qsym.orbit : AffineRank;
    import qsym.uniformreport : uniformLaw;
    import std.string : replace;
    auto tail = walk.terminal;
    Rational value;
    auto shift = AffineRank(n,symbolic,count).orbit(walk.seed,walk.scale,walk.offset,
        tail.coefficient,tail.offset,value);
    if (!tail.boxes.length)
        return "δ(" ~ (shift.length ? shift : value.toString) ~ ")[@axis@]";
    auto xs = tail.boxes;
    string pdf = xs.length == 1 ? uniformLaw(Interval(xs[0].lo+value,xs[0].hi+value)).density :
        factored(xs,value,axis ~ n);
    if (shift.length) pdf = pdf.replace("@axis@","(@axis@-(" ~ shift ~ "))");
    return pdf ~ "·λ[@axis@]";
}

/// Linear combination, either around a ranked application or at its
/// exit. Preserve the tree for the proof. Only the displayed densities
/// and moments are collected, after certifying existence at every leaf.
private auto mixture(Arena a, FunctionResult result, string axis, FunctionSyntax* syntax) {
    import qsym.gaussianreport : Gaussian, weight;
    import qsym.ir : Term;
    import qsym.randomwalkchecked : Walk;
    import qsym.report : Report;
    import qsym.rowproduct : lengthNames;
    import std.algorithm : min, max;
    import std.array : join, replace;
    import std.conv : text;

    auto b = result.bindings;
    auto w = Walk(a,b);
    auto root = result.reduction.output.id;
    auto recursive = b.containsFixed(root);
    auto exitTree = !recursive && w.node(root).op == BoundOp.distributionBind;
    if (!recursive && !exitTree && w.node(root).op != BoundOp.distributionAdd) return Report.init;
    bool symbolic, convolved, genericDraw, splitDraw, projected, choice;
    Term[] lengths;
    Rational mass;
    string steps;
    struct Sum {
        Rational[string] coefficients;
        string[] keys;

        void add(Rational c, string x) {
            if (c.zero) return;
            if (x !in coefficients) keys ~= x;
            coefficients[x] = coefficients.get(x,Rational(0)) + c;
        }
        string render() {
            string outp;
            foreach (x; keys) {
                auto c = coefficients[x];
                if (c.zero) continue;
                if (c < Rational(0)) { outp ~= "-"; c = -c; }
                else if (outp.length) outp ~= "+";
                if (!x.length) outp ~= c.toString;
                else outp ~= (c.one ? "" : c.toString ~ "·") ~ x;
            }
            return outp.length ? outp : "0";
        }
    }
    // Collect equal translates and factor out the common base measure.
    // Small ranks can have atoms, so collect those separately.
    struct Component { Rational factor; string count, body; string[] edges; }
    Component[] laws;
    Sum means;
    string collected() {
        import std.string : endsWith;
        enum dx = "·λ[@axis@]";
        string common;
        bool mixed;
        size_t ranks;
        foreach (piece; laws) if (piece.edges.length) {
            if (common.length && common != piece.count) mixed = true;
            common = piece.count;
            ranks = max(ranks,piece.edges.length);
        }
        string at(size_t rank) {
            Sum sum, densities;
            foreach (piece; laws) {
                auto body = rank < piece.edges.length ? piece.edges[rank] : piece.body;
                if (mixed && piece.edges.length) {
                    body = piece.body;
                    foreach_reverse (i,e; piece.edges)
                        body = text("if ",piece.count,"=",i," then ",e," else ",body);
                    body = "(" ~ body ~ ")";
                }
                if (body.endsWith(dx)) densities.add(piece.factor,body[0..$-dx.length]);
                else sum.add(piece.factor,body);
            }
            if (densities.keys.length) {
                auto pdf = densities.render();
                if (densities.keys.length > 1) pdf = "(" ~ pdf ~ ")";
                sum.add(Rational(1),pdf ~ dx);
            }
            return sum.render();
        }
        auto output = at(ranks);
        if (!mixed) foreach_reverse (i; 0..ranks)
            output = text("if ",common,"=",i," then ",at(i)," else ",output);
        return output;
    }

    import qsym.realchoice : splitRealChoice;
    string linear(uint id, Rational factor, string delegate(uint,Rational) @safe leaf, bool exit = false) {
        auto bind = w.node(id).op == BoundOp.distributionBind;
        uint left, right;
        Rational c;
        if ((bind && !exit && !b.containsFixed(id)) || !splitRealChoice(a,b,id,left,right,c)) return leaf(id,factor);
        choice = true;
        if (bind && !exit) splitDraw = true;
        auto tactic = bind ? "\n  qsym_mix_bind_" : "\n  qsym_mix_";
        if (right != uint.max) {
            steps ~= tactic ~ "add";
            auto l = linear(left,factor,leaf,exit), r = linear(right,factor,leaf,exit);
            if (!l.length || !r.length) return null;
            return "(.add " ~ l ~ " " ~ r ~ ")";
        }
        steps ~= tactic ~ "scale";
        auto body = linear(left,c*factor,leaf,exit);
        if (!body.length) return null;
        return "(.scale (" ~ c.toString ~ ") " ~ body ~ ")";
    }

    // The same linear combination may have been unfolded. Treat each
    // finite affine component as a tree of exits at rank zero, including
    // choices that first become visible after crossing some binders.
    string flat(uint id, Rational factor) {
        import qsym.uniformreport : uniformLaw;
        UniformTree tree;
        if (!tree.read(a,result,id,false)) {
            // A deterministic branch may already have reduced to a
            // scalar expression, while its sibling still has a loop.
            // Only use a point with a certified total location.
            import qsym.domain : simplifyDomain;
            import qsym.ir : Op, Sort;
            import qsym.readable : readableScalar;
            import std.algorithm : canFind;
            auto loc = w.node(w.inside(id,BoundOp.distributionDirac));
            if (!recursive || syntax is null || loc.op != BoundOp.scalar) return null;
            auto t = a.at(loc.data);
            if (a.sort(t) != Sort.real_) return null;
            foreach (i; a.viewPostorder(t)) {
                auto v = a.view(a.at(i));
                if (v.op == Op.variable && (v.value < 0 || v.value >= syntax.scalar.variables.length)) return null;
            }
            auto domain = simplifyDomain(a,t);
            if (domain.exhausted || domain.output != a.boolean(true)) return null;
            symbolic = true;
            if (!lengths.canFind(t)) lengths ~= t;
            auto x = syntax.scalar.format(a,t);
            laws ~= Component(factor,null,"δ(" ~ x ~ ")[@axis@]");
            means.add(factor,"(" ~ x ~ ")");
            mass = mass+factor;
            steps ~= "\n  qsym_mix_leaf\n  qsym_tree_point";
            return "(.leaf 0 (Distribution.Uniform.Spline.location ξ " ~ readableScalar(a,t.id) ~ ") [])";
        }
        steps ~= "\n  qsym_mix_leaf" ~ tree.proof;
        mass = mass+factor;
        projected |= tree.projected;
        auto xs = tree.boxes;
        if (!xs.length) {
            auto x = tree.offset;
            laws ~= Component(factor,null,"δ(" ~ x.toString ~ ")[@axis@]");
            means.add(factor*x,"");
            return "(.leaf 0 (" ~ x.toString ~ ") [])";
        }
        convolved |= xs.length > 1;
        auto pdf = xs.length == 1 ? uniformLaw(xs[0]).density : factored(xs,Rational(0),axis);
        laws ~= Component(factor,null,pdf ~ "·λ[@axis@]");
        foreach (box; xs) means.add(factor*(box.lo+box.hi)/Rational(2),"");
        return "(.leaf 0 0 [" ~ tree.args.join(",") ~ "])";
    }

    string component(uint id, Rational factor) {
        if (!b.containsFixed(id)) {
            steps ~= "\n  qsym_mix_point";
            auto end = linear(id,factor,&flat,true);
            return end.length ? "(.point 0 " ~ end ~ ")" : null;
        }
        UniformWalk walk;
        uint stop;
        Interval prefix;
        Gaussian g;
        bool drawn, uniformInput;
        auto v = w.node(id);
        if (v.op == BoundOp.distributionBind && w.node(v.b).op == BoundOp.lambda) {
            uniformInput = interval(a,b,v.a,prefix);
            drawn = uniformInput || weight(a,b,w.node(v.a),g);
            if (drawn) id = w.node(v.b).a;
        }
        if (!walk.readStep(a,result,id,stop,drawn) || walk.transition.boxes.length) return null;
        string n, N;
        Rational count;
        auto unknown = !a.isNumber(walk.count);
        if (!unknown) {
            count = a.number(walk.count).re;
            n = N = count.toString;
        } else {
            symbolic = true;
            if (syntax is null || !lengthNames(a,walk.count,*syntax,lengths,n,N)) return null;
        }
        auto point = walk.slope.zero;
        auto box = walk.innovation(), m = walk.scale;
        auto bounds = text(" (",box.lo.toString,",",box.hi.toString,") ");
        auto seed = walk.seed, y = fresh("y",axis ~ n);
        string wrap;
        auto mergeBox = uniformInput && m.one;
        // The input is another interval when the state is translated.
        // Other scale factors need a variable-width input law.
        if (drawn && point && !mergeBox) return null;
        auto original = prefix;
        if (drawn) {
            if (walk.mapped) {
                if (!mergeBox) return null;
                auto lo = walk.seedSlope*prefix.lo+walk.seedShift;
                auto hi = walk.seedSlope*prefix.hi+walk.seedShift;
                prefix = Interval(min(lo,hi),max(lo,hi));
            }
            genericDraw |= !mergeBox;
            seed = uniformInput ? (prefix.lo+prefix.hi)/Rational(2) : g.mean;
            steps ~= point ? "\n  qsym_mix_input y" ~ original.arguments :
                walk.mapped ? "\n  qsym_mix_affine y" ~ original.arguments :
                mergeBox ? "\n  qsym_mix_box y" ~ prefix.arguments :
                uniformInput ? "\n  qsym_mix_uniform y" ~ prefix.arguments : "\n  qsym_mix_gauss y";
            auto source = uniformInput ? "(.uniform" ~ prefix.arguments ~ ")" :
                text("(.gauss (",g.mean.toString,") (",g.variance.toString,"))");
            wrap = "(.draw " ~ source ~ " (fun y => ";
        }
        string orbit;
        if (point) {
            auto start = drawn ? text("((",walk.seedSlope.toString,")*y+(",walk.seedShift.toString,"))") :
                                 "(" ~ seed.toString ~ ")";
            auto params = text(" (",N,") ",start,
                " (",m.toString,") (",walk.offset.toString,")");
            auto st = walk.upward ? "(Distribution.Uniform.Spline.up (" ~ N ~ " : ℤ))" :
                                     "Distribution.Uniform.Spline.down";
            orbit = "(Distribution.Uniform.Spline.orbit" ~ params ~ ")";
            steps ~= "\n  qsym_mix_orbit" ~ (walk.nested ? "_cps" : "") ~ params ~ " " ~ st ~ " u0" ~ walk.transition.proof;
        } else {
            steps ~= (walk.upward ? "\n  qsym_mix_range (" ~ N ~ " : ℤ)" : "\n  qsym_mix_loop") ~
                walk.source.arguments ~ text(" (",walk.slope.toString,") (",walk.offset.toString,")");
        }
        steps ~= "\n  intro u0\n  qsym_terminal_stop";

        string exit(uint row, Rational probability) @safe {
            UniformTree tree;
            if (!tree.read(a,result,row,true)) return null;
            steps ~= "\n  qsym_mix_leaf" ~ tree.proof;
            auto c = tree.coefficient;
            walk.terminal = tree;
            if (mergeBox && !c.zero) {
                auto u = c*prefix.lo, v = c*prefix.hi;
                walk.terminal.boxes = [Interval(min(u,v),max(u,v))] ~ tree.boxes;
            }
            string pdf, mean;
            string[] edges;
            auto law = point ? orbitDisplay(walk,n,count,unknown,axis ~ y) :
                terminalDisplay(walk,count,n,unknown,axis ~ y,mean,pdf,edges,true,!drawn || mergeBox);
            if (drawn && !mergeBox) {
                if (syntax is null) return null;
                // A random seed translates the density argument. At
                // rank zero translate the point of an atom instead.
                auto shift = (c.one ? "" : "(" ~ c.toString ~ ")·") ~
                    (m.one ? "" : "(" ~ m.toString ~ ")^(" ~ n ~ ")·") ~ y;
                if (!c.zero) {
                    law = law.replace("@axis@", "(@axis@-" ~ shift ~ ")")
                        .replace("λ[(@axis@-" ~ shift ~ ")]","λ[@axis@]");
                    if (unknown && !tree.boxes.length) {
                        auto point = (c.one ? "" : "(" ~ c.toString ~ ")·") ~ y ~ displacement(-tree.offset);
                        law = law.replace("δ(" ~ tree.offset.toString ~ ")[(@axis@-" ~ shift ~ ")]",
                                          "δ(" ~ point ~ ")[@axis@]");
                    }
                }
                auto source = result;
                source.reduction.output = b.at(v.a);
                law = text("(∫(",y,":ℝ). (",law,")·(",syntax.formatAt(a,source,y),"))");
            }
            laws ~= Component(probability,n,law,edges);
            mass = mass + probability;
            auto center = (box.lo+box.hi)/Rational(2);
            auto bias = tree.offset;
            foreach (q; tree.boxes) bias = bias+(q.lo+q.hi)/Rational(2);
            if (m.one) {
                means.add(probability*(bias+c*seed+c*center*count),"");
                if (unknown) {
                    import std.string : indexOf;
                    means.add(probability*c*center,n.indexOf("+") >= 0 ? "(" ~ n ~ ")" : n);
                }
            } else {
                auto fixed = center/(Rational(1)-m);
                means.add(probability*(bias+c*fixed),"");
                means.add(probability*c*(seed-fixed),"(" ~ m.toString ~ ")^(" ~ n ~ ")");
            }
            return text("(.leaf (",c.toString,") (",tree.offset.toString,") [",tree.args.join(","),"])");
        }
        auto e = linear(stop,factor,&exit,true);
        if (!e.length) return null;
        if (point && drawn)
            return text("(.drawOrbit",original.arguments," (",N,") (",walk.seedSlope.toString,") (",
                        walk.seedShift.toString,") (",m.toString,") (",walk.offset.toString,") ",e,")");
        if (point) return text("(.point ",orbit," ",e,")");
        if (walk.mapped)
            return text("(.drawAffine",original.arguments," (",N,") (",walk.seedSlope.toString,") (",
                        walk.seedShift.toString,") (",m.toString,")",bounds,e,")");
        if (mergeBox) return text("(.drawBox",prefix.arguments," (",N,")",bounds,e,")");
        return text(wrap,"(.walk (",N,") ",drawn ? "y" : "(" ~ seed.toString ~ ")",
                    " (",m.toString,")",bounds,e,")",drawn ? "))" : "");
    }

    auto model = linear(root,Rational(1),&component);
    // The tree includes rank-zero atoms and single intervals after a
    // projection. Leave ordinary unsplit convolutions to splineReport.
    bool finite = choice ? projected || convolved : projected && !convolved;
    if (!model.length || !mass.one || (!recursive && !finite) || (splitDraw && genericDraw))
        return Report.init;
    auto value = "Distribution.Uniform.Spline.Mixture.law " ~ model;
    auto proof = "qsym_mix_begin " ~ model ~ steps;
    auto law = Collected(collected(),"ℝ",value,"1","fun x => (x : ℝ)",means.render,"0","1");
    auto report = Report(law,"BoundedEq",proof,proof,true,"qsym_mix_mass");
    report.symbolicLaw = symbolic;
    report.scalarParameters = lengths;
    report.leanMean = "Distribution.Uniform.Spline.Mixture.mean " ~ model;
    return report;
}

/// A step can contribute a whole block of intervals. Collect each
/// width once across the step and the exit. A group of r equal widths
/// contributes r+1 binomial differences, even if the lower limits vary.
private string blockDisplay(UniformTree row, UniformTree tail, Rational seed, string n,
        Rational count, bool symbolic, string axis, out string mean) {
    import qsym.orbit : AffineRank;
    import qsym.uniformreport : uniformLaw;
    import std.algorithm : min, max;
    import std.conv : text;
    auto rank = AffineRank(n,symbolic,count);
    string line(Rational base, Rational step) {
        Rational literal;
        auto x = rank.orbit(base,Rational(1),step,Rational(1),Rational(0),literal);
        return x.length ? x : literal.toString;
    }
    auto c = tail.coefficient, base = seed*c+tail.offset, drift = row.offset*c;
    auto low = base, high = base, deltaLo = drift, deltaHi = drift;
    struct Width { Rational step; long visits, suffix; }
    Width[] widths;
    size_t[string] positions;
    void add(Interval w, bool loop) {
        auto key = w.width.toString;
        if (key !in positions) {
            positions[key] = widths.length;
            widths ~= Width(w.width);
        }
        auto i = positions[key];
        if (loop) {
            deltaLo = deltaLo+w.lo;
            deltaHi = deltaHi+w.hi;
            ++widths[i].visits;
        } else {
            low = low+w.lo;
            high = high+w.hi;
            ++widths[i].suffix;
        }
    }
    if (!c.zero) foreach (w; row.boxes) {
        auto l = c*w.lo, h = c*w.hi;
        add(Interval(min(l,h),max(l,h)),true);
    }
    foreach (w; tail.boxes) add(w,false);
    mean = line((low+high)/Rational(2),(deltaLo+deltaHi)/Rational(2));
    enum dx = "·λ[@axis@]";
    string zero() {
        auto xs = tail.boxes;
        if (!xs.length) return "δ(" ~ base.toString ~ ")[@axis@]";
        if (xs.length == 1)
            return uniformLaw(Interval(low,high)).density ~ dx;
        return factored(xs,base,axis ~ n) ~ dx;
    }
    if (c.zero || (!symbolic && count.zero)) return zero();
    auto lower = line(low,deltaLo), upper = line(high,deltaHi);
    bool single = !tail.boxes.length && row.boxes.length == 1;
    string one() {
        return uniformLaw(Interval(low+deltaLo,high+deltaHi)).density ~ dx;
    }
    if (!symbolic && count.one && single) return one();
    string length(long perRow, long extra) {
        if (!symbolic) return (count*Rational(perRow)+Rational(extra)).toString;
        if (!perRow) return text(extra);
        if (perRow == 1 && !extra) return rank.atom();
        return text("(",perRow==1 ? "" : text(perRow,"·"),rank.atom(),
            extra > 0 ? "+" : "",extra ? text(extra) : "",")");
    }
    auto degree = length(cast(long)row.boxes.length,cast(long)tail.boxes.length-1);
    auto used = axis ~ n;
    string densityText;
    if (widths.length == 1) {
        auto w = widths[0];
        densityText = equalWidths(length(w.visits,w.suffix),degree,lower,upper,w.step,used);
    } else {
        string sums, end;
        auto z = lower == "0" ? "@axis@" : "@axis@-(" ~ lower ~ ")";
        auto divisor = degree ~ "!";
        foreach (w; widths) {
            auto k = fresh("k",used);
            used ~= k;
            auto size = length(w.visits,w.suffix);
            sums ~= text("(∑(",k,":ℕ). [",k,"≤",size,"]·(-1)^",k,"·choose(",size,",",k,")·");
            end ~= ")";
            z ~= "-" ~ (w.step.one ? "" : w.step.toString ~ "·") ~ k;
            if (!w.step.one) divisor ~= text("·(",w.step.toString,")^",size);
        }
        densityText = text("([",lower,"≤@axis@∧@axis@≤",upper,"]·",sums,
            "max(",z,",0)^",degree,end,"/(",divisor,"))");
    }
    auto display = densityText ~ dx;
    if (symbolic && single) display = text("if ",n,"=1 then ",one()," else ",display);
    if (symbolic && tail.boxes.length < 2) display = text("if ",n,"=0 then ",zero()," else ",display);
    return display;
}

/// Recognize the whole transition when it is not a chain of point
/// images of one draw. Use the same affine tree proof for both kernels.
private auto blockWalk(UniformWalk walk, string axis, string n, string N, Rational count,
                       bool symbolic, Term[] lengths) {
    import qsym.report : Report;
    import std.array : join;
    import std.conv : text;
    auto row = walk.transition, tail = walk.terminal, seed = walk.seed;
    string mean;
    auto display = blockDisplay(row,tail,seed,n,count,symbolic,axis,mean);
    enum ns = "Distribution.Uniform.Spline.";
    auto state = walk.upward ? "(" ~ ns ~ "up (" ~ N ~ " : ℤ))" : ns ~ "down";
    auto args = text(" (",N,") (",seed.toString,") (",row.offset.toString,") [",row.args.join(","),
        "] (",tail.coefficient.toString,") (",tail.offset.toString,") [",tail.args.join(","),"]");
    auto tactic = "qsym_block_walk" ~ (walk.nested ? "_cps" : "") ~ args ~ " " ~ state ~ " u0" ~ row.proof ~
        "\n  intro u0\n  qsym_terminal_stop" ~ tail.proof;
    auto law = Collected(display,"ℝ",ns ~ "Block.law" ~ args,"1","fun x => (x : ℝ)",mean,"0","1");
    auto report = Report(law,"BoundedEq",tactic,tactic,true,"qsym_block_mass");
    report.symbolicLaw = symbolic;
    report.scalarParameters = lengths;
    report.leanMean = ns ~ "Block.mean" ~ args;
    return report;
}

package auto countedSpline(Arena a, FunctionResult result, string axis,
                           FunctionSyntax* syntax) {
    import qsym.report : Report;
    import qsym.ir : Term;
    import qsym.rowproduct : lengthNames;
    import std.conv : text;
    UniformWalk walk;
    if (result.bindings is null || result.lowered || result.exhausted || result.scalarOnly ||
        !result.bindings.integrateContinuous()) return Report.init;
    if (!walk.read(a,result)) return mixture(a,result,axis,syntax);
    string n, N;
    Term[] lengths;
    auto symbolic = !a.isNumber(walk.count);
    Rational count;
    if (!symbolic) {
        count = a.number(walk.count).re;
        if (!walk.transition.boxes.length && count < Rational(2)) return Report.init;
        n = N = count.toString;
    } else if (syntax is null || !lengthNames(a,walk.count,*syntax,lengths,n,N)) return Report.init;
    if (walk.transition.boxes.length) return blockWalk(walk,axis,n,N,count,symbolic,lengths);
    auto box = walk.innovation();
    auto s = "(" ~ walk.seed.toString ~ ")", m = "(" ~ walk.scale.toString ~ ")";
    auto args = text(" (",N,") ",s," ",m);
    auto bounds = text(" (",box.lo.toString,",",box.hi.toString,")");
    auto tactic = (walk.upward ? "qsym_range_spline (" ~ N ~ " : ℤ)" : "qsym_counted_spline") ~ args ~
        walk.source.arguments ~ text(" (",walk.slope.toString,") (",walk.offset.toString,")") ~ box.arguments;
    import qsym.uniformreport : uniformLaw;
    auto tail = walk.terminal;
    if (tail.proof.length) {
        import std.array : join;
        import std.algorithm : min, max;
        auto c = tail.coefficient, shift = tail.offset;
        auto suffix = text(" (",c.toString,") (",shift.toString,") [",tail.args.join(","),"]");
        auto method = walk.upward ? "qsym_terminal_range (" ~ N ~ " : ℤ)" : "qsym_terminal_spline";
        auto steps = method ~ args ~ walk.source.arguments ~
            text(" (",walk.slope.toString,") (",walk.offset.toString,")") ~ box.arguments ~
            suffix ~ "\n  intro u0\n  qsym_terminal_stop" ~ tail.proof;
        auto value = "Distribution.Uniform.Spline.terminalLaw" ~ args ~ bounds ~ suffix;
        string pdf, mean;
        string[] unused;
        auto display = terminalDisplay(walk,count,n,symbolic,axis,mean,pdf,unused);
        auto law = Collected(display,"ℝ",value,"1","fun x => (x : ℝ)",mean,"0","1");
        if (!symbolic) law.density = pdf;
        auto report = Report(law,"BoundedEq",steps,steps,true,"qsym_terminal_mass");
        report.symbolicLaw = symbolic;
        report.scalarParameters = lengths;
        import std.string : indexOf;
        if (symbolic || mean.indexOf("^") >= 0 || count > Rational(expandedBytes/16))
            report.leanMean = "Distribution.Uniform.Spline.terminalMean" ~ args ~ bounds ~ suffix;
        return report;
    }
    if (walk.scale.zero) {
        // A reset forgets all previous values, but only after the
        // first draw. In particular the zero-step law is still atomic.
        auto law = uniformLaw(box);
        law.literal = "Distribution.Uniform.Spline.resetLaw (" ~ N ~ ") " ~ s ~ bounds;
        auto reset = Report(law,"BoundedEq",tactic,tactic,true,"qsym_counted_mass");
        if (symbolic) {
            reset.symbolicLaw = true;
            reset.scalarParameters = lengths;
            reset.law.density = null;
            reset.law.display = text("if ",n,"=0 then δ(",walk.seed.toString,")[@axis@] else ",law.display);
            reset.law.mean = text("if ",n,"=0 then ",walk.seed.toString," else ",law.mean);
            reset.leanMean = text("if (",N," : ℕ) = 0 then ",s," else ((",box.lo.toString,":ℝ)+(",box.hi.toString,"))/2");
        }
        return reset;
    }
    string mean;
    auto pdf = walkDensity(walk,box,count,n,symbolic,axis ~ n,mean);
    auto value = "Distribution.Convolution.law (Distribution.Uniform.Spline.repeated" ~ args ~ bounds ~ ")";
    auto display = pdf ~ "·λ[@axis@]";
    auto chooseArgs = text(" (",N,") ",s,bounds);
    // The equal-width closed form comes with a second proof equating
    // its binomial sum to the endpoint-difference density.
    import std.string : indexOf;
    if (!symbolic && walk.scale.one && pdf.indexOf("∑") >= 0)
        value = "Distribution.Convolution.law (Distribution.Uniform.Spline.chooseDensity" ~ chooseArgs ~ ")";
    if (symbolic) {
        value = walk.scale.one ? "Distribution.Uniform.Spline.chooseLaw" ~ chooseArgs :
            "Distribution.Uniform.Spline.walkLaw" ~ args ~ bounds;
        auto single = Interval(walk.scale*walk.seed+box.lo,walk.scale*walk.seed+box.hi);
        display = text("if ",n,"=0 then δ(",walk.seed.toString,")[@axis@] else if ",n,"=1 then ",
                       uniformLaw(single).display," else ",display);
    }
    auto law = Collected(display,"ℝ",value,"1","fun x => (x : ℝ)",mean,"0","1");
    if (!symbolic) law.density = pdf;
    auto report = Report(law,"BoundedEq",tactic,tactic,true,"qsym_counted_mass");
    report.symbolicLaw = symbolic;
    report.scalarParameters = lengths;
    if (symbolic || mean.indexOf("^") >= 0 || count > Rational(expandedBytes/16) ||
        (!walk.scale.one && pdf.indexOf("∑") >= 0))
        report.leanMean = text(m,"^(",N,")*",s," + Distribution.Uniform.Spline.drift (",N,") ",m,
            " * ((",box.lo.toString," + (",box.hi.toString,"))/2)");
    return report;
}

/// A sum can itself be sampled by an enclosing sum. Propagate the
/// requested affine score down both arms of each independent bind.
/// This does not use bind associativity: the observation theorem
/// proves that averaging the remaining draws preserves the score class.
private SplineReport treeSpline(Arena a, FunctionResult result, string axis) {
    UniformTree tree;
    if (!tree.read(a,result,result.reduction.output.id,false) || tree.boxes.length < 2)
        return SplineReport.init;
    Rational mean;
    foreach (box; tree.boxes) mean = mean + (box.lo+box.hi)/Rational(2);
    return finishSpline(tree.boxes,axis,mean,tree.args,"qsym_tree_spline",tree.proof);
}

private SplineReport finishSpline(Interval[] boxes, string axis, Rational mean,
                                  string[] args, string tactic, string steps) {
    import std.array : join;
    auto pdf = density(boxes,Rational(0),axis);
    auto params = " [" ~ args[0..$-2].join(",") ~ "] " ~ args[$-2] ~ " " ~ args[$-1];
    auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",
        "Distribution.Convolution.law (Distribution.Uniform.Spline.density" ~ params ~ ")",
        "1","fun x => (x : ℝ)",mean.toString,"0","1");
    law.density = pdf;
    return SplineReport(law,tactic ~ params ~ steps);
}

SplineReport splineReport(Arena a, FunctionResult result, bool checked = false, string axis = "@axis@") {
    import qsym.collected : outcomeType;
    import qsym.types : TypeId;
    auto ty = outcomeType(result,checked);
    auto b = result.bindings;
    if (ty == TypeId.init || b.typePool.view(ty).kind != TypeKind.real_) return SplineReport.init;
    auto flat = flatSpline(a,result,checked,axis);
    if (checked || flat.tactic.length) return flat;
    return treeSpline(a,result,axis);
}

private SplineReport flatSpline(Arena a, FunctionResult result, bool checked, string axis) {
    import std.array : join;
    import std.algorithm : min, max;
    import qsym.orbit : Reader;
    auto b = result.bindings;
    auto id = result.reduction.output.id;
    auto first = b.node(b.at(id));
    bool joined;
    if (!checked && first.op == BoundOp.distributionBind) {
        auto k = b.node(b.at(first.b));
        if (k.op == BoundOp.lambda) {
            auto body = b.node(b.at(k.a));
            joined = body.op == BoundOp.variable && body.data == 0;
        }
        if (joined) id = first.a;
    }
    auto marked = checked || joined;
    auto step = marked ? "qsym_marked_spline" : "qsym_spline";
    auto tactic = joined ? "qsym_affine_spline" : step;
    Interval[] boxes;
    string[] args, beforeDraw;
    bool composed;
    Rational mean;
    string steps = joined ? "\n  apply Distribution.Marks.projectReal" : "";
    while (true) {
        auto n = b.node(b.at(id));
        Interval x;
        if (n.op != BoundOp.distributionBind) break;
        auto k = b.node(b.at(n.b));
        if (k.op != BoundOp.lambda) return SplineReport.init;
        auto source = n.a;
        auto body = b.at(k.a);
        string[] images;
        // Compose only through invertible images of a real density.
        // Plain associativity would be unsound here: changing graph
        // coordinates can change the domain of a partial continuation.
        while (!interval(a,b,source,x)) {
            import qsym.binding : BoundTerm;
            auto src = b.node(b.at(source));
            if (marked || src.op != BoundOp.distributionBind) return SplineReport.init;
            auto h = b.node(b.at(src.b));
            if (h.op != BoundOp.lambda) return SplineReport.init;
            auto point = b.node(b.at(h.a));
            if (point.op != BoundOp.distributionDirac) return SplineReport.init;
            auto v = b.at(point.a);
            auto ctx = b.context(v);
            Reader.AffineForm!0 map;
            auto reader = Reader(a,b);
            if (ctx != b.context(body) ||
                !reader.affine(v.id,b.depth(ctx),map) || map.slope[0].zero)
                return SplineReport.init;
            images ~= "\n  qsym_affine_image (" ~ map.slope[0].toString ~ ")";
            BoundTerm[] values = [v];
            foreach (i; 1..b.depth(ctx)) values ~= b.variable(ctx,i);
            body = b.substitute(body,ctx,values);
            source = src.a;
        }
        string proof;
        foreach (i; 0..images.length)
            proof ~= images[i..$].join ~ "\n  qsym_regular_uniform" ~ x.arguments;
        beforeDraw ~= proof;
        composed |= images.length > 0;
        boxes ~= x;
        id = body.id;
    }
    if (!boxes.length || boxes.length == 1 && !checked) return SplineReport.init;

    // The variables are indexed from the innermost draw. Collect every
    // occurrence of a sample before transforming its interval. In particular
    // x+x-y uses two independent intervals and coefficients 2 and -1.
    const count = cast(uint)boxes.length;
    bool simple = count > 1 && returnsSum(a,b,id,count,marked);
    Reader.AffineForm!0 line;
    if (composed) tactic = "qsym_affine_spline";
    if (!simple) {
        auto reader = Reader(a,b);
        auto n = reader.node(id);
        if (marked) {
            if (n.op != BoundOp.distributionDirac) return SplineReport.init;
            n = reader.node(n.a);
        }
        if (n.op != BoundOp.distributionDirac || !reader.affine(n.a,count,line))
            return SplineReport.init;
        if (!checked) tactic = "qsym_affine_spline";
    }
    foreach (i, ref x; boxes) {
        steps ~= beforeDraw[i];
        if (simple) {
            if (composed) steps ~= "\n  qsym_spline_affine_draw" ~ x.arguments ~ " (1) (0)";
            else steps ~= "\n  " ~ step ~ "_draw" ~ x.arguments;
        } else {
            auto c = line.slope[count-i-1], d = i ? Rational(0) : line.offset;
            // Transport on the whole line requires a bijection. Even a
            // weight-zero region can contain an undefined continuation.
            if (c.zero) return SplineReport.init;
            steps ~= "\n  qsym_spline_affine_draw" ~ x.arguments ~
                     " (" ~ c.toString ~ ") (" ~ d.toString ~ ")";
            auto lo = c*x.lo+d, hi = c*x.hi+d;
            x = Interval(min(lo,hi),max(lo,hi));
        }
        args ~= "(" ~ x.lo.toString ~ "," ~ x.hi.toString ~ ")";
        mean = mean + (x.lo+x.hi)/Rational(2);
    }
    // The one-draw case is an affine image, with no convolution.
    // Use the same interval and change-of-variables witness as for sums.
    if (count == 1) {
        import qsym.uniformreport : uniformLaw;
        auto law = uniformLaw(boxes[0]);
        law.mean = law.score = null;
        return SplineReport(law, "qsym_uniform_eval\n  apply Distribution.MarkedBoundedEq.uniform" ~
            steps ~ "\n  qsym_spline_affine_done", "apply Distribution.Uniform.mass_one <;> norm_num",boxes[0]);
    }
    auto done = composed ? "qsym_composed_spline_done" : simple ? step ~ "_done" : "qsym_spline_affine_done";
    return finishSpline(boxes,axis,mean,args,tactic,steps ~ "\n  " ~ done);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    string draw(string x, string hi, string then) {
        return "bindD(weightD(λ(t:ℝ).[0≤t∧t≤" ~ hi ~ "]*(1/" ~ hi ~ ":ℝ),lebesgueD()),λ(" ~
            x ~ ":ℝ)." ~ then ~ ")";
    }
    SplineReport sum(string output, string upper = "1") {
        FunctionSyntax syntax;
        auto term = draw("x","1",draw("y",upper,draw("z","1","δ(" ~ output ~ ")")));
        return splineReport(a,syntax.run(a,term));
    }
    auto r = sum("x+y+z");
    assert(r.law.mean == "3/2" && r.law.display == r.law.density ~ "·λ[@axis@]");
    assert(r.law.density == "([0≤@axis@∧@axis@≤3]·(1/2·@axis@^2)+" ~
        "[1≤@axis@∧@axis@≤3]·(-3/2·(@axis@-1)^2)+[2≤@axis@∧@axis@≤3]·(3/2·(@axis@-2)^2))");
    assert(sum("z+(y+x)").law.density == r.law.density);
    assert(sum("x+y+z","2").law.mean == "2");
    assert(sum("x+z").law.mean == "1");
    assert(sum("x+x+z").law.mean == "3/2");
    assert(!sum("x*y+z").tactic.length);
    auto affine = sum("x+x-y+z+1/2");
    assert(affine.law.mean == "3/2" && affine.tactic.length);
    assert(affine.law.density == sum("2*x+z-y+1/2").law.density);

    FunctionSyntax syntax;
    // A draw may be mapped several times before its value is passed on.
    // A constant intermediate map projects out the newest coordinate.
    SplineReport composed(string output) {
        auto inner = draw("y","1","δ(" ~ output ~ ")");
        auto middle = "bindD(" ~ inner ~ ",λ(t:ℝ).δ(t))";
        auto body = "bindD(" ~ middle ~ ",λ(d:ℝ)." ~ draw("z","1","δ(d+z)") ~ ")";
        return splineReport(a,syntax.run(a,draw("x","1",body)));
    }
    assert(composed("x+y").law.density == r.law.density);
    assert(composed("x-2*y").law.density == sum("x-2*y+z").law.density);
    assert(composed("x").tactic.length && composed("x").law.mean == "1");
    // A missing variable alone cannot justify cancellation. Even a
    // constant image has to preserve the input mass.
    auto nonunit = syntax.run(a,"bindD(weightD(λ(t:ℝ).[0≤t∧t≤2],lebesgueD()),λ(x:ℝ)." ~
        draw("y","1","δ(y+7)") ~ ")");
    assert(!splineReport(a,nonunit).tactic.length);
    assert(!composed("x*y").tactic.length);
    assert(!composed("x+y*y").tactic.length);
    auto reflected = syntax.run(a,draw("x","1","δ(δ(2-3*x))"));
    auto single = splineReport(a,reflected,true);
    assert(single.box.lo == Rational(-1) && single.box.hi == Rational(2));
    assert(single.law.density == "([-1≤@axis@∧@axis@≤2]·(1/3))");
    assert(!splineReport(a,reflected).tactic.length);
    auto nonlinear = syntax.run(a,draw("x","1","δ(δ(x*x))"));
    assert(!splineReport(a,nonlinear,true).tactic.length);
    auto marked = syntax.run(a,draw("x","1",draw("y","1",draw("z","1","δ(δ(x+y+z))"))));
    assert(!splineReport(a,marked).tactic.length);
    assert(splineReport(a,marked,true).law.density == r.law.density);
    auto pair = syntax.run(a,draw("x","1",draw("y","1","δ(δ(x+x-y))")));
    auto image = splineReport(a,pair,true);
    assert(image.law.mean == "1/2");
    assert(image.law.density == "([-1≤@axis@∧@axis@≤2]·(1/2·(@axis@+1))+" ~
        "[0≤@axis@∧@axis@≤2]·(-1/2·@axis@)+[1≤@axis@∧@axis@≤2]·(-1/2·(@axis@-1)))");
    assert(!splineReport(a,pair).tactic.length);
    auto project = syntax.run(a,"bindD(" ~ draw("x","1",draw("y","1","δ(δ(x+x-y))")) ~
        ",λ(d:Distribution(ℝ)).d)");
    assert(splineReport(a,project).law.display == image.law.display);
}

unittest {
    import std.string : indexOf;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    enum u = "weightD(λ(x:ℝ).[0≤x∧x≤1]*(1:ℝ),lebesgueD())";
    enum pair = "bindD(" ~ u ~ ",λ(x:ℝ).bindD(" ~ u ~ ",λ(y:ℝ).δ(x+y)))";
    SplineReport nested(string output) {
        FunctionSyntax syntax;
        auto input = "bindD(" ~ pair ~ ",λ(t:ℝ).bindD(" ~ u ~ ",λ(z:ℝ).δ(" ~ output ~ ")))";
        return splineReport(a,syntax.run(a,input));
    }
    auto sum = nested("t+z");
    assert(sum.law.mean == "3/2" && sum.tactic.indexOf("qsym_tree_spline") == 0);
    assert(nested("1-2*t+z").law.mean == "-1/2");
    assert(!nested("t*z").tactic.length);
    assert(!nested("t-t+z").tactic.length);
    // Compare widths, not the boxes themselves. The output name must
    // not be captured by the finite difference index.
    auto boxes = new Interval[500];
    foreach (i, ref box; boxes)
        box = i%2 ? Interval(Rational(-1),Rational(0)) : Interval(Rational(1),Rational(2));
    auto pdf = density(boxes,Rational(0),"k");
    assert(pdf.indexOf("choose(500,k')") >= 0 && pdf.indexOf("0≤@axis@∧@axis@≤500") >= 0);
    auto half = Interval(Rational(0),Rational(1)/Rational(2));
    auto tail = density(boxes ~ half,Rational(0),"k");
    assert(tail.indexOf("[k'≤500]") >= 0 && tail.indexOf("choose(500,k')") >= 0);
    assert(tail.indexOf("max(@axis@-k'-1/2,0)^500") >= 0);
    // Different widths need not have coincident subset sums.
    auto w = Rational(1);
    foreach (ref box; boxes[0..14]) {
        box = Interval(Rational(0),w);
        w = w*Rational(2);
    }
    assert(density(boxes[0..14],Rational(0),"b").indexOf("b':𝔹^14") >= 0);
}
