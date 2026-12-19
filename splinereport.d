module qsym.splinereport;

import qsym.binding : BoundOp;
import qsym.gaussianreport : returnsSum;
import qsym.collected : Collected;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Rational;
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

private string fresh(string name, string used) {
    import std.string : indexOf;
    while (used.indexOf(name) >= 0) name ~= "'";
    return name;
}

private string displacement(Rational x) {
    return x.zero ? "" : x < Rational(0) ? "+" ~ (-x).toString : "-" ~ x.toString;
}

/// The binomial expansion of n equal-width differences. At the upper
/// endpoint the omitted last power is zero (degree ≥ 1).
private string equalWidths(string n, string degree, string lower, string upper,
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
                         string used) {
    auto bit = fresh("b",used), i = fresh("i",used);
    auto sum = "(∑(" ~ i ~ ":ℕ). [" ~ i ~ "<" ~ n ~ "]·" ~ bit ~ "[" ~ i ~ "]";
    import std.string : replace;
    auto shift = origin == "0" ? "" : "-(" ~ origin ~ ")";
    return "((∑(" ~ bit ~ ":𝔹^" ~ n ~ "). (-1)^" ~ sum ~ ")·max(@axis@" ~ shift ~ "-" ~
        sum ~ "·" ~ widths.replace("@i@",i) ~ "),0)^" ~ degree ~ ")/(" ~ degree ~ "!·" ~ factor ~ "))";
}

private string factored(Interval[] boxes, Rational origin, string used) {
    import std.conv : text;
    import std.array : join;
    string[] widths;
    auto volume = Rational(1);
    foreach (box; boxes) {
        origin = origin + box.lo;
        widths ~= box.width.toString;
        volume = volume * box.width;
    }
    return endpoints(text(boxes.length),text(boxes.length-1),origin.toString,
                     "[" ~ widths.join(",") ~ "][@i@]",volume.toString,used);
}

/// Translate and merge sorted lists of truncated powers. Coalesce equal
/// widths by Pascal's identity in a single pass, even for shifted boxes.
private string density(Interval[] boxes, Rational origin, string used) {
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
    auto denominator = Rational(1);
    Knot[] knots;
    if (equal) {
        if (count > expandedBytes/16) return compact();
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
            Knot[] next;
            size_t l, r;
            while (l < knots.length || r < knots.length) {
                if (next.length > expandedBytes/16) return compact();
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
            knots = next;
        }
        knots.length--;
    }
    auto outp = appender!string();
    auto hi = upper.toString;
    foreach (k; knots) {
        auto c = k.coefficient / denominator;
        auto z = k.x.zero ? "@axis@" : "(@axis@" ~ displacement(k.x) ~ ")";
        auto power = count == 2 ? z : z ~ "^" ~ to!string(count-1);
        if (!c.one) power = "(" ~ c.toString ~ "·" ~ power ~ ")";
        if (outp.data.length) outp.put("+");
        outp.put("[" ~ k.x.toString ~ "≤@axis@∧@axis@≤" ~ hi ~ "]·" ~ power);
        if (outp.data.length > expandedBytes) return compact();
    }
    return "(" ~ outp.data ~ ")";
}

/// An iteration of x ↦ m·x+c·U+d. The image of U must have positive
/// width. The stopping test, recursive argument and returned register
/// are checked separately from the arithmetic in the update.
private struct UniformWalk {
    import qsym.ir : Term;
    Term count;
    bool upward;
    Interval source;
    Rational seed, scale, slope = Rational(1), offset;

    bool read(Arena a, FunctionResult result) {
        import qsym.randomwalkchecked : Walk;
        import qsym.orbit : Reader;
        import qsym.ir : Builtin, Op, Sort;
        auto b = result.bindings;
        auto w = Walk(a,b);
        auto reader = Reader(a,b);
        auto app = w.node(result.reduction.output.id);
        uint start, initial;
        if (app.op != BoundOp.apply || !w.pair(app.b,start,initial) ||
            !reader.constant(initial,seed)) return false;
        auto loop = w.inside(app.a,BoundOp.distributionKernel);
        auto branch = w.node(w.inside(w.inside(loop,BoundOp.lambda),BoundOp.lambda));
        if (branch.op != BoundOp.conditional) return false;
        auto test = w.node(branch.a);
        upward = w.builtin(branch.a,Builtin.ltZ);
        if (upward) {
            Rational zero;
            if (!reader.constant(start,zero) || !zero.zero ||
                !w.variable(w.inside(test.a,BoundOp.first),0) ||
                !w.scalar(test.b,Op.builtin,Sort.integer)) return false;
            auto end = a.view(a.at(w.node(test.b).data));
            if (end.value != Builtin.castNZ) return false;
            count = a.at(end.a);
        } else {
            if (!w.naturalTerm(start) || !w.primitive(branch.a,Op.not_) ||
                !w.builtin(test.a,Builtin.nonzeroZ)) return false;
            auto castId = w.node(test.a).a;
            if (!w.builtin(castId,Builtin.castNZ) ||
                !w.variable(w.inside(w.node(castId).a,BoundOp.first),0)) return false;
            count = a.at(w.node(start).data);
        }
        if (!w.parameter(w.inside(upward ? branch.c : branch.b,BoundOp.distributionDirac),0))
            return false;
        auto step = w.node(upward ? branch.b : branch.c);
        auto call = w.node(w.inside(step.b,BoundOp.lambda));
        uint next, arg;
        if (step.op != BoundOp.distributionBind || call.op != BoundOp.apply ||
            !w.variable(call.a,2) || !w.pair(call.b,next,arg) || !w.variable(arg,0) ||
            !w.builtin(next,upward ? Builtin.addZ : Builtin.subN)) return false;
        auto index = w.node(next);
        Rational unit;
        if (!w.variable(w.inside(index.a,BoundOp.first),1) ||
            !reader.constant(index.b,unit) || !unit.one) return false;

        // Compose the deterministic images from outside in. No
        // dependence on the loop index or another draw is admitted.
        auto id = step.a;
        uint coordinate(uint i) {
            return w.variable(i,0) ? 0 : w.parameter(i,1) ? 1 : uint.max;
        }
        while (!interval(a,b,id,source)) {
            auto image = w.node(id);
            if (image.op != BoundOp.distributionBind) return false;
            auto value = w.inside(w.inside(image.b,BoundOp.lambda),BoundOp.distributionDirac);
            Reader.AffineForm!2 form;
            if (value == Walk.absent || !reader.affine(value,2,form,false,&coordinate) ||
                form.slope[0].zero) return false;
            offset = offset + slope*form.offset;
            scale = scale + slope*form.slope[1];
            slope = slope*form.slope[0];
            id = image.a;
        }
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
                           bool symbolic, string used, out string mean) {
    import std.conv : text;
    import std.string : indexOf;
    auto m = walk.scale;
    auto mag = m < Rational(0) ? -m : m;
    auto center = (box.lo+box.hi)/Rational(2);
    if (symbolic && (n.indexOf('+') >= 0 || n.indexOf('·') >= 0 || n.indexOf('^') >= 0)) n = "(" ~ n ~ ")";
    auto degree = symbolic ? "(" ~ n ~ "-1)" : (count-Rational(1)).toString;
    auto d = box.width;
    // Even the powers and their coefficients can be larger than the
    // requested presentation. Leave them factored when necessary.
    // For non-unit rational scales, all 2^n subset shifts differ:
    // equality would give a polynomial with coefficients 0,±1 and
    // a nonzero rational root of magnitude other than one. Use the
    // factored formula directly if the shifts alone exceed the layout.
    bool small = !symbolic && count <= Rational(expandedBytes/16);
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
            auto origin = step*walk.seed;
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
    if (m.one) {
        string translate(Rational v) {
            return symbolic ? plus(walk.seed.toString,v,n) : (walk.seed+count*v).toString;
        }
        mean = translate(center);
        return equalWidths(n,degree,translate(box.lo),translate(box.hi),d,used);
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
    string orbit(Rational v) {
        auto f = fixed(v);
        return numeric ? (f+(walk.seed-f)*power).toString : plus(f.toString,walk.seed-f,p);
    }
    mean = orbit(center);
    auto halfWidth = d/Rational(2);
    if (mag.one) {
        string endpoint(Rational sign) {
            if (symbolic) return plus(mean,sign*halfWidth,n);
            auto f = fixed(center);
            return (f+(walk.seed-f)*power+sign*count*halfWidth).toString;
        }
        return equalWidths(n,degree,endpoint(Rational(-1)),endpoint(Rational(1)),d,used);
    }
    auto r = base(mag);
    string lower;
    if (m > Rational(0)) lower = orbit(box.lo);
    else {
        auto f = fixed(center), radius = halfWidth/(mag-Rational(1));
        if (numeric) {
            auto absPower = power < Rational(0) ? -power : power;
            lower = (f+(walk.seed-f)*power-radius*(absPower-Rational(1))).toString;
        } else {
            auto start = plus((f+radius).toString,walk.seed-f,p);
            lower = plus(start,-radius,r ~ "^" ~ n);
        }
    }
    auto scale = (d.one ? "" : base(d) ~ "^" ~ n ~ "·") ~ r ~ "^(" ~ n ~ "·" ~ degree ~ "/2)";
    return endpoints(n,degree,lower,multiple(d,r ~ "^@i@"),scale,used);
}

package auto countedSpline(Arena a, FunctionResult result, string axis,
                           FunctionSyntax* syntax) {
    import qsym.report : Report;
    import qsym.ir : Term;
    import qsym.rowproduct : lengthNames;
    import std.conv : text;
    UniformWalk walk;
    if (result.bindings is null || result.lowered || result.exhausted || result.scalarOnly ||
        !result.bindings.integrateContinuous() || !walk.read(a,result)) return Report.init;
    string n, N;
    Term[] lengths;
    auto symbolic = !a.isNumber(walk.count);
    Rational count;
    if (!symbolic) {
        count = a.number(walk.count).re;
        if (count < Rational(2)) return Report.init;
        n = N = count.toString;
    } else if (syntax is null || !lengthNames(a,walk.count,*syntax,lengths,n,N)) return Report.init;
    auto box = walk.innovation();
    auto s = "(" ~ walk.seed.toString ~ ")", m = "(" ~ walk.scale.toString ~ ")";
    auto args = text(" (",N,") ",s," ",m);
    auto bounds = text(" (",box.lo.toString,",",box.hi.toString,")");
    auto tactic = (walk.upward ? "qsym_range_spline (" ~ N ~ " : ℤ)" : "qsym_counted_spline") ~ args ~
        walk.source.arguments ~ text(" (",walk.slope.toString,") (",walk.offset.toString,")") ~ box.arguments;
    import qsym.uniformreport : uniformLaw;
    if (walk.scale.zero) {
        // A reset forgets all previous values, but only after the
        // first draw. In particular the zero-step law is still atomic.
        auto law = uniformLaw(box);
        law.literal = "Distribution.Uniform.Spline.resetLaw (" ~ N ~ ") " ~ s ~ bounds;
        auto reset = Report(law,"BoundedEq",tactic,tactic,true,"qsym_counted_mass");
        if (symbolic) {
            reset.symbolicLaw = true;
            reset.lengths = lengths;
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
    report.lengths = lengths;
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
    import std.array : join;
    import std.algorithm : min, max;
    import qsym.orbit : Reader;
    auto b = result.bindings;
    auto reader = Reader(a,b);
    Interval[] boxes;
    string[] args;
    Rational mean;

    bool visit(uint id, Rational scale, Rational offset, out string proof) {
        Interval x;
        if (interval(a,b,id,x)) {
            auto u = scale*x.lo+offset, v = scale*x.hi+offset;
            auto box = Interval(min(u,v),max(u,v));
            boxes ~= box;
            args ~= "(" ~ box.lo.toString ~ "," ~ box.hi.toString ~ ")";
            mean = mean + (u+v)/Rational(2);
            proof = "\n  qsym_tree_draw" ~ x.arguments ~ " (" ~ scale.toString ~ ") (" ~ offset.toString ~ ")";
            return true;
        }
        uint[] sources;
        auto n = reader.node(id);
        while (n.op == BoundOp.distributionBind) {
            auto k = reader.node(n.b);
            if (k.op != BoundOp.lambda) return false;
            sources ~= n.a;
            n = reader.node(k.a);
        }
        Reader.AffineForm!0 map;
        if (!sources.length || n.op != BoundOp.distributionDirac ||
            !reader.affine(n.a,cast(uint)sources.length,map)) return false;
        // No occurrence of an outer sample is allowed in this row.
        // Every local occurrence contributes to the same slope.
        foreach (i, source; sources) {
            auto c = scale*map.slope[sources.length-i-1];
            auto d = i ? Rational(0) : offset + scale*map.offset;
            auto start = args.length;
            string sub;
            if (c.zero || !visit(source,c,d,sub)) return false;
            proof ~= "\n  qsym_tree_bind [" ~ args[start..$].join(",") ~ "] (" ~ c.toString ~ ") (" ~ d.toString ~ ")" ~ sub;
        }
        proof ~= "\n  qsym_tree_point";
        return true;
    }
    string steps;
    if (!visit(result.reduction.output.id,Rational(1),Rational(0),steps) || boxes.length < 2)
        return SplineReport.init;
    return finishSpline(boxes,axis,mean,args,"qsym_tree_spline",steps);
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
    assert(!sum("x+z").tactic.length);
    assert(!sum("x+x+z").tactic.length);
    assert(!sum("x*y+z").tactic.length);
    auto affine = sum("x+x-y+z+1/2");
    assert(affine.law.mean == "3/2" && affine.tactic.length);
    assert(affine.law.density == sum("2*x+z-y+1/2").law.density);

    FunctionSyntax syntax;
    // A draw may be mapped several times before its value is passed on.
    // Each intermediate map must be invertible in the newest coordinate.
    SplineReport composed(string output) {
        auto inner = draw("y","1","δ(" ~ output ~ ")");
        auto middle = "bindD(" ~ inner ~ ",λ(t:ℝ).δ(t))";
        auto body = "bindD(" ~ middle ~ ",λ(d:ℝ)." ~ draw("z","1","δ(d+z)") ~ ")";
        return splineReport(a,syntax.run(a,draw("x","1",body)));
    }
    assert(composed("x+y").law.density == r.law.density);
    assert(composed("x-2*y").law.density == sum("x-2*y+z").law.density);
    assert(!composed("x").tactic.length);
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
    // Different widths need not have coincident subset sums.
    auto w = Rational(1);
    foreach (ref box; boxes[0..14]) {
        box = Interval(Rational(0),w);
        w = w*Rational(2);
    }
    assert(density(boxes[0..14],Rational(0),"b").indexOf("b':𝔹^14") >= 0);
}
