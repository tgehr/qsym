module qsym.branchspline;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational;
import qsym.orbit : Reader;
import qsym.report : Report;
import qsym.splinereport : density;
import qsym.types : TypeId, TypeKind;
import qsym.uniformreport : Interval, interval;
import std.array : join;
import std.conv : text;

@safe:

private struct Input {
    bool draw;
    Rational value;
}

private struct Path {
    Rational mass;
    Interval[] boxes;
    string steps;

    string arguments() const {
        string[] items;
        foreach (w; boxes) items ~= text("(",w.lo,",",w.hi,")");
        return "[" ~ items.join(",") ~ "]";
    }

    // Insert one interval into the sorted multiset and supply the
    // permutation witnessing that only the order of summands changed.
    string prepend(Interval box, ref Interval[] target) {
        if (box.width.zero) return "(Or.inl (by norm_num))";
        if (mass.zero) return "(Or.inr (Or.inl (by norm_num)))";
        size_t i;
        while (i < boxes.length && (boxes[i].lo < box.lo ||
            boxes[i].lo == box.lo && boxes[i].hi < box.hi)) ++i;
        auto next = boxes[0..i] ~ [box] ~ boxes[i..$];
        if (target.length && target != next) return null;
        target = next;
        string proof = "(.refl _)";
        foreach (_; 0..i) proof = "(.trans (.swap _ _ _) (.cons _ " ~ proof ~ "))";
        return "(Or.inr (Or.inr " ~ proof ~ "))";
    }
}

private struct Paths {
    Reader r;
    uint budget = 256;
    bool shifted;
    Rational shift;

    // Substitute known, total values of the deterministic binders. A
    // terminal affine expression must use every random input exactly once.
    bool evaluate(uint id, Input[] env, bool terminal, out Rational value) {
        Reader.AffineForm!0 form;
        if (!r.affine(id,cast(uint)env.length,form)) return false;
        value = form.offset;
        foreach (i,u; env) {
            auto c = form.slope[$-1-i];
            if (u.draw) {
                if (terminal ? !c.one : !c.zero) return false;
            } else value = value + u.value*c;
        }
        return value.words < 128;
    }

    bool decide(uint id, Input[] env, out bool yes) {
        auto n = r.node(id);
        if (n.op != BoundOp.primitive) return false;
        auto op = r.a.view(r.a.at(n.data));
        bool neg = op.op == Op.not_;
        if (neg) {
            n = r.node(n.a);
            if (n.op != BoundOp.primitive) return false;
            op = r.a.view(r.a.at(n.data));
        }
        Rational v;
        if (op.op != Op.builtin ||
            op.value != Builtin.nonzeroN && op.value != Builtin.nonzeroZ && op.value != Builtin.nonzeroQ ||
            !evaluate(n.a,env,false,v)) return false;
        yes = v.zero == neg;
        return true;
    }

    bool read(uint id, Input[] env, out Path path) {
        if (!budget || env.length > 32) return false;
        --budget;
        auto n = r.node(id);
        if (n.op == BoundOp.conditional) {
            bool test;
            return decide(n.a,env,test) && read(test ? n.b : n.c,env,path);
        }
        if (n.op == BoundOp.distributionZero) {
            path.steps = "\n  qsym_slab_reject";
            return true;
        }
        if (n.op == BoundOp.distributionDirac) {
            Rational t;
            if (!evaluate(n.a,env,true,t) || shifted && shift != t) return false;
            shift = t;
            shifted = true;
            path.mass = Rational(1);
            path.steps = "\n  qsym_slab_point";
            return true;
        }
        Interval box;
        if (n.op != BoundOp.distributionBind || !interval(r.a,r.b,n.a,box)) return false;
        auto k = r.node(n.b);
        if (k.op != BoundOp.lambda) return false;

        // A branch may produce the final law or pass a deterministic
        // value to the rest of the program. Preserve the continuation
        // instead of assuming a particular register or counter update.
        auto branch = r.node(k.a);
        bool bind = branch.op == BoundOp.distributionBind;
        uint next;
        if (bind) {
            auto body = r.node(branch.b);
            if (body.op != BoundOp.lambda) return false;
            next = body.a;
            branch = r.node(branch.a);
        }
        if (branch.op != BoundOp.conditional) return false;
        auto cond = r.node(branch.a);
        if (cond.op != BoundOp.primitive) return false;
        auto op = r.a.view(r.a.at(cond.data)).op;
        if (op != Op.lt && op != Op.le) return false;
        bool forward = r.local(cond.a);
        Rational cut;
        if (!r.local(forward ? cond.a : cond.b) || !r.constant(forward ? cond.b : cond.a,cut) ||
            cut < box.lo || box.hi < cut) return false;
        string guard = forward ? (op == Op.lt ? "x < " : "x ≤ ") ~ cut.toString :
            "¬ (" ~ cut.toString ~ (op == Op.lt ? " < x)" : " ≤ x)");
        auto inputs = env ~ Input(true);
        bool follow(uint source, out Path p) {
            if (!bind) return read(source,inputs,p);
            auto point = r.node(source);
            Rational t;
            return point.op == BoundOp.distributionDirac && evaluate(point.a,inputs,false,t) &&
                read(next,inputs ~ Input(false,t),p);
        }
        Path left,right;
        if (!follow(forward ? branch.b : branch.c,left) ||
            !follow(forward ? branch.c : branch.b,right)) return false;
        auto l = Interval(box.lo,cut), u = Interval(cut,box.hi);
        auto hl = left.prepend(l,path.boxes), hr = right.prepend(u,path.boxes);
        if (!hl.length || !hr.length) return false;
        path.mass = (l.width*left.mass + u.width*right.mass) / box.width;
        if (path.mass.words > 128) return false;
        path.steps = text("\n  qsym_slab_split (",box.lo,") (",cut,") (",box.hi,") (",left.mass,") (",right.mass,
            ") ",left.arguments," ",right.arguments," (fun x => ",guard,") ",hl," ",hr,
            "\n  qsym_slab_branch",left.steps,"\n  qsym_slab_branch",right.steps);
        return true;
    }
}

/// Merge branches when the terminal sums have identical multisets of
/// uniform intervals. The same certificate handles varied thresholds,
/// nonzero offsets and different discrete updates along each path.
Report branchSpline(Arena a, FunctionResult result, bool normalize) {
    auto ty = outcomeType(result,false), b = result.bindings;
    if (ty == TypeId.init || b.typePool.view(ty).kind != TypeKind.real_ ||
        !b.integrateContinuous() || !b.integrateDiscrete()) return Report.init;
    auto tree = Paths(Reader(a,b));
    Path path;
    if (!tree.read(result.reduction.output.id,null,path)) return Report.init;
    auto z = path.mass.toString;
    enum ns = "Distribution.Uniform.Spline.";
    string step = "qsym_indexed_expression\n  try qsym_uniform_eval\n  apply " ~ ns ~ "Branch.";
    if (path.mass.zero) {
        if (normalize) return Report.init;
        auto law = Collected("0","ℝ","Distribution.zeroValue","0",null,null,"0","0");
        auto empty = Report(law,"BoundedEq",step ~ "empty (" ~ tree.shift.toString ~ ")" ~ path.steps);
        empty.successView = "Λ(x:ℝ). 0";
        return empty;
    }
    if (path.boxes.length < 2) return Report.init;
    auto pdf = density(path.boxes,tree.shift,"",true);
    auto literal = text(ns,"shiftedLaw ",path.arguments," (",tree.shift,")");
    auto view = pdf ~ "·λ[@axis@]";
    string abstraction;
    if (normalize) step ~= "normalized (" ~ z ~ ") (by norm_num)";
    else {
        import std.string : replace;
        step ~= "raw";
        abstraction = "Λ(t:ℝ). " ~ view.replace("@axis@","t");
        if (!path.mass.one) {
            abstraction = z ~ "·(" ~ abstraction ~ ")";
            view = z ~ "·" ~ view;
        }
        literal = "Distribution.scaleValue (some (" ~ z ~ ")) (" ~ literal ~ ")";
    }
    auto law = Collected(view,"ℝ",literal,z,null,null,"0",z);
    law.density = normalize || path.mass.one ? pdf : z ~ "·" ~ pdf;
    auto report = Report(law,normalize ? "BoundedNormalized" : "BoundedEq",step ~ path.steps,null,true);
    report.successView = abstraction;
    return report;
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;

    auto session = Session.open(), a = session.arena;
    auto box = "weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD())";
    Report test(string value, string second, string other) {
        FunctionSyntax syntax;
        string side(string l, string r) {
            return "bindD(" ~ box ~ ",λ(y:ℝ).if y<" ~ second ~ " then " ~ l ~ " else " ~ r ~ ")";
        }
        auto reject = "zeroD(ℝ)";
        auto body = "if x<1/3 then " ~ side(reject,"δ(" ~ value ~ ")") ~
            " else " ~ side("δ(" ~ other ~ ")",reject);
        return branchSpline(a,syntax.run(a,"bindD(" ~ box ~ ",λ(x:ℝ)." ~ body ~ ")"),true);
    }
    auto split = test("x+y+1","1/3","1+y+x");
    assert(split.law.mass == "4/9");
    assert(split.law.density.length && split.relation == "BoundedNormalized");
    assert(!test("x+y","1/2","x+y").tactic.length);          // unequal interval multisets
    assert(!test("x+y","1/3","x+y+1").tactic.length);        // differing locations
    assert(!test("x+y","1/3","x*x+y").tactic.length);        // nonlinear image
    assert(!test("x+y","1/3","x+y+1/(x-1)").tactic.length);  // partial return
}
