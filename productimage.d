module qsym.productimage;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Op, Rational;
import qsym.mellin : Product, product;
import qsym.orbit : Reader;
import qsym.report : Report;
import qsym.types : TypeId, TypeKind;
import qsym.uniformreport : Interval, interval;
import std.array : split;
import std.conv : text;

@safe:

private struct Draw {
    Product model;
    uint id;
    bool restricted, strict;
    Rational limit;
}

private string density(Product[2] outputs, string[] names, Rational mass) {
    import qsym.ir : Builtin, Session, Sort;
    import qsym.simplify : simplify;
    import qsym.spec : Parameter;
    import qsym.text : Syntax;
    auto session = Session.open(), a = session.arena;
    auto d = a.real_(mass);
    Parameter[] parameters;
    string[] bounds;
    foreach (i,p; outputs) {
        auto name = names[i];
        auto negative = p.scale < Rational(0);
        bounds ~= negative ? name~"<0" : "0<"~name;
        bounds ~= negative ? p.scale.toString~"≤"~name : name~"≤"~p.scale.toString;
        parameters ~= Parameter(name,Sort.real_);
        auto x = a.variable(Sort.real_,cast(uint)i);
        auto slope = (negative ? -p.scale : p.scale).inverse;
        auto k = cast(uint)(p.count-1);
        auto factor = k%2 ? -slope : slope;
        foreach (j; 2 .. k+1) factor = factor/Rational(j);
        auto height = a.real_(factor);
        if (k) {
            auto log = a.call(Builtin.logR,[negative ? a.neg(x) : x]);
            if (!slope.one) {
                auto offset = a.call(Builtin.logR,[a.real_(slope)]);
                if (k==1) height = a.add(a.mul(height,offset),a.mul(height,log));
                else height = a.mul(height,a.pow(a.add(offset,log),k));
            } else height = a.mul(height,a.pow(log,k));
        }
        d = a.mul(d,height);
    }
    auto simple = simplify(a,d);
    if (simple.exhausted) return null;
    auto pdf = Syntax(parameters).format(a,simple.output);
    auto support = bounds[$-1];
    foreach_reverse (i,t; bounds[0..$-1]) {
        support = t~"∧"~support;
        if (i) support = "("~support~")";
    }
    if (pdf=="1") return "["~support~"]";
    return "(["~support~"]·("~pdf~"))";
}


/// Difference of the CDF at the two edges of a moving interval. For
/// negative scales a common unit term cancels outside the exponential.
private Report shift(Product p, Rational width, Rational bias, bool exponential,
                     Rational mass, bool normalize, string proof) {
    import qsym.ir : Builtin, Session, Sort, Term;
    import qsym.simplify : simplify;
    import qsym.spec : Parameter;
    import qsym.text : Syntax;
    auto session = Session.open(), a = session.arena;
    auto z = a.variable(Sort.real_,0);
    enum name = "@axis@";
    auto syntax = Syntax([Parameter(name,Sort.real_)]);
    auto slope = p.scale;
    bool reverse = slope < Rational(0);
    auto lo = width < Rational(0) ? bias+width : bias;
    auto hi = width < Rational(0) ? bias : bias+width;
    auto factor = (normalize ? Rational(1) : mass)/(hi-lo);
    string show(Term t) {
        auto reduced = simplify(a,t);
        return syntax.format(a,reduced.exhausted ? t : reduced.output);
    }
    string edge(Rational offset, Rational weight) {
        auto arg = a.sub(z,a.real_(offset));
        auto t = a.mul(a.real_(slope.inverse),exponential ? a.call(Builtin.logR,[arg]) : arg);
        auto r = t, coeff = Rational(1);
        foreach (i; 1 .. p.count) {
            coeff = -coeff/Rational(cast(long)i);
            auto power = a.pow(a.call(Builtin.logR,[t]),cast(uint)i);
            r = a.add(r,a.mul(a.real_(coeff),a.mul(t,power)));
        }
        string start, middle, finish;
        if (!exponential && reverse) {
            weight = -weight;
            start = text(name,"<",offset);
            middle = text(offset+slope,"<",name);
            finish = text(name,"≤",offset+slope);
        } else if (exponential) {
            auto endpoint = text("exp(",slope,")"), base = (offset+Rational(1)).toString;
            auto point = show(arg);
            start = reverse ? endpoint~"<"~point : base~"<"~name;
            middle = reverse ? name~"<"~base : point~"<"~endpoint;
            finish = reverse ? base~"≤"~name : endpoint~"≤"~point;
            if (reverse) r = a.sub(a.real_(1),r);
        } else {
            start = text(offset,"<",name);
            middle = text(name,"<",offset+slope);
            finish = text(offset+slope,"≤",name);
        }
        auto body = show(a.mul(a.real_(weight),r));
        return text("[",start,"]·([",middle,"]·(",body,")+[",finish,"]",
            weight.one ? "" : "·"~weight.toString,")");
    }
    auto pdf = "("~edge(lo,factor)~"+"~edge(hi,-factor)~")";
    auto args = text(" ",p.count-1," ",exponential," (",slope,") (",lo,") (",hi,")");
    auto literal = "Distribution.Convolution.law (Distribution.Uniform.Mellin.Joint.shifted"~args~")";
    if (!normalize) literal = text("Distribution.scaleValue (some (",mass,")) (",literal,")");
    auto law = Collected(pdf~"·λ[@axis@]","ℝ",literal,mass.toString,null,null,"0",mass.toString);
    law.density = pdf;
    auto tactic = text("qsym_products_shift",args," (",width,") (",bias,") (",mass,")",
        proof,"\n  qsym_products_scalar");
    return Report(law,normalize ? "BoundedNormalized" : "BoundedEq",tactic,null,true);
}

/// Assign binders to coordinates backwards, passing each dependency of
/// a nested monomial to the same coordinate as its result. Repeated or
/// shared factors cannot be treated as independent draws.
package Report productImage(Arena a, FunctionResult result, string axis, bool normalize) {
    auto b = result.bindings;
    if (b is null || result.lowered || result.exhausted || !b.integrateContinuous()) return Report.init;
    auto ty = outcomeType(result,false);
    if (ty==TypeId.init) return Report.init;
    auto t = b.typePool.view(ty);
    bool scalar = t.kind==TypeKind.real_;
    if (!scalar && (t.kind!=TypeKind.vector || !t.dimension.constant || t.length!=2 ||
        b.typePool.view(t.fields[0]).kind!=TypeKind.real_)) return Report.init;
    auto names = axis.split(",");
    if (!scalar && names.length!=2) return Report.init;
    auto reader = Reader(a,b);
    auto d = reader.node(result.reduction.output.id);
    Draw[] draws;
    while (d.op==BoundOp.distributionBind) {
        Draw draw;
        draw.id = d.a;
        if (draws.length>=64 || reader.node(d.b).op!=BoundOp.lambda ||
            !product(a,b,d.a,false,draw.model,false,cast(uint)draws.length) ||
            draw.model.cut.present) return Report.init;
        draws ~= draw;
        d = reader.node(reader.node(d.b).a);
    }
    auto n = cast(uint)draws.length;
    if (n<2) return Report.init;
    uint tests;
    bool collect(uint id) {
        auto p = reader.node(id);
        if (++tests>16 || p.op!=BoundOp.primitive) return false;
        auto op = a.view(a.at(p.data)).op;
        if (op==Op.and_) return collect(p.a) && collect(p.b);
        Rational limit;
        auto x = reader.node(p.a);
        if ((op!=Op.le && op!=Op.lt) || x.op!=BoundOp.variable || x.data>=n ||
            !reader.constant(p.b,limit) || limit<=Rational(0)) return false;
        auto draw = &draws[n-1-x.data];
        if (!draw.restricted || limit<draw.limit || limit==draw.limit && op==Op.lt) {
            draw.restricted = true;
            draw.limit = limit;
            draw.strict = op==Op.lt;
        }
        return true;
    }
    while (d.op==BoundOp.conditional) {
        if (reader.node(d.c).op!=BoundOp.distributionZero || !collect(d.a)) return Report.init;
        d = reader.node(d.b);
    }
    if (d.op!=BoundOp.distributionDirac) return Report.init;
    Product[2] outputs;
    bool term(uint id, out Product p) {
        auto value = b.at(id);
        auto point = b.distribution(b.context(value),BoundOp.distributionDirac,[value]);
        return product(a,b,point.id,false,p,false,n);
    }
    bool exponential;
    Rational bias;
    if (scalar) {
        uint[] pending = [d.a];
        size_t index;
        bool swap;
        while (pending.length) {
            auto id = pending[$-1];
            pending.length--;
            auto v = reader.node(id);
            Rational constant;
            if (reader.constant(id,constant)) {
                bias = bias+constant;
                continue;
            }
            if (v.op==BoundOp.primitive) {
                auto op = a.view(a.at(v.data));
                if (op.op==Op.add) {
                    pending ~= v.b;
                    pending ~= v.a;
                    continue;
                }
                import qsym.ir : Builtin;
                if (op.op==Op.builtin && op.value==Builtin.expR) {
                    if (exponential) return Report.init;
                    exponential = true;
                    swap = index==1;
                    id = v.a;
                }
            }
            if (index==2 || !term(id,outputs[index++])) return Report.init;
        }
        if (index!=2) return Report.init;
        if (!exponential) {
            // A nested sample can itself be a product. Choose the axis
            // with one independent draw as the uniform summand.
            size_t[] counts;
            size_t count(Product p) {
                size_t k = p.count;
                foreach (j,used; p.uses) if (used) k = k+counts[$-1-j];
                return k;
            }
            foreach (draw; draws) counts ~= count(draw.model);
            swap = count(outputs[1])>1;
        }
        if (swap) {
            auto temp = outputs[0];
            outputs[0] = outputs[1];
            outputs[1] = temp;
        }
    } else {
        d = reader.node(d.a);
        foreach (ref p; outputs) {
            if (d.op!=BoundOp.vectorCons || !term(d.a,p)) return Report.init;
            d = reader.node(d.b);
        }
        if (d.op!=BoundOp.vectorNil) return Report.init;
    }
    auto mass = Rational(1);
    string proof;
    foreach_reverse (i,draw; draws) {
        if (outputs[0].uses[0]==outputs[1].uses[0]) return Report.init;
        bool first = outputs[0].uses[0];
        auto p = draw.model;
        auto args = text(" u",i," ",first," ",p.count," ",outputs[0].count," ",outputs[1].count,
            " ",p.coefficient()," (",outputs[0].coefficient(1),", ",outputs[1].coefficient(1),")");
        string head;
        if (draw.restricted) {
            Interval box;
            if (!interval(a,b,draw.id,box) || !box.lo.zero) return Report.init;
            if (draw.limit<p.scale) p.scale = draw.limit;
            auto share = p.scale/box.hi;
            mass = mass*share;
            head = text("\n  qsym_products_clip u",i," ",first," ",outputs[0].count," ",outputs[1].count,
                " (",box.hi,") (",p.scale,") (",outputs[0].coefficient(1),", ",outputs[1].coefficient(1),
                ") (Set.Ii",draw.strict?"o":"c"," (",draw.limit,")) (",share,")");
        } else head = "\n  qsym_products_act"~args~p.proof;
        proof = head~proof;
        foreach (j,ref outp; outputs) {
            auto chosen = (j==0)==first;
            outp.uses = outp.uses[1..$];
            foreach (k,used; p.uses) if (used && outp.uses[k]) return Report.init;
            if (!chosen) continue;
            foreach (k,used; p.uses) if (used) outp.uses[k] = true;
            outp.scale = outp.scale*p.scale;
            outp.count += p.count;
        }
    }
    auto l = outputs[0], m = outputs[1];
    if (!l.count || !m.count || (!exponential && l.count+m.count<3)) return Report.init;
    if (scalar) {
        if (m.count!=1 || l.count>32) return Report.init;
        return shift(l,m.scale,bias,exponential,mass,normalize,proof);
    }
    auto pdf = density(outputs,names,normalize ? Rational(1) : mass);
    if (!pdf.length) return Report.init;
    auto args = text(" ",l.count-1," ",m.count-1," ((",l.scale,"),(",m.scale,"))");
    auto literal = "Distribution.Uniform.Mellin.Joint.law"~args;
    if (!normalize) literal = text("Distribution.scaleValue (some (",mass,")) (",literal,")");
    auto display = text(pdf,"·λ[",names[0],"]·λ[",names[1],"]");
    auto law = Collected(display,"(Fin 2 → ℝ)",literal,mass.toString,null,null,"0",mass.toString);
    auto start = normalize ? "qsym_products_normal" : "qsym_products_raw";
    auto tactic = text(start,args," (",mass,")",proof,"\n  qsym_products_point");
    return Report(law,normalize ? "Uniform.Mellin.Joint.Normal" : "ImageEq",tactic);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    enum unit = "weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD())";
    Report image(string expression, string axis) {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        auto model = syntax.run(a,"bindD("~unit~",λ(x:ℝ).bindD("~unit~",λ(y:ℝ).bindD("~
            unit~",λ(z:ℝ).δ("~expression~"))))");
        return productImage(a,model,axis,true);
    }
    assert(image("x*z,y","v,w").tactic.length);
    assert(!image("x*z,x*y","v,w").tactic.length);
    assert(!image("x*x*z,y","v,w").tactic.length);
    assert(image("y-x*z","r").law.display == image("z-y*x","r").law.display);
    assert(image("y-x*z","r").tactic.length);
    assert(!image("y-x*y","r").tactic.length);
}
