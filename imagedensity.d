module qsym.imagedensity;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, weight;
import qsym.ir : Arena, Builtin, Op, Rational;
import qsym.report : Report;
import qsym.types : TypeKind;
import qsym.uniformreport : Interval, interval;
import std.string : replace;

@safe:

private enum axis = "@axis@";
private enum ns = "Distribution.ImageDensity.";

// A density and the two independent witnesses required at a terminal
// observation. The first identifies all total tests, the second its mass.
private struct Profile {
    string pdf, proof, unit;
    string support, factor;
    bool uniform, selfDelimited;
    Rational evenVariance;
    Rational lo, hi;
    // Exponential and logarithmic upper ends can be exact without being
    // rational. Track their original arguments to cancel the inverse map.
    enum End { number, exponential, logarithm, logRatio }
    End end;
    Rational base;
    string guard;

    string expression(string y) const {
        auto v = factor.replace(axis,y);
        if (!support.length) return v;
        auto test = "[" ~ support.replace(axis,y) ~ "]";
        if(v=="1") return test;
        if(selfDelimited) return "("~test~"·"~v~")";
        return "(" ~ test ~ "·(" ~ v ~ "))";
    }
}

private struct Analyzer {
    Arena a;
    Bindings b;

    BoundNode node(uint i) { return b.node(b.at(i)); }
    bool local(uint i) { auto n = node(i); return n.op == BoundOp.variable && n.data == 0; }
    bool prim(BoundNode n, Op op) { return n.op == BoundOp.primitive && a.view(a.at(n.data)).op == op; }
    bool call(BoundNode n, Builtin f) { return prim(n,Op.builtin) && a.view(a.at(n.data)).value == f; }
    bool number(uint i, out Rational r) {
        auto n = node(i);
        if (n.op != BoundOp.scalar || !a.isNumber(a.at(n.data))) return false;
        auto x = a.number(a.at(n.data));
        r = x.re;
        return x.im.zero && r.words <= 32;
    }
    bool zero(uint i) { Rational r; return number(i,r) && r.zero; }

    // Read a normalized box with one endpoint at zero. Check both the
    // width and its reciprocal before accepting an analytic endpoint.
    bool analyticBox(uint id, ref Profile p, out string upper, out string height) {
        auto d = node(id);
        if (d.op!=BoundOp.distributionWeight || node(d.b).op!=BoundOp.distributionLebesgue ||
            node(d.a).op!=BoundOp.lambda) return false;
        auto w=node(node(d.a).a);
        if (!prim(w,Op.mask) || !prim(node(w.a),Op.and_)) return false;
        auto l=node(node(w.a).a), u=node(node(w.a).b);
        if (!prim(l,Op.le) || !prim(u,Op.le)) return false;
        if (local(l.a)) { auto t=l; l=u; u=t; }
        if (!zero(l.a) || !local(l.b) || !local(u.a) ||
            node(u.b).op!=BoundOp.scalar || node(w.b).op!=BoundOp.scalar) return false;
        auto right=a.at(node(u.b).data), scale=a.at(node(w.b).data);
        auto term=a.view(right);
        if (term.op==Op.builtin && term.value==Builtin.expR && a.isNumber(a.at(term.a))) {
            auto t=a.number(a.at(term.a)).re;
            if (t.words>32 || scale!=a.call(Builtin.expR,[a.real_(-t)])) return false;
            p.end=Profile.End.exponential;
            p.hi=t;
            upper="(Real.exp ("~t.toString~"))";
            height="exp("~(-t).toString~")";
            return true;
        }
        bool logArg(uint t, out Rational r) {
            auto v=a.view(a.at(t));
            if(v.op!=Op.builtin || v.value!=Builtin.logR || !a.isNumber(a.at(v.a))) return false;
            r=a.number(a.at(v.a)).re;
            return r.words<=32 && r>Rational(1);
        }
        if (logArg(right.id,p.hi)) {
            if(scale!=a.inv(right)) return false;
            p.end=Profile.End.logarithm;
            upper="(Real.log ("~p.hi.toString~"))";
            height="log("~p.hi.toString~")⁻¹";
        } else {
            if(term.op!=Op.mul) return false;
            auto factor=term.a, numerator=term.b;
            if(a.view(a.at(factor)).op!=Op.inv) { factor=term.b; numerator=term.a; }
            auto inv=a.view(a.at(factor));
            if(inv.op!=Op.inv || !logArg(inv.a,p.base) || !logArg(numerator,p.hi)) return false;
            if(scale!=a.mul(a.at(inv.a),a.inv(a.at(numerator)))) return false;
            p.end=Profile.End.logRatio;
            upper="((Real.log ("~p.base.toString~"))⁻¹ * Real.log ("~p.hi.toString~"))";
            height="log("~p.hi.toString~")⁻¹·log("~p.base.toString~")";
            p.guard="have hb := Real.log_pos (show (1:ℝ) < "~p.base.toString~" by norm_num)\n  ";
        }
        p.guard~="have ht := Real.log_pos (show (1:ℝ) < "~p.hi.toString~" by norm_num)\n  ";
        return true;
    }

    bool source(uint id, out Profile p) {
        Gaussian g;
        if (weight(a,b,node(id),g)) {
            auto m=g.mean, v=g.variance, width=Rational(2)*v;
            auto z=m.zero ? axis : "("~axis~(m<Rational(0)?"+":"-")~(m<Rational(0)?-m:m).toString~")";
            if(m.zero) p.evenVariance=v;
            p.factor="sqrt("~(width.one?"":width.toString~"·")~"π)⁻¹·exp(-"~
                (width.one?"":width.inverse.toString~"·")~z~"^2)";
            p.pdf="(Distribution.Gaussian.pdf ("~m.toString~") ("~v.toString~"))";
            p.unit="(Distribution.Gaussian.mass_one _ (by norm_num))";
            p.proof="("~ns~"weights (p := "~p.pdf~") (by intro x; qsym_gauss_weight))";
            return true;
        }
        Interval i;
        string lo="(0)", hi;
        if (interval(a,b,id,i)) {
            p.lo=i.lo;
            p.hi=i.hi;
            lo="("~p.lo.toString~")";
            hi="("~p.hi.toString~")";
            p.factor=i.width.inverse.toString;
        } else if (!analyticBox(id,p,hi,p.factor)) return false;
        p.uniform=true;
        p.pdf="(Distribution.Uniform.pdf "~lo~" "~hi~")";
        p.unit="(Distribution.Uniform.mass_one (a := "~lo~") (b := "~hi~") (by first | norm_num1; done | positivity))";
        auto wt=p.end==Profile.End.number ? "qsym_uniform_weight "~lo~" "~hi :
            "qsym_image_box "~hi;
        p.proof="("~ns~"weights (p := "~p.pdf~") (by "~wt~"))";
        return true;
    }

    // The same two-to-one rule works for every even input. The Gaussian
    // source above supplies a proof of symmetry, independent of its scale.
    bool foldMap(BoundNode f, Profile p, ref Profile q, out string witness) {
        if(p.evenVariance.zero) return false;
        auto even="("~ns~"gaussian_even ("~p.evenVariance.toString~"))";
        q.support="0<"~axis;
        if(prim(f,Op.abs) && local(f.a)) {
            q.pdf="("~ns~"folded "~p.pdf~")";
            q.factor="2·"~p.factor;
            witness="("~ns~"fold "~p.pdf~" "~even~")";
            return true;
        }
        auto c=Rational(1);
        if(prim(f,Op.mul)) {
            if(number(f.a,c)) f=node(f.b);
            else if(number(f.b,c)) f=node(f.a);
            else return false;
        }
        if(c<=Rational(0) || !prim(f,Op.pow) || a.view(a.at(f.data)).value!=2 || !local(f.a))
            return false;
        auto arg=" ("~c.toString~")";
        witness="("~ns~"square "~p.pdf~" "~even~arg~" (by norm_num))";
        q.pdf="("~ns~"squared"~arg~" "~p.pdf~")";
        auto width=Rational(2)*p.evenVariance*c;
        import qsym.budget : Budget, Limit;
        import qsym.elementary : Elementary;
        Rational root;
        string scale;
        try {
            if(new Elementary(a,new Budget(100_000,8,64)).root(width,2,root))
                scale="sqrt("~axis~"·π)⁻¹"~(root.one?"":"·("~root.inverse.toString~")");
        } catch(Limit) { /* A non-factored radical is exact as well. */ }
        if(!scale.length) scale="sqrt("~width.toString~"·"~axis~"·π)⁻¹";
        q.factor=scale~"·exp(-"~axis~(width.one?"":"·("~width.inverse.toString~")")~")";
        return true;
    }

    bool mapped(uint id, bool checked, out Profile outp, uint depth = 0) {
        if(depth>=12) return false;
        auto d=node(id);
        if(d.op!=BoundOp.distributionBind || node(d.b).op!=BoundOp.lambda) return false;
        Profile p;
        if(!source(d.a,p) && !mapped(d.a,false,p,depth+1)) return false;
        auto k=node(node(d.b).a);
        bool logarithm;
        if (checked && k.op==BoundOp.conditional && prim(node(k.a),Op.lt) &&
            zero(node(k.a).a) && local(node(k.a).b) && node(k.c).op==BoundOp.distributionDirac &&
            node(node(k.c).a).op==BoundOp.distributionZero) {
            logarithm=true;
            k=node(k.b);
        }
        if(k.op!=BoundOp.distributionDirac) return false;
        if(checked) k=node(k.a);
        if(k.op!=BoundOp.distributionDirac) return false;
        auto f=node(k.a);
        string witness, proof;
        outp.guard=p.guard;
        if (logarithm) {
            if(!p.uniform || p.lo<Rational(0) || !call(f,Builtin.logR) || !local(f.a)) return false;
            if(p.end!=Profile.End.number && p.end!=Profile.End.exponential) return false;
            auto hi=p.end==Profile.End.exponential ? p.hi.toString :
                p.hi.one ? "0" : "log("~p.hi.toString~")";
            auto lo=p.lo.zero ? "" : (p.lo.one ? "0" : "log("~p.lo.toString~")")~"≤";
            outp.support=lo~axis~"≤"~hi;
            outp.selfDelimited=p.end==Profile.End.exponential || p.factor=="1";
            if(p.end==Profile.End.exponential)
                outp.factor="exp("~axis~(p.hi<Rational(0)?"+":"-")~(p.hi<Rational(0)?-p.hi:p.hi).toString~")";
            else outp.factor=(p.factor=="1"?"":p.factor~"·")~"exp("~axis~")";
            outp.pdf="("~ns~"logarithm "~p.pdf~")";
            witness="("~ns~"log "~p.pdf~" (by apply "~ns~"uniform_negative; norm_num))";
            proof=" (by qsym_image_log_rows) (by qsym_image_log_value)";
        } else if(!checked && foldMap(f,p,outp,witness)) {
            proof=" (by qsym_image_point)";
        } else {
            bool power=call(f,Builtin.powerR);
            Rational base;
            if(power) {
                if(!number(f.a,base) || base<=Rational(1) || !local(f.b)) return false;
            } else if(!call(f,Builtin.expR) || !local(f.a)) return false;
            auto rate=power?"(Real.log ("~base.toString~"))":"1";
            if(power) {
                outp.guard~="have hk := Real.log_pos (show (1:ℝ) < "~base.toString~" by norm_num)\n  ";
                witness="("~ns~"exp_mul "~p.pdf~" "~rate~" hk.ne')";
            } else witness="("~ns~"exp "~p.pdf~")";
            outp.pdf="("~ns~"exponential "~rate~" "~p.pdf~")";
            string coefficient=power?"·log("~base.toString~")⁻¹":"";
            if(p.uniform) {
                string bound(Rational t) {
                    if(t.zero) return "1";
                    if(!power) return "exp("~t.toString~")";
                    auto lit=base.integral?base.toString:"("~base.toString~")";
                    return t.one ? lit : lit~"^("~t.toString~")";
                }
                string hi;
                if(p.end==Profile.End.number) {
                    hi=bound(p.hi);
                    if(p.factor!="1") coefficient~="·"~p.factor;
                } else if((!power && p.end==Profile.End.logarithm) ||
                        (power && p.end==Profile.End.logRatio && p.base==base)) {
                    hi=p.hi.toString;
                    coefficient="·log("~hi~")⁻¹";
                } else return false;
                outp.support=bound(p.lo)~"≤"~axis~"∧"~axis~"≤"~hi;
                outp.factor=axis~"⁻¹"~coefficient;
            } else {
                auto inv="log("~axis~")";
                if(power) inv="("~inv~coefficient~")";
                outp.support="0<"~axis~(p.support.length?"∧("~p.support.replace(axis,inv)~")":"");
                outp.factor=axis~"⁻¹"~coefficient~"·"~p.factor.replace(axis,inv);
            }
            proof=checked?" (by qsym_image_rows) (by qsym_image_point)":" (by qsym_image_point)";
        }
        outp.unit="("~ns~"Transport.unit "~witness~" "~p.unit~")";
        outp.proof="("~ns~(checked?"checked ":"map ")~p.proof~" "~witness~proof~")";
        return true;
    }
}

Report imageDensity(Arena a, FunctionResult result, bool checked) {
    auto b=result.bindings;
    if(b is null || result.scalarOnly || result.lowered || result.exhausted) return Report.init;
    auto d=result.reduction.output;
    auto ty=b.typePool.view(b.type(d));
    if (b.context(d)!=b.empty() || ty.kind!=TypeKind.distribution) return Report.init;
    ty=b.typePool.view(ty.fields[0]);
    if(checked) {
        if(ty.kind!=TypeKind.distribution) return Report.init;
        ty=b.typePool.view(ty.fields[0]);
    }
    if(ty.kind!=TypeKind.real_) return Report.init;
    Profile p;
    auto reader=Analyzer(a,b);
    if(!reader.mapped(d.id,checked,p)) return Report.init;
    auto density=p.expression(axis);
    auto law=Collected(density~"·λ[@axis@]","ℝ","Distribution.Convolution.law "~p.pdf,"1",null,null,"0","1");
    law.density=density;
    auto prove=p.guard~"qsym_uniform_eval\n  refine "~p.proof;
    auto unit=p.guard~(checked?"unfold errorProbability\n  rw [Distribution.Marks.mass]\n  ":"")~"exact "~p.unit;
    return Report(law,checked?"MarkedBoundedEq":"TotalEq",prove,null,true,unit);
}
