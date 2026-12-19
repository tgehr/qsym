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

    bool failure(uint i) {
        return node(i).op==BoundOp.distributionDirac && node(node(i).a).op==BoundOp.distributionZero;
    }

    // Compose checked affine continuations from the outside in. Each
    // continuation must propagate the zero-mass marker unchanged.
    bool postMap(ref BoundNode row, ref Rational shift, ref Rational slope) {
        import qsym.orbit : Reader;
        auto reader=Reader(a,b);
        while(row.op==BoundOp.distributionBind) {
            auto k=node(row.b);
            if(k.op!=BoundOp.lambda) return false;
            auto select=node(k.a);
            if(select.op!=BoundOp.conditional || !failure(select.b)) return false;
            auto neg=node(select.a);
            if(!prim(neg,Op.not_) || !prim(node(neg.a),Op.nonzero)) return false;
            auto mass=node(node(neg.a).a), live=node(select.c);
            if(mass.op!=BoundOp.distributionMass || !local(mass.a) ||
                live.op!=BoundOp.distributionBind || !local(live.a) || node(live.b).op!=BoundOp.lambda)
                return false;
            Rational u,v;
            if(!reader.point(node(live.b).a,1,v,u) || u.zero) return false;
            shift=shift+slope*v;
            slope=slope*u;
            row=node(row.a);
        }
        return true;
    }

    // Laurent polynomials of degree -1..1 in z=x-pole. A single DAG
    // pass handles reciprocals before or after distributing the numerator,
    // as well as additions of terms with differently scaled denominators.
    bool readPole(uint root, Rational pole, out Rational centre, out Rational residue,
                  out Rational denominator) {
        import qsym.orbit : Reader;
        auto reader=Reader(a,b);
        struct Form { Rational inverse, fixed, linear; }
        Form[uint] forms;
        uint[] stack=[root];
        while(stack.length) {
            auto i=stack[$-1];
            if(i in forms) { stack.length--; continue; }
            auto n=node(i);
            Form value;
            if(prim(n,Op.inv)) {
                Rational shift, slope;
                if(!reader.linear(n.a,shift,slope) || slope.zero || -shift/slope!=pole) return false;
                if(denominator.zero) denominator=slope;
                value.inverse=slope.inverse;
            } else if(prim(n,Op.add) || prim(n,Op.mul)) {
                if(n.a !in forms) { stack~=n.a; continue; }
                if(n.b !in forms) { stack~=n.b; continue; }
                auto x=forms[n.a], y=forms[n.b];
                if(prim(n,Op.add)) {
                    value=Form(x.inverse+y.inverse,x.fixed+y.fixed,x.linear+y.linear);
                } else {
                    if((!x.inverse.zero && !y.inverse.zero) || (!x.linear.zero && !y.linear.zero))
                        return false;
                    value=Form(x.inverse*y.fixed+x.fixed*y.inverse,
                        x.fixed*y.fixed+x.inverse*y.linear+x.linear*y.inverse,
                        x.linear*y.fixed+x.fixed*y.linear);
                }
            } else {
                if(!reader.linear(i,value.fixed,value.linear)) return false;
                value.fixed=value.fixed+value.linear*pole;
            }
            forms[i]=value;
            stack.length--;
        }
        auto f=forms[root];
        if(!f.linear.zero || f.inverse.zero) return false;
        centre=f.fixed;
        residue=f.inverse;
        return true;
    }

    // A nonconstant fractional linear map has just one excluded point.
    // Each side of the pole is monotone, with orientation given by the
    // determinant. If it splits the interval the two image rays are disjoint.
    bool fraction(BoundNode k, Profile p, out Profile q) {
        import qsym.orbit : Reader;
        import std.conv : text;
        Rational offset, scale=Rational(1);
        if (!p.uniform || p.end!=Profile.End.number || !postMap(k,offset,scale) ||
            k.op!=BoundOp.conditional || !prim(node(k.a),Op.nonzero) || !failure(k.c)) return false;
        auto reader=Reader(a,b);
        Rational guard,coefficient;
        if (!reader.linear(node(k.a).a,guard,coefficient) || coefficient.zero) return false;
        auto pole = -guard/coefficient;
        auto outp=node(k.b);
        if(!postMap(outp,offset,scale)) return false;

        // Strict arithmetic can carry repeated definedness checks even
        // within the nonzero branch. Only discard equivalent exclusions.
        bool excludes(uint i) {
            Rational g,h;
            auto test=node(i);
            return prim(test,Op.nonzero) && reader.linear(test.a,g,h) && !h.zero && -g/h==pole;
        }
        while(outp.op==BoundOp.guard || outp.op==BoundOp.conditional) {
            if(outp.op==BoundOp.guard) {
                if(!excludes(outp.a)) return false;
                outp=node(outp.b);
            } else {
                auto neg=node(outp.a);
                if(!failure(outp.b) || !prim(neg,Op.not_) || !prim(node(neg.a),Op.nonzero)) return false;
                auto tested=node(node(neg.a).a);
                Rational c;
                if(tested.op!=BoundOp.guard || !excludes(tested.a) ||
                    !reader.constant(tested.b,c) || c.zero) return false;
                outp=node(outp.c);
            }
        }
        if (outp.op!=BoundOp.distributionDirac || node(outp.a).op!=BoundOp.distributionDirac)
            return false;
        Rational centre,residue,w;
        if (!readPole(node(outp.a).a,pole,centre,residue,w)) return false;
        auto t=-pole*w;
        centre=scale*centre+offset;
        auto u=centre*w, v=centre*t+scale*residue*w;
        auto det=u*t-v*w;
        if (det.zero) return false;
        auto args=text(" (",u,") (",v,") (",w,") (",t,")");
        auto law="("~ns~"fraction_transport "~p.pdf~args~" (by norm_num) (by norm_num))";
        q.pdf="("~ns~"fractional"~args~" "~p.pdf~")";
        q.proof="("~ns~"checkedAt ("~pole.toString~") "~p.proof~" "~law~
                " (by qsym_fraction_rows) (by qsym_fraction_point))";
        q.unit="("~ns~"Transport.unit "~law~" "~p.unit~")";
        auto increasing = det>Rational(0);
        string bound(Rational x, bool first) {
            if (x==pole) return null;
            auto y=((u*x+v)/(w*x+t)).toString;
            return first==increasing ? y~"≤"~axis : axis~"≤"~y;
        }
        auto lo=bound(p.lo,true), hi=bound(p.hi,false);
        auto joint=p.lo<pole && pole<p.hi ? "∨" : "∧";
        q.support=lo~(lo.length && hi.length ? joint : "")~hi;

        // |u*t-v*w| / (u-w*y)^2, factoring the slope for an integral shift.
        auto factor=(increasing?det:-det)/(p.hi-p.lo);
        auto shift=u/w;
        string z;
        if (shift.integral) {
            factor=factor/(w*w);
            z=shift.zero ? axis : "("~axis~(shift<Rational(0)?"+":"")~(-shift).toString~")";
        } else {
            z="("~(-w).toString~"·"~axis~(u<Rational(0)?"":"+")~u.toString~")";
        }
        q.factor=(factor.one?"":factor.toString~"·")~"("~z~"^2)⁻¹";
        q.selfDelimited=factor.one;
        return true;
    }

    // Both input and output may use a different affine coordinate.
    // Keeping the logarithm's positivity guard exact matters off the
    // support as well: the checked row must always be a defined marker.
    bool affineLog(BoundNode row, Profile p, out Profile q) {
        import qsym.orbit : Reader;
        import std.conv : text;
        Rational shift, scale=Rational(1);
        if (!p.uniform || p.end!=Profile.End.number || !postMap(row,shift,scale) ||
            row.op!=BoundOp.conditional || !prim(node(row.a),Op.lt) || !failure(row.c)) return false;
        auto test=node(row.a), live=node(row.b);
        if (!postMap(live,shift,scale)) return false;
        auto guarded=live.op==BoundOp.guard;
        auto g=live;
        if (guarded) live=node(live.b);
        if (live.op!=BoundOp.distributionDirac || node(live.a).op!=BoundOp.distributionDirac)
            return false;
        auto value=node(live.a).a;
        if (guarded && (node(g.a).op!=BoundOp.defined || node(g.a).a!=value)) return false;
        auto f=node(value);
        if (!call(f,Builtin.logR)) return false;
        auto reader=Reader(a,b);
        Rational k,r,l0,l1,u0,u1;
        if (!reader.linear(f.a,r,k) || k.zero || !reader.linear(test.a,l0,l1) ||
            !reader.linear(test.b,u0,u1) || (u1-l1)*k<=Rational(0) || (u1-l1)*r!=(u0-l0)*k)
            return false;
        auto lo=k*p.lo+r, hi=k*p.hi+r;
        if (k<Rational(0)) { auto tmp=lo; lo=hi; hi=tmp; }
        if (lo<Rational(0)) return false;

        auto args=text(" (",k,") (",r,")"), post=text(" (",scale,") (",shift,")");
        auto law=text("(",ns,"affine_log (",p.lo,") (",p.hi,")",args,post,
                " (by norm_num) (by norm_num) (by norm_num) (by norm_num))");
        q.pdf="("~ns~"affineImage"~post~" ("~ns~"logarithm ("~ns~"affineImage"~args~" "~p.pdf~")))";
        q.proof=text("(",ns,"checkedAt (",-r/k,") ",p.proof," ",law,
                " (by qsym_fraction_rows) (by qsym_affine_log_point))");
        q.unit="("~ns~"Transport.unit "~law~" "~p.unit~")";
        auto intercept=-shift/scale;
        string arg=axis;
        if (scale==Rational(-1)) arg="-"~axis;
        else if (!scale.one) arg~="·("~scale.inverse.toString~")";
        if (!intercept.zero) arg~=(intercept<Rational(0)?"":"+")~intercept.toString;
        auto y="exp("~arg~")";
        string bound(Rational t,bool lower) {
            if (t.zero) return null;
            if (t.one) return lower==(scale>Rational(0)) ? shift.toString~"≤"~axis :
                axis~"≤"~shift.toString;
            return lower?t.toString~"≤"~y:y~"≤"~t.toString;
        }
        q.support=bound(lo,true)~(lo.zero?"":"∧")~bound(hi,false);
        auto divisor=(hi-lo)*scale;
        if(divisor<Rational(0)) divisor=-divisor;
        q.factor=(divisor.one?"":divisor.inverse.toString~"·")~y;
        q.selfDelimited=divisor.one;
        return true;
    }

    bool mapped(uint id, bool checked, out Profile outp) {
        // Peel the bind spine iteratively. Only the terminal map may
        // contain checked markers, all preceding steps transport total tests.
        uint[] steps;
        Profile p;
        do {
            auto d=node(id);
            if(d.op!=BoundOp.distributionBind || node(d.b).op!=BoundOp.lambda) return false;
            steps~=node(d.b).a;
            id=d.a;
        } while(!source(id,p));
        foreach_reverse(i,step; steps) {
            if(!transport(node(step), checked && i==0, p, outp)) return false;
            p=outp;
        }
        return true;
    }

    bool directLog(BoundNode row) {
        if (row.op!=BoundOp.conditional || !prim(node(row.a),Op.lt) ||
            !zero(node(row.a).a) || !local(node(row.a).b) || !failure(row.c)) return false;
        auto live=node(row.b);
        if (live.op!=BoundOp.distributionDirac || node(live.a).op!=BoundOp.distributionDirac)
            return false;
        auto f=node(node(live.a).a);
        return call(f,Builtin.logR) && local(f.a);
    }

    bool transport(BoundNode k, bool checked, Profile p, out Profile outp) {
        // Keep direct logarithms in endpoint coordinates, so that
        // log(exp(t)) may cancel even for a non-rational endpoint.
        bool logarithm=checked && directLog(k);
        if (logarithm) k=node(k.b);
        else if (checked && (fraction(k,p,outp) || affineLog(k,p,outp))) return true;
        if(k.op!=BoundOp.distributionDirac) return false;
        if(checked) k=node(k.a);
        if(k.op!=BoundOp.distributionDirac) return false;
        auto f=node(k.a);
        string witness, proof;
        outp.guard=p.guard;
        if (logarithm) {
            if(!p.uniform || p.lo<Rational(0)) return false;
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
