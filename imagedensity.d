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
    Rational rate, height;
    uint degree;
    Rational lo, hi;
    // Exponential and logarithmic upper ends can be exact without being
    // rational. Track their original arguments to cancel the inverse map.
    enum End { number, exponential, logarithm, logRatio }
    End end;
    Rational base;
    string guard;
    string path, nonnegative, exponent, transition;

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
            p.support="0≤"~axis~"∧"~axis~"≤exp("~t.toString~")";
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
        p.support="0≤"~axis~"∧"~axis~"≤log("~p.hi.toString~")"~
            (p.end==Profile.End.logRatio?"·log("~p.base.toString~")⁻¹":"");
        p.guard~="have ht := Real.log_pos (show (1:ℝ) < "~p.hi.toString~" by norm_num)\n  ";
        return true;
    }

    // Read a half-line mask and a monomial times a decaying exponential.
    // The coefficient must match the integral at this rate and degree.
    // In particular an arbitrary positive weight is not a probability law.
    bool erlangSource(uint id, out Profile p) {
        import qsym.orbit : Reader;
        import std.conv : text;
        auto d=node(id);
        if (d.op!=BoundOp.distributionWeight || node(d.a).op!=BoundOp.lambda ||
            node(d.b).op!=BoundOp.distributionLebesgue) return false;
        auto w=node(node(d.a).a);
        if (!prim(w,Op.mask)) return false;
        auto test=node(w.a);
        bool closed=prim(test,Op.le);
        if ((!closed && !prim(test,Op.lt)) || !zero(test.a) || !local(test.b)) return false;

        Rational height=Rational(1), rate;
        uint degree, budget=128;
        uint[] stack=[w.b];
        auto reader=Reader(a,b);
        while (stack.length) {
            if (!budget) return false;
            --budget;
            auto i=stack[$-1]; stack.length--;
            auto f=node(i);
            Rational x;
            if (prim(f,Op.mul)) stack~=[f.a,f.b];
            else if (number(i,x)) height=height*x;
            else if (local(i)) ++degree;
            else if (prim(f,Op.pow) && local(f.a)) {
                auto n=a.view(a.at(f.data)).value;
                if (n>64) return false;
                degree+=n;
            } else if (call(f,Builtin.expR) && rate.zero) {
                Rational m,k;
                if (!reader.linear(f.a,m,k) || !m.zero || k>=Rational(0)) return false;
                rate=-k;
            } else return false;
            if (degree>64 || height.words>128 || rate.words>32) return false;
        }
        if (rate.zero) return false;
        auto z=rate;
        foreach (j; 1..degree+1) {
            z=z*rate/Rational(j);
            if (z.words>128) return false;
        }
        if (z!=height) return false;
        p.rate=rate;
        p.degree=degree;
        p.height=height;
        p.pdf=text("(",ns,"erlang ",degree," (",rate,") ",closed? "true":"false",")");
        p.unit=text("(",ns,"erlang_mass ",degree," ",closed? "true":"false"," (by norm_num))");
        p.proof="("~ns~"weights (p := "~p.pdf~") (by qsym_erlang_weight))";
        p.nonnegative=text("(",ns,"erlang_negative ",degree," (",rate,") ",closed? "true":"false",")");
        p.support=(closed?"0≤":"0<")~axis;
        p.factor=(height.one?"":height.toString~"·")~
            (degree ? axis~(degree==1?"":"^"~text(degree))~"·" : "")~
            "exp(-"~(rate.one?"":rate.toString~"·")~axis~")";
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
        } else if (!analyticBox(id,p,hi,p.factor)) return erlangSource(id,p);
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
        if (!postMap(k,offset,scale) ||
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
        q.guard=p.guard;
        if (!p.uniform || p.end!=Profile.End.number) {
            // Write the inverse map as pole + residue/(y-centre).
            // The excluded output must be masked before evaluating it.
            residue=residue*scale;
            auto distance=residue<Rational(0)?-residue:residue;
            auto z=centre.zero?axis:"("~axis~(centre<Rational(0)?"+":"")~(-centre).toString~")";
            if (!p.rate.zero && pole.zero) {
                // Pull the monomial through the inverse map together with
                // the Jacobian. Retain the sign of the image half-line.
                auto c=p.height*distance;
                foreach (j; 0..p.degree) {
                    c=c*residue;
                    if (c.words>256) return false;
                }
                auto decay=-p.rate*residue;
                q.support=residue>Rational(0)?centre.toString~"<"~axis:axis~"<"~centre.toString;
                q.factor=(c.one?"":c.toString~"·")~"("~z~"^"~text(p.degree+2)~")⁻¹·exp("~
                    (decay.one?"":decay==Rational(-1)?"-":decay.toString~"·")~z~"⁻¹)";
            } else {
                auto x="("~(pole.zero?"":pole.toString~"+")~"("~residue.toString~")·"~z~"⁻¹)";
                q.support=axis~"≠"~centre.toString;
                q.factor=(distance.one?"":distance.toString~"·")~"("~z~"^2)⁻¹·"~p.expression(x);
            }
            return true;
        }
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

    // Some normalized draws retain a branch consisting of a zero-mass
    // point scaled by constants. Its payload is total even at zero. Do
    // not use this identity for an arbitrary zero-weight computation.
    bool peel(ref uint id) {
        auto d=node(id);
        if (d.op==BoundOp.distributionAdd) {
            auto tail=node(d.b);
            bool vanishes;
            while (tail.op==BoundOp.distributionScale) {
                Rational r;
                if (!number(tail.a,r)) return false;
                vanishes|=r.zero;
                tail=node(tail.b);
            }
            if (!vanishes || tail.op!=BoundOp.distributionDirac) return false;
            auto marker=node(tail.a);
            if (marker.op!=BoundOp.distributionZero) {
                import qsym.orbit : Reader;
                Rational value;
                if (marker.op!=BoundOp.distributionDirac ||
                    !Reader(a,b).constant(marker.a,value)) return false;
            }
            id=d.a;
            d=node(id);
        }
        while (d.op==BoundOp.distributionScale) {
            Rational r;
            if (!number(d.a,r) || !r.one) return false;
            id=d.b;
            d=node(id);
        }
        return true;
    }

    // A checked bind reopens its input marker only after testing its
    // mass. Retain that check in the proof, including for the zero row.
    bool reopen(ref BoundNode k) {
        if (k.op!=BoundOp.conditional || !failure(k.b)) return false;
        auto neg=node(k.a), step=node(k.c);
        if (!prim(neg,Op.not_) || !prim(node(neg.a),Op.nonzero) ||
            step.op!=BoundOp.distributionBind || !local(step.a) || node(step.b).op!=BoundOp.lambda)
            return false;
        auto mass=node(node(neg.a).a);
        if (mass.op!=BoundOp.distributionMass || !local(mass.a)) return false;
        k=node(node(step.b).a);
        return true;
    }

    // Carry support information and a witness valid for subsequent
    // checked binds. A logarithm needs a new nonnegativity proof at each
    // stage. Knowing that a density integrates to one is insufficient.
    bool logStep(BoundNode k, Profile p, out Profile q) {
        auto continued=p.path.length!=0;
        if (continued && !reopen(k)) return false;
        if (!directLog(k)) return false;
        string live=p.nonnegative, rows, path;
        if (continued) {
            if (!live.length) return false;
            rows="(by intro d hd; rcases hd with rfl | ⟨x,rfl⟩ <;> qsym_image_marker)";
            path=p.path;
        } else {
            rows="(by intro x _; qsym_image_marker)";
            path="("~ns~"start "~p.proof~")";
            if (p.rate.zero) {
                if (!p.uniform || p.end!=Profile.End.number || p.lo<Rational(0)) return false;
                auto args=" (a := ("~p.lo.toString~")) (b := ("~p.hi.toString~"))";
                live="("~ns~"uniform_negative"~args~" (by norm_num))";
                if (p.lo>=Rational(1))
                    q.nonnegative="("~ns~"log_negative "~p.pdf~" ("~ns~"uniform_below_one (by norm_num)))";
            }
        }
        auto witness="("~ns~"log "~p.pdf~" "~live~")";
        q.transition=witness;
        q.pdf="("~ns~"logarithm "~p.pdf~")";
        q.unit="("~ns~"Transport.unit "~witness~" "~p.unit~")";
        q.path="("~ns~"next "~path~" "~witness~" "~rows~" (by qsym_image_next "~live~"))";
        q.proof="("~ns~"finish "~q.path~")";

        auto inv="exp("~axis~")";
        if (!p.rate.zero) {
            import std.conv : text;
            q.factor=(p.height.one?"":p.height.toString~"·")~
                "exp("~(p.degree?text(p.degree+1)~"·":"")~axis~"-"~
                (p.rate.one?"":p.rate.toString~"·")~inv~")";
            return true;
        }
        q.height=continued?p.height:(p.hi-p.lo).inverse;
        q.exponent=axis~(continued?"+"~p.exponent.replace(axis,inv):"");
        // A first uniform stage here is always followed by a second
        // logarithm. Its inverse exp(y) is positive, so the original
        // lower endpoint 1 adds no restriction to exp(exp(y)).
        q.support=continued?p.support.replace(axis,inv):
            (p.lo<=Rational(1)?"":p.lo.toString~"≤"~inv~"∧")~inv~"≤"~p.hi.toString;
        q.factor=(q.height.one?"":q.height.toString~"·")~"exp("~q.exponent~")";
        q.selfDelimited=q.height.one;
        return true;
    }

    // A checked bind may appear inside the positive branch of the
    // preceding guard. Read each stage with the same support calculus,
    // but verify their composition directly on the original source.
    bool inlineLog(BoundNode row, Profile p, out Profile q) {
        if (!p.uniform || p.lo<Rational(1) || !positiveTest(row)) return false;
        auto step=node(row.b);
        if (step.op!=BoundOp.distributionBind || node(step.b).op!=BoundOp.lambda) return false;
        row.b=step.a;
        auto point=node(row.b);
        if (point.op==BoundOp.guard) {
            auto test=node(point.a), live=node(point.b);
            if (test.op!=BoundOp.defined || live.op!=BoundOp.distributionDirac ||
                node(live.a).op!=BoundOp.distributionDirac || node(live.a).a!=test.a) return false;
            row.b=point.b;
        }
        Profile mid;
        if (!logStep(row,p,mid) || !logStep(node(node(step.b).a),mid,q)) return false;
        auto chain="("~ns~"Transport.comp "~mid.transition~" "~q.transition~")";
        q.proof="("~ns~"checkedAt 1 "~p.proof~" "~chain~
            " (by qsym_image_inline_rows) (by qsym_image_inline_point))";
        return true;
    }

    // Compose the transports inside a continuation as well as across
    // a spine of binds. Each intermediate row must be a total point.
    bool scaledPower(BoundNode k, Profile p, out Profile q) {
        import qsym.orbit : Reader;
        auto reader=Reader(a,b);
        if (!p.uniform || p.end!=Profile.End.number) return false;
        uint[] pending;
        uint budget=128;
        bool descend(ref BoundNode row) {
            while (row.op==BoundOp.distributionBind) {
                if (!budget || node(row.b).op!=BoundOp.lambda) return false;
                --budget;
                pending~=node(row.b).a;
                row=node(row.a);
            }
            return true;
        }
        auto row=k;
        if (!descend(row)) return false;
        auto guarded=row.op==BoundOp.guard;
        auto guard=row;
        if (guarded) row=node(row.b);
        if (row.op!=BoundOp.distributionDirac) return false;
        auto f=node(row.a);
        Rational scale=Rational(1), base;
        auto arg=row.a;
        if (prim(f,Op.mul)) {
            if (reader.constant(f.a,scale)) arg=f.b;
            else if (reader.constant(f.b,scale)) arg=f.a;
            else return false;
            f=node(arg);
        }
        if (scale<=Rational(0) || !call(f,Builtin.powerR) || !local(f.b) ||
            !reader.constant(f.a,base) || base<=Rational(1)) return false;
        if (guarded && (node(guard.a).op!=BoundOp.defined || node(guard.a).a!=arg)) return false;
        auto rate="(Real.log ("~base.toString~"))";
        auto witness="("~ns~"exp_mul "~p.pdf~" "~rate~" (Real.log_pos (by norm_num)).ne')";
        q.pdf="("~ns~"exponential "~rate~" "~p.pdf~")";
        auto args=" ("~scale.toString~") 0";
        witness="("~ns~"Transport.comp "~witness~" ("~ns~"affine_transport "~q.pdf~args~" (by norm_num)))";
        q.pdf="("~ns~"affineImage"~args~" "~q.pdf~")";
        auto log="log("~base.toString~")";
        auto t=(scale.one?"":"log("~scale.inverse.toString~")+")~"log("~axis~")";
        auto lo=p.lo.zero?"0":(p.lo.one?"":p.lo.toString~"·")~log;
        auto hi=p.hi.one?(scale*base).toString:p.hi.zero?scale.toString:
            (scale.one?"":scale.toString~"·")~"("~base.toString~")^("~p.hi.toString~")";
        auto bounds=lo~"≤"~t~"∧"~axis~"≤"~hi;
        q.factor=(p.factor=="1"?"":p.factor~"·")~log~"⁻¹·"~axis~"⁻¹";
        while (pending.length) {
            row=node(pending[$-1]); pending.length--;
            if (!descend(row) || row.op!=BoundOp.distributionDirac || !call(node(row.a),Builtin.expR) ||
                !local(node(row.a).a)) return false;
            witness="("~ns~"Transport.comp "~witness~" ("~ns~"exp "~q.pdf~"))";
            q.pdf="("~ns~"exponential 1 "~q.pdf~")";
            auto inv="log("~axis~")";
            bounds="1<"~axis~"∧("~bounds.replace(axis,inv)~")";
            q.factor=axis~"⁻¹·"~q.factor.replace(axis,inv);
        }
        q.support="0<"~axis~"∧("~bounds~")";
        q.unit="("~ns~"Transport.unit "~witness~" "~p.unit~")";
        q.proof="("~ns~"map "~p.proof~" "~witness~" (by qsym_image_mapped))";
        return true;
    }

    bool mapped(uint id, bool checked, out Profile outp) {
        // Peel the bind spine iteratively. A marked intermediate stage
        // must carry its own proof for the next checked continuation.
        uint[] steps;
        Profile p;
        do {
            auto d=node(id);
            if(d.op!=BoundOp.distributionBind || node(d.b).op!=BoundOp.lambda) return false;
            steps~=node(d.b).a;
            id=d.a;
        } while(!source(id,p));
        foreach_reverse(i,step; steps) {
            auto row=node(step);
            if (checked && (p.path.length || ((i!=0 || !p.rate.zero) && directLog(row)))) {
                if (!logStep(row,p,outp)) return false;
            } else if (!transport(row, checked && i==0, p, outp)) return false;
            p=outp;
        }
        return true;
    }

    bool positiveTest(BoundNode row) {
        return row.op==BoundOp.conditional && prim(node(row.a),Op.lt) &&
            zero(node(row.a).a) && local(node(row.a).b) && failure(row.c);
    }

    bool directLog(BoundNode row) {
        if (!positiveTest(row)) return false;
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
        else if (checked && (fraction(k,p,outp) || affineLog(k,p,outp) || inlineLog(k,p,outp)))
            return true;
        if(k.op!=BoundOp.distributionDirac) return !checked && scaledPower(k,p,outp);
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
    auto id=d.id;
    if (checked && !reader.peel(id)) return Report.init;
    if (!reader.mapped(id,checked,p)) return Report.init;
    auto density=p.expression(axis);
    auto law=Collected(density~"·λ[@axis@]","ℝ","Distribution.Convolution.law "~p.pdf,"1",null,null,"0","1");
    law.density=density;
    auto prove=p.guard~"qsym_uniform_eval\n  "~(id==d.id?"":"qsym_image_neutral\n  ")~"refine "~p.proof;
    auto unit=p.guard~(checked?"unfold errorProbability\n  rw [Distribution.Marks.mass]\n  ":"")~"exact "~p.unit;
    return Report(law,checked?"MarkedBoundedEq":"TotalEq",prove,null,true,unit);
}
