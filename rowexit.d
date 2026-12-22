module qsym.rowexit;

import qsym.binding : BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Number, Rational, Sort, Term;
import qsym.randomwalkchecked : Walk;
import qsym.report : ProductProof, Report;
import qsym.rowfill : Fill, fillLaw;
import qsym.prefixloop : PrefixLoop;
import qsym.rowkernel : Coordinate, Fraction;
import qsym.rowproduct : lengthNames;
import std.array : join, split;
import std.conv : text;
import std.string : replace;

@safe:

private enum ip = "Distribution.IndependentProduct.";

// An ordered composition, not a cartesian expansion. A later factor may
// only be printed as independent if its arguments were reconstructed
// without consulting any earlier draws. The exit remains under all binders.
package struct Factor {
    Fill fill;
    uint depth;
    string n, N;
    string carrier, literal, display, mass, step;
    string score, moment, mean, shown;
    string projection;
    bool bit;
    import qsym.cellkernel : Cell;
    Cell* cell;

    string sample(size_t j) { return text("sample",j); }
    string test(string x) { return score.replace("@x@",x); }
    string realStep(string args) {
        return fill.directSeed.length ? text("qsym_real_fill_direct ",args," (",fill.directSeed," : ℝ)") :
            "qsym_real_fill " ~ args ~ text(" ",fill.initial);
    }

    void uniform(Rational lo, Rational hi, bool row, string index) {
        auto l = lo.toString, h = hi.toString;
        auto args = text("(",l,") (",h,")");
        auto density = "Distribution.Uniform.pdf " ~ args;
        auto x = row ? "@axis@[" ~ index ~ "]" : "@axis@";
        auto weight = (Rational(1)/(hi-lo)).toString;
        display = text("[",l,"≤",x,"∧",x,"≤",h,"]·",weight=="1"?"":weight ~ "·","λ[",x,"]");
        mean = text("(((",l,":ℝ)+(",h,"))/2)");
        shown = ((lo+hi)/Rational(2)).toString;
        if (row) {
            display = text("∏(",index,"<",n,"). (",display,")");
            carrier = ip ~ "RealRow";
            literal = ip ~ "independent " ~ N ~ " (fun _ => " ~ ip ~ "realFactor (" ~ density ~ ")) " ~ ip ~ "realRow";
            auto factors = text(N," (fun _ : ℕ => (",l,":ℝ)) (fun _ : ℕ => (",h,":ℝ))");
            auto bounds = factors ~ " (by intros; norm_num)";
            mass = ip ~ "real_mass " ~ bounds;
            moment = ip ~ "real_coordinate " ~ bounds ~ " i";
            score = ip ~ "realAt i @x@";
            step = realStep(factors);
            shown = text("[",shown," for ",index," in 0..",n,"]");
        } else {
            carrier = "ℝ";
            literal = "Distribution.Convolution.law (" ~ density ~ ")";
            mass = text("Distribution.Uniform.mass_one (a := ",l,") (b := ",h,") (by norm_num)");
            moment = ip ~ "uniform_moment " ~ args ~ " (by norm_num)";
            score = "@x@";
            step = "refine " ~ ip ~ "uniform_exit " ~ args ~ " ?_ ?_\n  · qsym_uniform_weight " ~ args ~ "\n  intro x";
        }
    }

    void indexedUniform(string index) {
        auto lo = fill.lower, hi = fill.upper, h = fill.height;
        if (lo.top.constant && lo.bottom.constant && hi.top.constant && hi.bottom.constant) {
            uniform(lo.top.base/lo.bottom.base,hi.top.base/hi.bottom.base,true,index);
            return;
        }
        auto len = "((" ~ N ~ " : ℕ) : ℝ)";
        auto l = lo.render(index,n,false), u = hi.render(index,n,false);
        auto L = "(fun i : ℕ => (" ~ lo.render("(i : ℝ)",len,true) ~ " : ℝ))";
        auto U = "(fun i : ℕ => (" ~ hi.render("(i : ℝ)",len,true) ~ " : ℝ))";
        auto args = N ~ " " ~ L ~ " " ~ U;
        auto x = "@axis@[" ~ index ~ "]";
        auto weight = h.render(index,n,false);
        display = text("∏(",index,"<",n,"). ([",l,"≤",x,"∧",x,"≤",u,"]·",
            weight == "1" ? "" : "(" ~ weight ~ ")·","λ[",x,"])");
        carrier = ip ~ "RealRow";
        literal = ip ~ "independent " ~ N ~ " (fun j => " ~ ip ~
            "realFactor (Distribution.Uniform.pdf (" ~ L ~ " j) (" ~ U ~ " j))) " ~ ip ~ "realRow";
        auto bounds = args ~ " (by intro i hi; push_cast; first | positivity | linarith)";
        mass = ip ~ "real_mass " ~ bounds;
        moment = ip ~ "real_coordinate " ~ bounds ~ " i";
        score = ip ~ "realAt i @x@";
        step = realStep(args);
        mean = "(" ~ L ~ " i.val + " ~ U ~ " i.val)/2";
        Fraction avg;
        auto value = "(" ~ l ~ "+" ~ u ~ ")/2";
        if (lo.plus(hi,avg)) {
            avg.top = avg.top.scale(Rational(1)/Rational(2));
            value = avg.render(index,n,false);
        }
        shown = text("[",value," for ",index," in 0..",n,"]");
    }

    void point(string index) {
        import qsym.types : TypeKind;
        auto ty = fill.pointType;
        bool scalar = true;
        // The law can be formed for any reconstructed value. Only a
        // scalar score needs a chosen embedding into the reals.
        switch (fill.element) {
            case TypeKind.boolean: ty = "Bool"; break;
            case TypeKind.natural: ty = "ℕ"; break;
            case TypeKind.integer: ty = "ℤ"; break;
            case TypeKind.rational: ty = "ℚ"; break;
            case TypeKind.real_: ty = "ℝ"; break;
            default: scalar = false; break;
        }
        auto expr = fill.expression.replace("@i@","i");
        auto args = text(N," (fun i : ℕ => (",expr," : ",ty,"))");
        carrier = "(" ~ ip ~ "PointRow " ~ ty ~ ")";
        literal = "some (Distribution.Presentation.dirac (" ~ ip ~ "pointRow " ~ args ~ "))";
        shown = text("[",fill.printed.replace("@i@",index)," for ",index," in 0..",n,"]");
        display = "δ(" ~ shown ~ ")[@axis@]";

        step = fill.directSeed.length ? text("qsym_point_fill_direct ",args," (",fill.directSeed," : ",ty,")") :
            "qsym_point_fill " ~ args ~ text(" ",fill.initial);
        mass = "by rfl";
        if (!scalar) return;
        bool bitValue = fill.element == TypeKind.boolean;
        auto castScore = bitValue ? "(fun x : Bool => if x then (1:ℝ) else 0)" :
            "(fun x : " ~ ty ~ " => (x : ℝ))";
        score = ip ~ "pointAt " ~ castScore ~ " i @x@";
        mean = bitValue ? text("(",castScore," (",expr,"))") : text("(((",expr,") : ",ty,") : ℝ)");
        moment = ip ~ "point_coordinate " ~ args ~ " " ~ castScore ~ " i";
    }

    void coins(Report row) {
        auto args = N ~ " " ~ row.leanMean;
        carrier = row.law.leanType;
        literal = row.law.literal;
        display = row.law.display;
        step = row.tactic;
        mass = ip ~ "coin_mass " ~ args;
        score = ip ~ "indicatorAt i @x@";
        moment = ip ~ "coordinate " ~ args ~ " i";
        mean = row.leanMean ~ " i.val";
        shown = row.law.mean;
    }
}

private struct Chain {
    Walk w;
    alias w this;
    Factor[] parts;
    uint depth;
    size_t[] order;

    // The carrier is recovered from the terminal constructors. Packed
    // existential length witnesses are preserved in the checked image,
    // but are not extra random variables in the displayed joint law.
    bool tuple(uint id, string proj, out string ty, out string pack, uint fuel=64) {
        if (!fuel || id == absent) return false;
        foreach (j,ref f; parts) {
            if (f.N.length ? f.fill.slot(id,depth-f.depth,f.fill.rowLast) :
                f.bit ? boolean(id,false) : variable(id,depth-f.depth)) {
                if (f.projection.length) return false;
                order ~= j;
                f.projection = proj;
                ty = f.carrier;
                pack = f.sample(j);
                return true;
            }
        }
        auto v = node(id);
        if (v.op == BoundOp.pair) {
            string left, right, a1, a2;
            if (naturalTerm(v.a)) {
                foreach (ref f; parts) if (f.N.length && f.fill.count == a.at(node(v.a).data)) {
                    left="ℕ"; a1=f.N; break;
                }
                if (!left.length) return false;
            } else if (!tuple(v.a,proj ~ ".1",left,a1,fuel-1)) return false;
            if (!tuple(v.b,proj ~ ".2",right,a2,fuel-1)) return false;
            ty = "(" ~ left ~ " × " ~ right ~ ")";
            pack = "(" ~ a1 ~ ", " ~ a2 ~ ")";
            return true;
        }
        if (v.op != BoundOp.vectorCons) return false;
        string[] xs;
        string elem;
        while (v.op == BoundOp.vectorCons) {
            string t, x;
            // vectorCons already enforces one element type. Different
            // observers can print definitionally equal Lean abbreviations.
            if (!tuple(v.a,text("(",proj," ",xs.length,")"),t,x,fuel-1)) return false;
            if (!elem.length) elem=t;
            xs~=x;
            v=node(v.b);
        }
        if (v.op != BoundOp.vectorNil) return false;
        ty = text("(Fin ",xs.length," → ",elem,")");
        pack = "![" ~ xs.join(", ") ~ "]";
        return true;
    }

    // A finite scalar draw is often distributed through its continuation.
    // Abstract exactly one differing Boolean leaf. All shared fields must
    // be the same terms, so this cannot turn a copy into a fresh draw.
    bool branchPair(uint choice, out uint selected, out Factor factor) {
        auto op = node(choice);
        if (op.op != BoundOp.distributionAdd) return false;
        auto l = node(op.a), r = node(op.b);
        Number x, y;
        if (l.op != BoundOp.distributionScale || r.op != BoundOp.distributionScale ||
            node(l.a).op != BoundOp.scalar || node(r.a).op != BoundOp.scalar ||
            !b.literalNumber(a.at(node(l.a).data),x) || !b.literalNumber(a.at(node(r.a).data),y) ||
            x.re < Rational(0) || y.re < Rational(0) || !(x.re+y.re).one) return false;
        bool different;
        uint budget=256;
        bool sameContext(uint u, uint v) {
            if (!budget || u == absent || v == absent) return false;
            --budget;
            if (u == v) return true;
            if (boolean(u,false) && boolean(v,true) && !different) {
                different = true;
                return true;
            }
            auto x = node(u), y = node(v);
            return x.op == y.op && (x.op == BoundOp.pair || x.op == BoundOp.vectorCons) &&
                sameContext(x.a,y.a) && sameContext(x.b,y.b);
        }
        selected = success(l.b);
        if (!sameContext(selected,success(r.b)) || !different) return false;
        auto p = y.re.toString, q = x.re.toString;
        factor.bit = true;
        factor.carrier = "Bool";
        factor.literal = "some (" ~ ip ~ "two (1-(" ~ p ~ ")) (" ~ p ~ ") false true)";
        factor.mass = ip ~ "bit_mass (" ~ p ~ ")";
        factor.score = "(if @x@ then (1:ℝ) else 0)";
        factor.moment = ip ~ "bit_moment (" ~ p ~ ")";
        factor.shown = factor.mean = p;
        factor.display = q ~ "·δ(0)[@axis@]+" ~ p ~ "·δ(1)[@axis@]";
        factor.step = "try rw [show (1:ℝ)-(" ~ p ~ ") = (" ~ q ~ ") by norm_num]\n  rfl";
        return true;
    }

    Report observe(uint result, string axis, bool normalize) {
        string ty, pack;
        if (!tuple(result,"t",ty,pack) || !order.length) return Report.init;
        auto names = axis.split(",");
        if (names.length != order.length) return Report.init;
        string[] displays, means, types, values, claims, proofs;
        bool hasMean = true;
        foreach (idx,j; order) {
            auto f=parts[j];
            if (f.cell !is null) {
                f.cell.part = idx;
                f.cell.axis = text(names[idx],"[",f.cell.index,"]");
            }
            displays ~= f.display.replace("@axis@",names[idx]);
            if (!f.score.length) { hasMean = false; continue; }
            means ~= f.shown;
            types ~= f.N.length ? "(Fin " ~ f.N ~ " → ℝ)" : "ℝ";
            values ~= f.N.length ? "(fun i => " ~ f.mean ~ ")" : f.mean;
            auto ave = "average ξ";
            foreach (_; 0..idx) ave = "(" ~ ave ~ ").2";
            if (idx+1<order.length) ave = "(" ~ ave ~ ").1";
            claims ~= text("(",f.N.length?"∀ i : Fin " ~ f.N ~ ", ":"",
                normalize?"Distribution.ConditionalMean ":"Distribution.RawIntegral ",
                "(Distribution.bindValue @run@ (some some)) (fun t => ",f.test(f.projection),") (",ave,f.N.length?" i":"", "))");
            string pr = f.N.length ? "intro i\n    " : "";
            if (normalize) pr ~= "refine " ~ ip ~ "moment_mean (unitMass ξ) ?_\n    ";
            pr ~= "unfold displayed average\n    ";
            foreach (k,g; parts) {
                auto sample = g.sample(k);
                auto value = k<j ? f.mean : f.test(f.sample(j));
                auto probe = k==j ? "(fun z => " ~ f.test("z") ~ ")" : "(fun _ => " ~ value ~ ")";
                auto moment = k==j ? g.moment : ip ~ "moment_unit (" ~ g.mass ~ ") _";
                pr ~= text("refine ",ip,"moment_bind ",probe," (",moment,") ?_\n    intro ",sample,"\n    ");
            }
            proofs ~= pr ~ "rfl";
        }
        auto proof = new ProductProof;
        foreach (f; parts) {
            if (!f.mass.length) return Report.init;
            if (f.cell !is null) proof.cells ~= f.cell;
        }
        string literal = "some (Distribution.Presentation.dirac " ~ pack ~ ")";
        string verify;
        proof.mass = proof.erase = "rfl";
        foreach_reverse (j,f; parts) {
            literal = text("Distribution.bindValue (",f.literal,") (some fun ",f.sample(j)," =>\n    ",literal,")");
            proof.mass = ip ~ "unit_bind (" ~ f.mass ~ ") (fun _ => " ~ proof.mass ~ ")";
            proof.erase = ip ~ "success_bind (fun _ => " ~ proof.erase ~ ")";
        }
        foreach (f; parts)
            verify ~= "rw [" ~ ip ~ "tagSuccess_bind]\n  " ~ f.step ~ "\n  ";
        verify ~= "all_goals try rfl";
        auto law = Collected(displays.length == 1 ? displays[0] : "(" ~ displays.join(")·(") ~ ")",
            ty,literal,"1",null,null,"0","1");
        if (hasMean) law.mean = means.length == 1 ? means[0] : "(" ~ means.join(",") ~ ")";
        proof.factors = displays;
        proof.averageType = types.join(" × ");
        proof.average = values.length == 1 ? values[0] : "(" ~ values.join(", ") ~ ")";
        proof.claim = claims.join(" ∧\n    ");
        string[] holes; foreach (_; proofs) holes ~= "?_";
        proof.proof = proofs.length==1 ? proofs[0].replace("\n    ","\n  ") :
            "refine ⟨" ~ holes.join(", ") ~ "⟩\n  · " ~ proofs.join("\n  · ");
        auto r = Report(law,normalize?"Normalized":"TotalEq",verify,null,true);
        r.composition = proof;
        r.symbolicLaw = true;
        r.meanFromLaw = hasMean;
        return r;
    }
}

package Report fillReport(Walk w, FunctionResult r, ref FunctionSyntax syntax, string axis, bool normalize,
                          ref Term[] lengths) {
    auto chain = Chain(w);
    auto root = r.reduction.output.id;
    string fresh(string name) {
        bool taken() {
            foreach (x; axis.split(",")) if (x == name) return true;
            foreach (v; syntax.scalar.variables) if (v.name == name) return true;
            return false;
        }
        while (taken()) name ~= "_";
        return name;
    }
    auto index = fresh("i");
    // Consume only strict subterms. The transition validator never sees
    // what the next stage does with the completed row. A draw and a loop
    // both extend the same environment for the continuation.
    while (root != w.absent) {
        Factor f;
        auto draw = w.node(root);
        if (draw.op == BoundOp.apply) {
            f.fill = Fill(PrefixLoop(w));
            if (!f.fill.loop.read(root) || !lengthNames(w.a,f.fill.count,syntax,lengths,f.n,f.N)) break;
            // Existing closed forms are optional views of the same
            // overwrite. Keep the entire coordinate kernel otherwise.
            if (!f.fill.compact(root,syntax)) {
                import qsym.cellkernel : cellFactor;
                if (!cellFactor(f,r,syntax,index,axis,chain.parts.length)) break;
            } else if (f.fill.continuous) f.indexedUniform(index);
            else if (f.fill.deterministic) f.point(index);
            else {
                auto row = fillLaw(f.fill,syntax,axis,normalize,f.n,f.N);
                if (!chain.parts.length && f.fill.slot(w.success(f.fill.exitId),0,f.fill.rowLast)) return row;
                f.coins(row);
            }
            root = f.fill.exitId;
            chain.depth += 2;
        } else if (chain.parts.length && draw.op == BoundOp.distributionBind) {
            auto c = Coordinate(w,chain.parts[0].fill.count);
            Fraction lo, hi, h;
            if (!c.intervalFactor(draw.a,null,lo,hi,h) || !lo.top.constant || !lo.bottom.constant ||
                !hi.top.constant || !hi.bottom.constant) break;
            f.uniform(lo.top.base/lo.bottom.base,hi.top.base/hi.bottom.base,false,index);
            root = w.inside(draw.b,BoundOp.lambda);
            ++chain.depth;
        } else break;
        f.depth = chain.depth;
        chain.parts ~= f;
    }
    if (!chain.parts.length || root == w.absent) return Report.init;
    Factor terminal;
    uint selected;
    auto expanded = chain.branchPair(root,selected,terminal);
    if (expanded) chain.parts ~= terminal;
    auto output = chain.observe(expanded ? selected : w.success(root),axis,normalize);
    if (output.law.literal.length) return output;
    if (expanded) chain.parts = chain.parts[0..$-1];
    // Preserve a dependent continuation verbatim when no stronger observer
    // applies. Never assign it unit mass or silently project away errors.
    import qsym.rowresidual : rowResidual;
    return rowResidual(w,r,syntax,root,chain.parts,&fresh);
}
