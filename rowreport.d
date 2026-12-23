module qsym.rowreport;

import qsym.binding : BoundOp;
import qsym.collected : Collected, Points, literalAtoms, outcomeType;
import qsym.finite : WeightedAtom;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Number, Rational;
import qsym.product : ProductPrinter;
import qsym.report : Report;
import qsym.types : TypeId, TypeKind;
import std.array : join;
import std.conv : text;

@safe:

/// Observe a length and a partial lookup as a finite sequence. The caller
/// must request this view explicitly. A function stored alongside a natural
/// may have a larger domain, and remains unchanged inside computations.
Report rowReport(Arena a, FunctionResult result, bool markers, bool normalize) {
    auto ty = outcomeType(result,markers);
    if (ty == TypeId.init) return Report.init;
    auto b = result.bindings, p = b.typePool;
    auto row = p.view(ty);
    if (row.kind != TypeKind.tuple || row.fields.length != 2 ||
        p.view(row.fields[0]).kind != TypeKind.natural) return Report.init;
    auto fn = p.view(row.fields[1]);
    if (fn.kind != TypeKind.function_ || fn.fields[0] != row.fields[0]) return Report.init;
    auto printer = ProductPrinter(a,b);
    auto item = printer.carrier(fn.fields[1]);
    // An empty row needs a carrier even if no sample of this type can be printed.
    if (!item.length) item = "((" ~ b.leanType(fn.fields[1]) ~ " : Binding.Ty).denote)";
    auto carrier = "(ℕ × (Fin 1 → ℕ → Option " ~ item ~ "))";
    WeightedAtom[] atoms;
    Rational mass, failure;
    if (!literalAtoms(a,result,markers,atoms,mass,failure,true) || mass.zero) return Report.init;
    uint budget = 512;
    Points points;
    bool empty = atoms.length != 0 && mass != failure;
    foreach (atom; atoms) {
        string display, value;
        uint length;
        if (!readRow(printer,b.node(atom.dirac).a,item,budget,length,display,value)) return Report.init;
        empty &= length == 0;
        points.add(display,value,atom.weight);
    }
    auto key = "(fun x : " ~ carrier ~ " => (List.range x.1).map (x.2 ⟨0, of_decide_eq_true rfl⟩))";
    auto law = points.render(carrier,mass,failure,normalize);
    if (!law.literal.length) return Report.init;
    // Singleton tests remove one pair of delimiters belonging to δ.
    // Preserve the tuple delimiters of a row for these tests.
    foreach (ref v; law.values) v = "(" ~ v ~ ")";
    return rowView(law,key,markers,normalize,empty);
}

/// A deterministic length and guarded lookup describe a row directly.
/// Reuse the same constructor and coordinate score as an indexed fill.
/// Only invoke this for a row result, never an arbitrary (length, function).
Report pointRowReport(Arena a, ref FunctionSyntax syntax, FunctionResult result, string axis,
                      bool markers, bool normalize) {
    import qsym.rowexit : Factor;
    import qsym.randomwalkchecked : Walk;
    import qsym.rowproduct : lengthNames;
    import qsym.report : ProductProof;
    import qsym.ir : Term;
    if (outcomeType(result,markers) == TypeId.init) return Report.init;
    auto b = result.bindings, w = Walk(a,b), root = result.reduction.output.id;
    Factor f;
    Term[] parameters;
    // Keep an arbitrary scalar subterm intact if it is defined on the
    // whole parameter space. Its domain certificate justifies the
    // extraction of a value even at length zero, without evaluating
    // partial operations under the lookup guard.
    string parameter(Term t, bool lean) {
        import qsym.domain : simplifyDomain;
        import qsym.ir : Op, Sort;
        import qsym.readable : readableScalar;
        import std.algorithm : canFind;
        // A size may itself be a cell or part of a cell. Give equal
        // expressions equal interpretations wherever they occur.
        if (a.sort(t) == Sort.natural) {
            string n, N;
            if (!lengthNames(a,t,syntax,parameters,n,N)) return null;
            return lean ? N : n;
        }
        if (!parameters.canFind(t)) {
            foreach (id; a.viewPostorder(t)) {
                auto n = a.view(a.at(id));
                if (n.op == Op.variable && (n.value < 0 || n.value >= syntax.scalar.variables.length ||
                    syntax.scalar.variables[n.value].sort != n.sort)) return null;
            }
            auto domain = simplifyDomain(a,t);
            if (domain.exhausted || domain.output != a.boolean(true)) return null;
            parameters ~= t;
        }
        if (!lean) return syntax.scalar.format(a,t);
        auto term = readableScalar(a,t.id);
        auto sort = a.sort(t);
        if (sort == Sort.real_) return "(Distribution.Uniform.Spline.location ξ " ~ term ~ ")";
        auto fallback = sort == Sort.boolean ? "false" : "0";
        return "((Expr.eval ξ " ~ term ~ ").getD " ~ fallback ~ ")";
    }

    string index = "i";
    bool taken() {
        if (axis == index) return true;
        foreach (v; syntax.scalar.variables) if (v.name == index) return true;
        return false;
    }
    while (taken()) index ~= "'";
    bool point(uint atom, out Factor r) {
        r.fill.loop.w = w;
        auto row = markers ? w.success(atom) : w.inside(atom,BoundOp.distributionDirac);
        if (!r.fill.initializer(row)) return false;
        if (!lengthNames(a,r.fill.count,syntax,parameters,r.n,r.N)) return false;
        auto id = r.fill.initialValue, ty = b.type(b.at(id));
        r.fill.pointType = "(Binding.Ty.denote " ~ b.leanType(ty) ~ ")";
        r.fill.element = b.typePool.view(ty).kind;
        uint fuel = 512;
        r.fill.expression = r.fill.pointValue(id,0,syntax,true,fuel,true,&parameter);
        r.fill.printed = r.fill.pointValue(id,0,syntax,false,fuel,true,&parameter);
        if (!r.fill.expression.length || !r.fill.printed.length) return false;
        r.point(index);
        return true;
    }

    // A constructor evaluates its initializer once. A finite mixture of
    // such rows has a single choice shared by every position. Preserve
    // the original add/scale tree in the term, including repeated atoms,
    // and use linearity only to report the marginal coordinate score.
    bool mixture = w.node(root).op == BoundOp.distributionAdd ||
        w.node(root).op == BoundOp.distributionScale;
    if (mixture) {
        uint remaining = 128;
        Rational mass, moment;
        bool numeric = true;
        string[] terms, values, means;
        string visit(uint id, Rational weight) {
            if (!remaining || weight.words > 512) return null;
            --remaining;
            auto node = w.node(id);
            if (node.op == BoundOp.distributionAdd) {
                auto l = visit(node.a,weight), r = visit(node.b,weight);
                if (!l.length || !r.length) return null;
                return text("Distribution.addValue (",l,") (",r,")");
            }
            if (node.op == BoundOp.distributionScale) {
                Rational scale;
                if (!w.scaleWeight(id,scale) || scale < Rational(0)) return null;
                auto v = visit(node.b,weight*scale);
                if (!v.length) return null;
                return text("Distribution.scaleValue (some (",scale,")) (",v,")");
            }
            Factor r;
            if (!point(id,r)) return null;
            if (!terms.length) f = r;
            if (f.fill.count != r.fill.count || f.carrier != r.carrier) return null;
            auto prefix = weight.one ? "" : weight.toString ~ "·";
            terms ~= prefix ~ r.display;
            mass = mass + weight;
            if (mass.words > 512) return null;
            if (r.score.length) {
                import std.string : replace;
                auto value = r.fill.printed.replace("@i@",index);
                values ~= prefix ~ "(" ~ value ~ ")";
                means ~= text("(",weight," : ℝ)*(",r.mean,")");
                auto x = r.fill.initialValue;
                Number n;
                if (w.boolean(x,true) || w.boolean(x,false)) {
                    if (w.boolean(x,true)) moment = moment + weight;
                } else if (w.node(x).op == BoundOp.scalar && b.literalNumber(a.at(w.node(x).data),n))
                    moment = moment + weight*n.re;
                else numeric = false;
                if (moment.words > 512) return null;
            }
            return r.literal;
        }
        auto literal = visit(root,Rational(1));
        if (!literal.length || !mass.one) return Report.init;
        f.literal = literal;
        f.display = terms.join("+");
        if (f.score.length) {
            auto expression = numeric ? moment.toString : values.join("+");
            f.shown = text("[",expression," for ",index," in 0..",f.n,"]");
            f.mean = numeric ? moment.toString : means.join("+");
        }
    } else if (!point(root,f)) return Report.init;
    enum ip = "Distribution.IndependentProduct.";
    auto law = Collected(f.display,f.carrier,f.literal,"1",null,null,"0","1");
    auto proof = new ProductProof;
    proof.mass = proof.erase = "rfl";
    enum linear = "Distribution.scaleValue, Distribution.addValue, Distribution.integrate, Value.add, Value.mul";
    if (mixture) proof.mass = "by norm_num [Distribution.massValue, " ~ linear ~ "]";
    if (f.score.length) {
        law.mean = f.shown;
        proof.averageType = "Fin " ~ f.N ~ " → ℝ";
        proof.average = "(fun i => " ~ f.mean ~ ")";
        auto source = markers ? "(Distribution.bindValue @run@ (some some))" : "@run@";
        proof.claim = text("∀ i : Fin ",f.N,", ",
            normalize ? "Distribution.ConditionalMean " : "Distribution.RawIntegral ",
            source," (fun t => ",f.test("t"),") (average ξ i)");
        proof.proof = "intro i\n  ";
        if (normalize) proof.proof ~= "refine " ~ ip ~ "moment_mean (unitMass ξ) ?_\n  ";
        if (mixture)
            proof.proof ~= "unfold displayed average\n  norm_num [Distribution.RawIntegral, " ~ linear ~ ",\n    " ~
                ip ~ "pointRow, " ~ ip ~ "pointAt, Fin.cases_zero, i.isLt] <;> ring";
        else proof.proof ~= "exact " ~ f.moment;
    }
    auto tactic = "try qsym_indexed_evaluate\n  " ~
        (mixture ? "norm_num [Distribution.scaleValue, Distribution.addValue, " : "simp [") ~
        ip ~ "pointRow, " ~ ip ~ "scalarLength, Expr.eval,\n" ~
        "    Distribution.tagSuccess, Distribution.bindValue, Distribution.bind,\n" ~
        "    Distribution.diracValue, Tensor.pairValue, Tensor.consValue, Tensor.nilValue, Binding.guardValue,\n" ~
        "    Function1.apply, Function2.apply, Functions.leN, Functions.ltN, Functions.nonzeroN, Value.not,\n" ~
        "    Functions.castNZ, Functions.castZQ, Functions.castQR, Functions.addN, Functions.mulN,\n" ~
        "    Functions.addZ, Functions.mulZ, Functions.addQ, Functions.mulQ, Functions.powNN, Value.add,\n" ~
        "    Value.mul, Nat.lt_succ_iff, Nat.lt_one_iff, " ~ ip ~ "point_cons, " ~ ip ~ "point_empty]";
    if (mixture) tactic ~= " <;> repeat' first | rfl | apply And.intro";
    auto report = Report(law,normalize ? "Normalized" : "TotalEq",tactic,null,true);
    report.composition = proof;
    report.scalarParameters = parameters;
    report.symbolicLaw = true;
    report.meanFromLaw = f.score.length != 0;
    return report;
}

private Report rowView(Collected law, string key, bool markers, bool normalize, bool empty = false) {
    if (markers) key = "(Distribution.lawView " ~ key ~ ")";
    // Expose the pairing with the full law before reducing any lookup.
    // The lengths are now concrete, so the tests inspect exactly the
    // entries in the displayed list, including the empty list.
    auto proof = "qsym_collect_casts\n  ";
    if (normalize) proof ~= "refine ⟨(" ~ law.mass ~ "), by norm_num, ?_, ?_⟩\n  · qsym_collect_pairing\n  ";
    // Factor equal tests before inspecting their bodies. Reduce Value.add
    // and Value.mul on present arguments only until the lookup indices are
    // concrete, keeping partial operations inside masked entries intact.
    // The fallback also handles opaque cells by definitional equality.
    proof ~= "intro f\n" ~
        "  first\n" ~
        "  | (simp only [Readable.δ, Readable.nat, Readable.int, Readable.rat, Readable.fracR,\n" ~
        "       Readable.real, Readable.ratR, Readable.bool, Readable.unit, Readable.zeroD,\n" ~
        "       Readable.scaleRatD, Readable.addD, Readable.scaleD, Readable.lam, Readable.useVar,\n" ~
        "       Readable.binary, Readable.unary, Readable.maskR, Readable.maskN, Readable.negated,\n" ~
        "       Distribution.evalProbeAdd, Distribution.evalProbeMul, Distribution.eval_addN,\n" ~
        "       Distribution.eval_mulN, Distribution.eval_addZ, Distribution.eval_mulZ,\n" ~
        "       Binding.Expr.evalDirect_eq, Binding.Expr.eval, Expr.eval,\n" ~
        "       Distribution.lawView, Distribution.integrate, Distribution.scaleValue,\n" ~
        "       Distribution.addValue, Distribution.diracValue, Distribution.zeroValue,\n" ~
        "       Option.map_some', Option.pure_def, Option.bind_eq_bind, Option.some_bind,\n" ~
        "       Tensor.pairValue, Tensor.consValue, Tensor.nilValue, Fin.cases_zero,\n" ~
        "       Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one,\n" ~
        "       Value.add.eq_1, Value.mul.eq_1, Option.some.injEq, ← add_mul]\n" ~
        "     simp only [List.range, List.range.loop, List.map, Binding.Env.cons, Fin.mk_zero,\n" ~
        "       Fin.cases_zero, Functions.castQR, Functions.castNZ, Functions.castZQ,\n" ~
        "       Function1.apply, Function2.apply, Functions.leN, Functions.subN, Functions.nonzeroN,\n" ~
        "       Functions.addN, Functions.mulN, Functions.addZ, Functions.mulZ, Functions.nonzeroZ,\n" ~
        "       if_true, Option.some_bind, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one]\n" ~
        "     norm_num [Tensor.getValue, Fin.mk_zero, Binding.guardValue, Value.not, Value.mask,\n" ~
        "       Value.add, Value.mul] <;> first | rfl | qsym_pairing_ring)\n" ~
        "  | (try unfold Distribution.lawView)\n" ~
        "    conv_lhs => whnf\n" ~
        "    conv_rhs => whnf\n" ~
        "    apply congrArg Option.some\n" ~
        "    norm_num [Distribution.integrate, Binding.Env.cons, Binding.guardValue, Functions.nonzeroN,\n" ~
        "      Value.not, Functions.leN, Function2.apply, Value.mask] <;> first\n" ~
        "      | rfl\n" ~
        "      | norm_num [List.range, List.range.loop, List.map, Binding.Env.cons, Binding.guardValue,\n" ~
        "          Binding.Expr.eval, Expr.eval, Distribution.eval_addN, Distribution.eval_mulN,\n" ~
        "          Distribution.eval_addZ, Distribution.eval_mulZ, Functions.addN, Functions.addZ,\n" ~
        "          Functions.mulN, Functions.mulZ, Functions.castNZ, Functions.nonzeroZ, Functions.nonzeroN,\n" ~
        "          Function1.apply, Function2.apply, Functions.leN, Value.not, Value.mask] <;> ring!";
    auto report = Report(law,(normalize ? "ViewNormalized " : "ViewEq ") ~ key,proof);
    // The coordinate set is empty only when every successful row is
    // empty. No element score is required, even for a heterogeneous cell.
    if (empty) {
        report.rowLength = "0";
        report.law.mean = "[]";
        report.meanFromLaw = true;
    }
    return report;
}

/// Evaluate a concrete lookup only at its in-range positions. The supplied
/// element type is needed even for the empty list, where no point is read.
private bool readRow(ref ProductPrinter printer, uint id, string item, ref uint budget,
                     out uint length, out string display, out string value, scope FunctionSyntax* syntax = null,
                     FunctionResult result = FunctionResult.init) {
    auto a = printer.a, b = printer.b;
    auto pair = b.node(b.at(id));
    if (pair.op != BoundOp.pair) return false;
    auto size = b.node(b.at(pair.a)), tuple = b.node(b.at(pair.b));
    Number n;
    if (size.op != BoundOp.scalar || !b.literalNumber(a.at(size.data),n) ||
        !n.re.small || n.re.integer < 0 || n.re.integer > budget || tuple.op != BoundOp.vectorCons)
        return false;
    auto lookup = b.at(tuple.a);
    if (b.node(lookup).op != BoundOp.lambda) return false;
    string[] shown, literal;
    length = cast(uint)n.re.integer;
    foreach (i; 0u .. length) {
        --budget;
        auto arg = b.scalar(b.empty(),a.natural_(i));
        auto app = b.normalize(b.apply(lookup,arg),1024,true);
        string x, y;
        Rational[] coords;
        if (app.exhausted || !printer.point(app.output.id,x,y,coords)) return false;
        shown ~= syntax ? syntax.formatScoped(a,result,app.output.id,[]) : x;
        literal ~= y;
    }
    value = text("(",n.re.integer,", ![fun i : ℕ => ([",literal.join(", "),"] : List ",item,")[i]?])");
    display = "(" ~ shown.join(",") ~ (shown.length == 1 ? ",)" : ")");
    return true;
}

/// A product of observations is applied jointly to each point. Keep
/// existential witnesses in the literal law, with the key reading only
/// the user fields. The caller identifies the actual row coordinates.
Report rowTupleReport(Arena a, FunctionSyntax* syntax, FunctionResult result, bool markers,
                      bool normalize, uint packs, bool[] rows, string[] names) {
    import qsym.functional : unaryCall;
    import std.algorithm : canFind;
    if (names.length != rows.length || !syntax || !rows.canFind(true) || rows.length > 64 || packs > 64)
        return Report.init;
    auto ty = outcomeType(result,markers);
    if (ty == TypeId.init) return Report.init;
    auto b = result.bindings, p = b.typePool, printer = ProductPrinter(a,b);
    auto fields = p.view(ty);
    string root = "x";
    foreach (i; 0 .. packs) {
        if (fields.kind != TypeKind.tuple || fields.fields.length != 2 ||
            p.view(fields.fields[0]).kind != TypeKind.natural) return Report.init;
        fields = p.view(fields.fields[1]);
        root = "(" ~ root ~ ".2 ⟨0, of_decide_eq_true rfl⟩)";
    }
    auto homogeneous = fields.kind == TypeKind.vector;
    if (homogeneous ? !fields.dimension.constant || fields.length != rows.length :
        fields.kind != TypeKind.tuple || fields.fields.length != rows.length) return Report.init;
    size_t pairs;
    if (!homogeneous) {
        pairs = rows.length-1;
        while (pairs && fields.fields[pairs-1] == fields.fields[pairs]) --pairs;
    }
    string[] keys, items;
    foreach (i,isRow; rows) {
        auto field = fields.fields[homogeneous ? 0 : i];
        auto x = i < pairs ? root ~ ".1" : text("(",root," ⟨",i-pairs,", of_decide_eq_true rfl⟩)");
        if (i < pairs) root ~= ".2";
        string item;
        if (isRow) {
            auto row = p.view(field);
            if (row.kind != TypeKind.tuple || row.fields.length != 2 ||
                p.view(row.fields[0]).kind != TypeKind.natural) return Report.init;
            auto fn = p.view(row.fields[1]);
            if (fn.kind != TypeKind.function_ || fn.fields[0] != row.fields[0]) return Report.init;
            item = printer.carrier(fn.fields[1]);
            x = "(List.range " ~ x ~ ".1).map (" ~ x ~ ".2 ⟨0, of_decide_eq_true rfl⟩)";
        } else item = printer.carrier(field);
        if (!item.length) return Report.init;
        keys ~= x;
        items ~= item;
    }
    WeightedAtom[] atoms;
    Rational mass, failure;
    if (!literalAtoms(a,result,markers,atoms,mass,failure,true) || mass.zero) return Report.init;
    uint budget = 512;
    Points points;
    foreach (atom; atoms) {
        auto n = b.node(b.at(b.node(atom.dirac).a));
        string[] tags, visible, literals;
        foreach (i; 0 .. packs) {
            if (n.op != BoundOp.pair) return Report.init;
            auto tag = b.node(b.at(n.a)), tail = b.node(b.at(n.b));
            Number q;
            if (tag.op != BoundOp.scalar || !b.literalNumber(a.at(tag.data),q) ||
                !q.re.small || tail.op != BoundOp.vectorCons) return Report.init;
            tags ~= q.re.toString;
            n = b.node(b.at(tail.a));
        }
        foreach (i,isRow; rows) {
            if (!budget || n.op != (i < pairs ? BoundOp.pair : BoundOp.vectorCons)) return Report.init;
            --budget;
            string x,y;
            if (isRow) {
                uint length;
                if (!readRow(printer,n.a,items[i],budget,length,x,y,syntax,result)) return Report.init;
            } else {
                Rational[] coords;
                if (!printer.point(n.a,x,y,coords)) return Report.init;
                if (b.node(b.at(n.a)).op != BoundOp.scalar)
                    x = syntax.formatScoped(a,result,n.a,[]);
            }
            visible ~= unaryCall("δ",x) ~ "[" ~ names[i] ~ "]";
            literals ~= y;
            n = b.node(b.at(n.b));
        }
        if (n.op != BoundOp.vectorNil) return Report.init;
        auto v = "![" ~ literals[pairs..$].join(", ") ~ "]";
        foreach_reverse (l; literals[0..pairs]) v = "(" ~ l ~ ", " ~ v ~ ")";
        foreach_reverse (tag; tags) v = "(" ~ tag ~ ", ![" ~ v ~ "])";
        points.add(visible.join("·"),"(" ~ v ~ ")",atom.weight);
    }
    auto carrier = "((" ~ b.leanType(ty) ~ " : Binding.Ty).denote)";
    auto key = "(fun x : " ~ carrier ~ " => (" ~ keys.join(", ") ~ "))";
    auto law = points.render(carrier,mass,failure,normalize);
    if (!law.literal.length) return Report.init;
    string[] terms;
    foreach (i,v; law.values) terms ~= law.factors[i] ~ v;
    if (terms.length) law.display = terms.join("+");
    auto report = rowView(law,key,markers,normalize);
    report.indexed = true;
    return report;
}

@system unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report read(string term, bool checked = false, bool normalize = true) {
        FunctionSyntax syntax;
        return rowReport(a,syntax.run(a,term),checked,normalize);
    }
    enum first = "δ(((2:ℕ),λ(i:ℕ).i))";
    enum second = "δ(((2:ℕ),λ(i:ℕ).if i<2 then i else 9))";
    auto same = read("addD(scaleD(1/2," ~ first ~ "),scaleD(1/4," ~ second ~ "))");
    assert(same.measure("x") == "δ(0,1)[x]" && same.law.mass == "3/4");
    assert(same.pointView("x") == "[x=(0,1)]");
    assert(read("scaleD(1/2," ~ first ~ ")",false,false).measure("x") == "1/2·δ(0,1)[x]");
    assert(read("δ(((0:ℕ),λ(i:ℕ).undefined(ℕ)))").measure("x") == "δ()[x]");
    assert(read("δ(((1:ℕ),λ(i:ℕ).i))").measure("x") == "δ(0,)[x]");
    assert(!read("δ(((2:ℕ),λ(i:ℕ).if i=0 then i else undefined(ℕ)))").available);
    assert(!read("δ(((2:ℕ),undefined(ℕ→ℕ)))").available);
    assert(!read("scaleD(-1," ~ first ~ ")").available);
    assert(!read("δ(((1024:ℕ),λ(i:ℕ).i))").available);
    assert(!read("δ(((2:ℕ),λ(i:ℤ).i))").available);

    // A joint observation must retain a shared choice. Treating the
    // two row-valued axes as independent would produce four points.
    FunctionSyntax syntax;
    enum low = "((2:ℕ),λ(i:ℕ). (2:ℕ))";
    enum high = "((2:ℕ),λ(i:ℕ). (3:ℕ))";
    auto joint = syntax.run(a,"addD(scaleD(1/2,δ((" ~ low ~ "," ~ high ~ ")))," ~
        "scaleD(1/2,δ((" ~ high ~ "," ~ low ~ "))))");
    auto axes = ["a","b"];
    auto report = rowTupleReport(a,&syntax,joint,false,true,0,[true,true],axes);
    assert(report.measure("a,b") == "1/2·δ(2,2)[a]·δ(3,3)[b]+1/2·δ(3,3)[a]·δ(2,2)[b]");
    // The same storage shape may represent a function-valued product.
    // Do not discard the rest of a lookup without a row declaration.
    assert(!rowTupleReport(a,&syntax,joint,false,true,0,[true,false],axes).available);
    assert(!rowTupleReport(a,&syntax,joint,false,true,1,[true,true],axes).available);
}
