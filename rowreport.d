module qsym.rowreport;

import qsym.binding : BoundOp;
import qsym.collected : Points, literalAtoms, outcomeType;
import qsym.finite : WeightedAtom;
import qsym.functional : FunctionResult;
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
    if (!item.length) return Report.init;
    auto carrier = "(ℕ × (Fin 1 → ℕ → Option " ~ item ~ "))";
    WeightedAtom[] atoms;
    Rational mass, failure;
    if (!literalAtoms(a,result,markers,atoms,mass,failure,true) || mass.zero) return Report.init;
    uint budget = 512;
    Points points;
    foreach (atom; atoms) {
        auto pair = b.node(b.at(b.node(atom.dirac).a));
        if (pair.op != BoundOp.pair) return Report.init;
        auto size = b.node(b.at(pair.a)), tuple = b.node(b.at(pair.b));
        Number n;
        if (size.op != BoundOp.scalar || !b.literalNumber(a.at(size.data),n) ||
            !n.re.small || n.re.integer < 0 || n.re.integer > budget || tuple.op != BoundOp.vectorCons)
            return Report.init;
        auto lookup = b.at(tuple.a);
        if (b.node(lookup).op != BoundOp.lambda) return Report.init;
        string[] shown, literal;
        foreach (i; 0u .. cast(uint)n.re.integer) {
            --budget;
            auto arg = b.scalar(b.empty(),a.natural_(i));
            auto app = b.normalize(b.apply(lookup,arg),1024,true);
            string x, y;
            Rational[] coords;
            if (app.exhausted || !printer.point(app.output.id,x,y,coords)) return Report.init;
            shown ~= x;
            literal ~= y;
        }
        auto value = text("(",n.re.integer,", ![fun i : ℕ => ([",literal.join(", "),"] : List ",item,")[i]?])");
        auto display = "(" ~ shown.join(",") ~ (shown.length == 1 ? ",)" : ")");
        points.add(display,value,atom.weight);
    }
    auto key = "(fun x : " ~ carrier ~ " => (List.range x.1).map (x.2 ⟨0, by decide⟩))";
    if (markers) key = "(Distribution.lawView " ~ key ~ ")";
    auto law = points.render(carrier,mass,failure,normalize);
    if (!law.literal.length) return Report.init;
    // Singleton tests remove one pair of delimiters belonging to δ.
    // Preserve the tuple delimiters of a row for these tests.
    foreach (ref v; law.values) v = "(" ~ v ~ ")";
    // Expose the pairing with the full law before reducing any lookup.
    // The lengths are now concrete, so the tests inspect exactly the
    // entries in the displayed list, including the empty list.
    auto proof = "qsym_collect_casts\n  ";
    if (normalize) proof ~= "refine ⟨(" ~ law.mass ~ "), by norm_num, ?_, ?_⟩\n  · qsym_collect_pairing\n  ";
    proof ~= "intro f\n  unfold Distribution.lawView\n  " ~
        "conv_lhs => whnf\n  conv_rhs => whnf\n" ~
        "  apply congrArg Option.some\n" ~
        "  norm_num [Distribution.integrate, Binding.Env.cons, Binding.guardValue, Functions.nonzeroN,\n" ~
        "    Value.not, Functions.leN, Function2.apply, Value.mask] <;> first\n" ~
        "    | rfl\n" ~
        "    | norm_num [List.range, List.range.loop, List.map, Binding.Env.cons, Binding.guardValue,\n" ~
        "        Binding.Expr.eval, Expr.eval, Distribution.eval_addN, Distribution.eval_mulN,\n" ~
        "        Distribution.eval_addZ, Distribution.eval_mulZ, Functions.addN, Functions.addZ,\n" ~
        "        Functions.mulN, Functions.mulZ, Functions.castNZ, Functions.nonzeroZ, Functions.nonzeroN,\n" ~
        "        Function1.apply, Function2.apply, Functions.leN, Value.not, Value.mask] <;> ring!";
    return Report(law,(normalize ? "ViewNormalized " : "ViewEq ") ~ key,proof);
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
}
