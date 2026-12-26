/// Reports on rows for frontends that ask for them: a result is an array, or it
/// is a tuple with arrays in it.
module qsym.rowreport;

import qsym.choicereport : Columns, choiceReport;
import qsym.collected : outcomeType;
import qsym.drawnreport : drawnReport;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena;
import qsym.report : Report;
import qsym.rowvalue : isRow;
import qsym.types : TypeId;
import std.algorithm : canFind;

@safe:

private bool returnsRow(FunctionResult result, bool markers) {
    TypeId entry;
    auto type = outcomeType(result,markers);
    return type != TypeId.init && isRow(result.bindings,type,entry);
}

/// The law of a program that returns one of finitely many rows.
Report rowReport(Arena a, FunctionResult result, bool markers, bool normalize) {
    return returnsRow(result,markers) ? choiceReport(a,result,markers,normalize) : Report.init;
}

/// The same if the length can depend on parameters, or is large. Such a row has
/// one value everywhere, or it is the only result and its entries depend on their place.
Report pointRowReport(Arena a, ref FunctionSyntax syntax, FunctionResult result, string axis, bool markers, bool normalize) {
    if (!returnsRow(result,markers)) return Report.init;
    auto names = (() @trusted => &syntax)(); // It is not kept.
    foreach (mean; [true,false]) {
        auto r = drawnReport(a,result,markers,normalize,names,axis,mean);
        if (r.available) return r;
    }
    return choiceReport(a,result,markers,normalize,syntax.scalar.variables);
}

/// The law of a tuple with finitely many values. Its parts have these names. The
/// tuple stands in as many pairs with a tag as `packs` says.
Report rowTupleReport(Arena a, FunctionSyntax* syntax, FunctionResult result, bool markers,
                      bool normalize, uint packs, bool[] rows, string[] names) {
    if (names.length != rows.length || syntax is null || !rows.canFind(true) || rows.length > 64 || packs > 64)
        return Report.init;
    return choiceReport(a,result,markers,normalize,syntax.scalar.variables,false,false,Columns(packs,names));
}

@system unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report read(string term, bool checked = false, bool normalize = true) {
        FunctionSyntax syntax;
        return rowReport(a,syntax.run(a,term),checked,normalize);
    }
    enum first = "δ(((2:ℕ),λ(i:ℕ).guard(i<2,i)))";
    enum second = "δ(((2:ℕ),λ(i:ℕ).if i=0 then 0 else guard(i≤1,1)))";
    auto same = read("addD(scaleD(1/2," ~ first ~ "),scaleD(1/4," ~ second ~ "))");
    assert(same.measure("x") == "δ(0,1)[x]" && same.law.mass == "3 / 4",same.measure("x") ~ same.law.mass);
    assert(same.pointView("x") == "[x=(0,1)]");
    assert(read("scaleD(1/2," ~ first ~ ")",false,false).measure("x") == "1/2·δ(0,1)[x]");
    assert(read("δ(((0:ℕ),λ(i:ℕ).undefined(ℕ)))").measure("x") == "δ()[x]");
    assert(read("δ(((1:ℕ),λ(i:ℕ).guard(i<1,i)))").measure("x") == "δ(0,)[x]");
    // Something stands behind the end.
    assert(!read("δ(((1:ℕ),λ(i:ℕ).i))").available);
    assert(!read("δ(((2:ℕ),λ(i:ℕ).if i=0 then i else undefined(ℕ)))").available);
    assert(!read("δ(((2:ℕ),undefined(ℕ→ℕ)))").available);
    assert(!read("scaleD(-1," ~ first ~ ")").available);
    assert(!read("δ(((1024:ℕ),λ(i:ℕ).i))").available);
    assert(!read("δ(((2:ℕ),λ(i:ℤ).i))").available);

    // A joint observation must retain a shared choice. Treating the
    // two row-valued axes as independent would produce four points.
    FunctionSyntax syntax;
    enum low = "((2:ℕ),λ(i:ℕ). guard(i<2,(2:ℕ)))";
    enum high = "((2:ℕ),λ(i:ℕ). guard(i<2,(3:ℕ)))";
    auto joint = syntax.run(a,"addD(scaleD(1/2,δ((" ~ low ~ "," ~ high ~ ")))," ~
        "scaleD(1/2,δ((" ~ high ~ "," ~ low ~ "))))");
    auto axes = ["a","b"];
    auto report = rowTupleReport(a,&syntax,joint,false,true,0,[true,true],axes);
    assert(report.measure("a,b") == "1/2·δ(2,2)[a]·δ(3,3)[b]+1/2·δ(3,3)[a]·δ(2,2)[b]");
    assert(!rowTupleReport(a,&syntax,joint,false,true,1,[true,true],axes).available);
    // Lengths and entries that depend on parameters.
    FunctionSyntax open;
    open.declare("n:ℕ");
    auto shared_ = open.run(a,"bindD(addD(scaleD(1/3,δ((1:ℤ))),scaleD(2/3,δ((4:ℤ)))),λ(k:ℤ).δ((n+1,λ(i:ℕ).guard(i<n+1,k))))");
    auto rows = pointRowReport(a,open,shared_,"x",false,true);
    assert(rows.measure("x") == "1/3·δ([1 for i in 0..n+1])[x]+2/3·δ([4 for i in 0..n+1])[x]" && rows.law.mean == "[3 for i in 0..n+1]");
    auto certain = open.run(a,"δ((n,λ(i:ℕ).guard(i<n,2*i)))");
    rows = pointRowReport(a,open,certain,"x",false,true);
    assert(rows.measure("x") == "δ([2·i for i in 0..n])[x]" && rows.law.mean == "[2·i for i in 0..n]",rows.measure("x") ~ rows.law.mean);
}
