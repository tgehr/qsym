module qsym.productterm;

import qsym.binding : Bindings, BoundTerm, BoundOp, Scope;
import qsym.ir : Arena, Sort, Builtin;
import qsym.types : TypeKind;
import std.exception : enforce;

@safe:

/// Independent, left-to-right draws with a runtime length. A row carries
/// its length and a partial lookup. Only a value already sampled is stored
/// in the lookup, so reading an entry twice shares the same draw.
BoundTerm distributionProduct(Arena a, Bindings b, BoundTerm count, BoundTerm kernel) {
    auto ctx = b.context(count), p = b.typePool, nat = b.scalarType(Sort.natural);
    auto fn = p.view(b.type(kernel));
    enforce(b.type(count) == nat && b.context(kernel) == ctx &&
        fn.kind == TypeKind.function_ && fn.fields[0] == nat &&
        p.view(fn.fields[1]).kind == TypeKind.distribution,
        "distribution product requires a natural length and ℕ → Distribution(A)");
    auto item = p.view(fn.fields[1]).fields[0];
    auto row = p.tuple([nat,p.function_(nat,item)]);
    auto zero = a.natural_(0), one = a.natural_(1);
    auto empty = b.tuple(ctx,[b.scalar(ctx,zero),b.lambda(b.bottom(b.push(ctx,nat),item))]);
    auto size = b.node(count);
    if (size.op == BoundOp.scalar && a.at(size.data) == zero)
        return b.distribution(ctx,BoundOp.distributionDirac,[empty]);

    // An empty product does not consult its family, even when its length
    // becomes zero only after substitution. Keep evaluation under a lambda.
    if (b.node(kernel).op != BoundOp.lambda) {
        auto local = b.push(ctx,nat);
        uint[] shift;
        foreach (i; 0..b.depth(ctx)) shift ~= i+1;
        kernel = b.lambda(b.apply(b.rename(kernel,local,shift),b.variable(local,0)));
    }
    // Passing the family as a parameter keeps the step shared even when
    // the explicit form of a factor is a large sum of atomic measures.
    auto state = p.tuple([nat,b.type(kernel),row]);
    auto f = b.push(ctx,p.function_(state,p.distribution(row)));
    auto s = b.push(f,state), x = b.push(s,item), j = b.push(x,nat);
    BoundTerm field(BoundTerm v, long n) {
        return b.get(v,b.scalar(b.context(v),a.natural_(n)));
    }
    BoundTerm current(Scope scope_, uint slot) { return field(b.variable(scope_,slot),2); }
    auto input = b.variable(s,0), here = current(s,0), i = field(here,0);
    auto test = b.primitive(a.call(Builtin.ltN,[zero,zero]),[i,field(input,0)]);
    auto draw = b.apply(field(input,1),i);
    auto prev = current(j,2), index = b.variable(j,0);
    auto before = b.primitive(a.call(Builtin.ltN,[zero,zero]),[index,field(prev,0)]);
    auto inside = b.primitive(a.call(Builtin.leN,[zero,zero]),[index,field(prev,0)]);
    auto lookup = b.lambda(b.conditional(before,b.apply(field(prev,1),index),
        b.guard(inside,b.variable(j,1))));
    auto next = b.primitive(a.call(Builtin.addN,[zero,zero]),
        [field(current(x,1),0),b.scalar(x,one)]);
    auto old = b.variable(x,1);
    auto appended = b.tuple(x,[field(old,0),field(old,1),b.tuple(x,[next,lookup])]);
    auto step = b.distribution(s,BoundOp.distributionBind,[draw,b.lambda(b.apply(b.variable(x,2),appended))]);
    auto finish = b.distribution(s,BoundOp.distributionDirac,[here]);
    auto loop = b.zeroKernel(b.lambda(b.conditional(test,step,finish)));
    return b.apply(loop,b.tuple(ctx,[count,kernel,empty]));
}

/// Recover syntax only for the exact expansion of a product. In particular
/// a different loop body, initial row, or order of draws is never abbreviated.
bool distributionFactors(Arena a, Bindings b, BoundTerm t, out BoundTerm count, out BoundTerm kernel) {
    auto app = b.node(t);
    if (app.op != BoundOp.apply || b.node(b.at(app.a)).op != BoundOp.distributionKernel) return false;
    auto arg = b.node(b.at(app.b));
    if (arg.op != BoundOp.pair || b.type(b.at(arg.a)) != b.scalarType(Sort.natural)) return false;
    auto tail = b.node(b.at(arg.b));
    if (tail.op != BoundOp.pair) return false;
    auto p = b.typePool, fn = p.view(b.type(b.at(tail.a)));
    if (fn.kind != TypeKind.function_ || fn.fields[0] != b.scalarType(Sort.natural) ||
        p.view(fn.fields[1]).kind != TypeKind.distribution) return false;
    count = b.at(arg.a);
    kernel = b.at(tail.a);
    auto expansion = distributionProduct(a,b,count,kernel);
    if (expansion == t) return true;
    auto unfolded = b.node(expansion);
    if (unfolded.op != BoundOp.apply || unfolded.b != app.b) return false;
    // A scalar lookup can become an equivalent guarded sum. Normalize
    // just the closed step, never a user-supplied kernel, to compare it.
    auto loop = b.normalize(b.at(unfolded.a),64,true);
    return !loop.exhausted && loop.output.id == app.a;
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session, Number;

    auto session = Session.open(), a = session.arena;
    FunctionSyntax syntax;
    auto empty = syntax.run(a,"∏(i<0). undefined(Distribution(ℕ))");
    assert(!empty.exhausted && empty.bindings.node(empty.reduction.output).op == BoundOp.distributionDirac);

    auto deferred = syntax.run(a,"(λ(n:ℕ).prodN(n,undefined(ℕ→Distribution(𝔹))))(0)");
    assert(!deferred.exhausted && deferred.bindings.node(deferred.reduction.output).op == BoundOp.distributionDirac);

    auto indexed = syntax.run(a,"∏(i<2). δ(i+7)");
    auto b = indexed.bindings, ctx = b.empty();
    auto app = b.node(indexed.original);
    auto loop = b.at(app.a), f = b.at(b.node(loop).a);
    BoundTerm number(long n) { return b.scalar(ctx,a.natural_(n)); }
    BoundTerm count, family;
    assert(distributionFactors(a,b,indexed.original,count,family) && count == number(2));

    // Evaluate the defining functional for two draws plus the stop test.
    // The result is a single row whose two lookups retain the draw order.
    auto signature = b.typePool.view(b.type(loop));
    auto step = b.lambda(b.bottom(b.push(ctx,signature.fields[0]),signature.fields[1]));
    foreach (_; 0..3) step = b.apply(f,step);
    auto result = b.normalize(b.apply(step,b.at(app.b)),4096,true);
    assert(!result.exhausted && b.node(result.output).op == BoundOp.distributionDirac);
    auto row = b.at(b.node(result.output).a), lookup = b.get(row,number(1));
    assert(b.normalize(b.get(row,number(0)),4096,true).output == number(2));
    foreach (i; 0..2) assert(b.normalize(b.apply(lookup,number(i)),4096,true).output == number(i+7));
    assert(b.normalize(b.apply(lookup,number(2)),4096,true).output == b.bottom(ctx,b.scalarType(Sort.natural)));
    assert(!distributionFactors(a,b,b.apply(loop,b.tuple(ctx,[count,family,row])),count,family));

    auto shifted = syntax.run(a,"∏(-1≤i<2). δ(i)");
    b = shifted.bindings;
    ctx = b.empty();
    assert(!shifted.exhausted && distributionFactors(a,b,shifted.reduction.output,count,family));
    assert(count == number(3));
    foreach (i; 0..3) {
        auto factor = b.normalize(b.apply(family,number(i)),4096,true);
        assert(!factor.exhausted && b.node(factor.output).op == BoundOp.distributionDirac);
        auto payload = b.at(b.node(factor.output).a);
        Number value;
        assert(b.node(payload).op == BoundOp.scalar && b.type(payload) == b.scalarType(Sort.integer));
        assert(b.literalNumber(a.at(b.node(payload).data),value) && value == Number(i-1));
    }

    auto many = syntax.run(a,"∏(i<100000). addD(scaleD(1/2,δ(false)),scaleD(1/2,δ(true)))");
    assert(!many.exhausted && distributionFactors(a,many.bindings,many.reduction.output,count,family));
    auto shown = syntax.format(a,many);
    assert(shown.length < 150 && syntax.format(a,syntax.run(a,shown)) == shown);
}
