module qsym.cellkernel;

import qsym.binding : BindingResult, BoundOp, BoundTerm, Scope;
import qsym.collected : scalarCarrier;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Op, Sort, Term;
import qsym.prefixloop : PrefixLoop;
import qsym.rowexit : Factor;
import qsym.statistics : Statistics, statistics;
import std.conv : text;

@safe:

private enum ip = "Distribution.IndependentProduct.";

// A law lives in the ordinary scalar environment extended by a fresh
// position. No parameters of the original program are rebound.
package struct Cell {
    BoundTerm marked;
    BindingResult marginal;
    import qsym.report : Report;
    Report* observer;
    string prefix, index, axis, length;
    size_t part;
    uint slot;
    string name, carrier, score, average;
    Statistics* stats;
    bool checked;
    string environment(string i) {
        return text("(",ip,"cellEnv ξ ",slot," ",i,")");
    }
    string family() {
        return text("(fun j : ℕ => ",name,checked?".draw ":".live ",environment("j"),")");
    }
}

// Change the context of a whole subtree, not just the arguments of
// selected samplers. Only the counter, row length and solved registers can escape. Every
// other use of the state, the recursion variable or an enclosing draw
// rejects independence, including uses underneath local binders.
package struct Extract {
    PrefixLoop loop;
    alias loop this;
    Term index;
    uint fuel = 8192;
    bool plain = true;
    // A larger enclosing state can supply its own typed projection.
    Term delegate(uint,uint) @safe state;
    // Keep primitive nodes visible to the ordinary domain checker.
    // The projected position and register contain only total operations.
    BoundTerm scalarAt(Scope ctx, Term value) {
        auto v = a.view(value);
        if (!v.arity) return b.scalar(ctx,value);
        BoundTerm[] args;
        foreach (i; 0..v.arity) args ~= scalarAt(ctx,a.viewChild(value,i));
        return b.primitive(value,args);
    }

    BoundTerm project(uint id, Scope ctx, uint offset=0, uint under=0) {
        if (!fuel || id == absent) return BoundTerm.init;
        --fuel;
        uint depth = b.depth(ctx);
        auto value = state is null ? indexed(id,depth+offset,index) : state(id,depth+offset);
        if (value != Term.init) return scalarAt(ctx,value);
        if (state is null && first(id,depth+offset)) return b.scalar(ctx,a.castTo(index,Sort.integer));
        if (state is null && size(id,depth+offset)) return b.scalar(ctx,count);
        auto n = node(id);
        if (n.op == BoundOp.variable) {
            if (n.data < under) return b.variable(ctx,n.data);
            if (n.data < under + offset || n.data-offset >= depth) return BoundTerm.init;
            return b.variable(ctx,n.data-offset);
        }
        if (n.op == BoundOp.global) return BoundTerm.init;
        if (n.op == BoundOp.lambda || n.op == BoundOp.set || n.op == BoundOp.fixed) {
            // Local binders take precedence over a discarded lookup index.
            auto inner = b.push(ctx,b.type(b.variable(b.context(b.at(n.a)),0)));
            auto body = project(n.a,inner,offset,under+1);
            return body == BoundTerm.init ? body : b.rebuild(b.at(id),ctx,[body]);
        }
        BoundTerm[] args;
        foreach (child; [n.a,n.b,n.c]) if (child != absent) {
            auto u = project(child,ctx,offset,under);
            if (u == BoundTerm.init) return u;
            args ~= u;
        }
        return b.rebuild(b.at(id),ctx,args);
    }

    // A checked bind may test any distribution, including a failing
    // one. Erasing that test requires success markers at all leaves.
    // This is solely a choice of observation, never an independence test.
    bool successes(uint id) {
        if (!fuel || id == absent) return false;
        --fuel;
        auto n = node(id);
        if (success(id) != absent || n.op == BoundOp.distributionZero) return true;
        if (n.op == BoundOp.distributionBind) return successes(inside(n.b,BoundOp.lambda));
        if (n.op == BoundOp.distributionScale || n.op == BoundOp.guard) return successes(n.b);
        if (n.op == BoundOp.distributionAdd) return successes(n.a) && successes(n.b);
        if (n.op == BoundOp.conditional) return successes(n.b) && successes(n.c);
        return false;
    }

    // Present a successful marginal without the protocol markers.
    // This transformation is only valid on terminal total tests. The
    // joint law below always composes the original marked draws.
    BoundTerm marginal(uint id) {
        auto t = b.at(id), n = node(id), ctx = b.context(t);
        if (success(id) != absent) return b.at(n.a);
        if (n.op == BoundOp.distributionZero)
            return b.distribution(ctx,n.op,[],b.type(b.at(initialValue)));
        if (n.op == BoundOp.distributionBind)
            return b.distribution(ctx,n.op,[b.at(n.a),b.lambda(marginal(node(n.b).a))]);
        if (n.op == BoundOp.conditional)
            return b.conditional(b.at(n.a),marginal(n.b),marginal(n.c));
        if (n.op == BoundOp.guard)
            return b.guard(b.at(n.a),marginal(n.b));
        return b.distribution(ctx,n.op,[n.op == BoundOp.distributionAdd ? marginal(n.a) : b.at(n.a),
            marginal(n.b)]);
    }

    // Replace each tail call by the value of its one write. Distribute
    // this abstraction through sums, branches, weights and local binds.
    // A checked draw followed by a direct store needs no inspection of
    // the draw at all. Its error marker is part of the extracted law.
    BoundTerm collect(uint id, Scope ctx) {
        if (!fuel || id == absent) return BoundTerm.init;
        --fuel;
        uint depth = b.depth(ctx), draw, next;
        PrefixLoop.Stored stored;
        if (checkedBind(id,draw,next) && advance(next,depth+2,stored) && variable(stored.value,1)) {
            uint src, body;
            // An inserted checked identity may only disappear when all
            // reachable tags are successes. Errors still short-circuit.
            if (checkedBind(draw,src,body) && variable(success(body),0) && successes(src))
                draw = src;
            if (!successes(draw)) plain = false;
            return project(draw,ctx);
        }
        auto n = node(id);
        if (advance(id,depth,stored)) {
            BoundTerm payload;
            if (stored.value == absent) {
                auto ty = b.type(b.at(initialValue));
                Sort sort;
                if (!b.typePool.scalarSort(ty,sort)) return BoundTerm.init;
                if (sort == Sort.boolean) payload = b.scalar(ctx,a.boolean(stored.unit));
                else {
                    import qsym.ir : Number;
                    payload = b.scalar(ctx,a.number(Number(stored.unit ? 1 : 0),sort));
                }
            } else {
                payload = project(stored.value,ctx,1);
                if (payload == BoundTerm.init) return payload;
                // Storing a partial thunk and evaluating it before the
                // write need not agree. Require totality of inlined images.
                if (b.type(payload) != b.type(b.at(initialValue)) || !b.totalCell(payload)) return BoundTerm.init;
            }
            auto point = b.distribution(ctx,BoundOp.distributionDirac,[payload]);
            return b.distribution(ctx,BoundOp.distributionDirac,[point]);
        }
        if (failure(id)) {
            plain = false;
            auto zero = b.distribution(ctx,BoundOp.distributionZero,[],b.type(b.at(initialValue)));
            return b.distribution(ctx,BoundOp.distributionDirac,[zero]);
        }
        if (n.op == BoundOp.distributionBind && node(n.b).op == BoundOp.lambda) {
            auto source = project(n.a,ctx);
            if (source == BoundTerm.init) return source;
            auto inner = b.push(ctx,b.typePool.view(b.type(source)).fields[0]);
            auto body = collect(node(n.b).a,inner);
            return body == BoundTerm.init ? body : b.distribution(ctx,n.op,[source,b.lambda(body)]);
        }
        if (n.op != BoundOp.distributionScale && n.op != BoundOp.distributionAdd &&
            n.op != BoundOp.guard && n.op != BoundOp.conditional) return BoundTerm.init;
        auto x = n.op == BoundOp.distributionAdd ? collect(n.a,ctx) : project(n.a,ctx);
        if (x == BoundTerm.init) return x;
        auto y = collect(n.b,ctx);
        if (y == BoundTerm.init) return y;
        if (n.op == BoundOp.conditional) {
            auto z = collect(n.c,ctx);
            return z == BoundTerm.init ? z : b.conditional(x,y,z);
        }
        if (n.op == BoundOp.guard) return b.guard(x,y);
        return b.distribution(ctx,n.op,[x,y]);
    }
}

package bool cellFactor(ref Factor f, FunctionResult r, ref FunctionSyntax syntax, string index, string axis, size_t j) {
    auto loop = f.fill.loop, b = loop.b, a = loop.a;
    if (b.dependent || b.telescope) return false;
    auto c = new Cell;
    c.slot = cast(uint)syntax.scalar.variables.length;
    if (b.freshScalarIndex(r.reduction.output.id) > c.slot) return false;
    auto extract = Extract(loop,a.variable(Sort.natural,c.slot));
    c.marked = extract.collect(loop.transition,b.empty());
    return describeCell(f,syntax,index,axis,j,c,extract);
}

// Share presentation and moment extraction across all state layouts.
package bool describeCell(ref Factor f, ref FunctionSyntax syntax, string index, string axis, size_t j,
                          Cell* c, ref Extract extract) {
    import qsym.spec : Parameter;
    auto loop = f.fill.loop, b = loop.b, a = loop.a;
    if (c.marked == BoundTerm.init) return false;
    auto ty = b.type(b.at(loop.initialValue));
    if (b.type(c.marked) != b.typePool.distribution(b.typePool.distribution(ty))) return false;
    c.name = text("Cell",j);
    c.checked = !extract.plain;
    c.carrier = "(Binding.Ty.denote " ~ b.leanType(ty) ~ ")";
    f.carrier = "(" ~ ip ~ "PointRow " ~ c.carrier ~ ")";
    auto args = f.N ~ " " ~ c.family();
    f.cell = c;
    f.step = text(loop.carried ? "qsym_cell_register " : "qsym_cell_step ",
        f.N," ",c.name,".live ",c.name,".draw ",c.name,".Kernel.answer");
    if (loop.carried) f.step ~= text(" ",loop.register.family()," ",loop.rowLast);
    auto local = syntax;
    local.scalar.variables = syntax.scalar.variables ~ Parameter(index,Sort.natural);
    auto prefix = text("∏(",index,"<",f.n,"). (");
    auto cell = FunctionResult(b,c.marked,BindingResult.init);
    cell.reduction.input = cell.reduction.output = c.marked;
    c.prefix = prefix;
    c.length = f.N;
    c.index = index;
    if (c.checked) {
        f.literal = ip ~ "checkedRows " ~ args;
        f.display = prefix ~ local.format(a,cell) ~ ")";
        return true;
    }
    f.literal = ip ~ "cellProduct " ~ args;
    auto inner = b.push(b.empty(),b.typePool.distribution(ty));
    auto live = b.distribution(b.empty(),BoundOp.distributionBind,[c.marked,b.lambda(b.variable(inner,0))]);
    auto d = extract.marginal(c.marked.id);
    c.marginal = b.normalize(d,4096,true);
    auto view = FunctionResult(b,d,c.marginal);
    if (view.exhausted) {
        c.marginal = BindingResult.init;
        view.reduction.output = live;
    }
    import std.string : split;
    // A projected kernel can expose the same two-point law as a direct
    // row draw. Read it before scalar normalization expands the reciprocal.
    // The marginal and moment certificates still use the full cell kernel.
    import qsym.rowkernel : Coordinate, Fraction;
    auto position = Coordinate(loop.w,loop.count);
    if (a.isNumber(loop.count)) position.bound = a.number(loop.count).re;
    position.index = extract.index;
    Fraction p;
    if (position.bit(c.marked.id,null,p)) {
        auto size = a.view(loop.count).arity ? "(" ~ f.n ~ ")" : f.n;
        string prob, miss;
        f.display = text("∏(",index,"<",f.n,"). ",p.coin(index,size,position.radix,prob,miss));
    } else
        f.display = prefix ~ local.formatAt(a,view,text("@axis@[",index,"]"),axis.split(",") ~ index) ~ ")";
    // Ask the ordinary scalar observer for the mass and moment of ONE
    // factor. A failed integration cannot invalidate the product law.
    cell.original = cell.reduction.input = cell.reduction.output = live;
    auto scalar = scalarCarrier(b.typePool.view(ty).kind);
    if (scalar.length) c.stats = statistics(a,cell,false,true,false);
    if (c.stats is null) c.stats = statistics(a,cell,false,false);
    if (c.stats is null || !c.stats.evidence.one) return true;
    auto unit = text("(fun j _ => ",c.name,".unit ",c.environment("j"),")");
    f.mass = ip ~ "cell_product_mass " ~ args ~ " " ~ unit;
    if (!scalar.length || c.stats.integral.output == BoundTerm.init) return true;
    c.score = scalar == "Bool" ? "(fun x : Bool => if x then (1 : ℝ) else 0)" :
        "(fun x : " ~ scalar ~ " => (x : ℝ))";
    auto value = c.stats.symbolic ? local.scalar.format(a,a.at(b.node(c.stats.division.output).data)) :
        c.stats.moment.toString;
    c.average = c.stats.symbolic ? "((Mean.answer Binding.Globals.choose).evalDirect ξ (fun {_} _ => none)).getD 0" :
        c.stats.moment.toString;
    f.score = ip ~ "pointAt " ~ c.score ~ " i @x@";
    f.mean = c.name ~ ".mean " ~ c.environment("i.val");
    f.moment = text(ip,"cell_product_moment ",args," ",c.score," ",unit," i (",
        c.name,".moment ",c.environment("i.val"),")");
    f.shown = text("[",value," for ",index," in 0..",f.n,"]");
    return true;
}
