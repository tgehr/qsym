module qsym.orderedpath;

import qsym.binding : Bindings, BoundOp, BoundTerm;
import qsym.ir : Arena, Builtin, Op, Rational, Sort, Term;
import qsym.randomwalkchecked : Walk;
import qsym.types : TypeKind;

@safe:

/// F(i,x) binds a transition measure, then visits the preceding rank
/// with a state computed from i, x and the draw. Neither this state
/// nor the transition or exit may read F.
package struct CountedPath {
    Term count;
    bool upward, vector;
    // A cast of an enclosing binding expression lives under both the
    // recursive function and the row binder. Scalar terms are closed
    // with respect to these binders.
    bool symbolic;
    uint length = uint.max;
    uint initial = uint.max;
    uint transition, stop;

    // The input and recursive argument are pairs (counter, state).
    // Keep the entire suffix, including heterogeneous and vector states.
    uint seed, next, bound;
    // A singleton state passed directly from the draw needs no separate
    // pushforward. In this case initial names the unpacked seed.
    bool direct;
    // The step may be a tree of choices and draws. A single draw and
    // immediate recursive application admit a smaller certificate.
    uint row;
    bool simple;

    bool read(Arena a, Bindings b, uint application, bool broad = false) {
        auto w = Walk(a,b);
        auto app = w.node(application);
        if (app.op != BoundOp.apply) return false;
        auto loop = w.inside(app.a,BoundOp.distributionKernel);
        return rows(w,loop,app.b,false,broad,false);
    }

    bool readRows(Arena a, Bindings b, uint application) {
        auto w = Walk(a,b);
        auto app = w.node(application);
        if (app.op != BoundOp.apply) return false;
        return rows(w,w.inside(app.a,BoundOp.distributionKernel),app.b,false,true,true);
    }

    /// Reconstruct the same decomposition for display after eliminating
    /// the fixed point. Upward products store the end bound, not zero.
    bool readPath(Arena a, Bindings b, uint path) {
        auto w = Walk(a,b);
        auto node = w.node(path);
        if (node.op != BoundOp.distributionPathDown && node.op != BoundOp.distributionPathUp)
            return false;
        return rows(w,node.a,node.b,true,true,true) && upward == (node.op == BoundOp.distributionPathUp);
    }

    /// Rebase the upper bound in the original input scope. The two
    /// removed slots have been checked unused by the matcher.
    uint endInput(Bindings b) {
        auto ctx = b.context(b.at(seed)), term = b.at(bound);
        if (!symbolic) return b.rebuild(term,ctx,[]).id;
        BoundTerm[] values;
        foreach (i; 0..2) {
            auto old = b.variable(b.context(term),i);
            values ~= b.bottom(ctx,b.typePool.shift(b.type(old),-2));
        }
        foreach (i; 0..b.depth(ctx)) values ~= b.variable(ctx,i);
        return b.substitute(term,ctx,values).id;
    }

    /// Only the counter, rank and exit are checked here. A specialized
    /// walk observer verifies its own row, including every recursive edge.
    bool scalarHeader(Walk w, uint application) {
        auto app = w.node(application);
        return app.op == BoundOp.apply &&
            header(w,w.inside(app.a,BoundOp.distributionKernel),app.b,false,false,true);
    }

    private bool header(Walk w, uint loop, uint input, bool product, bool broad, bool branching) {
        import qsym.orbit : Reader;
        this = CountedPath.init;
        auto a = w.a, b = w.b;
        auto pair = w.node(input);
        vector = pair.op == BoundOp.vectorCons;
        if (vector ? !branching : pair.op != BoundOp.pair) return false;
        auto start = pair.a;
        seed = pair.b;
        auto branch = w.node(w.inside(w.inside(loop,BoundOp.lambda),BoundOp.lambda));
        if (branch.op != BoundOp.conditional) return false;
        auto test = w.node(branch.a);
        upward = w.builtin(branch.a,Builtin.ltZ);
        bound = upward ? test.b : start;
        if (upward) {
            if (vector || !first(w,test.a,0)) return false;
            symbolic = w.builtin(bound,Builtin.castNZ);
            if (symbolic) {
                if (!broad || b.depends(b.at(bound),0) || b.depends(b.at(bound),1))
                    return false;
                if (product && !w.builtin(start,Builtin.castNZ)) return false;
                length = w.node(product ? start : bound).a;
            } else {
                if (!w.scalar(bound,Op.builtin,Sort.integer)) return false;
                auto end = a.view(a.at(w.node(bound).data));
                if (end.value != Builtin.castNZ) return false;
                count = a.at(end.a);
                if (product && (w.node(start).op != BoundOp.scalar ||
                    w.node(start).data != w.node(bound).data)) return false;
            }
            if (!product) {
                Rational zero;
                if (!Reader(a,b).constant(start,zero) || !zero.zero) return false;
            }
        } else {
            if (!w.primitive(branch.a,Op.not_) || !w.builtin(test.a,Builtin.nonzeroZ))
                return false;
            auto castId = w.node(test.a).a;
            if (!w.builtin(castId,Builtin.castNZ) ||
                !first(w,w.node(castId).a,0)) return false;
            if (w.naturalTerm(start)) count = a.at(w.node(start).data);
            else if (!broad) return false;
        }

        stop = upward ? branch.c : branch.b;
        row = upward ? branch.b : branch.c;
        return !b.depends(b.at(stop),1);
    }

    private bool rows(Walk w, uint loop, uint input, bool product, bool broad, bool branching) {
        if (!header(w,loop,input,product,broad,branching)) return false;
        auto b = w.b;
        auto step = w.node(row);
        auto callId = w.inside(step.b,BoundOp.lambda);
        if (!vector && step.op == BoundOp.distributionBind && validCall(w,callId,2) &&
            !b.depends(b.at(step.a),1)) {
            simple = true;
            transition = step.a;
            next = nextOf(b,callId);
            uint ignored, draw;
            direct = w.pair(input,ignored,initial) &&
                w.pair(w.node(callId).b,ignored,draw) && w.variable(draw,0);
            return broad || (direct && b.typePool.view(b.type(b.at(initial))).kind == TypeKind.real_);
        }
        return branching && b.depends(b.at(row),1) && validRow(w,row,1);
    }

    /// Given a verified call, return the entire state suffix at that site.
    static uint nextOf(Bindings b, uint application) {
        auto arg = b.node(b.at(application)).b;
        return b.node(b.at(arg)).b;
    }

    // A tuple of naturals is encoded by vector cons, including the
    // counter. Its first projection is indexing at zero.
    private bool first(Walk w, uint id, uint depth) {
        if (!vector) return w.variable(w.inside(id,BoundOp.first),depth);
        auto get = w.node(id);
        uint i;
        return get.op == BoundOp.get && w.variable(get.a,depth) && w.natural(get.b,i) && i == 0;
    }

    bool validCall(Walk w, uint id, uint depth) {
        auto call = w.node(id), argument = w.node(call.b);
        if (call.op != BoundOp.apply || !w.variable(call.a,depth) ||
            argument.op != (vector ? BoundOp.vectorCons : BoundOp.pair) ||
            !w.builtin(argument.a,upward ? Builtin.addZ : Builtin.subN)) return false;
        auto index = w.node(argument.a);
        if (!first(w,index.a,depth-1) || w.node(index.b).op != BoundOp.scalar ||
            w.b.depends(w.b.at(argument.b),depth)) return false;
        auto unit = w.a.at(w.node(index.b).data);
        return upward ? unit == w.a.integer(1) || unit == w.a.call(Builtin.castNZ,[w.a.natural_(1)]) :
            unit == w.a.natural_(1);
    }

    // Every nonzero branch consumes exactly one step. A nested bind
    // must sample independently of the recursive continuation.
    private bool validRow(Walk w, uint id, uint depth) {
        auto q = w.node(id);
        bool free(uint child) { return !w.b.depends(w.b.at(child),depth); }
        bool arm(uint child) { return validRow(w,child,depth); }
        switch (q.op) {
            case BoundOp.apply:
                return validCall(w,id,depth);
            case BoundOp.distributionZero:
                return true;
            case BoundOp.conditional:
                return free(q.a) && arm(q.b) && arm(q.c);
            case BoundOp.distributionAdd:
                return arm(q.a) && arm(q.b);
            case BoundOp.distributionScale, BoundOp.guard:
                return free(q.a) && arm(q.b);
            case BoundOp.distributionBind:
                auto fn = w.node(q.b);
                return free(q.a) && fn.op == BoundOp.lambda && validRow(w,fn.a,depth+1);
            default:
                return false;
        }
    }

    /// Check each distinct form of dependence pointwise. Independent
    /// subgraphs use a single reads check, regardless of their size.
    string rowProof(Bindings b, scope string delegate(uint) @safe name) {
        enum prefix = "(Distribution.OrderedPath.Row.";
        string prove(uint id, uint depth) {
            if (!b.depends(b.at(id),depth)) return prefix~"free "~name(id)~" rfl)";
            auto q = b.node(b.at(id));
            switch (q.op) {
                case BoundOp.apply:
                    auto pair = b.node(b.at(q.b));
                    return prefix~(vector ? "vectorCall " : "call ")~name(q.a)~" "~name(pair.a)~" "~name(pair.b)~
                        " h rfl rfl rfl rfl rfl)";
                case BoundOp.conditional:
                    return prefix~"branch "~name(q.a)~" "~name(q.b)~" "~name(q.c)~
                        " rfl "~prove(q.b,depth)~" "~prove(q.c,depth)~")";
                case BoundOp.lambda:
                    return prefix~"lam "~name(q.a)~" (fun _ => "~prove(q.a,depth+1)~"))";
                case BoundOp.distributionBind, BoundOp.distributionAdd,
                     BoundOp.distributionScale, BoundOp.guard:
                    return prefix~"binary (c := "~b.leanType(b.type(b.at(id)))~") "~name(q.a)~
                        " "~name(q.b)~" "~b.valueOperation(q)~" "~prove(q.a,depth)~" "~prove(q.b,depth)~")";
                default:
                    assert(0,"invalid counted transition");
            }
        }
        return "(fun t g k h => "~prove(row,1)~")";
    }
}
