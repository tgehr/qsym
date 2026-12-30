module qsym.readable;

import qsym.binding : Bindings, BoundOp;
import qsym.functional : FunctionResult;
import qsym.types : TypeKind;
import qsym.ir : Arena, Builtin, builtinInfo, Op, Sort, suffix;
import qsym.proof : leanConstructor, leanRegion;
import qsym.syntax_stack : withSyntaxStack;
import std.array : join, replicate;
import std.conv : text, to;
import std.exception : enforce;
import std.string : indexOf;
@safe:

/// A self-contained syntax tree for the simplified term and a proof tying
/// it to the exported proof DAG. The definition may precede that DAG.
/// Place both declarations in the same namespace underneath QSym.
struct ReadableLean {
    string definition;
    string witness;
}

ReadableLean readableLean(Arena arena, FunctionResult result, bool original = false) {
    auto b = result.bindings;
    enforce(b !is null && !result.lowered && !result.scalarOnly && !b.dependent && !b.telescope,
            "readable binding certificates require a nondependent binding result");
    auto output = original ? result.reduction.input : result.reduction.output;
    auto name = original ? "original" : "answer";
    enforce(b.context(output) == b.empty(), "readable output requires a closed binding context");
    auto printer = Printer(arena,b);
    auto body = withSyntaxStack(() => printer.render(output.id));
    return ReadableLean(
        "open QSym.Readable in\n" ~
        "noncomputable def " ~ name ~ " (γ : Binding.Globals) : Binding.Expr [] " ~ b.leanType(b.type(output)) ~
        " :=\n  " ~ body ~ "\n",
        text("theorem ",name,"_eq (γ : Binding.Globals) : ",name," γ = BindingCertificate.t",output.id," γ := rfl\n"));
}

/// Close the sampled row and its enclosing checked outcome around a
/// returned lambda. The displayed pushforward evaluates exactly this
/// body, including any undefined or probabilistic applications.
string capturedFunction(Arena a, Bindings b, uint id, out string carrier) {
    auto value = b.at(id);
    if (b.node(value).op != BoundOp.lambda || b.depth(b.context(value)) != 2 ||
        b.dependent || b.telescope) return null;
    auto closed = b.lambda(b.lambda(value));
    if (b.context(closed) != b.empty()) return null;
    auto printer = Printer(a,b);
    auto body = withSyntaxStack(() => printer.render(closed.id));
    // A symbolic law has the scalar environment ξ but no function globals.
    if (printer.readsGlobals) return null;
    carrier = "(Binding.Ty.denote " ~ b.leanType(b.type(value)) ~ ")";
    return "(Distribution.IndependentProduct.capture (open QSym.Readable in\n  ((" ~ body ~
        " : Binding.Expr [] " ~ b.leanType(b.type(closed)) ~
        ").evalDirect ξ (fun {_} _ => none))))";
}

/// Abstract a continuation over the captured values in evaluation order.
/// An empty entry denotes a recursive call binder. No use of such a
/// binder is allowed, even under local lambdas or other kernels.
package string capturedExit(Arena a, Bindings b, uint id, string[] states, out string carrier) {
    import qsym.binding : BoundTerm;
    auto value = b.at(id), ctx = b.context(value);
    if (b.dependent || b.telescope || b.depth(ctx) != states.length) return null;
    auto result = b.typePool.view(b.type(value));
    if (result.kind != TypeKind.distribution ||
        b.typePool.view(result.fields[0]).kind != TypeKind.distribution) return null;
    auto target = b.empty();
    foreach (j,state; states) if (state.length)
        target = b.push(target,b.type(b.variable(ctx,cast(uint)(states.length-j-1))));
    BoundTerm[] substitution;
    uint slot;
    foreach_reverse (i,state; states) {
        auto j = cast(uint)substitution.length;
        if (!state.length && b.depends(value,j)) return null;
        substitution ~= state.length ? b.variable(target,slot++) : b.bottom(target,b.type(b.variable(ctx,j)));
    }
    auto closed = b.substitute(value,target,substitution);
    foreach (_; 0..slot) closed = b.lambda(closed);
    auto printer = Printer(a,b);
    auto body = withSyntaxStack(() => printer.render(closed.id));
    if (printer.readsGlobals) return null;
    carrier = "(Binding.Ty.denote " ~ b.leanType(result.fields[0]) ~ ")";
    auto call = "((" ~ body ~ " : Binding.Expr [] " ~ b.leanType(b.type(closed)) ~
        ").evalDirect ξ (fun {_} _ => none))";
    foreach (state; states) if (state.length)
        call = "(" ~ call ~ ".bind (fun finish => finish (" ~ state ~ ")))";
    return "(open QSym.Readable in\n  " ~ call ~ ")";
}

/// An evaluated subterm of a closed endpoint. A nested observation can
/// require this type before its enclosing proof has been elaborated.
package string readableLeaf(Arena arena, Bindings b, uint id, string name) {
    auto term = b.at(id);
    if (b.dependent || b.telescope || b.context(term) != b.empty()) return null;
    try {
        auto printer = Printer(arena,b);
        auto body = withSyntaxStack(() => printer.render(id));
        return "open QSym.Readable in\nnoncomputable def " ~ name ~ " (γ : Binding.Globals) : Binding.Expr [] " ~
            b.leanType(b.type(term)) ~ " :=\n  " ~ body ~ "\n";
    } catch (Exception _) {
        // Oversized expressions still use the inferred endpoint.
        return null;
    }
}

/// A closed scalar subterm with the same variables as the endpoint.
package string readableScalar(Arena arena, uint id) {
    return Printer(arena,null).scalar(id);
}

private struct Printer {
    Arena a;
    Bindings b;
    bool readsGlobals;
    // Inlining a shared DAG can expand exponentially. Bound the work and
    // reject oversized endpoints explicitly.
    uint budget = 32768;
    uint depth;
    void enter() {
        enforce(budget && depth < 512, "readable Lean endpoint is too large");
        --budget;
        ++depth;
    }

    string region(uint id) {
        enter();
        scope(exit) --depth;
        return "(" ~ leanRegion(a,a.at(id),&scalar,&region) ~ ")";
    }

    string scalar(uint id) {
        enter();
        scope(exit) --depth;
        auto n = a.node(a.at(id));
        if (n.region) return "(Expr." ~ (n.op == Op.add ? "sum" : "product") ~
            suffix(n.sort) ~ " " ~ region(id) ~ ")";
        // The endpoint has no quotient by one.
        if (n.op == Op.numberLit && n.sort == Sort.rational && a.number(n).re.integral)
            return "(.rat (" ~ a.number(n).re.toString ~ "))";
        return leanConstructor(a,n,&scalar);
    }

    static string operand(string value) {
        return value.indexOf('/') >= 0 || value[0] == '-' ? "(" ~ value ~ ")" : value;
    }

    string literal(uint id) {
        auto n = a.node(a.at(id));
        switch (n.op) {
            case Op.realLit: return "real " ~ operand(to!string(n.value));
            case Op.boolLit: return n.value ? "bool true" : "bool false";
            case Op.builtin:
                if (n.value != Builtin.castQR) break;
                auto v = a.node(a.at(n.a));
                if (v.op == Op.builtin && v.value == Builtin.castZQ) {
                    v = a.node(a.at(v.a));
                    if (v.op == Op.builtin && v.value == Builtin.castNZ) v = a.node(a.at(v.a));
                }
                if (v.op == Op.numberLit) {
                    auto name = v.sort == Sort.natural ? "natR" : v.sort == Sort.integer ? "intR" : "fracR";
                    return name ~ " " ~ operand(a.number(v).re.toString);
                }
                break;
            case Op.numberLit:
                auto q = operand(a.number(n).re.toString);
                switch (n.sort) {
                    case Sort.natural: return "nat " ~ q;
                    case Sort.integer: return "int " ~ q;
                    case Sort.rational: return "rat " ~ q;
                    case Sort.real_: return "ratR " ~ q;
                    default: break;
                }
                break;
            default: break;
        }
        return "scalar " ~ scalar(id);
    }

    // The ordinary notation is best for small terms. If inlining the
    // proof DAG exhausts the printing budget, share common subexpressions
    // with typed lets. Each binder starts a fresh block, so a shared open
    // expression can never refer to a variable in a sibling scope.
    private struct Block {
        uint[uint] uses;
        string[uint] names;
        string[] declarations;
        uint indent;
    }
    private Block block;
    private string[] context;
    private uint serial;
    private bool sharing;

    string render(uint id) {
        // Share a large finite mixture before it expands into a page of
        // duplicated outcomes. The hard limit still applies after sharing.
        auto op = b.node(b.at(id)).op;
        if (op == BoundOp.distributionAdd || op == BoundOp.distributionScale)
            budget = 1024;
        try return expression(id);
        catch (Exception e) {
            if (budget) throw e;
        }
        budget = 32768;
        sharing = true;
        return scopedBody(id,2);
    }

    private void count(uint id, uint level) {
        enforce(level < 512 && block.uses.length <= budget, "readable Lean endpoint is too large");
        if (++block.uses[id] > 1) return;
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.lambda || n.op == BoundOp.set || n.op == BoundOp.fixed) return;
        foreach (child; [n.a,n.b,n.c])
            if (child != uint.max) count(child,level+1);
    }

    private string scopedBody(uint id, uint indent) {
        auto outer = block;
        block = Block.init;
        block.indent = indent;
        scope(exit) block = outer;
        count(id,0);
        auto value = expression(id,0,cast(uint)context.length,indent);
        if (!block.declarations.length) return value;
        auto separator = "\n" ~ " ".replicate(indent);
        return block.declarations.join(separator) ~ separator ~ value;
    }

    string expression(uint id, int precedence = 0, uint scopeDepth = 0, uint indent = 2) {
        if (sharing && block.uses.get(id,0)>1) {
            if (auto name = id in block.names) return *name;
            auto t = b.at(id);
            if (b.node(t).a != uint.max) {
                // An intervening application can indent a lambda farther
                // than its binder depth suggests. Every continuation of a
                // shared RHS must be inside the let's actual layout block.
                auto value = inlineTerm(id,0,scopeDepth,block.indent+2);
                auto name = text("part",++serial);
                auto type = "Binding.Expr [" ~ context.join(", ") ~ "] " ~ b.leanType(b.type(t));
                block.declarations ~= "let " ~ name ~ " : " ~ type ~ " := " ~ value;
                block.names[id] = name;
                return name;
            }
        }
        return inlineTerm(id,precedence,scopeDepth,indent);
    }

    private string inlineTerm(uint id, int precedence, uint scopeDepth, uint indent) {
        enter();
        scope(exit) --depth;
        auto t = b.at(id), n = b.node(t);
        string ty() { return b.leanType(b.type(t)); }
        auto domain() { return b.typePool.view(b.type(t)).fields[0]; }
        string child(uint i, int p = 1025) { return expression(i,p,scopeDepth,indent+2); }
        string wrap(string s, int p = 1024) { return precedence > p ? "(" ~ s ~ ")" : s; }
        string split(string left, string right) {
            if (left.length + right.length + indent < 94) return left ~ " " ~ right;
            return left ~ "\n" ~ " ".replicate(indent+2) ~ right;
        }
        string call(string f) {
            auto x = child(n.a);
            if (n.b != uint.max) x = split(x,child(n.b));
            if (n.c != uint.max) x = split(x,child(n.c));
            return wrap(f ~ " " ~ x);
        }
        string varName(uint i) { return i ? text("x",i) : "x"; }
        string lambda(string type, string binder = "lam") {
            if (sharing) {
                auto outer = context;
                context = type ~ context;
                scope(exit) context = outer;
                auto body = scopedBody(n.a,indent+2);
                return binder ~ " " ~ type ~ " fun " ~ varName(scopeDepth) ~ " =>\n" ~
                    " ".replicate(indent+2) ~ body;
            }
            auto body = expression(n.a,0,scopeDepth+1,indent+2);
            return split(binder ~ " " ~ type ~ " fun " ~ varName(scopeDepth) ~ " =>",body);
        }
        switch (n.op) {
            case BoundOp.scalar: return wrap(literal(n.data));
            case BoundOp.unit: return "unit";
            case BoundOp.vectorNil: return wrap("nilV " ~ b.leanType(domain()));
            case BoundOp.vectorCons:
                uint[] fields;
                auto cursor = n;
                while (cursor.op == BoundOp.vectorCons) {
                    fields ~= cursor.a;
                    cursor = b.node(b.at(cursor.b));
                }
                if (cursor.op != BoundOp.vectorNil) return call("consV");
                string[] items;
                foreach (i; fields) items ~= child(i,0);
                return wrap("vector " ~ b.leanType(domain()) ~ " [" ~ items.join(", ") ~ "]");
            case BoundOp.pair: return call("pair");
            case BoundOp.first: return call("first");
            case BoundOp.rest: return call("rest");
            case BoundOp.get: return call("getV");
            case BoundOp.guard: return call("guardV");
            case BoundOp.defined: return call("definedV");
            case BoundOp.distributionDirac: return call("δ");
            case BoundOp.distributionScale:
                auto w = b.node(b.at(n.a));
                if (w.op == BoundOp.scalar) {
                    auto coeff = a.node(a.at(w.data));
                    if (coeff.op == Op.numberLit && coeff.sort == Sort.real_)
                        return wrap(operand(a.number(coeff).re.toString) ~ " •ᴰ " ~ child(n.b,70),70);
                }
                return call("scaleD");
            case BoundOp.distributionAdd: return wrap(split(child(n.a,65) ~ " +ᴰ",child(n.b,66)),65);
            case BoundOp.distributionZero: return wrap("zeroD " ~ b.leanType(domain()));
            case BoundOp.distributionLebesgue: return "lebesgueD";
            case BoundOp.distributionWeight: return call("weightD");
            case BoundOp.distributionMass: return call("massD");
            case BoundOp.distributionBind:
                return call(domain() == b.scalarType(Sort.real_) ? "bindRealD" : "bindD");
            case BoundOp.distributionIntegral:
                return call(domain() == b.scalarType(Sort.real_) ? "integralRealD" : "integralD");
            case BoundOp.distributionRange: return call("rangeD");
            case BoundOp.distributionSum:
                auto index = b.typePool.view(b.type(b.at(n.a))).fields[0];
                return call(index == b.scalarType(Sort.natural) ? "sumNatD" : "sumIntD");
            case BoundOp.distributionPathDown:
                return call(b.typePool.view(b.type(b.at(n.b))).kind == TypeKind.vector ?
                    "pathVectorDownD" : "pathDownD");
            case BoundOp.distributionPathUp: return call("pathUpD");
            case BoundOp.distributionKernel: return call("kernelD");
            case BoundOp.distributionFixed: return call("fixedD");
            case BoundOp.lambda: return wrap(lambda(b.leanType(domain())),0);
            case BoundOp.variable:
                enforce(n.data < scopeDepth,"invalid bound variable in readable Lean output");
                auto v = varName(scopeDepth-1-n.data);
                foreach (i; 0 .. n.data) v = "(.there " ~ v ~ ")";
                return wrap("useVar " ~ v);
            case BoundOp.apply: return call("app");
            case BoundOp.conditional: return call("choose");
            case BoundOp.polylog: return call("QSym.Readable.polylog");
            case BoundOp.chooseN: return call("chooseN");
            case BoundOp.popcount: return call("popcount");
            case BoundOp.sequence: return call("Binding.Expr.seq");
            case BoundOp.bottom: return wrap("Binding.Expr.constant (a := " ~ ty() ~ ") none");
            case BoundOp.global:
                readsGlobals = true;
                return wrap(text("Binding.Expr.constant (a := ",ty(),") (some (γ ",ty()," ",n.data,"))"));
            case BoundOp.typeValue:
                return wrap("Binding.Expr.constant (a := .type) (some " ~ b.leanType(b.typeDenoted(t)) ~ ")");
            case BoundOp.set: return wrap(lambda(b.leanType(domain()),"setOfVars"),0);
            case BoundOp.primitive:
                auto op = a.view(a.at(n.data));
                string sum() { return wrap(split(child(n.a,65) ~ " +",child(n.b,66)),65); }
                string product() { return wrap(split(child(n.a,70) ~ " *",child(n.b,71)),70); }
                switch (op.op) {
                    case Op.builtin:
                        switch (cast(Builtin)op.value) {
                            case Builtin.castQR:
                                bool isCast(uint i, Builtin f) {
                                    auto v = b.node(b.at(i));
                                    if (v.op != BoundOp.primitive) return false;
                                    auto p = a.view(a.at(v.data));
                                    return p.op == Op.builtin && p.value == f;
                                }
                                if (isCast(n.a,Builtin.castZQ)) {
                                    auto z = b.node(b.at(n.a));
                                    if (isCast(z.a,Builtin.castNZ)) return wrap("castNR " ~ child(b.node(b.at(z.a)).a));
                                    return wrap("castZR " ~ child(z.a));
                                }
                                return call("castQR");
                            case Builtin.castNZ: return call("castNZ");
                            case Builtin.castZQ: return call("castZQ");
                            case Builtin.expR: return call("expR");
                            case Builtin.addN, Builtin.addZ, Builtin.addQ: return sum();
                            case Builtin.mulN, Builtin.mulZ, Builtin.mulQ: return product();
                            default: return call(builtinInfo(cast(Builtin)op.value).code);
                        }
                    case Op.add: if (op.sort == Sort.real_) return sum(); break;
                    case Op.mul: if (op.sort == Sort.real_) return product(); break;
                    case Op.pow:
                        if (op.sort == Sort.real_) return wrap(text("powR ",child(n.a)," ",op.value));
                        break;
                    case Op.mask:
                        if (op.sort == Sort.natural) return call("maskN");
                        if (op.sort == Sort.real_) return call("maskR");
                        break;
                    case Op.inv: if (op.sort == Sort.real_) return call("invR"); break;
                    case Op.le: return call("leR");
                    case Op.lt: return call("ltR");
                    case Op.not_: return call("negated");
                    case Op.and_: return call("both");
                    case Op.or_: return call("either");
                    default: break;
                }
                goto default;
            case BoundOp.fixed: return wrap("unary " ~ ty() ~ " (" ~ lambda(ty()) ~ ") Recursion.fixedValue");
            default:
                auto args = child(n.a);
                if (n.b != uint.max) args = split(args,child(n.b));
                return wrap((n.b == uint.max ? "unary " : "binary ") ~ ty() ~ " " ~ args ~ " " ~ b.valueOperation(n));
        }
    }
}
