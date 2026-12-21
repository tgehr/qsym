module qsym.multicell;

import qsym.binding : BoundOp;
import qsym.cellkernel : Cell, Extract, describeCell;
import qsym.rowexit : Factor;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Builtin, Number, Rational, Sort, Term;
import qsym.randomwalkchecked : Walk;
import qsym.report : Report, ProductProof;
import qsym.rowproduct : lengthNames;
import qsym.rowkernel : Coordinate, Fraction;
import qsym.prefixloop : PrefixLoop;
import qsym.register : Register;
import std.conv : text;
import std.array : join, split;
import std.string : replace;

@safe:

private enum ip = "Distribution.IndependentProduct.";

// The compiler packs a heterogeneous prefix as pairs and a homogeneous
// suffix as a vector. Record the split, including singleton suffixes, so
// a read must use exactly the same projection as the matching write.
private struct Layout {
    uint pairs;
    uint[] fields;

    bool unpack(Walk w, uint id) {
        while (w.node(id).op == BoundOp.pair && fields.length < 64) {
            ++pairs;
            fields ~= w.node(id).a;
            id = w.node(id).b;
        }
        while (w.node(id).op == BoundOp.vectorCons && fields.length < 64) {
            fields ~= w.node(id).a;
            id = w.node(id).b;
        }
        return pairs < fields.length && w.node(id).op == BoundOp.vectorNil;
    }

    bool reads(Walk w, uint id, uint depth, size_t field) const {
        if (field < pairs) id = w.inside(id,BoundOp.first);
        else {
            uint offset;
            auto get = w.node(id);
            if (get.op != BoundOp.get || !w.natural(get.b,offset) || offset != field-pairs) return false;
            id = get.a;
        }
        foreach (_; 0 .. (field < pairs ? field : pairs)) id = w.inside(id,BoundOp.rest);
        return w.variable(id,depth);
    }

    string pack(string[] entries) const {
        auto suffix = "![" ~ entries[pairs..$].join(", ") ~ "]";
        return pairs ? "(" ~ entries[0..pairs].join(", ") ~ ", " ~ suffix ~ ")" : suffix;
    }
}

private struct Component {
    Register reg;
    PrefixLoop row;
    bool buffer;
    uint factor = uint.max;
    string projection;
}

// Binder depth is counted at the point the source is evaluated, before
// adding the local value (and possibly a checked-outcome marker).
private struct Input {
    uint source, depth, binders;
    uint field = uint.max;
    string type, display, literal, mass, score, moment, mean, value;
    Cell* cell;
    uint image = uint.max, offset;
    uint alternative = uint.max, leftWeight, rightWeight;
}

// Resolve the recursive transition first. No distribution recognizer
// participates in mapping state slots to deterministic or sampled values.
private struct Slices {
    Walk w;
    alias w this;
    Layout layout;
    Component[] slots;
    Input[] inputs;
    Term count, index;
    uint exitId;

    bool address(uint id, uint depth) {
        auto check = node(id);
        if (!builtin(id,Builtin.ltN)) return false;
        foreach (j,ref field; slots)
            if (field.buffer && layout.reads(w,inside(check.b,BoundOp.first),depth,j) &&
                field.row.position(check.a,depth)) return true;
        return false;
    }

    bool advance(uint id, uint depth) {
        auto call = node(id);
        Layout next;
        if (call.op != BoundOp.apply || !variable(call.a,depth+1) || !next.unpack(w,call.b) ||
            next.pairs != layout.pairs || next.fields.length != slots.length) return false;
        auto counter = node(next.fields[0]);
        if (!builtin(next.fields[0],Builtin.addZ) || !layout.reads(w,counter.a,depth,0) ||
            !PrefixLoop(w).literal(counter.b,1)) return false;
        foreach (j,ref field; slots) {
            if (!j) continue;
            auto update = next.fields[j];
            if (!field.buffer) {
                if (!field.reg.solve(w,update,(uint x) => layout.reads(w,x,depth,j))) return false;
                continue;
            }
            PrefixLoop.Stored stored;
            if (!field.row.writeAt(update,depth,stored,
                (uint x,uint d) => layout.reads(w,x,d,j))) return false;
            foreach (k,ref input; inputs) {
                if (!input.binders || stored.value == absent) continue;
                auto offset = 1+depth-input.depth-input.binders;
                if (!b.depends(b.at(stored.value),offset)) continue;
                if (!variable(stored.value,offset)) {
                    if (input.binders != 1) return false;
                    input.image = stored.value;
                    input.offset = offset;
                }
                // Reusing a draw for two rows creates a joint cell, not
                // two independent factors. Never count its mass twice.
                if (input.field != absent) return false;
                input.field = cast(uint)j;
                field.factor = cast(uint)k;
                break;
            }
            if (field.factor == absent) {
                if (stored.value == absent) {
                    Sort kind;
                    if (!b.typePool.scalarSort(b.type(b.at(field.row.initialValue)),kind)) return false;
                    auto point = kind == Sort.boolean ? a.boolean(stored.unit) :
                        a.number(Number(stored.unit ? 1 : 0),kind);
                    stored.value = b.scalar(b.empty(),point).id;
                }
                field.factor = cast(uint)inputs.length;
                inputs ~= Input(stored.value,depth,0,cast(uint)j);
            }
        }
        foreach (ref input; inputs) if (input.field == absent) return false;
        return true;
    }

    bool read(uint root) {
        auto app = node(root);
        if (app.op != BoundOp.apply) return false;
        auto body = node(inside(inside(inside(app.a,BoundOp.distributionKernel),BoundOp.lambda),BoundOp.lambda));
        if (body.op != BoundOp.conditional || !builtin(body.a,Builtin.ltZ) ||
            !layout.unpack(w,app.b) || layout.fields.length < 3 || !layout.pairs ||
            !layout.reads(w,node(body.a).a,0,0) || !PrefixLoop(w).literal(layout.fields[0],0)) return false;
        auto hi = node(node(body.a).b);
        if (hi.op != BoundOp.scalar) return false;
        auto end = a.at(hi.data);
        exitId = success(body.c);
        if (exitId == absent) return false;
        slots.length = layout.fields.length;
        uint rows;
        foreach (j,seed; layout.fields) {
            if (!j) continue;
            auto f = &slots[j];
            if (f.reg.initial(w,seed)) continue;
            f.row = PrefixLoop(w);
            if (!f.row.initializer(seed)) return false;
            f.buffer = true;
            if (rows++ && count != f.row.count) return false;
            count = f.row.count;
        }
        if (!rows || (a.castTo(count,Sort.integer) != end &&
            !(a.isNumber(count) && a.isNumber(end) && a.number(count) == a.number(end)))) return false;

        uint budget = 512;
        return transition(body.b,0,rows,budget,0);
    }

    // Lowering an atomic choice can distribute its continuation over
    // the summands. Zip matching continuations only if a single stored
    // value differs. Coupled branches cannot pass this check.
    bool alternatives(uint lhs, uint rhs, uint depth, uint rows, ref uint budget, uint nesting) {
        Rational l,r;
        if (nesting >= 12 || !scaleWeight(lhs,l) || !scaleWeight(rhs,r) ||
            l < Rational(0) || r < Rational(0) || l+r != Rational(1)) return false;
        auto pos = inputs.length;
        auto right = this;
        right.slots = slots.dup;
        right.inputs = inputs.dup;
        if (!transition(node(lhs).b,depth,rows,budget,nesting+1) ||
            !right.transition(node(rhs).b,depth,rows,budget,nesting+1) ||
            inputs.length != right.inputs.length) return false;
        foreach (j,ref f; slots) if (f.reg != right.slots[j].reg) return false;
        auto changed = inputs.length;
        foreach (k,ref x; inputs) {
            auto y = right.inputs[k];
            if (x == y) continue;
            if (k < pos || x.binders || y.binders || x.field != y.field ||
                x.depth != y.depth || x.alternative != absent || y.alternative != absent ||
                changed < inputs.length) return false;
            x.alternative = y.source;
            x.leftWeight = node(lhs).a;
            x.rightWeight = node(rhs).a;
            changed = k;
        }
        if (changed == inputs.length) return false;
        // Restore the original integration order.
        auto choice = inputs[changed];
        for (auto k = changed; k > pos; --k) inputs[k] = inputs[k-1];
        inputs[pos] = choice;
        foreach (k,ref x; inputs) slots[x.field].factor = cast(uint)k;
        return true;
    }

    bool transition(uint cursor, uint depth, uint rows, ref uint budget, uint nesting) {
        while (budget) {
            --budget;
            auto t = node(cursor);
            if (t.op == BoundOp.apply) return advance(cursor,depth);
            if (t.op == BoundOp.distributionAdd)
                return alternatives(t.a,t.b,depth,rows,budget,nesting);
            if (t.op == BoundOp.conditional && failure(t.c) && address(t.a,depth)) {
                cursor = t.b;
                continue;
            }
            if (t.op != BoundOp.distributionBind || inputs.length >= rows) return false;
            uint source, next;
            if (checkedBind(cursor,source,next)) {
                inputs ~= Input(source,depth,2);
                cursor = next;
                depth += 2;
            } else {
                inputs ~= Input(t.a,depth,1);
                cursor = inside(t.b,BoundOp.lambda);
                ++depth;
            }
        }
        return false;
    }

    // No access to an earlier draw or row content is authorized here.
    // The coordinate solver accepts only closed parameters and local
    // deterministic lets in addition to these indexed projections.
    Term project(uint id, uint depth) {
        if (layout.reads(w,id,depth,0)) return a.castTo(index,Sort.integer);
        foreach (j,ref f; slots) {
            if (!j) continue;
            if (f.buffer) {
                if (f.row.position(id,depth)) return index;
                if (layout.reads(w,inside(id,BoundOp.first),depth,j)) return count;
            } else {
                auto t = f.reg.project(w,id,index,(uint x) => layout.reads(w,x,depth,j));
                if (t != Term.init) return t;
            }
        }
        return Term.init;
    }

    // An observation of one projected source. Reuse the same scalar
    // domain and mass checks as a functional row constructor.
    bool observe(ref Input draw, string i, string n, string N) {
        if (!draw.binders || draw.image != absent) return false;
        auto c = Coordinate(w,count);
        if (a.isNumber(count)) c.bound = a.number(count).re;
        c.index = index;
        c.project = (uint id,uint depth) => project(id,draw.depth + depth);
        auto source = draw.source;
        uint inner,identity;
        if (checkedBind(source,inner,identity) && variable(success(identity),0)) source = inner;
        Term[] locals;
        if (!c.resolve(source,locals)) return false;
        Fraction p, lo, hi, height;
        string show(Fraction x) { return x.render(i,n,false,c.radix); }
        string expr(Fraction x) { return x.render("(i : ℝ)","((" ~ N ~ " : ℕ) : ℝ)",true,c.radix); }
        auto item = "[@axis@[" ~ i ~ "]]";
        if (draw.binders == 2 && c.bit(source,locals,p)) {
            auto yes = show(p), no = "(1-" ~ yes ~ ")";
            if (p.top.constant && p.bottom.constant) {
                auto value = p.top.base/p.bottom.base;
                yes = value.toString;
                no = (Rational(1)-value).toString;
            }
            draw.type = "Bool";
            draw.display = "(" ~ no ~ "·δ(0)" ~ item ~ "+" ~ yes ~ "·δ(1)" ~ item ~ ")";
            auto P = expr(p);
            draw.literal = "some (" ~ ip ~ "two (1-(" ~ P ~ ")) (" ~ P ~ ") false true)";
            draw.mass = ip ~ "bit_mass _";
            draw.moment = ip ~ "bit_moment _";
            draw.score = "(fun v : Bool => if v then 1 else 0)";
            draw.mean = P;
            draw.value = yes;
            return true;
        }
        if (draw.binders == 1 && c.intervalFactor(source,locals,lo,hi,height)) {
            auto label = "@axis@[" ~ i ~ "]";
            auto density = show(height);
            if (density.length > 1 && density[0] == '(' && density[$-1] == ')' &&
                height.top.constant && height.bottom.constant) density = density[1..$-1];
            draw.display = "[" ~ show(lo) ~ "≤" ~ label ~ "∧" ~ label ~ "≤" ~ show(hi) ~ "]·" ~
                (density=="1" ? "" : "(" ~ density ~ ")·") ~ "λ" ~ item;
            draw.type = "ℝ";
            draw.literal = "Distribution.Convolution.law (Distribution.Uniform.pdf (" ~ expr(lo) ~ ") (" ~ expr(hi) ~ "))";
            draw.mass = "Distribution.Uniform.mass_one (by first | positivity | linarith)";
            draw.score = "(fun v : ℝ => v)";
            draw.moment = ip ~ "uniform_moment _ _ (by first | positivity | linarith)";
            draw.mean = "((" ~ expr(lo) ~ ")+(" ~ expr(hi) ~ "))/2";
            Fraction sum;
            if (lo.top.zero) sum=hi;
            else if (!lo.plus(hi,sum)) {
                draw.value = "(" ~ show(lo) ~ "+" ~ show(hi) ~ ")/2";
                return true;
            }
            sum.bottom = sum.bottom.scale(Rational(2));
            draw.value = sum.top.constant && sum.bottom.constant ? (sum.top.base/sum.bottom.base).toString : show(sum);
            return true;
        }
        return false;
    }

    // Project a whole kernel, including its inner binders. This route
    // is independent of the sampler, the element type, and the number
    // of local draws. The ordinary cell observer supplies a unit proof.
    bool kernel(ref Input draw, size_t k, string i, string n, string axis, ref FunctionSyntax syntax) {
        import qsym.binding : BoundTerm;
        if (b.dependent || b.telescope) return false;
        Factor f;
        f.fill.loop = slots[draw.field].row;
        f.n = n;
        f.N = N;
        auto c = new Cell;
        c.slot = cast(uint)syntax.scalar.variables.length;
        auto e = Extract(f.fill.loop,index);
        e.state = (uint id,uint d) => project(id,d+draw.depth);
        auto source = e.project(draw.source,b.empty(),draw.binders ? 0 : 1);
        if (source == BoundTerm.init) return false;
        if (draw.binders == 2) {
            if (!e.successes(draw.source)) return false;
            c.marked = source;
        } else {
            auto ctx = b.empty();
            if (draw.binders) ctx = b.push(ctx,b.typePool.view(b.type(source)).fields[0]);
            else if (!b.totalCell(source)) return false;
            auto value = draw.binders ? b.variable(ctx,0) : source;
            if (draw.image != absent) {
                value = e.project(draw.image,ctx,draw.offset);
                if (value == BoundTerm.init || !b.totalCell(value)) return false;
            }
            BoundTerm successPoint(BoundTerm v) {
                auto point = b.distribution(ctx,BoundOp.distributionDirac,[v]);
                return b.distribution(ctx,BoundOp.distributionDirac,[point]);
            }
            auto marked = successPoint(value);
            if (draw.alternative != absent) {
                auto other = e.project(draw.alternative,ctx,1);
                if (other == BoundTerm.init || !b.totalCell(other)) return false;
                BoundTerm scale(uint weight, BoundTerm d) {
                    auto c = b.scalar(ctx,a.at(node(weight).data));
                    return b.distribution(ctx,BoundOp.distributionScale,[c,d]);
                }
                marked = b.distribution(ctx,BoundOp.distributionAdd,
                    [scale(draw.leftWeight,marked),scale(draw.rightWeight,successPoint(other))]);
            }
            c.marked = draw.binders ? b.distribution(b.empty(),BoundOp.distributionBind,[source,b.lambda(marked)]) : marked;
        }
        if (!describeCell(f,syntax,i,axis,k,c,e) || !f.mass.length) return false;
        draw.cell = c;
        import qsym.collected : scalarCarrier;
        draw.type = scalarCarrier(b.typePool.view(b.type(b.at(f.fill.loop.initialValue))).kind);
        if (!draw.type.length) draw.type = c.carrier;
        draw.literal = c.name ~ ".live " ~ c.environment("i");
        draw.mass = c.name ~ ".unit " ~ c.environment("@j@");
        auto shown = f.display[c.prefix.length..$-1];
        draw.display = "(" ~ shown ~ ")";
        if (f.shown.length) {
            draw.score = c.score;
            draw.mean = c.name ~ ".mean " ~ c.environment("i");
            draw.moment = c.name ~ ".moment " ~ c.environment("i.val");
            draw.value = f.shown[1..$-text(" for ",i," in 0..",n,"]").length];
        }
        return true;
    }

    // Projections of the nested ordered product, in draw order.
    string pick(size_t j) {
        string path = "z";
        foreach (_; 0..j) path ~= ".2";
        return "(fun z => " ~ path ~ (j+1 < inputs.length ? ".1" : "") ~ ")";
    }

    string state() {
        string[] values = ["(xs.length : ℤ)"];
        foreach (j,ref f; slots) if (j)
            values ~= f.buffer ? ip ~ "cellPrefix bound _ (xs.map " ~ pick(f.factor) ~ ")" :
                f.reg.render("xs.length",true);
        return layout.pack(values);
    }

    // Reconstruct the actual checked exit, including existential sizes
    // and homogeneous tuple suffixes. Factor order is independent of
    // both the order of the state and the order of the return values.
    uint[] order;
    string N;
    bool image(uint id, string path, out string ty, out string expression, uint fuel = 64) {
        if (!fuel || id == absent) return false;
        foreach (j,ref field; slots) if (field.buffer && layout.reads(w,id,0,j)) {
            auto k = field.factor;
            if (field.projection.length) return false;
            field.projection = path;
            order ~= k;
            ty = "(" ~ ip ~ "PointRow " ~ inputs[k].type ~ ")";
            expression = ip ~ "cellRow (xs.map " ~ pick(k) ~ ")";
            return true;
        }
        auto t = node(id);
        if (t.op == BoundOp.pair) {
            string l,r,x,y;
            if (naturalTerm(t.a) && a.at(node(t.a).data) == count) {
                l = "ℕ";
                x = N;
            } else if (!image(t.a,path ~ ".1",l,x,fuel-1)) return false;
            if (!image(t.b,path ~ ".2",r,y,fuel-1)) return false;
            ty = "(" ~ l ~ " × " ~ r ~ ")";
            expression = "(" ~ x ~ ", " ~ y ~ ")";
            return true;
        }
        if (t.op != BoundOp.vectorCons) return false;
        string[] values;
        string item;
        while (t.op == BoundOp.vectorCons && values.length < 64) {
            string elem,value;
            if (!image(t.a,text("(",path," ",values.length,")"),elem,value,fuel-1) ||
                (item.length && elem != item)) return false;
            item = elem;
            values ~= value;
            t = node(t.b);
        }
        if (t.op != BoundOp.vectorNil) return false;
        ty = text("(Fin ",values.length," → ",item,")");
        expression = "![" ~ values.join(", ") ~ "]";
        return true;
    }

    string product(string name, string[] terms) {
        string result = terms[$-1];
        foreach_reverse (x; terms[0..$-1]) result = ip ~ name ~ " (" ~ x ~ ") (" ~ result ~ ")";
        return result;
    }

    string moment(size_t k) {
        string proof = k+1 == inputs.length ? inputs[k].moment : inputs[$-1].mass;
        foreach_reverse (j,ref f; inputs[0..$-1]) {
            auto law = j == k ? "ordered_pair_left" : j < k ? "ordered_pair_right" : "ordered_pair_mass";
            proof = ip ~ law ~ " (" ~ (j == k ? f.moment : f.mass) ~ ") (" ~ proof ~ ")";
        }
        return proof.replace("@j@","i.val");
    }

    Report report(string axis, bool normalize, ref FunctionSyntax syntax, ref Term[] parameters) {
        import qsym.collected : Collected;
        import std.algorithm : canFind;
        string n;
        if (!lengthNames(a,count,syntax,parameters,n,N)) return Report.init;
        string i = "i";
        auto names = axis.split(",");
        bool taken() {
            foreach (v; syntax.scalar.variables) if (v.name == i) return true;
            return names.canFind(i);
        }
        while (taken()) i ~= "_";
        string[] types, draws, units;
        auto proof = new ProductProof;
        string prelude;
        foreach (k,ref input; inputs) {
            if (!observe(input,i,n,N)) {
                if (!kernel(input,k,i,n,axis,syntax)) return Report.init;
                proof.cells ~= input.cell;
                auto name = input.cell.name;
                prelude ~= "unfold " ~ name ~ ".live " ~ name ~ ".draw " ~ name ~ ".Kernel.answer\n  ";
            }
            types ~= input.type;
            draws ~= input.literal;
            units ~= input.mass.replace("@j@","j");
        }
        string ty, pack;
        if (!image(exitId,"t",ty,pack) || !order.length || order.length != names.length) return Report.init;
        auto list = "List (" ~ types.join(" × ") ~ ")";
        auto literal = ip ~ "cellImage " ~ N ~ " (fun i : ℕ => " ~ product("orderedPair",draws) ~
            ") (fun xs : " ~ list ~ " => " ~ pack ~ ")";
        auto unit = "(fun j hj => " ~ product("ordered_pair_mass",units) ~ ")";
        proof.mass = ip ~ "cell_image_mass _ _ _ " ~ unit;
        proof.erase = ip ~ "cell_image_erase _ _ _";
        string[] density = new string[inputs.length];
        string[] averages, values, claims, proofs, results, holes;
        foreach (idx,k; order) {
            auto f = inputs[k];
            density[k] = f.display.replace("@axis@",names[idx]);
            if (f.cell !is null) f.cell.axis = names[idx] ~ "[" ~ i ~ "]";
            if (!f.score.length) continue;
            results ~= "[" ~ f.value ~ " for " ~ i ~ " in 0.." ~ n ~ "]";
            averages ~= "(Fin " ~ N ~ " → ℝ)";
            values ~= "(fun i : Fin " ~ N ~ " => (fun i : ℕ => " ~ f.mean ~ ") i.val)";
            auto ave = "average ξ";
            foreach (_; 0..idx) ave = "(" ~ ave ~ ").2";
            if (idx+1 < order.length) ave = "(" ~ ave ~ ").1";
            claims ~= text("(∀ i : Fin ",N,", ",normalize?"Distribution.ConditionalMean ":"Distribution.RawIntegral ",
                "(Distribution.bindValue @run@ (some some)) (fun t => ",ip,"pointAt ",f.score," i.val ",
                slots[f.field].projection,") (",ave," i))");
            auto one = "intro i\n    ";
            if (normalize) one ~= "refine " ~ ip ~ "moment_mean (unitMass ξ) ?_\n    ";
            proofs ~= one ~ "unfold displayed average\n    refine " ~ ip ~ "cell_image_moment _ _ _ " ~ unit ~
                " i (" ~ moment(k) ~ ") ?_\n    intro xs x hx heq\n    exact " ~ ip ~ "mapped_lookup " ~ pick(k) ~ " " ~ f.score ~ " heq";
            holes ~= "?_";
        }
        // A discarded independent coordinate contributes unit mass.
        proof.jointPrefix = "∏(" ~ i ~ "<" ~ n ~ "). (";
        foreach (k,d; density) if (d.length) {
            auto c = inputs[k].cell;
            if (c !is null) {
                c.part = proof.factors.length;
                c.prefix = "(";
            }
            proof.factors ~= d;
        }
        auto displayed = proof.jointPrefix ~ proof.factors.join("·") ~ ")";
        auto law = Collected(displayed,ty,literal,"1",null,null,"0","1");

        if (results.length == order.length) {
            law.mean = results.length == 1 ? results[0] : "(" ~ results.join(",") ~ ")";
            proof.averageType = averages.join(" × ");
            proof.average = values.length == 1 ? values[0] : "(" ~ values.join(", ") ~ ")";
            proof.claim = claims.join(" ∧\n    ");
            proof.proof = proofs.length == 1 ? proofs[0].replace("\n    ","\n  ") :
                "refine ⟨" ~ holes.join(", ") ~ "⟩\n  · " ~ proofs.join("\n  · ");
        }
        auto tactic = prelude ~ "qsym_multi_cell " ~ N ~ " (fun (bound : ℕ) (xs : " ~ list ~ ") => " ~ state() ~ ")";
        auto result = Report(law,normalize?"Normalized":"TotalEq",tactic,null,true);
        result.composition = proof;
        result.symbolicLaw = true;
        result.meanFromLaw = law.mean.length != 0;
        return result;
    }
}

package Report slicedProduct(Walk w, FunctionResult r, string axis, bool normalize,
                             ref FunctionSyntax syntax, ref Term[] lengths) {
    auto loop = Slices(w);
    if (!loop.read(r.reduction.output.id) || !loop.inputs.length) return Report.init;
    // A single writer with at most one register has the shorter
    // PrefixLoop proof. Keep it for that overlapping fragment.
    if (loop.inputs.length == 1 && loop.slots.length <= 3) return Report.init;
    auto slot = cast(uint)syntax.scalar.variables.length;
    if (w.b.freshScalarIndex(r.reduction.output.id) > slot) return Report.init;
    loop.index = w.a.variable(Sort.natural,slot);
    return loop.report(axis,normalize,syntax,lengths);
}
