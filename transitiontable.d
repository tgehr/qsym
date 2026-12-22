module qsym.transitiontable;

import qsym.binding : BoundOp, BoundTerm;
import qsym.collected : outcomeType, Points;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Number, Op, Rational, Sort;
import qsym.orbit : Reader;
import qsym.product : ProductPrinter;
import qsym.report : Report;
import qsym.types : TypeId;
import qsym.uniformreport : Interval, interval;
import std.conv : text;
import std.string : join;

@safe:

// A row is either deterministic or a split of a known uniform. Both
// successors have to be checked, even if one has probability zero.
private struct Row {
    size_t lower, upper;
    Interval range;
    Rational cut;
    bool split, strict;
    uint maps;
}

private struct Stage {
    BoundTerm[] states;
    string[] labels;
    string carrier;
    Row[] rows;
    Rational[][] probabilities;

    string score(size_t i, string[] atoms) {
        string[] values;
        foreach (j,p; probabilities[i]) if (!p.zero) {
            auto factor = p.one ? "" : "(" ~ p.toString ~ ") * ";
            values ~= factor ~ "f (" ~ atoms[j] ~ ")";
        }
        return "(" ~ values.join(" + ") ~ ")";
    }

    string table(string[] atoms) {
        string[] entries;
        foreach (i,s; labels) entries ~= "(" ~ s ~ ", " ~ score(i,atoms) ~ ")";
        return "([" ~ entries.join(", ") ~ "] : List (" ~ carrier ~ " × ℝ))";
    }
}

/// Evaluate local kernels only at reachable inputs. Propagating tests
/// backwards then shares all continuations that reach the same state,
/// without expanding a tree of paths or commuting dependent integrals.
package Report transitionTable(Arena a, FunctionResult result, bool normalize) {
    auto b = result.bindings;
    auto ty = outcomeType(result,false);
    if (ty == TypeId.init || !b.integrateContinuous()) return Report.init;
    auto carrier = ProductPrinter(a,b).carrier(ty);
    if (!carrier.length) return Report.init;
    bool realOutput = ty == b.scalarType(Sort.real_);
    auto read = Reader(a,b);
    auto root = result.reduction.output, n = b.node(root);
    if (n.op == BoundOp.distributionBind && read.node(n.a).op == BoundOp.distributionWeight) {
        import qsym.refreshtable : refreshTable;
        return refreshTable(a,result,normalize);
    }
    if (n.op != BoundOp.distributionBind || read.node(n.a).op != BoundOp.distributionBind ||
        !b.hasContinuous(n.a)) return Report.init;
    Stage[] stages;
    BoundTerm[] previous;
    uint budget = 128;
    Stage stage;
    stage.states = [BoundTerm.init];
    bool stochastic;

    while (true) {
        auto finalRow = n.op != BoundOp.distributionBind;
        auto source = finalRow ? root : b.at(n.a);
        if (!finalRow && (read.node(n.b).op != BoundOp.lambda ||
            b.typePool.view(b.type(source)).fields[0] == b.scalarType(Sort.real_))) return Report.init;
        if (stages.length > 24 || b.containsFixed(source.id)) return Report.init;
        foreach (i; 1 .. previous.length)
            if (b.depends(source,cast(uint)i)) return Report.init;
        Stage next;
        auto output = b.typePool.view(b.type(source)).fields[0];
        next.carrier = ProductPrinter(a,b).carrier(output);
        if (!next.carrier.length) return Report.init;

        BoundTerm[] maps;
        bool insert(BoundTerm value, out size_t pos) {
            foreach_reverse (k; maps) {
                auto reduced = b.normalize(b.apply(k,value),512,true);
                if (reduced.exhausted) return false;
                auto row = b.node(reduced.output);
                if (row.op != BoundOp.distributionDirac) return false;
                value = b.at(row.a);
            }
            foreach (i,s; next.states) if (s == value) { pos = i; return true; }
            string shown, label;
            Rational[] coordinates;
            if (!ProductPrinter(a,b).point(value.id,shown,label,coordinates) ||
                label.length > 256 || next.states.length >= 16) return false;
            pos = next.states.length;
            next.labels ~= label;
            next.states ~= value;
            return true;
        }

        bool point(uint id, out size_t pos) {
            auto n = read.node(id);
            if (n.op != BoundOp.distributionDirac) return false;
            auto v = b.at(n.a);
            if (b.context(v) != b.empty()) {
                if (b.depends(v,0)) return false;
                v = b.substitute(v,b.empty(),[b.bottom(b.empty(),b.scalarType(Sort.real_))]);
            }
            return insert(v,pos);
        }
        foreach (state; stage.states) {
            maps = null;
            if (!budget) return Report.init;
            --budget;
            auto d = source;
            if (previous.length) {
                previous[0] = state;
                auto applied = b.substitute(source,b.empty(),previous);
                auto row = b.normalize(applied,512,true);
                if (row.exhausted) return Report.init;
                d = row.output;
            }
            Row edge;
            auto q = b.node(d);
            if (q.op == BoundOp.distributionDirac) {
                if (!point(d.id,edge.lower)) return Report.init;
            } else {
                if (finalRow) return Report.init;
                // A comparison can be returned first as a Boolean and
                // consumed by an outer bind. Carry the whole continuation,
                // including any postprocessing of the selected value.
                for (;;) {
                    if (q.op != BoundOp.distributionBind || read.node(q.b).op != BoundOp.lambda ||
                        b.typePool.view(b.type(b.at(q.a))).fields[0] == b.scalarType(Sort.real_) &&
                        read.node(q.a).op != BoundOp.distributionWeight) return Report.init;
                    if (interval(a,b,q.a,edge.range)) break;
                    if (maps.length >= 8) return Report.init;
                    maps ~= b.at(q.b);
                    q = read.node(q.a);
                }
                edge.maps = cast(uint)maps.length;
                auto test = read.node(read.node(q.b).a);
                bool event = test.op == BoundOp.distributionDirac;
                if (!event && test.op != BoundOp.conditional) return Report.init;
                auto cond = read.node(test.a);
                if (cond.op != BoundOp.primitive) return Report.init;
                auto op = a.view(a.at(cond.data)).op;
                if (op != Op.lt && op != Op.le) return Report.init;
                Rational x,y,p,r;
                if (!read.linear(cond.a,x,p) || !read.linear(cond.b,y,r) || r == p) return Report.init;
                edge.cut = (y-x)/(p-r);
                if (edge.cut < edge.range.lo || edge.range.hi < edge.cut) return Report.init;
                edge.strict = (op == Op.lt) == (r < p);
                if (event) {
                    if (!insert(b.scalar(b.empty(),a.boolean(r < p)),edge.lower) ||
                        !insert(b.scalar(b.empty(),a.boolean(p < r)),edge.upper)) return Report.init;
                } else if (!point(r < p ? test.b : test.c,edge.lower) ||
                    !point(r < p ? test.c : test.b,edge.upper)) return Report.init;
                stochastic = edge.split = true;
            }
            stage.rows ~= edge;
        }
        stages ~= stage;
        stage = next;
        if (finalRow) break;
        previous = [stage.states[0]] ~ previous;
        root = b.at(read.node(n.b).a);
        n = b.node(root);
    }
    if (!stochastic || stages.length < 3) return Report.init;
    auto atoms = stage.labels;
    foreach (i; 0 .. atoms.length) {
        auto row = new Rational[atoms.length];
        row[i] = Rational(1);
        stage.probabilities ~= row;
    }
    stages ~= stage;
    foreach_reverse (i; 0 .. stages.length-1) {
        auto next = stages[i+1].probabilities;
        foreach (edge; stages[i].rows) {
            auto row = next[edge.lower].dup;
            if (edge.split) {
                auto p = (edge.cut-edge.range.lo)/edge.range.width;
                foreach (j,ref v; row) {
                    v = p*v + (Rational(1)-p)*next[edge.upper][j];
                    if (v.words > 64) return Report.init;
                }
            }
            stages[i].probabilities ~= row;
        }
    }

    Points points;
    Rational mean;
    bool numeric = true;
    foreach (i,p; stages[0].probabilities[0]) if (!p.zero) {
        auto value = "(" ~ atoms[i] ~ ")";
        points.add(value,value,p,stage.states[i].id);
        auto x = b.node(stage.states[i]);
        Number q;
        if (x.op != BoundOp.scalar) numeric = false;
        else if (a.view(a.at(x.data)).op == Op.boolLit) mean = mean + Rational(a.view(a.at(x.data)).value)*p;
        else if (b.literalNumber(a.at(x.data),q)) mean = mean + q.re*p;
        else numeric = false;
    }
    auto law = points.render(carrier,Rational(1),Rational(0),normalize);
    string proof = normalize ? "apply Distribution.TransitionTable.normalize\n  rotate_left\n  · qsym_collect_pairing\n  " : "";
    proof ~= text("qsym_indexed_expression\n  try qsym_uniform_eval\n  intro f\n  refine Eq.trans (b := some ",
        stages[0].score(0,atoms),") ?_ ?_\n  rotate_left\n  · qsym_collect_pairing\n  ");
    foreach (i; 0 .. stages.length-2) {
        auto next = stages[i+1];
        proof ~= text("apply Distribution.TransitionTable.",i ? "step" : "start",realOutput ? "Real " : " ",next.table(atoms),"\n  · intro t ht\n    ");
        auto pad = i ? "\n      " : "\n    ";
        if (i) {
            proof ~= "refine ⟨";
            foreach (_; stages[i].rows) proof ~= "?_,";
            proof ~= "trivial⟩";
        }
        string at(size_t j) {
            auto path = "ht";
            foreach (_; 0 .. j) path ~= ".2";
            return path ~ ".1";
        }
        foreach (edge; stages[i].rows) {
            if (i) proof ~= "\n    · qsym_table_guard" ~ pad;
            if (edge.split) {
                foreach (_; 0 .. edge.maps)
                    proof ~= "rw [Distribution.TransitionTable.read_bind]" ~ pad;
                proof ~= text("qsym_table_split",edge.range.arguments," (",edge.cut,") ",
                    next.score(edge.lower,atoms)," ",next.score(edge.upper,atoms)," ",edge.strict,
                    " ",at(edge.lower)," ",at(edge.upper));
            } else proof ~= "exact " ~ at(edge.lower);
        }
        proof ~= "\n  ";
    }
    proof ~= "exact ⟨";
    foreach (_; stages[$-2].rows) proof ~= "rfl,";
    proof ~= "trivial⟩";
    auto report = Report(law,normalize ? "Normalized" : "TotalEq",proof);
    if (numeric) {
        report.law.mean = mean.toString;
        report.law.score = carrier == "Bool" ? "fun x => if x then 1 else 0" : "fun x => (x : ℝ)";
        report.meanFromLaw = true;
        report.meanTactic = (normalize ? "apply (reported γ ξ ρ).mean" :
            "refine ((reported γ ξ ρ) _).trans ?_") ~ "\n  unfold displayed average\n  qsym_collect_pairing";
    }
    return report;
}
