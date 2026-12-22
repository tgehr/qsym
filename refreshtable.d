module qsym.refreshtable;

import qsym.binding : Bindings, BoundOp, BoundTerm;
import qsym.collected : Points, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Number, Op, Rational, Sort, Term;
import qsym.orbit : Reader;
import qsym.orderedpath : CountedPath;
import qsym.product : ProductPrinter;
import qsym.report : Report;
import qsym.uniformreport : Interval, interval;
import std.conv : text;
import std.string : join;
@safe:

private struct Row {
    string atom, state, score;
    Rational threshold, cut;
    bool strict, advance;
    Interval range;
}

// A state may contain the same uniform coordinate in several fields.
// Keep it symbolic throughout the deterministic updates. Any other
// free variable, including the iteration index, rules this observer out.
private string stateLiteral(Arena a, Bindings b, uint id, ref uint budget) {
    if (!budget) return null;
    --budget;
    auto n = b.node(b.at(id));
    if (n.op == BoundOp.variable && n.data == 0) return "x";
    if (n.op == BoundOp.scalar || n.op == BoundOp.unit) {
        string label,value;
        Rational[] coordinates;
        if (!ProductPrinter(a,b).point(id,label,value,coordinates)) return null;
        return value;
    }
    if (n.op == BoundOp.pair) {
        auto head = stateLiteral(a,b,n.a,budget);
        auto tail = stateLiteral(a,b,n.b,budget);
        return head.length && tail.length ? text("(",head,", ",tail,")") : null;
    }
    string[] fields;
    while (n.op == BoundOp.vectorCons) {
        auto field = stateLiteral(a,b,n.a,budget);
        if (!field.length) return null;
        fields ~= field;
        n = b.node(b.at(n.b));
    }
    return n.op == BoundOp.vectorNil ? "![" ~ fields.join(", ") ~ "]" : null;
}

/// Follow the unique fresh branch. The other branch returns to exactly
/// the same state and therefore has the same test result forever.
package Report refreshTable(Arena a, FunctionResult result, bool normalize) {
    auto b = result.bindings;
    auto read = Reader(a,b);
    auto root = result.reduction.output;
    auto outer = b.node(root);
    Interval range;
    if (b.dependent || b.telescope || b.context(root) != b.empty() ||
        read.node(outer.b).op != BoundOp.lambda || !interval(a,b,outer.a,range)) return Report.init;
    auto body = read.node(outer.b).a;
    CountedPath path;
    if (read.node(body).op != BoundOp.distributionPathDown ||
        !path.readPath(a,b,body) || !path.simple || path.count == Term.init ||
        !a.isNumber(path.count) || b.depends(b.at(read.node(body).a),0)) return Report.init;
    auto n = a.number(path.count).re;
    if (!n.small || n.integer <= 0 || n.integer > 32) return Report.init;
    auto count = cast(uint)n.integer;
    auto realTy = b.scalarType(Sort.real_);
    auto ctx = b.push(b.push(b.empty(),b.scalarType(Sort.natural)),realTy);
    auto latent = b.variable(ctx,0);
    auto original = b.at(read.node(body).b);
    auto state = b.substitute(b.at(path.seed),ctx,[latent]);
    auto rowCtx = b.context(b.at(path.row));
    if (b.depth(rowCtx) != 3) return Report.init;
    auto dead = b.bottom(ctx,b.type(b.variable(rowCtx,1)));
    auto ignored = b.bottom(ctx,realTy);
    auto zero = b.scalar(ctx,a.natural_(0));
    auto rank = b.variable(ctx,1);
    BoundTerm reduce(BoundTerm open) {
        // Abstract first so normalization knows that the inputs are defined.
        auto depth = b.depth(b.context(open));
        foreach (_; 0 .. depth) open = b.lambda(open);
        auto reduced = b.normalize(open,512,true);
        if (reduced.exhausted) return BoundTerm.init;
        auto term = reduced.output;
        foreach (_; 0 .. depth) {
            auto binder = b.node(term);
            if (binder.op != BoundOp.lambda) return BoundTerm.init;
            term = b.at(binder.a);
        }
        return term;
    }
    BoundTerm eval(uint id, BoundTerm[] values) {
        return reduce(b.substitute(b.at(id),ctx,values));
    }
    Row[] rows;
    auto remaining = Rational(1);
    Points points;
    Rational mean;
    bool numeric = true;
    auto ty = outcomeType(result,false);
    auto carrier = ProductPrinter(a,b).carrier(ty);
    for (uint i = 0; i <= count; ++i) {
        Row row;
        row.range = range;
        uint fuel = 64;
        row.state = stateLiteral(a,b,state.id,fuel);
        if (!row.state.length || row.state.length > 256) return Report.init;
        auto input = b.rebuild(original,ctx,[zero,state]);
        auto stop = eval(path.stop,[input,dead,ignored]);
        if (stop == BoundTerm.init || b.node(stop).op != BoundOp.distributionDirac) return Report.init;
        auto atom = b.at(b.node(stop).a);
        string label;
        Rational[] coordinates;
        if (!ProductPrinter(a,b).point(atom.id,label,row.atom,coordinates)) return Report.init;
        auto p = remaining;
        if (i != count) {
            input = b.rebuild(original,ctx,[rank,state]);
            auto transition = eval(path.transition,[input,dead,ignored]);
            if (transition == BoundTerm.init) return Report.init;
            auto split = b.node(transition);
            if (split.op != BoundOp.conditional) return Report.init;
            auto cond = read.node(split.a);
            if (cond.op != BoundOp.primitive) return Report.init;
            auto op = a.view(a.at(cond.data)).op;
            if (op != Op.lt && op != Op.le) return Report.init;
            Rational x,y,l,r;
            if (!read.linear(cond.a,x,l) || !read.linear(cond.b,y,r) || l == r) return Report.init;
            row.threshold = (y-x)/(l-r);
            row.cut = row.threshold < range.lo ? range.lo :
                range.hi < row.threshold ? range.hi : row.threshold;
            row.strict = (op == Op.lt) == (r < l);
            auto left = read.node(r < l ? split.b : split.c);
            auto right = read.node(r < l ? split.c : split.b);
            row.advance = left.op == BoundOp.distributionBind;
            auto fresh = row.advance ? left : right;
            auto held = row.advance ? right : left;
            if (held.op != BoundOp.distributionDirac || fresh.op != BoundOp.distributionBind ||
                read.node(fresh.b).op != BoundOp.lambda ||
                !interval(a,b,fresh.a,range)) return Report.init;
            if (eval(path.next,[b.at(held.a),input,dead,ignored]) != state) return Report.init;
            auto draw = read.node(read.node(fresh.b).a);
            if (draw.op != BoundOp.distributionDirac) return Report.init;
            // Push the recursive update through the refresh before discarding
            // the old coordinate. In particular a captured field may still
            // read the old draw even if the sample itself does not.
            auto both = b.context(b.at(draw.a));
            auto prior = b.substitute(input,both,[b.variable(both,1),b.variable(both,2)]);
            auto update = reduce(b.substitute(b.at(path.next),both,[b.at(draw.a),prior,
                b.bottom(both,b.type(dead)),b.bottom(both,realTy)]));
            if (update == BoundTerm.init || b.depends(update,1)) return Report.init;
            state = b.substitute(update,ctx,[latent,ignored,rank]);
            remaining = remaining * (row.advance ? row.cut-row.range.lo :
                row.range.hi-row.cut) / row.range.width;
            if (remaining.words > 64) return Report.init;
            p = p-remaining;
        }
        rows ~= row;
        if (!p.zero) {
            auto value = b.substitute(atom,b.empty(),[b.bottom(b.empty(),realTy),
                b.bottom(b.empty(),b.scalarType(Sort.natural))]);
            points.add(label,"(" ~ row.atom ~ ")",p,value.id);
            if (b.node(atom).op != BoundOp.scalar || coordinates.length != 1) numeric = false;
            else mean = mean + p*coordinates[0];
        }
    }
    auto law = points.render(carrier,Rational(1),Rational(0),normalize);
    foreach_reverse (i; 0 .. rows.length) {
        auto row = rows[i];
        auto score = "f (" ~ row.atom ~ ")";
        if (i != count) {
            auto following = rows[i+1].score;
            score = text("((",row.range.hi,"-(",row.range.lo,"))⁻¹ * (((",row.cut,")-(",
                row.range.lo,"))*",row.advance ? following : score," + ((",row.range.hi,")-(",
                row.cut,"))*",row.advance ? score : following,"))");
        }
        rows[i].score = i == count ? "(" ~ score ~ ")" : score;
    }
    string proof = normalize ? "apply Distribution.TransitionTable.normalize\n  rotate_left\n  · qsym_collect_pairing\n  " : "";
    proof ~= text("qsym_indexed_expression\n  try qsym_uniform_eval\n  intro f\n  refine Eq.trans (b := some ",
        rows[0].score,") ?_ ?_\n  rotate_left\n  · qsym_collect_pairing\n  qsym_refresh_start",rows[0].range.arguments,"\n  ");
    foreach (i; 0 .. count) {
        auto row = rows[i], next = rows[i+1];
        auto idle = "(f (" ~ row.atom ~ "))";
        proof ~= text("qsym_refresh_step ", count-i-1, " (fun x => ",next.state,")",next.range.arguments,
            " (",row.threshold,") (",row.cut,") ",row.advance ? next.score : idle," ",row.advance ? idle : next.score,
            " ",row.strict," ",row.advance,"\n  ");
    }
    proof ~= "qsym_refresh_finish";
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
