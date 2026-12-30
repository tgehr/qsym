/// Laws of real numbers whose densities are integrals of elementary functions.
/// A result that is a line in one of the draws takes the place of this draw.
/// What is left are integrals over the other draws at every number, which
/// `cellproof.d` finds.
module qsym.densityreport;

import qsym.binding : Bindings, BoundOp, Scope;
import qsym.cellintegral : Cells, Integral;
import qsym.celltree : Writer, up;
import qsym.clipprofile : Profile;
import qsym.endpointprofile : Shape;
import qsym.cellproof : Certificate, Line, Moved, NumberProgram, Part, Shares, factors, list, mask, mul, quotient, summed;
import qsym.cylinder : Leaf;
import qsym.drawdata : Definitions;
import qsym.evidence : Reasons, Stated, one, zero;
import qsym.formalsum : Atom, Sum, Sums;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Rational, Sort;
import qsym.meanreport : Mean;
import qsym.parameters : Cases;
import qsym.realdata : Bound, Data, Fact;
import qsym.report : ObservedTerms, Report;
import qsym.shownterm : Shown;
import qsym.spec : Parameter;
import qsym.turning : Turned, Turning;
import std.algorithm : SwapStrategy, all, canFind, count, map, min, sort, startsWith;
import std.array : join;
import std.conv : text, to;
import std.math : isFinite;
import std.range : iota, retro;
import std.string : replace;

@safe:

private alias Q = Rational;

/* The leaves of a program whose results move with a draw. */

/// How the result of a leaf takes the place of one of its draws.
private struct Move {
    string fate;
    Part[] parts;
    uint rank;

    /// The simplest ways first. Of the lines the innermost draw is taken first.
    static Move[] of(ref Certificate e, Leaf l) {
        auto all = lines(l,false,e.a.known);
        if (!all.length) all = turns(e,l);
        if (!all.length) all = lines(l,true,e.a.known);
        if (all.length) e.failure = null;
        return all;
    }
    /// The result is a line in the draw.
    private static Move[] lines(Leaf l, bool partial, Fact[] known) {
        Move[] all;
        foreach (i; 0 .. l.k) {
            Line y;
            if (!Line.of(l.k-1,i,l.results[0],known,y) || y.partial != partial) continue;
            auto d = y.dense(l.ws);
            if (d.w.known) all ~= Move(text("(.moves ",i,")"),[d],y.rank);
        }
        return sorted(all);
    }
    /// The result is any expression in the draw.
    static Move[] turns(ref Certificate e, Leaf l) {
        Move[] all;
        auto n = l.k-1;
        foreach (i; 0 .. l.k) {
            auto first = (size_t j) => Data.atom(j < i ? j+1 : j == i ? 0 : j);
            auto t = Turning(e.a,factors(l.ws,first),l.results[0].put(first),n,e.definitions);
            Turned x;
            if (!t.of(x)) { e.fail(t.failure); continue; }
            e.definitions = t.definitions;
            Part[] ds;
            foreach (d; x.parts) ds ~= Part(n,d.put((j) => Data.atom(!j ? n : j <= n ? j-1 : j)));
            all ~= Move(text("(.turns ",i," ",e.definitions.brief("turn","Distribution.Cells.Turn",x.term),")"),ds,cast(uint)ds.length);
        }
        return sorted(all);
    }
    private static Move[] sorted(Move[] all) {
        all.sort!((x,y) => x.rank < y.rank,SwapStrategy.stable);
        return all;
    }
}

/// The density of a sum of integrals at a number, piece by piece.
private struct Density {
    Shown.Part[] parts;
    Data data;   // `Piece`
    string grid; // the cells with the integrals on each of them
    Data apart = one; // the factor of the integrals that stands in front

    // A density with its open end at zero may contain a power of a
    // logarithm that has been expanded into logs of individual factors.
    // Infer a scale from the opposite endpoint. Accept only if the
    // complete formal polynomial re-expands to a rational multiple.
    private static Data scaledLog(Sums a, Sum value, Sum edge, real sample) {
        Q end;
        if (value.parts.length < 2 || !edge.number(end) || end.zero) return Data.init;
        int degree;
        foreach (p; value.parts) {
            if (p.exponent.length || !p.powers.length) return Data.init;
            int n;
            foreach (f; p.powers) {
                auto x = a.atoms[f.atom];
                if (x.kind != Atom.Kind.function_ || x.name != ".log" || f.n <= 0 || f.n > 32 - n) return Data.init;
                n += f.n;
            }
            if (degree && n != degree) return Data.init;
            degree = n;
        }
        auto old = a.at, marks = a.signs.length;
        scope(exit) { a.at = old; a.signs.length = marks; }
        a.at = [sample];
        auto arg = a.scale(a.variable(0),end.inverse);
        auto powers = a.pow(a.log(arg),degree);
        Q coefficient;
        if (!Sums.multiple(value,powers,coefficient)) return Data.init;
        auto y = Data.of(".fn",Data(".log"),Data.number(end.inverse).times(Data.atom(0)));
        if (degree > 1) y = Data.of(".pow",y,Data(text(degree)));
        return Data.number(coefficient).times(y);
    }

    /// The integrals have the factor `c`. Its roots and what it cancels are parts
    /// of the values.
    static bool of(ref Certificate e, Part[] ds, Data c, out Density d, Shape profile) {
        auto a = e.a;
        auto before = new string[ds.length];
        Cells grid;
        bool found(Part[] ds) {
            a.at = null;
            Integral[] is_;
            foreach (x; ds) is_ ~= new Integral(a,x.w,x.n+1);
            Sum[] thresholds;
            foreach (cut; profile.cuts) {
                auto difference = a.read(cut,1);
                if (!difference.zero) thresholds ~= difference;
            }
            grid = new Cells(a,is_,thresholds);
            return grid.cells.length != 0;
        }
        // Functions of sums are the simplest in the coordinates of the partial sums.
        auto others = ds.dup;
        bool sums;
        foreach (i, ref x; others) {
            Moved m;
            foreach (k; 0 .. x.n+1) a.at ~= 0.3141L+0.1L*k;
            if (summed(a,x.w,x.n,m)) { x.w = m.w; before[i] = m.before; sums = true; }
            a.at = null;
        }
        if (sums && found(others)) ds = others;
        else {
            before[] = null;
            sums = false;
        }
        if (!sums && !found(ds)) {
            e.fail("no density: " ~ grid.trouble);
            // Lines take the places of some of the other variables.
            uint fuel = 12;
            bool moved(ref Part d, ref string first, size_t depth) {
                if (found([d])) return true;
                if (depth) foreach (m; Moved.of(d.w,d.n,a.known)) {
                    if (!fuel) return false;
                    --fuel;
                    auto x = Part(d.n,m.w);
                    auto y = first ~ m.before;
                    if (moved(x,y,depth-1)) { d = x; first = y; return true; }
                }
                return false;
            }
            ds = ds.dup;
            foreach (i, ref x; ds) if (!moved(x,before[i],x.n > 1 ? x.n-1 : 0)) return false;
            if (!found(ds)) return false;
            e.failure = null;
        }
        auto cells = grid.cells;
        auto factor = a.read(c,0), mass = a.inverse(factor), some = mass.known ? Sums.common(mass,a.parameters.length != 0) : Sum.none;
        bool apart = factor.parts.length != 1 || !factor.parts[0].powers.all!(x => a.atoms[x.atom].kind == Atom.Kind.function_ && [".sqrt",".pi"].canFind(a.atoms[x.atom].name));
        bool split = apart && some.known && mass.parts.length > 1 && some.parts[0].powers.length;
        auto rest = split ? a.cancelled(a.over(mass,some)) : Sum.none;
        if (rest.known && a.usual(rest) < 0) { rest = a.negated(rest); some = a.negated(some); }
        if (apart) d.apart = split ? Data.of(".inv",a.data(rest,0)) : c;
        // The value on every cell. Cells with the same one are one piece.
        Sum[] values, whole;
        foreach (x; cells) {
            auto v = Sum.init;
            foreach (f; x.found) v = a.add(v,f.value);
            if (!v.known) return e.fail("no value of the density");
            values ~= a.cancelled(split ? a.over(v,some) : v);
            whole ~= a.cancelled(a.mul(v,factor));
        }
        // The factor can cancel something in all of them.
        static size_t powers(Sum v) { size_t n; foreach (ref p; v.parts) n += p.powers.length; return n; }
        bool shorter(size_t i) {
            return values[i].zero || whole[i].known && (whole[i].parts.length < values[i].parts.length ||
                a.parameters.length && whole[i].parts.length == values[i].parts.length && powers(whole[i]) < powers(values[i]));
        }
        // Products with a product, or the number in the total, if there is less to read then.
        bool single = apart && !split && mass.parts.length == 1 && whole.all!(v => v.known && v.parts.length <= 1) && Sums.size(whole) < Sums.size(values)+Sums.size(factor);
        if (!apart || iota(values.length).all!shorter || single) { d.apart = one; values = whole; }
        else if (!split && mass.known) {
            auto q = Sums.content(mass,values).inverse;
            foreach (ref v; values) v = Sums.scale(v,q);
            if (!q.one) d.apart = Data.of(".inv",a.data(Sums.scale(mass,q),0));
        }
        import qsym.exponentialcontent : exponentialContent;
        exponentialContent(a,values,d.apart);
        bool finite(Sum v, Sum at) { return a.put(v,0,at).known && a.value(a.put(v,0,at)).isFinite; }
        for (size_t i; i < cells.length;) {
            auto j = i;
            while (j+1 < cells.length && Sums.same(values[i],values[j+1])) ++j;
            if (!values[i].zero) {
                a.at = null;
                auto lo = cells[i].range.lo, hi = cells[j].range.hi, x = Data.atom(0);
                auto next = j+1 < cells.length && !values[j+1].zero;
                Data above, below;
                if (!hi.infinite) below = Data.of(!next && finite(values[i],hi.at) ? ".le" : ".lt",x,a.data(hi.at,0));
                if (!lo.infinite) above = Data.of(finite(values[i],lo.at) ? ".le" : ".lt",a.data(lo.at,0),x);
                Data value;
                if (!lo.infinite && !hi.infinite &&
                    ((lo.at.zero && above.head == ".lt" && below.head == ".le") ||
                     (hi.at.zero && above.head == ".le" && below.head == ".lt")))
                    value = scaledLog(a,values[i],lo.at.zero ? hi.at : lo.at,cells[i].at);
                d.parts ~= Shown.Part(!above.known ? below : below.known ? Data.of(".and",above,below) : above,
                    value.known ? value : a.collected(values[i],1));
            }
            i = j+1;
        }
        d.data = Data.of(".term",zero);
        foreach (i, x; d.parts.retro.copied) {
            auto t = Data.of(".term",x.value);
            if (x.condition.known) t = mask(x.condition,t);
            d.data = i ? Data.of(".add",t,d.data) : t;
        }
        if (d.apart != one) d.data = mul(Data.of(".term",d.apart),d.data);
        // The cells.
        Data[] ends;
        foreach (i, x; cells) {
            ends ~= x.range.hi.infinite ? Data.init : a.data(x.range.hi.at,0);
            a.at = null;
            if (i && !x.range.hi.infinite) e.closed.ordered(ends[i].minus(ends[i-1]));
        }
        // Use the candidate for every cell identity, including the two tails.
        if (profile.display.length) d.data = profile.piece;
        string[] all;
        string named(string s) { return e.definitions.brief("grid","Distribution.Cells.Grid",s); }
        foreach (x; cells) {
            a.at = [x.at];
            auto shown = new Writer(a,d.data,1,Definitions.init);
            auto hs = shown.within(x.range,0);
            foreach (h; e.closed.hs) hs ~= Stated(h.bound,up(h.t));
            auto n = new Reasons(a,[x.range],hs);
            string[] trees;
            Data[] raws;
            foreach (i, y; ds) {
                auto w = new Writer(a,y.w,y.n+1,e.definitions);
                auto r = w.write(x.found[i].tree,n);
                if (w.failure.length) return e.fail(w.failure);
                e.definitions = w.definitions;
                string after;
                foreach (_; 0 .. before[i].count("(.line")) after ~= ")";
                trees ~= before[i] ~ r.tree ~ after;
                raws ~= r.value;
            }
            auto raw = zero;
            foreach (y; raws.retro) raw = y.plus(raw);
            a.at = [x.at];
            string way;
            auto u = shown.along(n,d.data,way);
            auto names = n.same(c.times(raw),u);
            if (shown.failure.length || n.failure.length) return e.fail(shown.failure.length ? shown.failure : n.failure);
            all ~= named("(.cell " ~ e.definitions.brief("notes","List RealTerm.Note",n.shown) ~ " [" ~ trees.join(", ") ~ "] " ~ way ~ " " ~
                e.definitions.brief("names","Option RealTerm.Names",names) ~ ")");
        }
        a.at = null;
        if (e.closed.failure.length) return e.fail(e.closed.failure);
        d.grid = all[$-1];
        foreach_reverse (i; 0 .. all.length-1) d.grid = named("(.cut " ~ ends[i].toString ~ " " ~ all[i] ~ " " ~ d.grid ~ ")");
        return true;
    }
}
private auto copied(R)(R xs) {
    typeof(xs.front)[] all;
    foreach (x; xs) all ~= x;
    return all;
}

// Whether the sign of a number is in it: the normal form writes the densities
// of odd powers with these. There are clearer ones, piece by piece.
private bool signed(Arena a, Bindings b, uint id) {
    import qsym.ir : Builtin, Op;
    uint[] pending = [id];
    bool[uint] seen;
    while (pending.length) {
        id = pending[$-1];
        pending.length--;
        if (id in seen) continue;
        seen[id] = true;
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.primitive) {
            auto f = a.view(a.at(n.data));
            if (f.op == Op.builtin && f.value == Builtin.signR) return true;
        }
        foreach (child; [n.a,n.b,n.c]) if (child != uint.max) pending ~= child;
    }
    return false;
}

/// The report on a program whose results are numbers, or successes that are
/// marked. Functions that are integrated as they are have reports without
/// integrals, unless their mass is not known (`plain`).
Report densityReport(Arena a, FunctionResult result, bool markers, bool normalize, const(Parameter)[] variables = null, bool mean = false, bool plain = false, string axis = "@axis@") {
    NumberProgram p;
    Definitions definitions;
    if (!NumberProgram.of(a,result,markers,p,definitions,!mean && !variables.length)) return Report.init;
    auto b = result.bindings;
    if (!p.parameters.length) {
        if (!plain && b.node(result.reduction.output).op == BoundOp.distributionWeight && !signed(a,b,result.reduction.output.id)) return Report.init;
        // No result moves with a draw, so that there are finitely many of them.
        import qsym.choicereport : choiceReport;
        if (p.leaves.all!(l => p.fails(l) || l.results[0].closed)) return choiceReport(a,result,markers,normalize,null,false,true);
    }
    Report shaped(Shape profile) {
        return Cases.of(a,b,p,variables,normalize,(q,ref e,ref shown) => densityOf(a,b,q,normalize,e,shown,profile),"ℝ",definitions,mean);
    }
    // The same proof must work for the more compact form. Keep the
    // ordinary report if the comparison cuts or the new identity fail.
    auto initial = shaped(Shape.init);
    if (!markers && !mean && !p.parameters.length && initial.law.literal.length && initial.law.display.length) {
        import qsym.sectionprofile : clippedSections;
        import qsym.mixedreport : smoothEndpoints;
        auto clip = clippedSections(a,result);
        auto profile = clip.display.length ?
            Shape(clip.display,null,clip.literal(),Profile.ns,"List (RealTerm.Term × " ~ Profile.ns ~ "Edge)",
                clip.list(),clip.piece(),clip.cuts) : smoothEndpoints(a,result,axis);
        if (profile.display.length && profile.display.length < initial.law.display.length) {
            auto compact = shaped(profile);
            if (compact.law.literal.length) return compact;
        }
    }
    return initial;
}

/// The same for the parts of a program that are reached in a case of the parameters.
package Report densityOf(Arena a, Bindings b, NumberProgram p, bool normalize, ref Certificate e, ref Shown terms_, Shape profile = Shape.init) {
    auto ctx = b.empty(), markers = p.markers;
    Report none() { debug(cells) { import std.stdio : stderr; () @trusted { stderr.writeln("cells: ",e.failure); }(); } return Report.init; }

    // Where the leaves go.
    string[] fates;
    Move[][] moves; // of the leaves without a fate yet
    Leaf[] moved;
    Part[] moving, failing;
    static struct Point { Data at; Part[] ds; string[] trees; Certificate.Total mass; }
    Point[] points;
    size_t[] fails;
    size_t[][] stays;
    foreach (n, l; p.leaves) {
        if (p.fails(l)) {
            fates ~= ".fails";
            failing ~= p.whole(l);
            fails ~= n;
            continue;
        }
        auto x = l.results[0];
        if (x.closed) {
            size_t i;
            while (i < points.length && points[i].at != x) ++i;
            if (i == points.length) { points ~= Point(x); stays ~= null; }
            points[i].ds ~= p.whole(l);
            stays[i] ~= n;
            fates ~= text(".stays ",i);
            continue;
        }
        moves ~= Move.of(e,l);
        moved ~= l;
        fates ~= null;
        if (!moves[$-1].length) return none;
    }
    auto s = e.a;
    Shares shares;
    if (!Shares.of(e,p,normalize,shares)) return none;
    auto M = shares.M, c = shares.c;
    auto unitNames = normalize ? shares.unit(e) : null;
    if (profile.display.length && points.length) return none;
    // The first ways for which all integrals are found.
    auto density = Density(null,Data.init,"(.cell [] [] .all none)");
    bool turned;
    for (size_t attempt; moves.length; ++attempt) {
        bool more() { foreach (m; moves) if (attempt < m.length) return true; return false; }
        if (!more && !turned) {
            // A result that is a line in a draw can be solved for another one.
            turned = true;
            foreach (i, ref m; moves) if (m[0].fate.startsWith("(.moves")) m ~= Move.turns(e,moved[i]);
            e.failure = null;
        }
        if (!more || attempt == 6 || attempt && s.work > 400_000) return none;
        auto before = e.definitions;
        auto hs = e.closed.hs;
        auto notes = e.closed.notes;
        moving = null;
        foreach (m; moves) moving ~= m[min(attempt,m.length-1)].parts;
        if (Density.of(e,moving,c,density,profile)) {
            size_t i;
            foreach (ref f; fates) if (!f.length) { auto m = moves[i++]; f = m[min(attempt,m.length-1)].fate; }
            break;
        }
        debug(cells) none;
        if ((e.failure ~ e.closed.failure).canFind("too large numbers") && !s.rootsAbove) { s.rootsAbove = true; --attempt; }
        e.definitions = before;
        e.closed.hs = hs;
        e.closed.notes = notes;
        e.closed.failure = e.failure = null;
    }
    string[] atoms, masses, pointTrees;
    Data[] weights;
    foreach (i, ref x; points) {
        if (!shares.part(e,stays[i],x.mass)) return none;
        string names;
        weights ~= shares.share(e,x.mass,names);
        pointTrees ~= "([" ~ x.mass.trees.join(", ") ~ "], " ~ names ~ ")";
    }
    Certificate.Total failure;
    if (markers && !shares.part(e,fails,failure)) return none;
    string lostNames;
    auto lost = shares.share(e,failure,lostNames);

    if (e.closed.failure.length) { e.fail(e.closed.failure); return none; }

    // As they are shown.
    string formula(Data t) { return terms_.number(t); }
    auto open = b.push(ctx,b.scalarType(Sort.real_));
    auto formed = b.lower(b.substitute(terms_.sum(density.parts,density.apart,open),ctx,[b.scalar(ctx,terms_.axis)]));
    auto pdf = grouped(terms_.syntax.format(a,formed));
    Report report;
    auto law = &report.law;
    string[] shown;
    if (density.parts.length) shown ~= pdf ~ "·λ[@axis@]";
    string literal;
    string written(Data t) { return t.written(["x"],p.parameters); }
    // Keep the original points for sorting, weights and moments. The
    // comparison of atomic measures is a separate, optional certificate.
    Data[] locations, visibleWeights;
    foreach (i, x; points) {
        atoms ~= "(" ~ weights[i].toString ~ ", " ~ x.at.toString ~ ")";
        if (weights[i].head == ".zero") continue;
        locations ~= x.at;
        visibleWeights ~= weights[i];
    }
    auto collection = moves.length || markers ? null : collectAtoms(e,locations,visibleWeights);
    foreach_reverse (i, x; locations) {
        auto atom = "(Distribution.Uniform.Partition.atom (" ~ written(visibleWeights[i]) ~ ") (" ~ written(x) ~ "))";
        literal = literal.length ? "(.add " ~ atom ~ " " ~ literal ~ ")" : atom;
    }
    foreach (i, x; locations) {
        auto v = "(" ~ formula(x) ~ ")";
        auto factor = visibleWeights[i] == one ? "" : grouped(formula(visibleWeights[i])) ~ "·";
        shown ~= factor ~ "δ" ~ v ~ "[@axis@]";
        // Point queries use the very same weights as the emitted law.
        if (!moves.length) {
            law.values ~= v;
            law.factors ~= factor;
        }
    }
    law.display = shown.length ? shown.join("+") : "0";
    if (!literal.length) law.density = pdf;
    auto expression = moves.length ? written(density.data) : null;
    law.literal = !moves.length ? "some " ~ (literal.length ? literal : ".zero") :
        literal.length ? "some (.add (.density (fun x : ℝ => some (" ~ expression ~ ")) some) " ~ literal ~ ")" :
        "Distribution.Convolution.law (fun x : ℝ => " ~ expression ~ ")";
    law.leanType = "ℝ";
    law.mass = law.successMass = written(M);
    law.error = markers ? formula(lost) : "0";
    if (markers) law.leanError = written(lost);

    // The certificate.
    enum ns = "Distribution.Cylinder.";
    auto name = e.definitions.add("program",ns ~ "Program",p.term);
    string[] staying;
    foreach (x; points) staying ~= list(x.ds);
    auto parts = e.definitions.add("parts",ns ~ "Sorted","⟨" ~ list(moving) ~ ",\n    [" ~ staying.join(", ") ~ "],\n    " ~ list(failing) ~ "⟩");
    auto piece = moves.length ? e.definitions.add("density","RealTerm.Piece",density.data.toString) : null;
    auto shape = moves.length ? "(some " ~ piece ~ ")" : "none";
    auto grid = e.definitions.add("grid","Distribution.Cells.Grid",density.grid);
    auto terms = new ObservedTerms;
    p.evaluated(terms,name);
    auto shared_ = (normalize ? " (c := " ~ c.toString ~ ")" : "") ~ " (M := " ~ M.toString ~ ") (y := " ~ shape ~ ") (bs := [" ~ atoms.join(", ") ~ "]) (x := " ~ parts ~
        ") (fs := [" ~ fates.join(", ") ~ "])\n    (G := " ~ grid ~ ") (ts := [" ~ pointTrees.join(", ") ~ "])";
    auto sorted = "rfl", dense = "rfl";
    // By the density, where the integral of the results over the draws is not found.
    bool spread(out Mean m) {
        string evidence;
        Certificate.Total t;
        if (!moves.length || !e.exist(p.data,true,evidence) || !e.total([Part(1,mul(Data.of(".term",Data.atom(0)),density.data))],t)) return false;
        auto raw = zero;
        foreach_reverse (i, x; points) { raw = weights[i].times(x.at).plus(raw); t.value = s.add(t.value,s.read(weights[i].times(x.at),0)); }
        raw = t.raw.plus(raw);
        auto w = m.value = s.data(t.value,0);
        auto text = " (E := " ~ evidence ~ ") (T := " ~ t.trees[0] ~ ") (N := " ~ e.same(raw,w) ~ ")";
        if (normalize && markers) {
            // The part of the successes.
            Certificate.Total kept;
            string names;
            size_t[] ns;
            foreach (n, l; p.leaves) if (!p.fails(l)) ns ~= n;
            if (!shares.part(e,ns,kept)) return false;
            auto K = shares.share(e,kept,names);
            if (!e.closed.need(Bound.above,c) || !e.closed.need(Bound.above,K)) return false;
            m.value = quotient(s,t.value,s.read(K,0));
            text ~= " (w := " ~ w.toString ~ ") (K := " ~ K.toString ~ ") (t := ([" ~ kept.trees.join(", ") ~ "], " ~ names ~ ")) (N' := " ~ e.same(K.times(m.value),w) ~ ")";
        } else if (normalize) {
            if (!e.closed.need(Bound.above,M)) return false;
            text ~= " (N' := " ~ unitNames ~ ")";
        }
        if (e.closed.failure.length || e.failure.length) return false;
        // The law has the same facts.
        sorted = e.definitions.claim("sorted","Distribution.Cylinder.sorted [" ~ (markers ? "(false, 0)" : "") ~ "] [" ~ points.map!(x => x.at.toString).join(", ") ~ "] " ~
            name ~ ".leaves [" ~ fates.join(", ") ~ "] = some " ~ parts);
        dense = e.definitions.claim("dense","Distribution.Cells.dense (" ~ shares.facts(e) ~ ") " ~ c.toString ~ " " ~ parts ~ ".moving " ~ shape ~ " " ~ grid ~ " = true");
        m.proof = "(Distribution.Cells." ~ (markers ? "marked_" : "") ~ "spread_" ~ (normalize ? "mean" : "moment") ~ shared_ ~ text ~ " (v := " ~ m.value.toString ~ ")\n    " ~ shares.massive(e) ~
            "\n    " ~ e.reads ~ " rfl " ~ sorted ~ (markers ? "" : " rfl") ~ " " ~ dense ~ " rfl rfl" ~ (!normalize ? "" : markers ? " rfl rfl rfl" : " rfl rfl") ~ ")";
        return true;
    }
    Mean mean;
    auto facts = shares.massive(e);
    auto before = e.definitions;
    auto known = !p.boundedTests && Mean.of(e,p,normalize,shares,mean);
    if (!known && !p.boundedTests) {
        debug(cells) none;
        e.definitions = before;
        e.failure = e.closed.failure = null;
        known = spread(mean);
        if (known) facts = shares.massive(e);
        else {
            debug(cells) none;
            e.definitions = before;
            e.failure = e.closed.failure = null;
        }
    }
    terms.definitions = e.definitions.code;
    terms.massive = facts;
    terms.law = "(Distribution.Cells." ~ (p.boundedTests ? "BoundedTests." : "") ~ (markers ? "marked_" : "") ~ (normalize ? "report" : "raw") ~ shared_ ~ (markers ? " (p := " ~ lost.toString ~ ") (t := ([" ~ failure.trees.join(", ") ~ "], " ~ lostNames ~ "))" : "") ~
        (normalize ? " (N' := " ~ unitNames ~ ")" : "") ~ "\n    " ~ facts ~ "\n    " ~ e.reads ~ " " ~ sorted ~ (markers ? "" : " rfl") ~ " " ~ dense ~ " rfl" ~ (markers ? " rfl" : "") ~ (normalize ? " rfl" : "") ~ ")";
    if (collection.length) terms.law = "(Distribution.Cells.Atoms." ~ (normalize ? "norm" : "raw") ~
        collection ~ " " ~ facts ~ " rfl rfl " ~ terms.law ~ ")";
    if (profile.display.length) {
        const pn = profile.ns;
        law.display = profile.display;
        law.literal = profile.literal;
        if (profile.density.length) law.density = profile.density;
        auto xs = e.definitions.add(profile.density.length ? "differences" : "clipped",profile.type,profile.argument);
        terms.definitions = e.definitions.code;
        terms.law = text("(",pn,normalize ? "norm " : "raw ",xs," (y := ",piece,") rfl ",terms.law,")");
    }
    report.relation = (markers ? "Marked" : "") ~ (normalize ? "BoundedNormalized" : "BoundedEq");
    report.indexed = true;
    // An atomic or mixed law has a measure view even when it has no
    // density. Keep the certified outcome instead of reprinting the
    // unreduced integral from the source program.
    if (!markers && !normalize && literal.length)
        report.successView = "Λ(x:ℝ). " ~ law.display.replace("@axis@","x");
    report.terms = terms;
    if (known) mean.write(terms_,p.parameters,report);
    if (p.parameters.length && markers) shares.failures(e,lost,failure,lostNames,unitNames,p,report);
    return report;
}

// Normalize the locations in the current region. Equal locations need
// not be adjacent, and equal probabilities alone do not identify outcomes.
private string collectAtoms(ref Certificate e, ref Data[] locations, ref Data[] weights) {
    if (locations.length < 2) return null;
    auto a = e.a;
    a.at = null;
    Data[] xs, ws, ys;
    // Atoms.collect inserts each point into the already collected suffix.
    // Append a new location after the existing groups, as Atoms.insert does.
    foreach (x; locations) xs ~= a.data(a.read(x,0),0);
    foreach_reverse (i, x; xs) {
        size_t j;
        while (j < ys.length && ys[j] != x) ++j;
        if (j == ys.length) {
            ys ~= x;
            ws ~= weights[i];
        } else ws[j] = Data.of(".add",weights[i],ws[j]);
    }
    if (ys.length == xs.length) return null;
    auto before = e.definitions;
    auto notes = e.closed.notes; auto hs = e.closed.hs;
    bool keep;
    scope(exit) if (!keep) {
        e.definitions = before;
        e.closed.notes = notes;
        e.closed.hs = hs;
        e.closed.failure = null;
    }
    string[] from, ns, sums, ks, to;
    Data[] totals;
    foreach (i, x; xs) {
        from ~= text("(",weights[i],", ",locations[i],")");
        ns ~= text("(",x,", ",e.same(locations[i],x),")");
    }
    foreach (i, w; ws) {
        auto v = a.data(a.read(w,0),0);
        sums ~= text("(",w,", ",ys[i],")");
        ks ~= e.same(w,v);
        totals ~= v;
        to ~= text("(",v,", ",ys[i],")");
    }
    if (e.closed.failure.length) return null;
    keep = true;
    locations = ys;
    weights = totals;
    return " (xs := [" ~ from.join(", ") ~ "]) (ns := [" ~ ns.join(", ") ~ "]) (zs := [" ~
        sums.join(", ") ~ "]) (ks := [" ~ ks.join(", ") ~ "]) (ys := [" ~ to.join(", ") ~ "])";
}

private string grouped(string s) {
    import qsym.cylinder : grouped;
    uint open;
    foreach (i, c; s) {
        if (c == '(' || c == '[') ++open;
        else if (c == ')' || c == ']') --open;
        else if (!open && s[i .. $].length > 1 && s[i .. i+2] == "·") return "(" ~ s ~ ")";
    }
    return grouped(s);
}

@system unittest {
    import core.exception : AssertError;
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    import std.string : replace;
    auto session = Session.open(), a = session.arena;
    enum unit = "[0≤t∧t≤1]", normal = "exp(-t^2/2)/sqrt(2*π)", rate = "[0≤t]*exp(-t)";
    string draw(string x, string body, string weight = unit) { return "bindD(weightD(λ(t:ℝ)." ~ weight ~ ",lebesgueD()),λ(" ~ x ~ ":ℝ)." ~ body ~ ")"; }
    Report law(string term, bool markers = false, bool normalize = true) {
        FunctionSyntax syntax;
        return densityReport(a,syntax.run(a,term),markers,normalize);
    }
    void check(string term, string shown, string mean = null, bool markers = false, bool normalize = true, string error = "0", size_t line = __LINE__) {
        auto r = law(term,markers,normalize);
        if (r.law.display != shown.replace("z","@axis@") || r.law.mean != mean || r.law.error != error)
            throw new AssertError(r.law.display ~ " with mean " ~ r.law.mean ~ " and error " ~ r.law.error,__FILE__,line);
    }
    // Products and quotients, for which the integrals are logarithms.
    check(draw("x",draw("y",draw("w","δ(x*y+w)"))),"([0<z∧z<1]·(-z·log(z)+z)+[1<z∧z≤2]·(z·log(z-1)-z-log(z-1)+2))·λ[z]","3/4");
    check(draw("x",draw("y","δ(x+y)"),"[1≤t∧t≤2]*t⁻¹"),"(([1≤z∧z<2]·log(z)+[2≤z∧z≤3]·(log(2)-log(z-1)))·log(2)⁻¹)·λ[z]","1/2+log(2)⁻¹");
    // Results that are not lines in one of the draws have another one that is.
    check(draw("x",draw("y","δ(x^2+y)")),"([0≤z∧z<1]·sqrt(z)+[1≤z∧z≤2]·(-sqrt(z-1)+1))·λ[z]","5/6");
    // Draws without a bound.
    check(draw("x",draw("y","δ(x+y)"),normal),"(1/2·erf(-z·sqrt(2)⁻¹+sqrt(2)⁻¹)+1/2·erf(z·sqrt(2)⁻¹))·λ[z]","1/2");
    check(draw("x",draw("y","δ(x+y)"),"[0≤t]*exp(-t)"),"([0≤z∧z<1]·(-exp(-z)+1)+[1≤z]·(exp(-z+1)-exp(-z)))·λ[z]","3/2");
    // Points beside the density, and paths that are lost or fail.
    check(draw("x",draw("y","if x<1/2 then δ(x*y) else δ((3:ℝ))")),"([0<z∧z≤1/2]·-log(2·z))·λ[z]+(1/2)·δ(3)[z]","25/16");
    check(draw("x","if x<0 then δ(0:ℝ) else δ(x)",normal),"([0≤z]·(sqrt(2·π)⁻¹·exp(-1/2·z^2)))·λ[z]+(1/2)·δ(0)[z]","sqrt(2·π)⁻¹");
    check(draw("x",draw("y","if x*y<1/2 then δ(x+y) else zeroD(ℝ)")),"([0≤z∧z<1]·z+[1≤z∧z<sqrt(2)]·(-z+2)+[sqrt(2)≤z∧z≤3/2]·(-z-sqrt(z^2-2)+2))·λ[z]","3/4",false,false);
    // Masses that are not evidently positive, but the weights are so somewhere.
    check(draw("x",draw("y","if x<y then δ(x+y) else zeroD(ℝ)"),rate),"([0≤z∧z<1]·(e-exp(-z·(1/2)+1))+[1≤z∧z≤2]·(-exp(-z·(1/2)+1)+exp(-z+2)))·λ[z]","-3/2·e+5");
    check(draw("x",draw("y","if x<y then if y<1/2 then δ(1:ℝ) else δ(x+y) else zeroD(ℝ)"),rate),
        "([1≤z∧z≤2]·(-exp(-z·(1/2)+1)+exp(-z+2))+[1/2≤z∧z<1]·(e-exp(-z+3/2)))·λ[z]+(-1/2·e+exp(1/2))·δ(1)[z]","3/8·e-3·exp(1/2)+5");
    // Integrals that need a line in the draws in the place of one of them.
    enum later = "exp(-(t-1)^2/2)/sqrt(2*π)", plain = "exp(-t^2/2)", moved = "exp(-(t-1)^2/2)";
    check(draw("x",draw("y","if x<y then δ(x) else zeroD(ℝ)",later),normal),
        "((sqrt(2·π)⁻¹·exp(-1/2·z^2)·erf(-z·sqrt(2)⁻¹+sqrt(2)⁻¹)+sqrt(2·π)⁻¹·exp(-1/2·z^2))·(erf(1/2)+1)⁻¹)·λ[z]","-(erf(1/2)+1)⁻¹·sqrt(π)⁻¹·exp(-1/4)");
    check(draw("x",draw("y","if x<y then δ(x) else δ(y)",later),normal),
        "(sqrt(2·π)⁻¹·(1/2)·exp(-1/2·z^2)·erf(-z·(1/2)·sqrt(2)+1/2·sqrt(2))-sqrt(2·π)⁻¹·(1/2)·exp(-1/2·(z-1)^2)·erf(z·(1/2)·sqrt(2))+sqrt(2·π)⁻¹·(1/2)·exp(-1/2·z^2)+sqrt(2·π)⁻¹·(1/2)·exp(-1/2·(z-1)^2))·λ[z]","-1/2·erf(1/2)+1/2-sqrt(π)⁻¹·exp(-1/4)");
    check(draw("x",draw("y",draw("w","if x<y then if x<w then δ(x) else δ(w) else if y<w then δ(y) else δ(w)",normal),normal),normal),
        "(sqrt(2·π)⁻¹·(3/4)·erf(z·sqrt(2)⁻¹)^2·exp(-1/2·z^2)-sqrt(2·π)⁻¹·(3/2)·exp(-1/2·z^2)·erf(z·sqrt(2)⁻¹)+sqrt(2·π)⁻¹·(3/4)·exp(-1/2·z^2))·λ[z]","-sqrt(π)⁻¹·(3/2)");
    // The mass has factors that are above, too, or cancels.
    check(draw("x",draw("y","if x<y then δ(x) else zeroD(ℝ)",moved),plain),
        "((-sqrt(2·π)⁻¹·exp(-1/2·z^2)·erf(z·sqrt(2)⁻¹-sqrt(2)⁻¹)+sqrt(2·π)⁻¹·exp(-1/2·z^2))·(erf(1/2)+1)⁻¹)·λ[z]","-(erf(1/2)+1)⁻¹·sqrt(π)⁻¹·exp(-1/4)");
    check(draw("x",draw("y","if x<y then δ(x+y) else zeroD(ℝ)",moved),plain),"(sqrt(π)⁻¹·(1/2)·exp(-1/4·(z-1)^2))·λ[z]","1");
    // Results with an inverse, for a part of the line or for some values of the other draws.
    check(draw("x","δ(x^2)",normal),"([0<z]·((sqrt(z)·sqrt(2·π))⁻¹·exp(-z·(1/2))))·λ[z]","1");
    check(draw("x","δ(exp(x))"),"([1≤z∧z≤e]·z⁻¹)·λ[z]","e-1");
    check(draw("x","if x=0 then zeroD(ℝ) else δ(1/x)",rate),"([0<z]·((z^2)⁻¹·exp(-z⁻¹)))·λ[z]");
    check(draw("x","if 0<x then δ(-log(x)) else δ(-1:ℝ)"),"([0≤z]·exp(-z))·λ[z]","1");
    check(draw("x","δ(1/(1+exp(-x)))",rate),"([1/2≤z∧z≤1]·(z^2)⁻¹)·λ[z]","log(2)");
    check(draw("x","if 0<x then if x<1 then δ(log(x/(1-x))) else δ(0:ℝ) else δ(0:ℝ)"),"(((exp(z)+1)^2)⁻¹·exp(z))·λ[z]");
    check(draw("x",draw("y","δ(x^2+y^2)",normal),normal),"([0≤z]·(1/2·exp(-z·(1/2))))·λ[z]","2");
    check(draw("x",draw("y","δ(x^2+y^2)")),"([1<z∧z≤2]·(1/2·atan(sqrt(z-1)⁻¹)-1/2·atan(sqrt(z-1)))+[0≤z∧z<1]·(1/4·π))·λ[z]","2/3");
    check(draw("x",draw("y","δ(sqrt(x^2+y^2))",normal),normal),"([0≤z]·(z·exp(-1/2·z^2)))·λ[z]","sqrt(2)⁻¹·sqrt(π)");
    check(draw("x",draw("y","if y=0 then zeroD(ℝ) else δ(x/y)",normal),normal),"((z^2+1)·π)⁻¹·λ[z]");
    check(draw("x",draw("y","if x+y=0 then zeroD(ℝ) else δ(x/(x+y))",rate),rate),"[0≤z∧z≤1]·λ[z]");
    check(draw("x",draw("y","δ(abs(x-y))")),"([0≤z∧z≤1]·(-2·z+2))·λ[z]","1/3");
    check(draw("x",draw("y","δ(exp(x+y))")),"([1≤z∧z<e]·(z⁻¹·log(z))+[e≤z∧z≤exp(2)]·(-z⁻¹·log(z)+2·z⁻¹))·λ[z]","-2·e+exp(2)+1");
    check(draw("x",draw("y",draw("w","δ(x^2+y^2+w^2)",normal),normal),normal),"([0≤z]·(sqrt(2·π)⁻¹·sqrt(z)·exp(-z·(1/2))))·λ[z]","3");
    // The mean by the density, also with points and with paths that are lost or fail.
    check(draw("x",draw("y","if 0<x∧0<y then δ(x/(x+y)) else zeroD(ℝ)",rate),rate),"[0≤z∧z≤1]·λ[z]","1/2");
    enum root = "if 0<x then if x<1 then ONE else δ(sqrt(x)) else zeroD(ℝ)", some = "if 0<x then if x<1 then ONE else δ(δ(sqrt(x))) else δ(zeroD(ℝ))";
    check(draw("x",root.replace("ONE","zeroD(ℝ)"),rate),"([1≤z]·(2·z·exp(-z^2+1)))·λ[z]","-1/2·sqrt(π)·e·erf(1)+1/2·sqrt(π)·e+1");
    check(draw("x",root.replace("ONE","zeroD(ℝ)"),rate),"([1≤z]·(2·z·exp(-z^2)))·λ[z]","-1/2·sqrt(π)·erf(1)+1/2·sqrt(π)+exp(-1)",false,false);
    check(draw("x",root.replace("ONE","δ(3:ℝ)"),rate),"([1≤z]·(2·z·exp(-z^2)))·λ[z]+(-exp(-1)+1)·δ(3)[z]","-1/2·sqrt(π)·erf(1)+1/2·sqrt(π)-2·exp(-1)+3");
    check(draw("x",some.replace("ONE","δ(zeroD(ℝ))"),rate),"([1≤z]·(2·z·exp(-z^2)))·λ[z]","-1/2·sqrt(π)·e·erf(1)+1/2·sqrt(π)·e+1",true,true,"-exp(-1)+1");
    check(draw("x",some.replace("ONE","δ(zeroD(ℝ))"),rate),"([1≤z]·(2·z·exp(-z^2)))·λ[z]","-1/2·sqrt(π)·erf(1)+1/2·sqrt(π)+exp(-1)",true,false,"-exp(-1)+1");
    // Nothing beside the density, or no density.
    check(draw("x",draw("y","if x*y<0 then δ(x) else zeroD(ℝ)")),"0","0",false,false);
    check(draw("x",draw("y","if x*y<0 then δ(x) else δ((3:ℝ))")),"δ(3)[z]","3");
    // Products, with the exponential integral or Bessel functions.
    check(draw("x",draw("y","δ(x*y)",normal),normal),"([0<z]·(besselK(0,z)·π⁻¹)+[z<0]·(besselK(0,-z)·π⁻¹))·λ[z]","0");
    check(draw("x",draw("y","δ(x*(x+y))",normal),normal),"([0<z]·(besselK(0,z·sqrt(2))·π⁻¹·exp(z))+[z<0]·(besselK(0,-z·sqrt(2))·π⁻¹·exp(z)))·λ[z]","1");
    check(draw("x",draw("y","δ(2*x*(y-1)+3)",later),normal),"([3<z]·(besselK(0,z·(1/2)-3/2)·π⁻¹·(1/2))+[z<3]·(besselK(0,-z·(1/2)+3/2)·π⁻¹·(1/2)))·λ[z]","3");
    check(draw("x",draw("y","δ(x*y)",rate),rate),"([0<z]·(2·besselK(0,2·sqrt(z))))·λ[z]","1");
    check(draw("x",draw("y",draw("w","δ((x+y)*w)",rate),rate),rate),"([0<z]·(2·besselK(1,2·sqrt(z))·sqrt(z)))·λ[z]","2");
    check(draw("x",draw("y","δ(x*y)",normal)),"(E1(1/2·z^2)·sqrt(2·π)⁻¹·(1/2))·λ[z]","0");
    check(draw("x",draw("y","δ((2*x-1)*y+3)",normal)),"(E1(1/2·(z-3)^2)·sqrt(2·π)⁻¹·(1/2))·λ[z]","3");
    check(draw("x",draw("y","δ(x*y)",rate)),"([0<z]·E1(z))·λ[z]","1/2");
    check(draw("x",draw("y","δ(exp(-x)*y)",rate),rate),"([0<z]·E1(z))·λ[z]","1/2");
    // Differences of squares, and draws with a random variance.
    check(draw("x",draw("y","δ(x^2-y^2)",normal),normal),"([0<z]·(besselK(0,z·(1/2))·π⁻¹·(1/2))+[z<0]·(besselK(0,-z·(1/2))·π⁻¹·(1/2)))·λ[z]","0");
    check(draw("x",draw("y","if x<0 then δ(0:ℝ) else δ(sqrt(x)*y)",normal),rate),"([z<0]·(sqrt(2)⁻¹·exp(z·sqrt(2)))+[0≤z]·(sqrt(2)⁻¹·exp(-z·sqrt(2))))·λ[z]","0");
    check(draw("x",draw("y",draw("w","if x+y<0 then δ(0:ℝ) else δ(sqrt(x+y)*w)",normal),rate),rate),
        "([z<0]·(-z·(1/2)·exp(z·sqrt(2))+1/4·sqrt(2)·exp(z·sqrt(2)))+[0≤z]·(z·(1/2)·exp(-z·sqrt(2))+1/4·sqrt(2)·exp(-z·sqrt(2))))·λ[z]","0");
    check(draw("x",draw("y","δ(x*y^2)",normal),rate),"([0<z]·((sqrt(2)·sqrt(z))⁻¹·exp(-sqrt(2)·sqrt(z))))·λ[z]","1");
    check(draw("x",draw("y","δ(x*y^2)",normal)),"([0<z]·(erf(sqrt(2)⁻¹·sqrt(z))+(sqrt(z)·sqrt(π))⁻¹·sqrt(2)·exp(-z·(1/2))-1))·λ[z]","1/2");
    // No integral that is known, and a value that is not defined everywhere.
    assert(!law(draw("x",draw("y","δ(x*y)",normal),rate)).available);
    assert(!law(draw("x",draw("y","δ(x/y)"))).available);
}
