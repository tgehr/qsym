module qsym.geometricgrid;

import qsym.binding : BoundOp;
import qsym.collected : Collected, Points, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational, Sort;
import qsym.orbit : Reader, power;
import qsym.types : TypeId;
import std.algorithm : sort, uniq;
import std.array : array;
import std.conv : text;

@safe:

/// The value of a Boolean observation can change only at finitely many
/// thresholds j = m*i+b. After all crossings, their order is permanent.
/// Keep the early rows explicitly and integrate jumps of the remaining
/// staircase by summing geometric series. The certificate checks the
/// resulting function pointwise on the whole grid, including null sets.
private struct Cut {
    long m, b;
    long at(long i) const { return m*i+b; }
}

private alias Cell = uint delegate(long, long) @safe;
private enum failed = 2u, omitted = 3u;

private Cell literal(uint x) {
    return (long i, long j) => x;
}

private struct Grid {
    Reader read;
    Cut[] lines;
    long start;
    uint fuel = 128;

    bool series(ref uint id, out Rational p, out Rational q) {
        auto d = read.node(id);
        if (d.op != BoundOp.distributionSum) return false;
        auto k = read.node(d.a);
        if (k.op != BoundOp.lambda) return false;
        auto row = read.node(k.a);
        if (row.op != BoundOp.distributionScale) return false;
        auto w = read.node(row.a);
        if (w.op != BoundOp.primitive || read.a.view(read.a.at(w.data)).op != Op.mul ||
            !read.constant(w.a,p) || p <= Rational(0)) return false;
        auto n = read.node(w.b);
        if (n.op != BoundOp.primitive) return false;
        auto op = read.a.view(read.a.at(n.data));
        if (op.op != Op.builtin || op.value != Builtin.powRN || !read.local(n.b) || !read.constant(n.a,q) ||
            q < Rational(0) || q >= Rational(1) || q.words > 16) return false;
        id = row.b;
        return true;
    }

    bool plain(uint id, out uint term) {
        auto n = read.node(id);
        term = id;
        if (n.op != BoundOp.guard) return true;
        auto h = read.node(n.a);
        if (h.op != BoundOp.defined || !cell(h.a,0)) return false;
        term = n.b;
        return true;
    }

    // Only total operations on natural and integer arguments are allowed.
    // Check both branches before choosing any representative grid point.
    Cell cell(uint expr, uint boxes) {
        if (!fuel) return null;
        --fuel;
        uint id;
        if (!plain(expr,id)) return null;
        auto n = read.node(id);
        if (n.op == BoundOp.conditional) {
            auto h = cell(n.a,0), x = cell(n.b,boxes), y = cell(n.c,boxes);
            if (!h || !x || !y) return null;
            return (long i, long j) => h(i,j) ? x(i,j) : y(i,j);
        }
        if (boxes) {
            if (n.op == BoundOp.distributionZero) return literal(boxes == 1 && marked ? failed : omitted);
            if (n.op != BoundOp.distributionDirac) return null;
            return cell(n.a,boxes-1);
        }
        if (n.op == BoundOp.scalar) {
            auto node = read.a.view(read.a.at(n.data));
            return node.op == Op.boolLit ? literal(cast(uint)node.value) : null;
        }
        if (n.op != BoundOp.primitive) return null;
        auto op = read.a.view(read.a.at(n.data));
        if (op.op == Op.nonzero) {
            Rational r;
            if (!plain(n.a,id) || !read.constant(id,r)) return null;
            return literal(!r.zero);
        }
        if (op.op == Op.not_ || op.op == Op.and_ || op.op == Op.or_) {
            auto x = cell(n.a,0);
            if (!x) return null;
            if (op.op == Op.not_) return (long i, long j) => 1u - x(i,j);
            auto y = cell(n.b,0);
            if (!y) return null;
            if (op.op == Op.and_) return (long i, long j) => x(i,j) & y(i,j);
            return (long i, long j) => x(i,j) | y(i,j);
        }
        if (op.op != Op.builtin) return null;
        auto code = cast(Builtin)op.value;
        bool ne = code == Builtin.nonzeroZ || code == Builtin.nonzeroN;
        bool lt = code == Builtin.ltZ || code == Builtin.ltN;
        if (!ne && !lt && code != Builtin.leZ && code != Builtin.leN) return null;
        Reader.Affine x,y;
        if (!read.affine(n.a,2,x) || (!ne && !read.affine(n.b,2,y))) return null;
        auto a = x.slope[1]-y.slope[1], b = x.slope[0]-y.slope[0], c = x.offset-y.offset;
        foreach (v; [a,b,c]) if (!v.small || v.integer < -1024 || v.integer > 1024) return null;
        auto u = a.integer, v = b.integer, w = c.integer;
        // The signed division below needs the mathematical floor.
        long floor(long n, long d) {
            return n/d - (n%d != 0 && (n < 0) != (d < 0));
        }
        if (v) {
            if (u % v) return null;
            auto m = -u/v, h = floor(-w,v);
            // Include both sides of a possible isolated equality.
            lines ~= Cut(m,h);
            lines ~= Cut(m,h+1);
        } else if (u) {
            auto end = floor(-w,u) + 1;
            if (end > start) start = end;
        }
        return (long i, long j) {
            auto t = u*i+v*j+w;
            return cast(uint)(ne ? t != 0 : lt ? t < 0 : t <= 0);
        };
    }
    bool marked;

    private Cut[] ordered(Cut[] cuts) {
        return cuts.sort!((u,v) => u.m == v.m ? u.b < v.b : u.m < v.m).uniq.array;
    }

    bool partition() {
        // The zero line also detects when a cut enters or leaves ℕ.
        lines ~= Cut(0,0);
        lines = ordered(lines);
        if (lines.length > 12) return false;
        foreach (i, a; lines) foreach (b; lines[i+1..$]) {
            if (a.m == b.m || a.b <= b.b) continue;
            auto crossing = (a.b-b.b + (b.m-a.m)-1)/(b.m-a.m);
            if (crossing > start) start = crossing;
        }
        return start <= 12;
    }


    // A jump of size z at j ≥ m*t+b contributes
    // z*s^b / ((1-s)*(1-q*s^m)) to the unscaled sum over t,j.
    // Setting q to zero picks out just the first row.
    bool integrate(Cell test, Rational p, Rational q, Rational r, Rational s,
                   out Rational[4] weights, out string plan) {
        enum names = ["no","yes","failure","0"];
        auto one = Rational(1);
        foreach_reverse (row; 0 .. start+1) {
            bool tail = row == start;
            Cut[] cuts;
            foreach (line; lines) {
                auto cut = Cut(tail ? line.m : 0,line.at(row));
                if (cut.b > 0 || cut.b == 0 && cut.m > 0) cuts ~= cut;
            }
            // At a crossing, the tied interval is empty. Sample one row
            // later to recover the order immediately after the crossing.
            auto i = row + tail;
            auto prev = test(i,0);
            auto term = "(.base " ~ names[prev] ~ ")";
            auto rate = tail ? q : Rational(0);
            foreach (ref w; weights) w = w*q;
            auto base = p*r/(one-s);
            weights[prev] = weights[prev] + base/(one-rate);
            foreach (cut; ordered(cuts)) {
                if (cut.m < 0 || cut.m > 64 || cut.b > 64) return false;
                auto next = test(i,cut.at(tail));
                if (prev == next) continue;
                auto jump = base*power(s,cut.b)/(one-rate*power(s,cut.m));
                weights[prev] = weights[prev]-jump;
                weights[next] = weights[next]+jump;
                if (weights[prev].words > 512 || weights[next].words > 512) return false;
                term = text("(.jump ",term," ",cut.m," ",cut.b," (",names[next]," - ",names[prev],"))");
                prev = next;
            }
            plan = tail ? term : "(.cons " ~ term ~ "\n      " ~ plan ~ ")";
        }
        plan = "(fun (no yes failure : ℝ) => show Distribution.GeometricGrid.Plan from " ~ plan ~ ")";
        return true;
    }
}

struct GridReport {
    Collected law;
    string tactic, meanTactic;
}

GridReport geometricGrid(Arena a, FunctionResult result, bool markers, bool normalize) {
    auto ty = outcomeType(result,markers);
    auto b = result.bindings;
    if (ty == TypeId.init || ty != b.scalarType(Sort.boolean) || !b.integrateDiscrete())
        return GridReport.init;
    Grid grid;
    grid.read = Reader(a,b);
    grid.marked = markers;
    auto id = result.reduction.output.id;
    Rational p,q,r,s;
    if (!grid.series(id,p,q) || !grid.series(id,r,s)) return GridReport.init;
    auto test = grid.cell(id,markers ? 2 : 1);
    if (!test || !grid.partition()) return GridReport.init;
    Rational[4] weights;
    string plan;
    if (!grid.integrate(test,p,q,r,s,weights,plan)) return GridReport.init;
    auto success = weights[0]+weights[1], mass = success+weights[failed];
    if (mass.words > 512 || normalize && mass.zero) return GridReport.init;
    Points points;
    foreach (i, name; ["(false)","(true)"])
        if (!weights[i].zero) points.add(name,name,weights[i]);
    auto law = points.render("Bool",mass,weights[failed],normalize);
    if (!law.literal.length) return GridReport.init;
    string params;
    foreach (v; [p,q,r,s]) params ~= " (" ~ v.toString ~ ")";
    params ~= "\n    " ~ plan;
    auto kind = markers ? "_marked" : "";
    auto rule = "qsym_grid" ~ kind ~ " (" ~ mass.toString ~ ")";
    string mean;
    if (!normalize || !success.zero) {
        law.mean = (normalize ? weights[1]/success : weights[1]).toString;
        law.score = "fun x => if x then 1 else 0";
        mean = "qsym_grid_mean (" ~ success.toString ~ ")" ~ params;
    }
    return GridReport(law,rule ~ params,mean);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    GridReport grid(string body, bool marked = false, bool normalize = true) {
        FunctionSyntax syntax;
        auto term = "sumD(λ(i:ℕ).scaleD(1/2*(1/2)^i,sumD(λ(j:ℕ).scaleD(1/3*(2/3)^j," ~ body ~ "))))";
        return geometricGrid(a,syntax.run(a,term),marked,normalize);
    }
    assert(grid("δ(i=j)").law.display == "3/4·δ(false)+1/4·δ(true)");
    assert(grid("δ(2*i+1<j)").law.mean == "2/7");
    assert(grid("δ(i+j≤2)").law.mean == "115/216");
    auto checked = grid("if i≠2∧j≠3 then δ(δ(i=j)) else δ(zeroD(𝔹))",true);
    assert(checked.law.error == "137/648" && checked.law.mean == "2/7");
    auto observed = "if i≠2∧j≠3 then δ(i=j) else zeroD(𝔹)";
    assert(grid(observed).law.mean == "2/7");
    assert(grid(observed,false,false).law.mean == "73/324");
    assert(!grid("δ(i*i=j)").tactic.length);
    assert(!grid("δ((i sub 1)=j)").tactic.length);
}
