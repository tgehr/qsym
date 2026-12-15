module qsym.partitionreport;

import qsym.binding : BoundOp;
import qsym.collected : Collected, Points, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Op, Rational;
import qsym.orbit : Reader;
import qsym.report : Report;
import qsym.types : TypeId, TypeKind;
import qsym.uniformreport : Interval, interval;

@safe:

private string arg(Rational q) { return " (" ~ q.toString ~ ")"; }

/// Read every branch before partitioning. The integration semantics is
/// strict at *every* real input, even outside the interval of positive
/// weight. Only a total continuation may discard endpoints of cells.
private struct Partition {
    Reader reader;
    Interval box;
    bool bits;
    Rational[] cuts;
    uint budget = 256;

    bool guard(uint id, Rational x, out bool yes, bool collect) {
        if (!budget) return false;
        --budget;
        auto n = reader.node(id);
        if (n.op == BoundOp.scalar) {
            auto v = reader.a.view(reader.a.at(n.data));
            yes = v.value != 0;
            return v.op == Op.boolLit;
        }
        if (n.op != BoundOp.primitive) return false;
        auto code = reader.a.view(reader.a.at(n.data)).op;
        if (code == Op.not_) {
            if (!guard(n.a,x,yes,collect)) return false;
            yes = !yes;
            return true;
        }
        if (code == Op.and_ || code == Op.or_) {
            bool u,v;
            if (!guard(n.a,x,u,collect) || !guard(n.b,x,v,collect)) return false;
            yes = code == Op.and_ ? u && v : u || v;
            return true;
        }
        if (code != Op.lt && code != Op.le) return false;
        Rational l,r,s,t;
        if (!reader.linear(n.a,l,s) || !reader.linear(n.b,r,t)) return false;
        if (collect && s != t) {
            auto cut = (r-l)/(s-t);
            if (box.lo < cut && cut < box.hi) cuts ~= cut;
        }
        yes = code == Op.lt ? l+s*x < r+t*x : l+s*x <= r+t*x;
        return true;
    }

    bool read(uint id, Rational x, out Rational offset, out Rational slope, out bool reject, bool collect) {
        if (!budget) return false;
        --budget;
        auto n = reader.node(id);
        if (n.op == BoundOp.distributionZero) {
            reject = true;
            return true;
        }
        if (n.op == BoundOp.distributionDirac) {
            if (!bits) return reader.linear(n.a,offset,slope);
            bool y;
            if (!guard(n.a,x,y,collect)) return false;
            offset = Rational(y ? 1 : 0);
            return true;
        }
        if (n.op != BoundOp.conditional) return false;
        bool yes;
        if (!guard(n.a,x,yes,collect)) return false;
        if (collect && !read(n.c,x,offset,slope,reject,true)) return false;
        return read(collect || yes ? n.b : n.c,x,offset,slope,reject,collect);
    }
}

/// On each open cell all affine comparisons have fixed signs. Piecewise
/// affine pushforwards have a uniform density on each nondegenerate image.
/// A constant image contributes an atom, including inside another image.
Report partitionReport(Arena a, FunctionResult result) {
    import std.algorithm : countUntil, sort, uniq, min, max;
    import std.array : array, join;
    auto b = result.bindings;
    auto ty = outcomeType(result,false);
    if (ty == TypeId.init) return Report.init;
    auto kind = b.typePool.view(ty).kind;
    bool bits = kind == TypeKind.boolean;
    if (!bits && kind != TypeKind.real_) return Report.init;
    auto n = b.node(result.reduction.output);
    Interval box;
    if (n.op != BoundOp.distributionBind || !interval(a,b,n.a,box)) return Report.init;
    auto k = b.node(b.at(n.b));
    if (k.op != BoundOp.lambda) return Report.init;
    auto partition = Partition(Reader(a,b),box,bits,[box.lo,box.hi]);
    Rational d,c;
    bool reject;
    if (!partition.read(k.a,box.lo,d,c,reject,true)) return Report.init;
    auto ends = partition.cuts.sort().uniq.array;
    if (ends.length > 17) return Report.init;

    struct Cell {
        Rational d,c;
        bool reject;
    }
    Cell[] parts;
    Rational retained;
    foreach (i; 1 .. ends.length) {
        auto lo = ends[i-1], hi = ends[i];
        // Midpoints select a branch. The certificate proves its formula
        // agrees with the kernel everywhere on the open interval.
        if (!partition.read(k.a,(lo+hi)/Rational(2),d,c,reject,false)) return Report.init;
        parts ~= Cell(d,c,reject);
        if (!reject) retained = retained + (hi-lo);
    }
    if (retained.zero || retained.words > 128) return Report.init;
    auto evidence = retained/box.width;
    Rational mean;
    Points atoms;
    string[] cells, supports, steps;
    Rational[] heights;
    Rational[2] bitMass;
    foreach (i,part; parts) {
        auto lo = ends[i], hi = ends[i+1];
        if (i+1 < parts.length) steps ~= "qsym_partition_join" ~ arg(hi);
        if (part.reject) {
            cells ~= ".zero";
            steps ~= "qsym_partition_reject";
            continue;
        }
        auto p = (hi-lo)/retained;
        c = part.c;
        d = part.d;
        mean = mean + p * (d + c*(lo+hi)/Rational(2));
        if (mean.words > 128) return Report.init;
        if (c.zero) {
            string value = bits ? (d.one ? " (true)" : " (false)") : arg(d);
            if (bits) bitMass[d.one] = bitMass[d.one] + p;
            else atoms.add(value[1..$],value[1..$],p);
            cells ~= "(Distribution.Uniform.Partition.atom" ~ arg(p) ~ value ~ ")";
            steps ~= "qsym_partition_point";
        } else {
            auto u = d+c*lo, v = d+c*hi;
            auto image = Interval(min(u,v),max(u,v));
            // Different branches can have exactly the same image.
            string support = "[" ~ image.lo.toString ~ "≤@axis@∧@axis@≤" ~ image.hi.toString ~ "]";
            auto index = supports.countUntil(support);
            if (index < 0) {
                supports ~= support;
                heights ~= p/image.width;
            } else heights[index] = heights[index] + p/image.width;
            cells ~= "(Distribution.Uniform.Partition.slab" ~ arg(p) ~ image.arguments ~ ")";
            steps ~= "qsym_partition_affine" ~ arg(c) ~ arg(d);
        }
    }
    auto literal = cells[$-1];
    foreach_reverse (cell; cells[0..$-1]) literal = "(.add " ~ cell ~ " " ~ literal ~ ")";
    foreach (i, p; bitMass) if (!p.zero) {
        string value = i ? "(true)" : "(false)";
        atoms.add(value,value,p);
    }
    auto law = atoms.render(bits ? "Bool" : "ℝ",Rational(1),Rational(0),false);
    bool indexed = supports.length != 0;
    if (indexed) {
        string[] pdf;
        foreach (i, term; supports) {
            auto h = heights[i];
            if (!h.one) term ~= "·" ~ (h.integral ? h.toString : "(" ~ h.toString ~ ")");
            pdf ~= term;
        }
        auto sum = pdf.join("+");
        if (pdf.length > 1 || sum[$-1] != ']') sum = "(" ~ sum ~ ")";
        law.display = sum ~ "·λ[@axis@]";
        if (!law.atoms.length) law.density = sum;
        foreach (atom; law.atoms) law.display ~= "+" ~ atom ~ "[@axis@]";
        // A mixture with atoms admits neither a pure PMF nor a pure PDF.
        law.factors = law.values = law.atoms = null;
    }
    law.mass = law.successMass = evidence.toString;
    law.literal = "some " ~ literal;
    law.score = bits ? "fun x => if x then 1 else 0" : "fun x => (x : ℝ)";
    law.mean = mean.toString;
    auto tactic = (bits ? "qsym_partition_discrete" : "qsym_partition") ~ box.arguments ~ arg(evidence) ~ " " ~ literal ~
                  "\n  " ~ steps.join("\n  ");
    return Report(law,bits ? "Normalized" : "BoundedNormalized",tactic,tactic,indexed);
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report image(string body) {
        FunctionSyntax syntax;
        auto result = syntax.run(a,"bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(x:ℝ)." ~ body ~ ")");
        return partitionReport(a,result);
    }

    auto mixed = image("if x<1/2 then δ(x) else δ((3:ℝ))");
    assert(mixed.law.display == "[0≤@axis@∧@axis@≤1/2]·λ[@axis@]+1/2·δ(3)[@axis@]");
    assert(!mixed.law.density.length && !mixed.law.values.length);
    assert(mixed.law.mean == "13/8");
    auto folded = image("if x<1/2 then δ(1-x) else δ(x)");
    assert(folded.law.density == "([1/2≤@axis@∧@axis@≤1]·2)");
    assert(folded.law.mean == "3/4");
    auto observed = image("if x<1/2 then δ(3-2*x) else zeroD(ℝ)");
    assert(observed.law.mass == "1/2" && observed.law.mean == "5/2");
    assert(observed.law.density == "[2≤@axis@∧@axis@≤3]");
    auto bit = image("δ(x≤1/4∨3/4≤x)");
    assert(bit.law.display == "1/2·δ(false)+1/2·δ(true)");
    assert(!image("δ(x*x)").law.literal.length);
    // A non-total branch outside the support cannot be dropped.
    assert(!image("if x<2 then δ(x) else δ(1/x)").law.literal.length);
}
