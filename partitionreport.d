module qsym.partitionreport;

import qsym.binding : Bindings, BoundOp, BoundTerm;
import qsym.collected : Collected, Points, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational, Sort;
import qsym.orbit : Reader;
import qsym.report : ObservedTerms, Report;
import qsym.types : TypeKind;
import qsym.uniformreport : Interval, interval;

@safe:

private string arg(Rational q) { return " (" ~ q.toString ~ ")"; }

/// Read every branch before partitioning. The integration semantics is
/// strict at *every* real input, even outside the interval of positive
/// weight. Only a total continuation may discard endpoints of cells.
package struct Partition {
    Reader reader;
    Interval box;
    bool discrete; // the coordinates of points are truth values and integers
    bool marks;    // points stand under a second Dirac measure
    BoundTerm sample;
    bool failed;   // a mark without a point
    bool squared, weighted;
    Rational rate, shift;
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
        // Equality is represented by the negation of a nonzero test.
        // Cut at the root even if the sign on both sides is the same.
        if (code != Op.lt && code != Op.le && code != Op.nonzero) return false;
        Rational l,r,s,t;
        if (!reader.linear(n.a,l,s) || code != Op.nonzero && !reader.linear(n.b,r,t)) return false;
        if (collect && s != t) {
            auto cut = (r-l)/(s-t);
            if (box.lo < cut && cut < box.hi) cuts ~= cut;
        }
        yes = code == Op.nonzero ? !(l+s*x).zero : code == Op.lt ? l+s*x < r+t*x : l+s*x <= r+t*x;
        return true;
    }

    // A rounded affine coordinate changes only at inverse integer
    // boundaries. Collect them before evaluating combinations, so repeated
    // occurrences always share the same sample and the same partition.
    bool rounded(uint id, Rational x, out Rational value, bool collect) {
        import qsym.number : BigInt;
        import std.algorithm : min, max;
        if (!budget) return false;
        --budget;
        if (reader.constant(id,value)) return value.integral;
        auto n = reader.node(id);
        if (n.op != BoundOp.primitive) return false;
        auto op = reader.a.view(reader.a.at(n.data));
        if (op.op != Op.builtin) return false;
        auto code = cast(Builtin)op.value;
        if (code == Builtin.addZ || code == Builtin.mulZ) {
            Rational l,r;
            if (!rounded(n.a,x,l,collect) || !rounded(n.b,x,r,collect)) return false;
            value = code == Builtin.addZ ? l+r : l*r;
            return value.words <= 128;
        }
        if (code != Builtin.floorR && code != Builtin.ceilR) return false;
        Rational d,c;
        if (!reader.linear(n.a,d,c)) return false;
        Rational floor(Rational t) {
            auto m = t.numerator/t.denominator;
            if (t.numerator%t.denominator < 0) --m;
            return Rational(m,BigInt(1));
        }
        if (collect && !c.zero) {
            auto u = c*box.lo+d, v = c*box.hi+d;
            for (auto q = floor(min(u,v))+Rational(1); q < max(u,v); q = q+Rational(1)) {
                if (cuts.length > 64) return false;
                cuts ~= (q-d)/c;
            }
        }
        auto t = c*x+d;
        value = code == Builtin.floorR ? floor(t) : -floor(-t);
        return true;
    }

    // Partition all coordinates together. Independent partitions would
    // lose the correlation between tests and rounding of the same draw.
    BoundTerm point(uint id, Rational x, bool collect) {
        import qsym.ir : Number, Sort;
        if (!budget) return BoundTerm.init;
        --budget;
        auto b = reader.b, ctx = b.empty(), ty = b.type(b.at(id));
        auto kind = b.typePool.view(ty).kind;
        if (kind == TypeKind.boolean) {
            bool bit;
            if (!guard(id,x,bit,collect)) return BoundTerm.init;
            return b.scalar(ctx,reader.a.boolean(bit));
        }
        if (kind == TypeKind.integer) {
            Rational z;
            if (!rounded(id,x,z,collect)) return BoundTerm.init;
            return b.scalar(ctx,reader.a.number(Number(z),Sort.integer));
        }
        auto n = reader.node(id);
        BoundTerm[] fields;
        while (n.op == BoundOp.pair || n.op == BoundOp.vectorCons) {
            auto field = point(n.a,x,collect);
            if (field == BoundTerm.init) return BoundTerm.init;
            fields ~= field;
            n = reader.node(n.b);
        }
        if (!fields.length || n.op != BoundOp.vectorNil) return BoundTerm.init;
        return b.tuple(ctx,fields,ty);
    }

    // A likelihood can be constant on cells of the same partition. Read
    // the whole expression first, even if a mask is always false here.
    bool score(uint id, Rational x, out Rational value, bool collect) {
        if (!budget) return false;
        --budget;
        if (reader.constant(id,value)) return value >= Rational(0);
        auto n = reader.node(id);
        if (n.op != BoundOp.primitive) return false;
        auto op = reader.a.view(reader.a.at(n.data));
        if (op.op == Op.builtin && op.value >= Builtin.castNZ && op.value <= Builtin.castQR)
            return score(n.a,x,value,collect);
        if (op.op == Op.mask) {
            bool yes;
            if (!guard(n.a,x,yes,collect) || !score(n.b,x,value,collect)) return false;
            if (!yes) value = Rational(0);
            return true;
        }
        if (op.op != Op.add && op.op != Op.mul) return false;
        Rational l,r;
        if (!score(n.a,x,l,collect) || !score(n.b,x,r,collect)) return false;
        value = op.op == Op.mul ? l*r : l+r;
        return value.words <= 128;
    }

    // Collect the cuts of all subexpressions before using a branch.
    // Coefficients on a cell may themselves depend on comparison masks.
    // No guard licenses discarding a partial subexpression.
    bool affineCell(uint id, Rational x, out Rational d, out Rational c, bool collect) {
        if (!budget) return false;
        --budget;
        if (reader.linear(id,d,c)) return true;
        auto n = reader.node(id);
        if (n.op != BoundOp.primitive) return false;
        auto op = reader.a.view(reader.a.at(n.data));
        if (op.op == Op.builtin && op.value >= Builtin.castNZ && op.value <= Builtin.castQR)
            return affineCell(n.a,x,d,c,collect);
        if (op.op == Op.mask) {
            bool yes;
            if (!guard(n.a,x,yes,collect) || !affineCell(n.b,x,d,c,collect)) return false;
            if (!yes) d = c = Rational(0);
            return true;
        }
        if (op.op != Op.add && op.op != Op.mul) return false;
        Rational l,m,r,t;
        if (!affineCell(n.a,x,l,m,collect) || !affineCell(n.b,x,r,t,collect)) return false;
        if (op.op == Op.add) {
            d = l+r;
            c = m+t;
        } else {
            if (!m.zero && !t.zero) return false;
            d = l*r;
            c = l*t+m*r;
        }
        return d.words <= 128 && c.words <= 128;
    }

    bool realImage(uint id, Rational at, out Rational offset, out Rational slope, bool collect) {
        import qsym.affinedensity : closedCoordinate;
        import qsym.ir : Sort, Term;
        import qsym.polynomial : rationalShiftedSquare;
        squared = false;
        shift = Rational(0);
        if (reader.linear(id,offset,slope)) return true;
        // Try the existing square recognizer independently. It reads
        // polynomials without masks and does not need a cell decomposition.
        auto remaining = budget;
        auto a = reader.a;
        auto x = a.variable(Sort.real_,0);
        auto y = closedCoordinate(a,reader,budget,id,x);
        if (y == Term.init || !rationalShiftedSquare(a,y,x,slope,offset,shift)) {
            budget = remaining;
            shift = Rational(0);
            return affineCell(id,at,offset,slope,collect);
        }
        squared = true;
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
        weighted = n.op == BoundOp.distributionScale;
        rate = Rational(1);
        if (weighted) {
            if (!score(n.a,x,rate,collect)) return false;
            n = reader.node(n.b);
            if (n.op != BoundOp.distributionDirac) return false;
        }
        if (n.op == BoundOp.distributionDirac) {
            if (marks) {
                n = reader.node(n.a);
                failed = n.op == BoundOp.distributionZero;
                if (failed) return true;
                if (n.op != BoundOp.distributionDirac) return false;
            }
            if (!discrete) return realImage(n.a,x,offset,slope,collect);
            sample = point(n.a,x,collect);
            return sample != BoundTerm.init;
        }
        if (n.op != BoundOp.conditional) return false;
        bool yes;
        if (!guard(n.a,x,yes,collect)) return false;
        if (collect && !read(n.c,x,offset,slope,reject,true)) return false;
        return read(collect || yes ? n.b : n.c,x,offset,slope,reject,collect);
    }
}

/// The numbers where a program divides the range of its draw, or nothing.
private Rational[] divide(ref Partition partition, uint body) {
    import std.algorithm : sort, uniq;
    import std.array : array;
    partition.cuts = [partition.box.lo,partition.box.hi];
    Rational d,c;
    bool reject;
    if (!partition.read(body,partition.box.lo,d,c,reject,true)) return null;
    auto ends = partition.cuts.sort().uniq.array;
    return ends.length > 17 ? null : ends;
}

/// A uniform draw whose image has finitely many points. Tests of these points
/// do not tell it from the program `law`, which adds them one after the other.
package struct FiniteDraw {
    BoundTerm law;
    string proof; // the term of `NullRows.Pruning`
}

/// Spell out a finite choice of programs that draw real numbers.
package bool spellChoices(ref FunctionResult result) {
    auto b = result.bindings;
    if (b is null || !b.integrateContinuous() || !b.integrateDiscrete()) return false;
    auto root = b.node(result.reduction.output);
    if (root.op != BoundOp.distributionRange) return false;
    uint work = 4096;
    bool sample(uint id) {
        if (!work) return false;
        --work;
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.distributionLebesgue) return true;
        foreach (child; [n.a,n.b,n.c])
            if (child != uint.max && sample(child)) return true;
        return false;
    }
    return sample(root.b) && b.specializeChoices(result.reduction);
}

package FiniteDraw finiteDraw(Arena a, Bindings b, uint id, bool marks) {
    import qsym.cutproof : FiniteImage, TestedDraw, cutNames, drawWeight, numbers;
    import std.array : join;
    auto n = b.node(b.at(id));
    Interval box;
    if (n.op != BoundOp.distributionBind || !interval(a,b,n.a,box)) return FiniteDraw.init;
    auto type = b.typePool.view(b.type(b.at(id))).fields[0];
    if (marks) type = b.typePool.view(type).fields[0];
    auto kind = b.typePool.view(type).kind;
    if (kind != TypeKind.boolean && kind != TypeKind.integer && kind != TypeKind.tuple && kind != TypeKind.vector) return FiniteDraw.init;
    auto k = b.node(b.at(n.b));
    if (k.op != BoundOp.lambda) return FiniteDraw.init;
    auto partition = Partition(Reader(a,b),box,true,marks);
    auto ends = divide(partition,k.a);
    if (!ends.length) return FiniteDraw.init;
    auto image = FiniteImage(a,b,marks);
    foreach (i; 1 .. ends.length) {
        auto lo = ends[i-1], hi = ends[i];
        Rational d,c;
        bool reject;
        partition.sample = BoundTerm.init;
        partition.failed = false;
        // Midpoints select a branch. The proof decides every test on the
        // whole open interval.
        if (!partition.read(k.a,(lo+hi)/Rational(2),d,c,reject,false)) return FiniteDraw.init;
        if (reject) image.reject();
        else image.add((hi-lo)*partition.rate/box.width,partition.sample);
    }
    auto tested = TestedDraw.read(a,b,n.b,true,marks);
    auto weight = drawWeight(a,b,n.a,box);
    if (!tested.known || !weight.length) return FiniteDraw.init;
    return FiniteDraw(image.program(b.type(b.at(id))),"(" ~ cutNames ~ (marks ? "Image.pruneMarks " : "Image.prune ") ~ tested.pack ~ "\n    " ~ tested.data ~ " " ~
        box.range ~ " " ~ numbers(ends) ~ "\n    [" ~ image.entries.join(", ") ~ "] rfl\n    " ~ weight ~ "\n    " ~ tested.proof ~ "\n    " ~ image.proof ~ ")");
}

/// On each open cell all affine comparisons have fixed signs. Piecewise
/// affine pushforwards have a uniform density on each nondegenerate image.
/// Squares use both regular inverse branches. Constant images contribute
/// atoms, including points inside another branch's density.
Report partitionReport(Arena a, FunctionResult result, bool markers = false) {
    import qsym.cutproof : TestedDraw, cutNames, drawWeight, numbers;
    import qsym.drawdata : Definitions;
    import qsym.product : ProductPrinter;
    import qsym.realterm : RealTerms, rationalForm;
    import std.algorithm : all, max, min;
    import std.array : join;
    auto b = result.bindings;
    auto ty = outcomeType(result,markers);
    if (ty != b.scalarType(Sort.real_)) return Report.init;
    auto n = b.node(result.reduction.output);
    // A normalized sample may leave neutral scales and a failure of weight zero.
    bool wrapped = markers && n.op != BoundOp.distributionBind;
    if (wrapped) {
        import qsym.gaussianreport : markedSample;
        n = markedSample(Reader(a,b),result.reduction.output.id);
    }
    Interval box;
    if (n.op != BoundOp.distributionBind || !interval(a,b,n.a,box)) return Report.init;
    auto k = b.node(b.at(n.b));
    if (k.op != BoundOp.lambda) return Report.init;
    auto body = k.a;
    if (markers) {
        auto mark = b.node(b.at(body));
        if (mark.op != BoundOp.distributionDirac ||
            b.node(b.at(mark.a)).op != BoundOp.distributionDirac) return Report.init;
        body = mark.a;
    }
    auto partition = Partition(Reader(a,b),box);
    auto ends = divide(partition,body);
    if (!ends.length) return Report.init;

    struct Cell {
        Rational d,c;
        bool reject, squared, weighted;
        Rational rate, shift;
    }
    Cell[] parts;
    Rational retained;
    foreach (i; 1 .. ends.length) {
        auto lo = ends[i-1], hi = ends[i];
        Rational d,c;
        bool reject;
        // Midpoints select a branch. The certificate proves its formula
        // agrees with the kernel everywhere on the open interval.
        if (!partition.read(body,(lo+hi)/Rational(2),d,c,reject,false)) return Report.init;
        parts ~= Cell(d,c,reject,partition.squared,partition.weighted,partition.rate,partition.shift);
        if (!reject) retained = retained + (hi-lo)*partition.rate;
    }
    if (retained.zero || retained.words > 128) return Report.init;
    // A filter returning its original sample can retain strict predicates
    // in the displayed density. The bounded-integral certificate uses
    // closed slabs, equivalent up to the finitely many cut points.
    bool filter = parts.all!(t => t.reject || t.c.one && t.d.zero && !t.squared && !t.weighted);
    string comparison(size_t j) {
        if (filter) {
            auto probe = partition;
            Rational offset, slope;
            bool excluded;
            if (probe.read(body,ends[j],offset,slope,excluded,false) && excluded) return "<";
        }
        return "≤";
    }
    auto evidence = retained/box.width;
    Rational mean;
    Points atoms;
    string[] cells, shares;
    struct Density {
        string support;
        Rational height;
        bool root;
        Rational shift;
    }
    Density[] components;
    void addDensity(string support, Rational h, bool root = false, Rational shift = Rational.init) {
        if (h.zero) return;
        foreach (ref term; components) if (term.support == support && term.root == root && term.shift == shift) {
            term.height = term.height + h;
            return;
        }
        components ~= Density(support,h,root,shift);
    }
    // A positive target has up to two preimages. Each regular sheet
    // contributes 1/(2√y), even if the two target intervals overlap.
    void sheet(Rational l, Rational h, Rational factor, Rational shift) {
        if (h <= Rational(0)) return;
        auto lower = l <= Rational(0) ? shift.toString ~ "<" : (l*l+shift).toString ~ "≤";
        addDensity("[" ~ lower ~ "@axis@∧@axis@≤" ~ (h*h+shift).toString ~ "]",factor,true,shift);
    }
    string number(Rational q) { return " " ~ rationalForm(q).term; }
    foreach (i,part; parts) {
        auto lo = ends[i], hi = ends[i+1];
        if (part.reject) {
            cells ~= ".zero";
            shares ~= ".zero";
            continue;
        }
        auto p = (hi-lo)*part.rate/retained, c = part.c, d = part.d;
        auto u = d+c*lo, v = d+c*hi;
        mean = mean + p * (part.squared ? (u*u+u*v+v*v)/Rational(3)+part.shift : (u+v)/Rational(2));
        if (mean.words > 128) return Report.init;
        if (c.zero) {
            if (!p.zero) atoms.add("(" ~ d.toString ~ ")","(" ~ d.toString ~ ")",p);
            cells ~= "(Distribution.Uniform.Partition.atom" ~ arg(p) ~ arg(d) ~ ")";
            shares ~= ".atom" ~ number(p) ~ number(d);
            continue;
        }
        auto image = Interval(min(u,v),max(u,v));
        auto h = p/image.width;
        if (part.squared) {
            sheet(image.lo,image.hi,h/Rational(2),part.shift);
            sheet(-image.hi,-image.lo,h/Rational(2),part.shift);
        } else {
            addDensity("[" ~ image.lo.toString ~ comparison(i) ~ "@axis@∧@axis@" ~
                       comparison(i+1) ~ image.hi.toString ~ "]",h);
        }
        auto law = !part.squared ? "slab" : part.shift.zero ? "squared" : "shiftedSquare";
        cells ~= "(Distribution.Uniform.Partition." ~ law ~ arg(p) ~ image.arguments ~ (part.shift.zero ? "" : arg(part.shift)) ~ ")";
        shares ~= (part.squared ? ".square" : ".slab") ~ number(p) ~ " " ~ image.range ~ (part.squared ? number(part.shift) ~ number(c) ~ number(d) : "");
    }
    auto literal = cells[$-1];
    foreach_reverse (cell; cells[0..$-1]) literal = "(.add " ~ cell ~ " " ~ literal ~ ")";
    auto law = atoms.render("ℝ",Rational(1),Rational(0),false);
    bool indexed = components.length != 0;
    if (indexed) {
        string[] pdf;
        foreach (term; components) {
            auto h = term.height;
            auto inside = "@axis@";
            if (!term.shift.zero) {
                auto offset = -term.shift;
                auto scale = (h*h).inverse;
                // Move a rational prefactor under the root when this clears
                // both denominators.
                if (scale.integral && (scale*offset).integral && !scale.one) {
                    inside = scale.toString ~ "·" ~ inside;
                    offset = scale*offset;
                    h = Rational(1);
                }
                inside ~= (offset > Rational(0) ? "+" : "") ~ offset.toString;
            }
            auto factor = h.integral ? h.toString : "(" ~ h.toString ~ ")";
            auto root_ = "sqrt(" ~ inside ~ ")⁻¹";
            if (term.root) factor = h.one ? root_ : "(" ~ root_ ~ "·" ~ factor ~ ")";
            pdf ~= term.support ~ (!term.root && h.one ? "" : "·" ~ factor);
        }
        auto sum = pdf.join("+");
        if (pdf.length > 1 || components[0].root || !components[0].height.one) sum = "(" ~ sum ~ ")";
        law.display = sum ~ "·λ[@axis@]";
        if (!law.atoms.length) law.density = sum;
        foreach (atom; law.atoms) law.display ~= "+" ~ atom ~ "[@axis@]";
        // A mixture with atoms admits neither a pure PMF nor a pure PDF.
        law.factors = law.values = law.atoms = null;
    }
    law.mass = law.successMass = evidence.toString;
    law.literal = "some " ~ literal;
    law.score = "fun x => (x : ℝ)";
    law.mean = mean.toString;

    auto tested = TestedDraw.read(a,b,n.b,false,markers);
    auto weight = drawWeight(a,b,n.a,box);
    if (!tested.known || !weight.length) return Report.init;
    Definitions definitions;
    enum point = "(.point ";
    auto image = markers ? definitions.add("point","RealTerm.Piece",tested.data[point.length .. $-1]) :
        definitions.add("image",cutNames ~ "Image RealTerm.Piece",tested.data);
    auto list = definitions.add("shares","List " ~ cutNames ~ "Share","[" ~ shares.join(", ") ~ "]");
    auto data = image ~ " " ~ box.range ~ (markers ? "" : number(evidence)) ~ " " ~ numbers(ends) ~ " " ~ list;
    auto rule = "(" ~ cutNames ~ (markers ? "marked_" : "Image.");
    auto terms = new ObservedTerms(rule ~ "report " ~ data ~ " rfl)",rule ~ "mean " ~ data ~ number(mean) ~ " rfl)");
    terms.definitions = definitions.code;
    terms.value = markers ? "(" ~ cutNames ~ "marked " ~ image ~ " " ~ box.range ~ ")" : "(" ~ image ~ ".law " ~ box.range ~ ")";
    terms.evaluation = "(Known.same (Known.bind" ~ (markers ? "Law" : "Real") ~ " (Known.density " ~ weight ~ ")\n      " ~ tested.proof ~ ") rfl)";
    if (wrapped) {
        import qsym.cutproof : neutral;
        neutral(a,b,result.reduction.output.id,terms);
    }
    auto report = Report(law,markers ? "MarkedBoundedNormalized" : "BoundedNormalized",null,null,indexed);
    report.terms = terms;
    return report;
}

unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report image(string body, bool markers = false) {
        FunctionSyntax syntax;
        auto result = syntax.run(a,"bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(x:ℝ)." ~ body ~ ")");
        return partitionReport(a,result,markers);
    }
    // Truth values and integers make a finite law.
    Collected finite(string body, bool markers = false) {
        import qsym.zerodensity : nullPruning, zeroDensityCollected;
        FunctionSyntax syntax;
        BoundTerm kept;
        auto result = syntax.run(a,"bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(x:ℝ)." ~ body ~ ")");
        auto law = zeroDensityCollected(a,result,markers,true,kept);
        assert(!law.literal.length || nullPruning(a,result,markers).length);
        return law;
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
    auto bit = finite("δ(x≤1/4∨3/4≤x)");
    assert(bit.display == "1/2·δ(true)+1/2·δ(false)",bit.display);
    // A singleton equality needs a cut even when its result is false
    // throughout both adjacent cells. Read every field at the same x.
    auto joint = finite("δ((1/4<x,x=3/4,floor(2*x)))");
    assert(joint.display == "1/4·δ(false,false,0)+1/4·δ(true,false,0)+1/2·δ(true,false,1)",joint.display);
    assert(joint.mean == "(3/4,0,1/2)");
    auto exclusive = finite("δ((x<1/2,x>1/2))");
    assert(exclusive.display == "1/2·δ(true,false)+1/2·δ(false,true)");
    assert(exclusive.mean == "(1/2,1/2)");
    assert(!finite("δ((x<1/2,1/x))").literal.length);
    auto floor = finite("δ(2*floor(2*x))");
    assert(floor.display == "1/2·δ(0)+1/2·δ(2)" && floor.mean == "1");
    auto signed = finite("δ(δ(floor(-2*x)))",true);
    assert(signed.display == "1/2·δ(-1)+1/2·δ(-2)",signed.display);
    assert(signed.mean == "-3/2" && signed.error == "0");
    // A mark without a point is a failure.
    auto partly = finite("if x<1/3 then δ(zeroD(ℤ)) else δ(δ(ceil(x)))",true);
    assert(partly.display == "2/3·δ(1)" && partly.error == "1/3",partly.display);
    auto ceiling = finite("δ(ceil(2*x))");
    assert(ceiling.display == "1/2·δ(1)+1/2·δ(2)");
    // A bare Dirac becomes a pushforward before partitionReport runs.
    // Exercise both a retained bind and the checked outcome wrapper.
    foreach (marked; [false,true]) {
        string point(string value) {
            return marked ? "δ(δ(" ~ value ~ "))" : "bindD(δ(" ~ value ~ "),λ(y:ℝ).δ(y))";
        }
        auto masks = image(point("[x<1/2]*(1-x)+[1/2≤x]*x"),marked);
        assert(masks.law.density == folded.law.density && masks.law.mean == folded.law.mean);
        assert(!image(point("[x<0]*(1/x)+x"),marked).law.literal.length);
    }
    auto likelihood = image("scaleD([x<1/2]*(1/3:ℝ),δ((8:ℝ)))");
    assert(likelihood.law.mass == "1/6" && likelihood.law.mean == "8");
    assert(likelihood.law.display == "δ(8)");
    auto weighted = image("scaleD([0≤x∧x≤3/4]*(1/2:ℝ),δ(2*x))");
    assert(weighted.law.mass == "3/8" && weighted.law.mean == "3/4");
    assert(weighted.law.density == "([0≤@axis@∧@axis@≤3/2]·(2/3))");
    auto square = image("bindD(δ(x*x),λ(y:ℝ).δ(y))");
    assert(square.law.density == "([0<@axis@∧@axis@≤1]·(sqrt(@axis@)⁻¹·(1/2)))");
    assert(square.law.mean == "1/3");
    auto sheets = image("bindD(δ((2*x-1)^2),λ(y:ℝ).δ(y))");
    assert(sheets.law.density == square.law.density && sheets.law.mean == square.law.mean);
    auto product = image("bindD(δ(x*(x+1)),λ(y:ℝ).δ(y))");
    assert(product.law.density == "([0≤@axis@∧@axis@≤2]·sqrt(4·@axis@+1)⁻¹)");
    assert(product.law.mean == "5/6");
    assert(!image("δ(x*x*x)").law.literal.length);
    // A sample behind neutral scales, beside a failure without weight.
    FunctionSyntax syntax;
    auto wrapped = syntax.run(a,"bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(x:ℝ).δ(δ(x*x)))");
    auto b = wrapped.bindings, ctx = b.empty();
    BoundTerm scaled(long q, BoundTerm x) {
        import qsym.ir : Number;
        return b.distribution(ctx,BoundOp.distributionScale,[b.scalar(ctx,a.number(Number(q),Sort.real_)),x]);
    }
    auto failure = b.distribution(ctx,BoundOp.distributionDirac,[b.distribution(ctx,BoundOp.distributionZero,[],b.scalarType(Sort.real_))]);
    auto draw = wrapped.reduction.output;
    wrapped.reduction.output = b.distribution(ctx,BoundOp.distributionAdd,[scaled(1,draw),scaled(0,failure)]);
    auto beside = partitionReport(a,wrapped,true);
    assert(beside.law.density == square.law.density && beside.law.mean == "1/3");
    assert(beside.terms.claim.length && beside.terms.mean.length);
    wrapped.reduction.output = b.distribution(ctx,BoundOp.distributionAdd,[scaled(1,draw),scaled(1,failure)]);
    assert(!partitionReport(a,wrapped,true).law.literal.length);
    // A non-total branch outside the support cannot be dropped.
    assert(!image("if x<2 then δ(x) else δ(1/x)").law.literal.length);
}
