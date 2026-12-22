module qsym.partitionreport;

import qsym.binding : BoundOp, BoundTerm;
import qsym.collected : Collected, Points, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational;
import qsym.orbit : Reader;
import qsym.report : Report;
import qsym.productmean : ProductMoments;
import qsym.types : TypeId, TypeKind;
import qsym.uniformreport : Interval, interval;

@safe:

private string arg(Rational q) { return " (" ~ q.toString ~ ")"; }

/// Read every branch before partitioning. The integration semantics is
/// strict at *every* real input, even outside the interval of positive
/// weight. Only a total continuation may discard endpoints of cells.
package struct Partition {
    Reader reader;
    Interval box;
    bool bits, integer, product;
    BoundTerm sample;
    string proof;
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
        if (!collect) {
            auto step = code == Builtin.floorR ? "qsym_partition_floor" : "qsym_partition_ceil";
            proof ~= "\n    " ~ step ~ " u" ~ arg(c) ~ arg(d) ~ arg(value);
        }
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
            if (product) {
                sample = point(n.a,x,collect);
                return sample != BoundTerm.init;
            }
            if (integer) return rounded(n.a,x,offset,collect);
            if (!bits) return realImage(n.a,x,offset,slope,collect);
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

// Accumulate points before conditioning, even when different rows
// have coincident outputs or different retained fractions.
private struct Branch {
    Points* points;
    Rational coefficient;
    ProductMoments* moments;
    Rational evidence, scalar;
    string proof, literal;
    uint cells;
}

/// On each open cell all affine comparisons have fixed signs. Piecewise
/// affine pushforwards have a uniform density on each nondegenerate image.
/// Squares use both regular inverse branches. Constant and rounded images
/// contribute atoms, including points inside another branch's density.
Report partitionReport(Arena a, FunctionResult result, bool markers = false) {
    return partitionLeaf(a,result,markers,null);
}

private Report partitionLeaf(Arena a, FunctionResult result, bool markers, Branch* branch) {
    import std.algorithm : sort, uniq, min, max;
    import std.array : array, join;
    auto b = result.bindings;
    auto ty = outcomeType(result,markers);
    if (ty == TypeId.init) return Report.init;
    auto kind = b.typePool.view(ty).kind;
    bool bits = kind == TypeKind.boolean;
    bool integer = kind == TypeKind.integer;
    bool product = kind == TypeKind.tuple || kind == TypeKind.vector;
    bool discrete = bits || integer || product;
    if (!discrete && kind != TypeKind.real_) return Report.init;
    auto n = b.node(result.reduction.output);
    bool wrapped = markers && !discrete && n.op != BoundOp.distributionBind;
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
    auto partition = Partition(Reader(a,b),box,bits,integer,product);
    partition.cuts = [box.lo,box.hi];
    Rational d,c;
    bool reject;
    if (!partition.read(body,box.lo,d,c,reject,true)) return Report.init;
    auto ends = partition.cuts.sort().uniq.array;
    if (ends.length > 17) return Report.init;

    struct Cell {
        Rational d,c;
        bool reject, squared;
        string proof;
        bool weighted;
        Rational rate, shift;
        BoundTerm sample;
    }
    Cell[] parts;
    Rational retained;
    foreach (i; 1 .. ends.length) {
        auto lo = ends[i-1], hi = ends[i];
        // Midpoints select a branch. The certificate proves its formula
        // agrees with the kernel everywhere on the open interval.
        partition.proof = null;
        if (!partition.read(body,(lo+hi)/Rational(2),d,c,reject,false)) return Report.init;
        parts ~= Cell(d,c,reject,partition.squared,partition.proof,partition.weighted,partition.rate,partition.shift,partition.sample);
        if (!reject) retained = retained + (hi-lo)*partition.rate;
    }
    if (retained.zero || retained.words > 128) return Report.init;
    // A filter returning its original sample can retain strict predicates
    // in the displayed density. The bounded-integral certificate uses
    // closed slabs, equivalent up to the finitely many cut points.
    import std.algorithm : all;
    bool filter = !discrete && parts.all!(t => t.reject || t.c.one && t.d.zero && !t.squared && !t.weighted);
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
    string[] cells, steps;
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
    import qsym.product : ProductPrinter;
    auto printer = ProductPrinter(a,b);
    ProductMoments moments;
    Rational[2] bitMass;
    foreach (i,part; parts) {
        auto lo = ends[i], hi = ends[i+1];
        if (i+1 < parts.length) steps ~= "qsym_partition_join" ~ arg(hi);
        if (part.reject) {
            cells ~= ".zero";
            steps ~= "qsym_partition_reject";
            continue;
        }
        auto p = (hi-lo)*part.rate/retained;
        if (part.weighted) steps ~= "qsym_partition_weight" ~ arg(part.rate);
        c = part.c;
        d = part.d;
        auto u = d+c*lo, v = d+c*hi;
        mean = mean + p * (part.squared ? (u*u+u*v+v*v)/Rational(3)+part.shift : (u+v)/Rational(2));
        if (mean.words > 128) return Report.init;
        if (c.zero) {
            string value = bits ? (d.one ? " (true)" : " (false)") : arg(d);
            if (product) {
                string shown, term;
                Rational[] coordinates;
                if (!printer.point(part.sample.id,shown,term,coordinates)) return Report.init;
                moments.add(p,coordinates);
                if (branch) branch.moments.add(branch.coefficient*evidence*p,coordinates);
                if (kind == TypeKind.vector) term = "(" ~ term ~ ")";
                if (!p.zero) atoms.add(shown,term,p,part.sample.id);
                if (branch && !p.zero && !branch.coefficient.zero)
                    branch.points.add(shown,term,branch.coefficient*evidence*p,part.sample.id);
                value = " " ~ term;
            } else if (bits) bitMass[d.one] = bitMass[d.one] + p;
            else if (!p.zero) {
                atoms.add(value[1..$],value[1..$],p);
                if (branch && !branch.coefficient.zero)
                    branch.points.add(value[1..$],value[1..$],branch.coefficient*evidence*p);
            }
            cells ~= "(Distribution.Uniform.Partition.atom" ~ arg(p) ~ value ~ ")";
            if (part.proof.length || product)
                steps ~= "· qsym_partition_integer u" ~ part.proof ~ "\n    qsym_partition_done";
            else steps ~= "qsym_partition_point";
        } else {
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
            auto shift = part.shift.zero ? "" : arg(part.shift);
            cells ~= "(Distribution.Uniform.Partition." ~ law ~ arg(p) ~ image.arguments ~ shift ~ ")";
            steps ~= (part.squared ? "qsym_partition_square" : "qsym_partition_affine") ~ arg(c) ~ arg(d);
        }
    }
    auto literal = cells[$-1];
    foreach_reverse (cell; cells[0..$-1]) literal = "(.add " ~ cell ~ " " ~ literal ~ ")";
    foreach (i, p; bitMass) if (!p.zero) {
        string value = i ? "(true)" : "(false)";
        atoms.add(value,value,p);
        if (branch && !branch.coefficient.zero)
            branch.points.add(value,value,branch.coefficient*evidence*p);
    }
    if (branch) {
        branch.evidence = evidence;
        branch.scalar = branch.coefficient*evidence*mean;
        branch.literal = "(.scale" ~ arg(evidence) ~ " " ~ literal ~ ")";
        branch.proof = "qsym_partition_branch" ~ box.arguments ~ arg(evidence) ~ "\n  " ~ steps.join("\n  ");
        branch.cells = cast(uint)cells.length;
    }
    auto carrier = printer.carrier(ty);
    if (!carrier.length) return Report.init;
    auto law = atoms.render(carrier,Rational(1),Rational(0),false);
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
            auto root = "sqrt(" ~ inside ~ ")⁻¹";
            if (term.root) factor = h.one ? root : "(" ~ root ~ "·" ~ factor ~ ")";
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
    if (product) moments.finish(law,b.typePool,ty,Rational(1));
    else {
        law.score = bits ? "fun x => if x then 1 else 0" : "fun x => (x : ℝ)";
        law.mean = mean.toString;
    }
    auto tactic = (discrete ? "qsym_partition_discrete" : wrapped ? "qsym_marked_partition" : "qsym_partition") ~ box.arguments ~ arg(evidence) ~ " " ~ literal ~
                  "\n  " ~ steps.join("\n  ");
    auto relation = discrete ? "Normalized" :
                    markers ? "MarkedBoundedNormalized" : "BoundedNormalized";
    // Reuse the checked joint law for every score, so the open-cell
    // arguments only have to be replayed once regardless of dimension.
    auto meanTactic = product && !markers ?
        "have h := reported γ ξ ρ\n  rw [sourceSound γ ξ ρ] at h\n  " ~
        "unfold answer displayed at h\n  refine Distribution.Normalized.mean h _ _ ?_\n  " ~
        "qsym_partition_moment" : tactic;
    return Report(law,relation,tactic,meanTactic,indexed);
}

/// Partition the leaves of a finite choice independently. Keep the
/// exact outer presentation in the proof and collect coincident atoms
/// only at the terminal observation. No branch is skipped at zero weight.
package Report partitionMixture(Arena a, ref FunctionResult result, bool markers, bool normalize) {
    import std.array : join;
    auto b = result.bindings;
    auto ty = outcomeType(result,markers);
    if (ty == TypeId.init || !b.integrateContinuous() || !b.integrateDiscrete()) return Report.init;
    auto kind = b.typePool.view(ty).kind;
    if (kind != TypeKind.boolean && kind != TypeKind.integer &&
        kind != TypeKind.tuple && kind != TypeKind.vector) return Report.init;
    auto trial = result;
    auto root = b.node(trial.reduction.output);
    if (root.op == BoundOp.distributionRange) {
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
        if (!sample(root.b) || !b.specializeChoices(trial.reduction)) return Report.init;
        root = b.node(trial.reduction.output);
    }
    if (root.op != BoundOp.distributionAdd && root.op != BoundOp.distributionScale)
        return Report.init;

    enum ns = "Distribution.Uniform.Partition.Mixture.";
    auto read = Reader(a,b);
    auto points = new Points;
    auto moments = new ProductMoments;
    Rational scalar;
    uint count, work = 256, cells;
    string[] steps;
    string carrier;
    bool visit(uint id, Rational p, out string literal, out Rational mass, out string total) {
        if (!work || p.words > 128) return false;
        --work;
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.distributionAdd) {
            string l,r,x,y;
            Rational u,v;
            steps ~= "apply " ~ ns ~ "add";
            if (!visit(n.a,p,l,u,x) || !visit(n.b,p,r,v,y)) return false;
            literal = "(.add " ~ l ~ " " ~ r ~ ")";
            total = "(" ~ x ~ "+" ~ y ~ ")";
            mass = u+v;
            return mass.words <= 128;
        }
        if (n.op == BoundOp.distributionScale) {
            Rational q;
            if (!read.constant(n.a,q) || q < Rational(0)) return false;
            steps ~= "apply " ~ ns ~ "scale" ~ arg(q);
            string child;
            if (!visit(n.b,p*q,child,mass,total)) return false;
            literal = "(.scale" ~ arg(q) ~ " " ~ child ~ ")";
            total = "(" ~ arg(q) ~ "*" ~ total ~ ")";
            mass = mass*q;
            return mass.words <= 128;
        }
        if (n.op != BoundOp.distributionBind) return false;
        auto view = trial;
        view.reduction.output = b.at(id);
        auto branch = new Branch(points,p,moments);
        auto leaf = partitionLeaf(a,view,markers,branch);
        if (!leaf.law.literal.length || !branch.cells || cells+branch.cells > 256) return false;
        cells += branch.cells;
        ++count;
        carrier = leaf.law.leanType;
        mass = branch.evidence;
        scalar = scalar + branch.scalar;
        if (scalar.words > 512) return false;
        total = arg(mass);
        steps ~= branch.proof;
        literal = branch.literal;
        return true;
    }

    string literal,total;
    Rational z;
    if (!visit(trial.reduction.output.id,Rational(1),literal,z,total) || count < 2 || z.zero) return Report.init;
    auto law = points.render(carrier,z,Rational(0),normalize);
    if (!law.literal.length) return Report.init;
    auto proof = "qsym_partition_tree\n  " ~
        "try simp only [Rat.cast_one, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_div, Rat.cast_neg, " ~
        "Int.cast_one, Int.cast_zero, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]\n  ";
    if (normalize) {
        law.literal = "Distribution.scaleValue (some (" ~ z.toString ~ " : ℝ)⁻¹) (some " ~ literal ~ ")";
        proof ~= "refine " ~ ns ~ (markers ? "normalize_tagged" : "normalize_plain") ~
            arg(z) ~ " (by norm_num) (p := " ~ total ~ ") ?_ ?_";
        steps ~= "norm_num";
    } else {
        law.literal = "some " ~ literal;
        proof ~= "refine " ~ ns ~ (markers ? "tagged" : "raw") ~ " (p := " ~ total ~ ") ?_";
    }
    auto divisor = normalize ? z : Rational(1);
    if (kind == TypeKind.vector || kind == TypeKind.tuple)
        moments.finish(law,b.typePool,ty,divisor);
    else {
        law.score = kind == TypeKind.boolean ? "fun x => if x then 1 else 0" : "fun x => (x : ℝ)";
        law.mean = (scalar/divisor).toString;
    }
    auto relation = normalize ? "Normalized" : "TotalEq";
    if (markers) relation = "Uniform.Partition.Mixture.Checked" ~ relation ~ " displayed";
    auto h = "(reported γ ξ ρ)" ~ (markers ? ".2" : "");
    auto meanTactic = (normalize ? "refine " ~ h ~ ".mean _ _ ?_" :
        "refine (" ~ h ~ " _).trans ?_") ~ "\n  unfold displayed average\n  qsym_mixture_moment";
    result.reduction = trial.reduction;
    auto report = Report(law,relation,proof ~ "\n  " ~ steps.join("\n  "),meanTactic,false);
    report.meanFromLaw = true;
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
    // A singleton equality needs a cut even when its result is false
    // throughout both adjacent cells. Read every field at the same x.
    auto joint = image("δ((1/4<x,x=3/4,floor(2*x)))");
    assert(joint.law.display == "1/4·δ(false,false,0)+1/4·δ(true,false,0)+1/2·δ(true,false,1)",
           joint.law.display);
    assert(joint.law.mean == "(3/4,0,1/2)");
    auto exclusive = image("δ((x<1/2,x>1/2))");
    assert(exclusive.law.display == "1/2·δ(true,false)+1/2·δ(false,true)");
    assert(exclusive.law.mean == "(1/2,1/2)");
    assert(!image("δ((x<1/2,1/x))").law.literal.length);
    auto floor = image("δ(2*floor(2*x))");
    assert(floor.law.display == "1/2·δ(0)+1/2·δ(2)" && floor.law.mean == "1");
    auto signed = image("δ(δ(floor(-2*x)))",true);
    assert(signed.law.display == "1/2·δ(-1)+1/2·δ(-2)");
    assert(signed.law.mean == "-3/2" && signed.law.error == "0");
    auto ceiling = image("δ(ceil(2*x))");
    assert(ceiling.law.display == "1/2·δ(1)+1/2·δ(2)");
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
    // A non-total branch outside the support cannot be dropped.
    assert(!image("if x<2 then δ(x) else δ(1/x)").law.literal.length);
}
