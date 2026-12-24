module qsym.indexprogram;

import qsym.binding : Bindings, BoundOp, BoundTerm;
import qsym.cutproof : FiniteImage;
import qsym.evaluation : Evaluation;
import qsym.ir : Arena, Builtin, Number, Op, Rational, Sort;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.orbit : Reader, power;
import qsym.partitionreport : FiniteDraw;
import qsym.product : ProductPrinter;
import qsym.realterm : RealForm, RealTerms, rationalForm;
import qsym.types : TypeKind;
import std.array : join, replace;
import std.conv : text;

@safe:

private enum ns = "Distribution.Index.";
private Rational one() { return Rational(1); }

/// The greatest integer below a number, unless it is too large.
private bool floor(Rational x, out long n) {
    enum limit = 1L << 40;
    auto m = x.numerator/x.denominator;
    if (x.numerator%x.denominator < 0) --m;
    if (m > limit || m < -limit) return false;
    n = m.toLong();
    return true;
}

/// An expression u·i + v·j + w in two indices.
private struct Affine {
    Rational u, v, w;
    int sign(long i, long j) const {
        auto x = u*Rational(i) + v*Rational(j) + w;
        return x.zero ? 0 : x < Rational(0) ? -1 : 1;
    }
}

/// A condition on the indices, with its data.
private struct Test {
    enum Kind { known, below, most, apart, not, both, either }
    Kind kind;
    bool value;  // of a known one
    Affine form; // is less than zero, at most zero, or not zero
    Test* a, b;
    string data;

    bool at(long i, long j) const {
        final switch (kind) {
            case Kind.known: return value;
            case Kind.below: return form.sign(i,j) < 0;
            case Kind.most: return form.sign(i,j) <= 0;
            case Kind.apart: return form.sign(i,j) != 0;
            case Kind.not: return !a.at(i,j);
            case Kind.both: return a.at(i,j) && b.at(i,j);
            case Kind.either: return a.at(i,j) || b.at(i,j);
        }
    }
    // What the sign of the form has to be for a comparison to keep its truth.
    private char mark(long i, long j) const {
        auto s = form.sign(i,j);
        return kind == Kind.apart ? "-0+"[s+1] : at(i,j) ? 't' : 'f';
    }
}

/// A coordinate of a point: a truth value, an integer, or the number of a
/// constant in a list.
private struct Digit {
    Test* bit;
    Affine whole;
    bool constant;
    Sort sort;
    string data;
    BoundTerm value; // of a constant
}

/// A line m·t + b for the second index.
private struct Line {
    long m, b;
    string data() const { return text("(",m,", ",b,")"); }
}

/// A program over the indices that have been drawn, as in `Index.Prog`.
private struct Node {
    enum Kind { reject, point, scale, choose, add, sum }
    Kind kind;
    Test* test;
    Rational c, x, y;     // a weight c·xⁱ·yʲ
    string weight;        // and its data
    Digit[] digits;       // of a point
    uint term;
    bool failed;          // a mark without a point
    bool alone;           // a point that is no part of the data
    Test*[] tests;        // the comparisons below a sum
    bool graded;          // points there have the second index in a coordinate
    Line[][] cuts;        // where it is divided, for every part of the first index
    Node* a, b;
    bool marks;

    string data() const {
        final switch (kind) {
            case Kind.reject: return ".reject";
            case Kind.point:
                if (alone) return "(.point ())";
                if (failed) return "(.point none)";
                string[] d;
                foreach (ref x; digits) d ~= x.data;
                auto all = "[" ~ d.join(", ") ~ "]";
                return "(.point " ~ (marks ? "(some " ~ all ~ ")" : all) ~ ")";
            case Kind.scale: return "(.scale " ~ weight ~ " " ~ a.data ~ ")";
            case Kind.choose: return "(.choose " ~ test.data ~ " " ~ a.data ~ " " ~ b.data ~ ")";
            case Kind.add: return "(.add " ~ a.data ~ " " ~ b.data ~ ")";
            case Kind.sum:
                string[] parts;
                foreach (c; cuts) parts ~= listed(c);
                return "(.sum [" ~ parts.join(", ") ~ "] " ~ a.data ~ ")";
        }
    }
    static string listed(const Line[] lines) {
        string[] l;
        foreach (x; lines) l ~= x.data;
        return "[" ~ l.join(", ") ~ "]";
    }
}

/// Reads programs over one or two natural indices into data, and proves for all
/// indices that a program is what its data say. A single index is the second
/// one of two, behind a zero.
private struct Programs {
    Arena a;
    Bindings b;
    bool marks;
    private bool single;
    private Reader reader;
    private OpenEvaluation tests, weights;
    private string[] indices;    // that are in scope, the innermost last
    private Test*[] first;       // comparisons outside of the second sum
    private Node*[] sums;        // over the second index
    private Node* inner;
    private string pack;         // a point from the readings of its digits
    private string named;        // of a single index
    private bool alone;          // all points are this term, and no part of the data
    private uint term = uint.max;
    private string[][] constants; // the values that a coordinate has as a constant
    private uint budget = 512;

    this(Arena a, Bindings b, bool marks) {
        this.a = a; this.b = b; this.marks = marks;
        reader = Reader(a,b);
        tests = OpenEvaluation(a,b,new RealTerms,null);
        weights = OpenEvaluation(a,b,new RealTerms,null);
    }

    private void push() {
        if (single) tests.reals.atom("((0 : ℕ) : ℝ)","((0 : ℕ) : ℝ)",null);
        auto x = named.length ? named : indices.length || single ? "j" : "i";
        indices ~= x;
        tests.variables ~= tests.exactVariable(x,Sort.natural);
        weights.variables ~= weights.exactVariable(x,Sort.natural);
    }
    private void pop(size_t scoped, size_t weighed) {
        indices.length--;
        tests.variables.length--;
        weights.variables.length--;
        tests.reals.forget(scoped);
        weights.reals.forget(weighed);
    }

    private bool affine(uint id, out Affine f) {
        Reader.Affine x;
        auto n = cast(uint)indices.length;
        if (!reader.affine(id,n,x)) return false;
        f.w = x.offset;
        if (n == 2 || n && single) f.v = x.slope[0];
        if (n == 2 || n && !single) f.u = x.slope[n-1];
        foreach (q; [f.u,f.v,f.w]) if (q.words > 4) return false;
        return true;
    }

    private Test* test(uint id, out string proof) {
        auto x = tests.term(id);
        // The indices are the only numbers that a condition compares.
        if (x.kind != OpenValue.Kind.truth || tests.reals.atoms.length > indices.length + single) return null;
        auto t = condition(id);
        if (t is null) return null;
        t.data = x.data;
        proof = x.proof;
        return t;
    }
    private Test* condition(uint id) {
        if (!budget) return null;
        --budget;
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.scalar) {
            auto v = a.view(a.at(n.data));
            return v.op == Op.boolLit ? new Test(Test.Kind.known,v.value != 0) : null;
        }
        if (n.op != BoundOp.primitive) return null;
        auto op = a.view(a.at(n.data));
        if (op.op == Op.not_ || op.op == Op.and_ || op.op == Op.or_) {
            auto x = condition(n.a), y = op.op == Op.not_ ? x : condition(n.b);
            return x is null || y is null ? null : new Test(op.op == Op.not_ ? Test.Kind.not : op.op == Op.and_ ? Test.Kind.both : Test.Kind.either,false,Affine.init,x,y);
        }
        auto code = op.op == Op.builtin ? cast(Builtin)op.value : Builtin.invalid;
        auto z = new Test;
        if (op.op == Op.lt || code == Builtin.ltN || code == Builtin.ltZ || code == Builtin.ltQ) z.kind = Test.Kind.below;
        else if (op.op == Op.le || code == Builtin.leN || code == Builtin.leZ || code == Builtin.leQ) z.kind = Test.Kind.most;
        else if (op.op == Op.nonzero || code == Builtin.nonzeroN || code == Builtin.nonzeroZ || code == Builtin.nonzeroQ) z.kind = Test.Kind.apart;
        else return null;
        Affine x, y;
        if (!affine(n.a,x) || z.kind != Test.Kind.apart && !affine(n.b,y)) return null;
        z.form = Affine(x.u-y.u,x.v-y.v,x.w-y.w);
        if (inner !is null) inner.tests ~= z;
        else first ~= z;
        return z;
    }

    // An integer that is a polynomial in the indices.
    private string whole(uint id, out string proof) {
        auto n = b.node(b.at(id));
        Number q;
        if (n.op == BoundOp.scalar && b.literalNumber(a.at(n.data),q) && q.im.zero && q.re.integral) {
            proof = Evaluation(a,b,new RealTerms).term(id).proof;
            return "(.number (" ~ q.re.toString ~ "))";
        }
        if (n.op == BoundOp.variable && n.data < indices.length) {
            auto k = indices.length-1-n.data, x = indices[k];
            proof = "(rfl : some " ~ x ~ " = some " ~ x ~ ")";
            return text("(.index ",k+single,")");
        }
        if (n.op != BoundOp.primitive) return null;
        auto op = a.view(a.at(n.data));
        if (op.op != Op.builtin) return null;
        string l, r;
        switch (op.value) {
            case Builtin.castNZ:
                auto x = whole(n.a,l);
                if (l.length) proof = "(Known.apply Functions.castNZ " ~ l ~ " True.intro)";
                return x;
            case Builtin.addN, Builtin.addZ, Builtin.mulN, Builtin.mulZ:
                auto x = whole(n.a,l), y = l.length ? whole(n.b,r) : null;
                if (!r.length) return null;
                auto sum = op.value == Builtin.addN || op.value == Builtin.addZ;
                auto f = (sum ? "add" : "mul") ~ (op.value == Builtin.addN || op.value == Builtin.mulN ? "N" : "Z");
                proof = "(Known.apply₂ Functions." ~ f ~ " " ~ l ~ " " ~ r ~ " True.intro)";
                return (sum ? "(.add " : "(.mul ") ~ x ~ " " ~ y ~ ")";
            default: return null;
        }
    }

    // The point as an expression in the readings `v` of its digits.
    private string coordinates(uint id, Node* p, out string proof) {
        auto n = b.node(b.at(id));
        if (n.op == BoundOp.vectorNil) { proof = "Known.nil"; return "![]"; }
        if (n.op == BoundOp.pair || n.op == BoundOp.vectorCons) {
            string l, r;
            auto x = coordinates(n.a,p,l), y = x.length ? coordinates(n.b,p,r) : null;
            if (!y.length) return null;
            auto pair = n.op == BoundOp.pair;
            proof = (pair ? "(Known.pair " : "(Known.cons ") ~ l ~ " " ~ r ~ ")";
            return pair ? "(" ~ x ~ ", " ~ y ~ ")" : "![" ~ x ~ (y == "![]" ? "" : ", ") ~ y["![".length .. $];
        }
        Digit d;
        if (!b.typePool.scalarSort(b.type(b.at(id)),d.sort)) return null;
        auto k = p.digits.length;
        auto place = text("(v ",k,").");
        if (constants.length <= k) constants.length = k+1;
        switch (d.sort) {
            case Sort.boolean:
                d.bit = test(id,proof);
                if (d.bit is null) return null;
                d.data = "(.bit " ~ d.bit.data ~ ")";
                place ~= "1";
                break;
            case Sort.natural, Sort.integer:
                d.data = "(.whole " ~ whole(id,proof) ~ ")";
                if (!proof.length || !affine(id,d.whole)) return null;
                if (inner !is null && !d.whole.v.zero) inner.graded = true;
                place ~= d.sort == Sort.natural ? "2.toNat" : "2";
                break;
            case Sort.rational, Sort.real_:
                if (n.op != BoundOp.scalar) return null;
                auto x = Evaluation(a,b,new RealTerms).term(id);
                if (!x.known) return null;
                size_t code;
                while (code < constants[k].length && constants[k][code] != x.value) ++code;
                if (code == constants[k].length) constants[k] ~= x.value;
                d.constant = true;
                d.value = b.scalar(b.empty(),a.at(n.data));
                d.whole.w = Rational(cast(long)code);
                d.data = text("(.whole (.number ",code,"))");
                proof = x.proof;
                place = text("((@",k,"@ : List ",d.sort == Sort.real_ ? "ℝ" : "ℚ",").getD ",place,"2.toNat 0)");
                break;
            default: return null;
        }
        p.digits ~= d;
        return place;
    }

    private Node* read(uint id, out string proof) {
        if (!budget) return null;
        --budget;
        auto n = b.node(b.at(id));
        auto z = new Node;
        z.marks = marks;
        string l, r;
        switch (n.op) {
            case BoundOp.distributionZero: proof = "rfl"; return z;
            case BoundOp.distributionDirac:
                z.kind = Node.Kind.point;
                if (alone) {
                    if (term != uint.max && term != id) return null;
                    term = id;
                    z.alone = true;
                    proof = IndexWindow.here;
                    return z;
                }
                if (marks) {
                    n = b.node(b.at(n.a));
                    z.failed = n.op == BoundOp.distributionZero;
                    if (z.failed) {
                        proof = "(Known.dirac (rfl : Distribution.zeroValue = some .zero))";
                        return z;
                    }
                    if (n.op != BoundOp.distributionDirac) return null;
                }
                z.term = n.a;
                auto shape = coordinates(n.a,z,l);
                if (!shape.length || pack.length && pack != shape) return null;
                pack = shape;
                proof = "(Known.dirac " ~ l ~ ")";
                if (marks) proof = "(Known.dirac " ~ proof ~ ")";
                return z;
            case BoundOp.distributionScale:
                z.kind = Node.Kind.scale;
                if (!weight(n.a,z,l)) return null;
                z.a = read(n.b,r);
                if (z.a is null) return null;
                proof = "(congrArg₂ Distribution.scaleValue " ~ l ~ " " ~ r ~ ")";
                return z;
            case BoundOp.distributionAdd:
                z.kind = Node.Kind.add;
                z.a = read(n.a,l);
                z.b = z.a is null ? null : read(n.b,r);
                if (z.b is null) return null;
                proof = "(congrArg₂ Distribution.addValue " ~ l ~ " " ~ r ~ ")";
                return z;
            case BoundOp.conditional:
                string p;
                z.kind = Node.Kind.choose;
                z.test = test(n.a,p);
                z.a = z.test is null ? null : read(n.b,l);
                z.b = z.a is null ? null : read(n.c,r);
                if (z.b is null) return null;
                proof = "(Known.selected " ~ p ~ " " ~ l ~ " " ~ r ~ ")";
                return z;
            case BoundOp.distributionSum:
                if (indices.length != 1 || single) return null;
                return sum(n.a,proof);
            default: return null;
        }
    }

    private Node* sum(uint row, out string proof) {
        auto k = b.node(b.at(row));
        if (k.op != BoundOp.lambda || b.typePool.view(b.type(b.at(row))).fields[0] != b.scalarType(Sort.natural)) return null;
        auto z = new Node(Node.Kind.sum);
        auto second = indices.length || single;
        if (second) {
            sums ~= z;
            inner = z;
        }
        auto scoped = tests.reals.atoms.length, weighed = weights.reals.atoms.length;
        push();
        auto x = indices[$-1];
        string each;
        z.a = read(k.a,each);
        pop(scoped,weighed);
        if (second) inner = null;
        if (z.a is null) return null;
        proof = "(Known.summed fun " ~ x ~ " => " ~ each ~ ")";
        return z;
    }

    // A positive number times powers with indices as their exponents.
    private bool weight(uint id, Node* z, out string proof) {
        auto r = weights.reals;
        auto x = weights.term(id);
        if (x.kind != OpenValue.Kind.real_ || !x.plain || !x.form.monomial) return false;
        auto part = x.form.poly.parts[0];
        if (part.factor < Rational(0) || part.factor.words > 64) return false;
        auto form = rationalForm(part.factor);
        z.c = part.factor;
        z.x = z.y = one;
        string[] powers;
        foreach (m; part.monomial) {
            auto y = r.atoms[m.variable/2];
            if (m.variable & 1 || y.name != "power" || !y.argument.number || y.argument.value < Rational(0) || y.argument.value.words > 16) return false;
            size_t k;
            while (k < indices.length && indices[k] != y.index) ++k;
            if (k == indices.length) return false;
            k += single;
            foreach (_; 0 .. m.exponent) {
                form = RealTerms.multiplied(form,r.atomForm(m.variable/2));
                powers ~= text("(",y.argument.term,", ",k,")");
                if (k) z.y = z.y*y.argument.value;
                else z.x = z.x*y.argument.value;
            }
        }
        z.weight = rationalForm(z.c).term ~ " [" ~ powers.join(", ") ~ "]";
        proof = weights.shown(x,form);
        return true;
    }

    /// Read a sum over the first index, and the proof that it is one of its data.
    Node* program(uint id, out string proof) {
        auto n = b.node(b.at(id));
        if (n.op != BoundOp.distributionSum) return null;
        bool nested(uint id, uint depth = 0) {
            auto n = b.node(b.at(id));
            if (n.op == BoundOp.distributionSum) return true;
            if (depth > 64) return false;
            if (n.op == BoundOp.distributionScale) return nested(n.b,depth+1);
            if (n.op == BoundOp.distributionAdd) return nested(n.a,depth+1) || nested(n.b,depth+1);
            return n.op == BoundOp.conditional && (nested(n.b,depth+1) || nested(n.c,depth+1));
        }
        auto k = b.node(b.at(n.a));
        if (k.op != BoundOp.lambda) return null;
        single = !nested(k.a);
        return sum(n.a,proof);
    }

    /// The type of the points that `pack` makes.
    string points(uint id) {
        auto type = b.typePool.view(b.type(b.at(id))).fields[0];
        if (marks) type = b.typePool.view(type).fields[0];
        return ProductPrinter(a,b).carrier(type);
    }
    string packed(string carrier) {
        auto shape = pack;
        foreach (k, c; constants) shape = shape.replace(text("@",k,"@"),"[" ~ c.join(", ") ~ "]");
        return "(fun v => (" ~ (shape.length ? shape : "default") ~ " : " ~ carrier ~ "))";
    }
}

/// Adds up the weights of the points that such a program returns.
private struct Shares {
    Programs* p;
    Rational[] masses;
    BoundTerm[] points;
    string[][] readings;
    private Rational[][] coordinates;
    private size_t[string] places;
    long rows, classes;
    private size_t strip; // the number of a part of the first index

    // A weight c·xⁱ·yʲ of a point.
    private static struct Entry { Rational c, x, y; size_t point; }

    // What does not change on a part: at most one first index, or one second index for each.
    private static struct Sample { long i, j; bool row, lone; }

    private bool place(Node* n, Sample s, out size_t k) {
        string[] values;
        Rational[] numbers;
        foreach (ref d; n.digits) {
            if (d.bit !is null) {
                auto yes = d.bit.at(s.i,s.j);
                numbers ~= Rational(yes);
                values ~= yes ? "(true, 0)" : "(false, 0)";
                continue;
            }
            if (!d.whole.u.zero && !s.row || !d.whole.v.zero && !s.lone) return false;
            auto z = d.whole.u*Rational(s.i) + d.whole.v*Rational(s.j) + d.whole.w;
            if (!z.integral || z.words > 64) return false;
            numbers ~= z;
            values ~= "(false, " ~ z.toString ~ ")";
        }
        auto key = n.failed ? "none" : "[" ~ values.join(", ") ~ "]";
        if (auto known = key in places) { k = *known; return true; }
        if (points.length >= 64) return false;
        auto t = BoundTerm.init;
        if (!n.failed) {
            size_t next;
            t = built(n.term,n,s,next);
            if (t == BoundTerm.init) return false;
        }
        k = places[key] = points.length;
        points ~= t;
        readings ~= values;
        coordinates ~= numbers;
        masses ~= Rational(0);
        return true;
    }

    // The point at a sample, as a closed term.
    private BoundTerm built(uint id, Node* p, Sample s, ref size_t k) {
        auto b = this.p.b;
        auto n = b.node(b.at(id));
        auto ctx = b.empty(), type = b.type(b.at(id));
        Sort sort;
        if (b.typePool.scalarSort(type,sort)) {
            auto d = p.digits[k++];
            if (d.bit !is null) return b.scalar(ctx,this.p.a.boolean(d.bit.at(s.i,s.j)));
            if (d.constant) return d.value;
            return b.scalar(ctx,this.p.a.number(Number(d.whole.u*Rational(s.i) + d.whole.v*Rational(s.j) + d.whole.w),sort));
        }
        BoundTerm[] fields;
        while (n.op == BoundOp.pair || n.op == BoundOp.vectorCons) {
            auto x = built(n.a,p,s,k);
            if (x == BoundTerm.init) return x;
            fields ~= x;
            n = b.node(b.at(n.b));
        }
        return n.op == BoundOp.vectorNil ? b.tuple(ctx,fields,type) : BoundTerm.init;
    }

    private bool entries(Node* n, Sample s, Entry w, ref Entry[] all) {
        final switch (n.kind) {
            case Node.Kind.reject: return true;
            case Node.Kind.point:
                all ~= w;
                return place(n,s,all[$-1].point);
            case Node.Kind.scale: return entries(n.a,s,Entry(w.c*n.c,w.x*n.x,w.y*n.y),all);
            case Node.Kind.choose: return entries(n.test.at(s.i,s.j) ? n.a : n.b,s,w,all);
            case Node.Kind.add: return entries(n.a,s,w,all) && entries(n.b,s,w,all);
            case Node.Kind.sum: return false;
        }
    }

    // A test of the first index alone keeps the sign that it has at s.
    private static bool settled(const Affine f, long s) {
        return f.u.zero || f.sign(s,0) == (f.u < Rational(0) ? -1 : 1);
    }

    // Where the tests of a sum change, for the first indices s + m·t. Behind
    // finitely many of them the lines keep their order.
    private bool lines(Node* n, long s, long m, out Line[] all) {
        import std.algorithm : sort, uniq;
        import std.array : array;
        foreach (t; n.tests) {
            auto f = t.form;
            if (f.v.zero) {
                if (m && !settled(f,s)) return false;
                continue;
            }
            long h, slope;
            if (!floor(-(f.u*Rational(s)+f.w)/f.v,h)) return false;
            if (m && (!(f.u*Rational(m)/f.v).integral || !floor(-f.u*Rational(m)/f.v,slope))) return false;
            foreach (x; [h,h+1]) {
                if (slope < 0 ? x > 0 : slope > 0 && x < 0) return false;
                if (slope > 0 || !slope && x > 0) all ~= Line(slope,x);
            }
        }
        if (n.graded && !m) {
            long last;
            foreach (l; all) if (l.b > last) last = l.b;
            if (last > 64) return false;
            foreach (x; 1 .. last) all ~= Line(0,x);
        }
        all = all.sort!((x,y) => x.m == y.m ? x.b < y.b : x.m < y.m).uniq.array;
        long last;
        foreach (l; all) {
            if (l.b < last) return false;
            last = l.b;
        }
        // Larger powers of a rate would be written out in the weights.
        return last <= 256 && all.length <= 128;
    }

    // Add c·xᵗ for all t, or for t = 0 if there is only this one.
    private bool add(Rational c, Rational x, size_t k, bool row) {
        if (!row) {
            if (x >= one) return false;
            c = c/(one-x);
        }
        masses[k] = masses[k]+c;
        return masses[k].words <= 512;
    }

    private bool part(Node* n, long s, long m, Entry w) {
        final switch (n.kind) {
            case Node.Kind.reject: return true;
            case Node.Kind.point:
                size_t k;
                return place(n,Sample(s,0,!m,true),k) && add(w.c*power(w.x,s),power(w.x,m),k,!m);
            case Node.Kind.scale: return part(n.a,s,m,Entry(w.c*n.c,w.x*n.x,w.y*n.y));
            case Node.Kind.choose: return part(n.test.at(s,0) ? n.a : n.b,s,m,w);
            case Node.Kind.add: return part(n.a,s,m,w) && part(n.b,s,m,w);
            case Node.Kind.sum: return divided(n,s,m,w);
        }
    }

    private bool divided(Node* n, long s, long m, Entry w) {
        Line[] all, kept;
        if (!lines(n,s,m,all)) return false;
        Entry[] last;
        string before;
        // The weight behind a line, summed over the second index.
        bool behind(Line l, bool less) {
            foreach (e; last) {
                if (e.y >= one) return false;
                auto c = e.c*power(e.x,s)*power(e.y,l.b)/(one-e.y);
                if (!add(less ? -c : c,power(e.x,m)*power(e.y,l.m),e.point,!m)) return false;
            }
            return true;
        }
        all = Line(0,0) ~ all;
        foreach (k, l; all) {
            // A part between two lines that meet begins with the next row.
            bool bounded = k+1 < all.length;
            auto t = bounded && all[k+1].b == l.b ? 1 : 0;
            auto at = Sample(s+m*t,l.m*t+l.b,!m,bounded && all[k+1] == Line(l.m,l.b+1));
            string marks;
            foreach (x; n.tests) marks ~= x.mark(at.i,at.j);
            if (n.graded) marks ~= text(k);
            if (k && marks == before) continue;
            before = marks;
            Entry[] here;
            if (!entries(n.a,at,w,here)) return false;
            if (k) {
                if (!behind(l,true)) return false;
                kept ~= l;
            }
            last = here;
            if (!behind(l,false)) return false;
        }
        // A sum behind a test of the first index is not on every part.
        if (n.cuts.length <= strip) n.cuts.length = strip+1;
        n.cuts[strip] = kept;
        return true;
    }

    /// All weights of a program, over all indices.
    bool sum(Node* root) {
        auto unit = Entry(one,one,one);
        if (p.single) return divided(root,0,0,unit);
        // Tests such as 2·j < i depend on the remainder of the first index.
        import std.numeric : gcd;
        classes = 1;
        foreach (n; p.sums) foreach (t; n.tests) if (!t.form.v.zero) {
            auto d = (t.form.u/t.form.v).denominator;
            if (d > 12) return false;
            classes = classes/gcd(classes,d.toLong())*d.toLong();
            if (classes > 12) return false;
        }
        bool permanent(long s) {
            foreach (t; p.first) if (!settled(t.form,s)) return false;
            foreach (n; p.sums) {
                Line[] l;
                if (!lines(n,s,classes,l)) return false;
            }
            return true;
        }
        next: for (;; ++rows) {
            if (rows > 32) return false;
            foreach (r; 0 .. classes) if (!permanent(rows+r)) continue next;
            break;
        }
        foreach (i; 0 .. rows+classes) {
            strip = i;
            if (!part(root.a,i,i < rows ? 0 : classes,unit)) return false;
        }
        return true;
    }

    /// The points in the order of their coordinates, a failure behind them.
    size_t[] order() {
        import std.algorithm : cmp, sort;
        import std.array : array;
        import std.range : iota;
        auto all = iota(points.length).array;
        all.sort!((i,j) => coordinates[i].length && (!coordinates[j].length || cmp(coordinates[i],coordinates[j]) < 0));
        return all;
    }

    string division(Node* root) const {
        return p.single ? "(.one " ~ Node.listed(root.cuts[0]) ~ ")" : text("(.two ",rows," ",classes,")");
    }
}

/// The finite law of a sum over one or two natural indices, whose results do
/// not depend on them on finitely many parts.
package FiniteDraw finiteSum(Arena a, Bindings b, uint id, bool marks) {
    auto programs = new Programs(a,b,marks);
    string proof;
    auto root = programs.program(id,proof);
    if (root is null) return FiniteDraw.init;
    auto carrier = programs.points(id);
    if (!carrier.length) return FiniteDraw.init;
    auto shares = Shares(programs);
    if (!shares.sum(root)) return FiniteDraw.init;
    auto image = FiniteImage(a,b,marks);
    foreach (i; shares.order) {
        if (shares.masses[i] <= Rational(0)) return FiniteDraw.init;
        image.add(shares.masses[i],shares.points[i],shares.readings[i]);
    }
    return FiniteDraw(image.program(b.type(b.at(id))),"(" ~ ns ~ (marks ? "pruneMarks " : "prune ") ~ programs.packed(carrier) ~ "\n    " ~
        root.a.data ~ "\n    " ~ shares.division(root) ~ " [" ~ image.entries.join(", ") ~ "] rfl\n    " ~ proof ~ "\n    " ~ image.proof ~ ")");
}

/// The numbers for which a program returns a certain point, where it returns
/// nothing for all others: `count` ones from `start` on, or all of them.
package struct IndexWindow {
    enum here = "@point@"; // stands for the proof on the point
    long start, count;
    string data, proof;     // the program over the index `i`
    uint term;              // the point with its Dirac measure
    bool known() const { return proof.length != 0; }
    string length() const { return count ? text("(some ",count,")") : "none"; }

    /// Read the body of a function of an index that returns the point under
    /// certain conditions. They have to be settled on each of the three parts.
    static IndexWindow read(Arena a, Bindings b, uint body_) {
        import std.algorithm : sort;
        auto p = Programs(a,b,false);
        p.single = p.alone = true;
        p.named = "i";
        IndexWindow z;
        auto sum = new Node(Node.Kind.sum);
        p.inner = sum;
        p.push();
        string proof;
        auto root = p.read(body_,proof);
        if (root is null || p.term == uint.max) return z;
        long[] cuts;
        foreach (t; sum.tests) if (!t.form.v.zero) {
            long h;
            if (!floor(-t.form.w/t.form.v,h)) return z;
            foreach (x; [h,h+1]) if (x > 0) cuts ~= x;
        }
        long stop;
        bool inside, behind;
        foreach (x; [0L] ~ cuts.sort.release) {
            auto here = returns(root,x,x+1) == 1;
            if (here && behind) return z;
            if (here && !inside) z.start = x;
            if (!here && inside) { stop = x; behind = true; }
            inside = here;
        }
        if (!inside && !behind || z.start && returns(root,0,z.start) || returns(root,z.start,stop) != 1 || stop && returns(root,stop,0)) return z;
        z.count = stop ? stop-z.start : 0;
        z.data = root.data;
        z.proof = proof;
        z.term = p.term;
        return z;
    }

    // Whether the point is returned for all indices from lo on, up to hi if that is not zero: 1, 0, or -1 if that is not settled.
    private static int returns(const Node* n, long lo, long hi) {
        if (n.kind == Node.Kind.reject) return 0;
        if (n.kind == Node.Kind.point) return 1;
        if (n.kind != Node.Kind.choose) return -1;
        auto t = settled(n.test,lo,hi);
        return t < 0 ? t : returns(t ? n.a : n.b,lo,hi);
    }
    // The same for a test, as `Cond.settled` decides it.
    private static int settled(const Test* t, long lo, long hi) {
        final switch (t.kind) {
            case Test.Kind.known: return t.value;
            case Test.Kind.below, Test.Kind.most, Test.Kind.apart:
                auto first = t.form.sign(0,lo), last = hi ? t.form.sign(0,hi-1) : t.form.v.zero ? first : t.form.v < Rational(0) ? -1 : 1;
                auto below = first < 0 && last < 0, above = first > 0 && last > 0;
                if (t.kind == Test.Kind.below) return below ? 1 : first >= 0 && last >= 0 ? 0 : -1;
                if (t.kind == Test.Kind.most) return first <= 0 && last <= 0 ? 1 : above ? 0 : -1;
                return below || above ? 1 : !first && !last ? 0 : -1;
            case Test.Kind.not:
                auto x = settled(t.a,lo,hi);
                return x < 0 ? x : 1-x;
            case Test.Kind.both, Test.Kind.either:
                auto x = settled(t.a,lo,hi), y = settled(t.b,lo,hi), decides = t.kind == Test.Kind.either;
                return x == decides || y == decides ? decides : x < 0 || y < 0 ? -1 : !decides;
        }
    }
}

@system unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    import qsym.report : Report, terminalReport, unnormalizedReport;
    auto session = Session.open(), a = session.arena;
    Report law(string source, bool marked = false, bool normalize = true) {
        FunctionSyntax syntax;
        syntax.unfinished = true;
        auto term = syntax.run(a,source);
        auto r = normalize ? terminalReport(a,term,marked) : unnormalizedReport(a,term,marked);
        // The other reports on such laws do not agree on total tests only.
        return r.finite is null || !r.finite.tested ? Report.init : r;
    }
    enum first = "sumD(λ(i:ℕ).scaleD(1/2*(1/2)^i,", second = "sumD(λ(j:ℕ).scaleD(1/3*(2/3)^j,";
    Report one(string row, bool marked = false, bool normalize = true) { return law(first ~ row ~ "))",marked,normalize); }
    Report two(string row, bool marked = false, bool normalize = true) { return law(first ~ second ~ row ~ "))))",marked,normalize); }

    // One index. A point can depend on it where it is bounded.
    assert(one("if i<3 then δ(true) else δ(false)").law.display == "1/8·δ(false)+7/8·δ(true)");
    assert(one("if i<3 then δ(i) else δ(0)").law.mean == "1/2");
    assert(one("δ((i<3,2≤i))").law.atoms.length == 3);
    assert(one("if i*2<5 then δ(3/2:ℝ) else scaleD(1/2,δ(1:ℝ))",false,false).law.mean == "11/8");
    assert(one("if 2≤i then δ((3:ℝ,1/2:ℝ)) else zeroD(ℝ^2)",false,false).law.mean == "(3/4,1/8)");
    auto capped = one("if i<2 then δ(δ(i)) else δ(zeroD(ℕ))",true);
    assert(capped.law.error == "1/4" && capped.law.mean == "1/3");
    assert(!one("if i*i<9 then δ(true) else δ(false)").available);
    assert(!one("if i<300 then δ(true) else δ(false)").available);

    // Two indices, with lines that meet, bounded parts, and remainders.
    assert(two("δ(i=j)").law.display == "3/4·δ(false)+1/4·δ(true)");
    assert(two("δ(2*i+1<j)").law.mean == "2/7");
    assert(two("δ(i+j≤2)").law.mean == "115/216");
    assert(two("δ(2*j<i)").law.mean == "1/5");
    assert(two("δ(3*j=2*i+1)").law.mean == "1/17");
    assert(two("if i<j then δ(1:ℤ) else if i=j then δ(0:ℤ) else δ(-1:ℤ)").law.mean == "1/4");
    enum tested = "if i≠2∧j≠3 then ";
    auto checked = two(tested ~ "δ(δ(i=j)) else δ(zeroD(𝔹))",true);
    assert(checked.law.error == "137/648" && checked.law.mean == "2/7");
    assert(two(tested ~ "δ(i=j) else zeroD(𝔹)").law.mean == "2/7");
    assert(two(tested ~ "δ(i=j) else zeroD(𝔹)",false,false).law.mean == "73/324");
    assert(law(first ~ "if 2<i then " ~ second ~ "δ(i<j))) else δ(true)))").law.mean == "193/216");
    assert(law("addD(scaleD(1/2,δ(true)),scaleD(1/2," ~ first ~ "δ(i<3)))))").law.mean == "15/16");
    assert(!two("δ(i*i=j)").available && !two("δ((i sub 1)=j)").available && !two("δ(i)").available);
}
