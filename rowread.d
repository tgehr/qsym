/// Rows that were drawn, and whose entries are read behind that. In Lean such a
/// row is a function of the numbers below its length. Two of them can be put
/// together to a longer one (`JoinedRows.lean`).
module qsym.rowread;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.cylinder : Node, Reading;
import qsym.evidence : one;
import qsym.ir : Rational, Sort;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.realdata : Data;
import qsym.realterm : rationalForm;
import qsym.types : TypeId, TypeKind;
import std.conv : text;

@safe:

private alias Q = Rational;
private alias Kind = OpenValue.Kind;
private alias Value = OpenValue delegate(ref OpenEvaluation) @safe;
private enum ns = "Distribution.Rows.";

package struct Row {
    string name;     // of the function in Lean
    Value size;      // the length
    TypeId type;     // of an entry
    string[] lists;  // those of the entries of the rows that it consists of
    string listed;   // the proof that its list is these ones, one behind the other

    /// An entry whose value is known: that there is such a place, and what stands there.
    static struct Entry { string inside; Value value; string proof; }
    /// Those from the first place on, or from the place `j` on.
    Entry[] known;
    bool counted;
    /// There are so many places from there on, and this is the proof for one.
    size_t places;
    string delegate(size_t) @safe there;
    /// The one behind the next place, if the rest of the row is read there.
    Value later;
    /// An entry that is needed and not known.
    bool asked;
    size_t place;

    void forget() {
        known = null;
        later = null;
        counted = false;
        places = 0;
    }
    /// The row as a value.
    OpenValue whole(ref OpenEvaluation e) {
        OpenValue x;
        x.kind = Kind.function_;
        x.value = "(" ~ ns ~ "held " ~ name ~ ")";
        x.proof = "rfl";
        x.at_ = (ref OpenEvaluation e, OpenValue x, out string same) => entry(e,x,same);
        return OpenValue.tuple(size(e),OpenValue.list([x]));
    }
    /// The entries from the place `at` on as a value, with the proof that this is one, or the end.
    OpenValue rest(ref OpenEvaluation e, OpenValue at, string within) {
        auto n = size(e);
        OpenValue x, length;
        length.kind = Kind.exact;
        length.plain = true;
        length.form = e.reals.subtracted(n.form,at.form);
        length.value = "(" ~ OpenEvaluation.argument(n.value) ~ " - " ~ at.value ~ ")";
        length.reading = "((Nat.cast_sub " ~ within ~ ").trans (congrArg₂ (fun p q : ℝ => p - q) " ~ n.reading ~ " " ~ at.reading ~ "))";
        x.kind = Kind.function_;
        x.value = "(" ~ ns ~ "rest " ~ name ~ " " ~ at.value ~ ")";
        x.proof = "rfl";
        x.at_ = (ref OpenEvaluation e, OpenValue x, out string same) => ahead(e,x,same);
        return OpenValue.tuple(length,OpenValue.list([x]));
    }
    /// Those behind the place `j`.
    OpenValue moved(ref OpenEvaluation e) { return rest(e,next(e,e.exactVariable("j",Sort.natural)),"(Nat.succ_le_of_lt hj)"); }
    // There can be another place `i`.
    private OpenValue ahead(ref OpenEvaluation e, OpenValue x, out string same) {
        if (!x.plain || !x.form.poly.known) return OpenValue.init;
        bool is_(OpenValue y) {
            if (x.form.poly.key != y.form.poly.key) return false;
            same = "(Known.exactly Nat.cast_injective " ~ x.proof ~ " " ~ y.reading ~ " " ~ e.reals.equal(x.form,y.form) ~ ")";
            return true;
        }
        if (is_(OpenEvaluation.literal(Q(0),Sort.natural))) {
            if (e.presence && places) return OpenValue.passed("-","(" ~ ns ~ "rest_there " ~ name ~ " " ~ there(0) ~ ")");
            if (!known.length) { asked = true; place = 0; return OpenValue.init; }
            auto z = known[0].value(e);
            z.proof = "(" ~ ns ~ "rest_at " ~ name ~ " " ~ known[0].inside ~ " " ~ known[0].proof ~ ")";
            return z;
        }
        if (later is null || !is_(next(e,e.exactVariable("i",Sort.natural)))) return OpenValue.init;
        auto z = later(e);
        z.proof = "hi'";
        return z;
    }
    bool is_(ref const OpenValue x) const {
        return x.kind == Kind.pair && x.parts[1].kind == Kind.row && x.parts[1].parts.length == 1 && x.parts[1].parts[0].value == "(" ~ ns ~ "held " ~ name ~ ")";
    }
    /// The list of all entries in Lean.
    string list() const { return joined(lists); }
    private static string joined(const string[] xs) { return xs.length == 1 ? xs[0] : "(" ~ xs[0] ~ " ++ " ~ joined(xs[1 .. $]) ~ ")"; }
    /// The number `j + k`, or `k`.
    static OpenValue at(ref OpenEvaluation e, bool counted, size_t k) {
        if (!counted) return OpenEvaluation.literal(Q(k),Sort.natural);
        auto x = e.exactVariable("j",Sort.natural);
        foreach (_; 0 .. k) x = next(e,x);
        return x;
    }
    static OpenValue next(ref OpenEvaluation e, OpenValue x) {
        x.form = e.reals.added(x.form,rationalForm(Q(1)));
        x.value = "(" ~ x.value ~ " + 1)";
        x.reading = "(" ~ ns ~ "cast_next " ~ x.reading ~ ")";
        return x;
    }
    private OpenValue entry(ref OpenEvaluation e, OpenValue x, out string same) {
        if (!x.plain || !x.form.poly.known) return OpenValue.init;
        auto from = at(e,counted,0), distance = e.reals.subtracted(x.form,from.form);
        Q k;
        if (!distance.becomes(k) || !k.integral || k < Q(0) || !(k < Q(128))) return OpenValue.init;
        auto n = cast(size_t)k.integer;
        auto y = at(e,counted,n);
        same = "(Known.exactly Nat.cast_injective " ~ x.proof ~ " " ~ y.reading ~ " " ~ e.reals.equal(x.form,y.form) ~ ")";
        if (e.presence && n < places) return OpenValue.passed("-","(" ~ ns ~ "held_there " ~ name ~ " " ~ there(n) ~ ")");
        if (n >= known.length) { asked = true; place = n; return OpenValue.init; }
        auto z = known[n].value(e);
        z.proof = "(" ~ ns ~ "held_at " ~ name ~ " " ~ known[n].inside ~ " " ~ known[n].proof ~ ")";
        return z;
    }
}

/// That a pair is the rest of a row behind the place `j`, as the body of a loop writes it.
package string moved(Reading* r, uint id, Row* row) {
    auto b = r.b;
    BoundNode node(uint i) { return b.node(b.at(i)); }
    auto n = node(id), f = n.op == BoundOp.pair ? node(n.b) : BoundNode.init, g = f.op == BoundOp.vectorCons && node(f.b).op == BoundOp.vectorNil ? node(f.a) : BoundNode.init;
    if (g.op != BoundOp.lambda || b.typePool.view(row.type).kind != TypeKind.boolean) return null;
    auto j = r.e.exactVariable("j",Sort.natural), length = r.e.evaluates(n.a,row.moved(r.e).parts[0]), known = r.e.reals.atoms.length;
    if (!length.length) return null;
    scope(exit) r.e.reals.forget(known);
    string reads(Data condition, string proof, bool absent, bool value) {
        auto atoms = r.e.reals.atoms.length;
        auto i = r.e.exactVariable("i",Sort.natural);
        string p;
        r.within(r.environment(i),() => r.under(condition,true,proof,() {
            OpenValue x;
            Data c;
            if (!r.value(g.a,x,c) || c.known || x.absent != absent || !absent && (x.kind != Kind.truth || x.value != (value ? "true" : "false"))) return Node.init;
            p = x.proof;
            return Node("-");
        }));
        r.e.reals.forget(atoms);
        return p;
    }
    auto size = row.size(r.e), end = Data.read(size.form.term);
    // `i + j + 1`
    auto i = r.e.exactVariable("i",Sort.natural), place = Row.next(r.e,r.e.sum(i,j,Sort.natural)), here = Data.read(place.form.term);
    auto reading = "(" ~ ns ~ "cast_next " ~ r.e.sum(i,j,Sort.natural).reading ~ ")";
    string[2] within;
    foreach (bit; 0 .. 2) {
        row.later = (ref OpenEvaluation e) => OpenValue.decided(bit != 0,"rfl");
        scope(exit) row.later = null;
        within[bit] = reads(Data.of(".le",Data.of(".add",here,one),end),"(" ~ ns ~ "next_le hi " ~ reading ~ " " ~ size.reading ~ ")",false,bit != 0);
        if (!within[bit].length) return null;
    }
    auto over = reads(Data.of(".le",end,here),"(" ~ ns ~ "least_le hi " ~ size.reading ~ " " ~ reading ~ ")",true,false);
    if (!over.length) return null;
    return "(Known.pair " ~ length ~ " (Known.cons (congrArg some (" ~ ns ~ "rest_moves (fun i hi => " ~ ns ~ "both_bits (fun hi' => " ~ within[0] ~ ") (fun hi' => " ~ within[1] ~ ")) (fun i hi => " ~ over ~ "))) Known.nil))";
}

/// The rows that a program reads.
package struct Rows {
    Bindings b;
    Row*[] all;

    private BoundNode node(uint i) { return b.node(b.at(i)); }
    /// The same row for another evaluation.
    bool again(ref OpenEvaluation e, ref OpenValue x) {
        foreach (r; all) if (r.is_(x)) { x = r.whole(e); return true; }
        return false;
    }
    /// A row that is written out and consists of two of these, one behind the other.
    OpenValue joined(Reading* r, uint id) {
        // `(n, λ(i). …)`
        auto n = node(id), f = node(n.b), g = f.op == BoundOp.vectorCons && node(f.b).op == BoundOp.vectorNil ? node(f.a) : BoundNode.init;
        if (g.op != BoundOp.lambda || all.length < 2) return OpenValue.init;
        auto length = r.e.term(n.a);
        if (length.kind != Kind.exact || !length.plain) return OpenValue.init;
        foreach (x; all) {
            foreach (y; all) {
                if (y is x || y.type != x.type) continue;
                auto sum = r.e.sum(x.size(r.e),y.size(r.e),Sort.natural);
                if (sum.form.poly.key != length.form.poly.key) continue;
                auto before = entries(r,g.a,x,null,sum);
                if (!before.length) break;
                auto behind = entries(r,g.a,y,x.size,sum), over = behind.length ? nothing(r,g.a,sum) : null;
                if (!over.length) continue;
                auto z = put(x,y);
                bool known;
                foreach (w; all) if (w.name == z.name) {
                    // What is known of its entries is there.
                    z = w;
                    known = true;
                }
                auto v = z.whole(r.e);
                auto size = r.e.evaluates(n.a,v.parts[0]);
                if (!size.length) continue;
                if (!known) all ~= z;
                v.proof = "(Known.pair " ~ size ~ " (Known.cons (congrArg some (" ~ ns ~ "joins " ~ before ~ " " ~ behind ~ " " ~ over ~ ")) Known.nil))";
                return v;
            }
        }
        return OpenValue.init;
    }
    private Row* put(Row* x, Row* y) {
        auto z = new Row("(" ~ ns ~ "joined " ~ x.name ~ " " ~ y.name ~ ")",(ref OpenEvaluation e) => e.sum(x.size(e),y.size(e),Sort.natural),x.type,x.lists ~ y.lists);
        // `(x₁ ++ (x₂ ++ …)) ++ y` with the brackets on the other side
        string turned(const string[] xs) {
            if (xs.length == 1) return "rfl";
            auto p = "(List.append_assoc " ~ xs[0] ~ " " ~ Row.joined(xs[1 .. $]) ~ " " ~ y.list ~ ")";
            return xs.length == 2 ? p : "(" ~ p ~ ".trans (congrArg (fun xs => " ~ xs[0] ~ " ++ xs) " ~ turned(xs[1 .. $]) ~ "))";
        }
        z.listed = "(" ~ ns ~ "joined_list " ~ x.name ~ " " ~ y.name ~ ")";
        if (x.listed != "rfl" || y.listed != "rfl") z.listed = "(" ~ z.listed ~ ".trans (congrArg₂ (fun xs ys => xs ++ ys) " ~ x.listed ~ " " ~ y.listed ~ "))";
        if (x.lists.length > 1) z.listed = "(" ~ z.listed ~ ".trans " ~ turned(x.lists) ~ ")";
        return z;
    }
    // The body of the function for every entry of a row, whose places begin at `from`.
    private string entries(Reading* r, uint body, Row* row, Value from, OpenValue sum) {
        auto truth = b.typePool.view(row.type).kind == TypeKind.boolean;
        Sort sort;
        if (!truth && !b.typePool.scalarSort(row.type,sort)) return null;
        scope(exit) row.forget;
        row.counted = true;
        row.places = 1;
        row.there = (size_t k) => "hj";
        string one_(Value value) {
            row.known = [Row.Entry("hj",value,"hb")];
            auto atoms = r.e.reals.atoms.length;
            auto j = r.e.exactVariable("j",Sort.natural), size = row.size(r.e), i = from is null ? j : r.e.sum(from(r.e),j,Sort.natural);
            string proof;
            auto after = Data.of(".add",Data.read(j.form.term),one);
            // Such a place of the first row is one of both together, too.
            Node whole(scope Node delegate() @safe f) {
                return from !is null ? f() : r.under(Data.of(".le",after,Data.read(sum.form.term)),true,"(" ~ ns ~ "next_le (Nat.lt_add_right _ hj) rfl " ~ sum.reading ~ ")",f);
            }
            r.within(r.environment(i),() => r.under(Data.of(".le",after,Data.read(size.form.term)),true,"(" ~ ns ~ "next_le hj rfl " ~ size.reading ~ ")",() => whole(() {
                OpenValue x;
                Data c;
                auto y = value(r.e);
                if (!r.value(body,x,c) || c.known || x.kind != y.kind) return Node.init;
                if (y.kind == Kind.real_) { if (x.form.poly.key != y.form.poly.key) return Node.init; proof = r.e.shown(x,y.form); }
                else { if (x.value != y.value) return Node.init; proof = x.proof; }
                return Node("-");
            })));
            r.e.reals.forget(atoms);
            return proof;
        }
        if (truth) {
            auto p = one_((ref OpenEvaluation e) => OpenValue.decided(false,"rfl")), q = p.length ? one_((ref OpenEvaluation e) => OpenValue.decided(true,"rfl")) : null;
            return q.length ? "(fun j hj => " ~ ns ~ "both_bits (fun hb => " ~ p ~ ") (fun hb => " ~ q ~ "))" : null;
        }
        auto p = one_((ref OpenEvaluation e) => sort == Sort.real_ ? e.realVariable("b") : e.exactVariable("b",sort));
        return p.length ? "(fun j hj b hb => " ~ p ~ ")" : null;
    }
    // Behind both of them there is nothing.
    private string nothing(Reading* r, uint body, OpenValue sum) {
        auto atoms = r.e.reals.atoms.length;
        auto j = r.e.exactVariable("j",Sort.natural);
        string proof;
        r.within(r.environment(j),() => r.under(Data.of(".le",Data.read(sum.form.term),Data.read(j.form.term)),true,"(" ~ ns ~ "least_le hj " ~ sum.reading ~ " rfl)",() {
            OpenValue x;
            Data c;
            if (!r.value(body,x,c) || c.known || !x.absent) return Node.init;
            proof = x.proof;
            return Node("-");
        }));
        r.e.reals.forget(atoms);
        return proof.length ? "(fun j hj => " ~ proof ~ ")" : null;
    }
}
