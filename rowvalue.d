/// Rows that are written out in the results of a program (`RowValue.lean`).
module qsym.rowvalue;

import qsym.binding : Bindings, BoundNode, BoundOp;
import qsym.cylinder : Node, Reading;
import qsym.functional : FunctionSyntax;
import qsym.ir : Arena, Rational, Sort, Term;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.product : ProductPrinter;
import qsym.realdata : Data;
import qsym.spec : Parameter;
import qsym.types : TypeId, TypeKind;
import std.array : join;
import std.conv : text;

@safe:

private alias Kind = OpenValue.Kind;
private enum ns = "Distribution.Rows.";

/// A row is a pair of its length and a function for what stands at every place.
package bool isRow(Bindings b, TypeId t, out TypeId entry) {
    auto v = b.typePool.view(t);
    if (v.kind != TypeKind.tuple || v.fields.length != 2 || v.fields[0] != b.scalarType(Sort.natural)) return false;
    auto f = b.typePool.view(v.fields[1]);
    if (f.kind != TypeKind.function_ || f.fields[0] != b.scalarType(Sort.natural)) return false;
    entry = f.fields[1];
    return true;
}
/// Whether values of this type have rows in them.
package bool hasRows(Bindings b, TypeId t) {
    TypeId entry;
    if (isRow(b,t,entry)) return true;
    auto v = b.typePool.view(t);
    if (v.kind == TypeKind.vector || v.kind == TypeKind.tuple) foreach (f; v.fields) if (hasRows(b,f)) return true;
    return false;
}
/// The type as Lean writes it.
package string carrierOf(Arena a, Bindings b, TypeId t) {
    string of(TypeId t) {
        TypeId entry;
        string x, y;
        if (isRow(b,t,entry)) return (x = of(entry)).length ? "(" ~ ns ~ "Row " ~ x ~ ")" : null;
        auto v = b.typePool.view(t);
        if (v.kind == TypeKind.vector && v.dimension.constant) return (x = of(v.fields[0])).length ? text("(Fin ",v.length," → ",x,")") : null;
        if (v.kind == TypeKind.tuple) return (x = of(v.fields[0])).length && (y = of(b.typePool.tuple(v.fields[1 .. $]))).length ? "(" ~ x ~ " × " ~ y ~ ")" : null;
        return ProductPrinter(a,b).carrier(t);
    }
    auto x = of(t);
    return x.length ? x : "((" ~ b.leanType(t) ~ " : Binding.Ty).denote)";
}

/// Reads such rows. The entries of a short one are listed. A long one, or one
/// whose length depends on parameters, has the same value at all of its places.
package struct WrittenRows {
    Arena a;
    Bindings b;
    const(Parameter)[] variables;
    Reading* r;
    Term[] lengths; // with certificates for their domains
    OpenValue[] results;
    private enum most = 128;

    private BoundNode node(uint i) { return b.node(b.at(i)); }
    private static OpenValue condition(Data c) { OpenValue x; x.data = c.toString; return x; }

    OpenValue read(uint id) {
        auto n = node(id), f = node(n.b), g = f.op == BoundOp.vectorCons ? node(f.a) : BoundNode.init;
        TypeId entry;
        if (g.op != BoundOp.lambda || !isRow(b,b.type(b.at(id)),entry)) return OpenValue.init;
        auto type = carrierOf(a,b,entry);
        OpenValue length;
        Data c;
        if (!type.length) return OpenValue.init;
        if (r.value(n.a,length,c)) {
            if (c.known) return condition(c);
            if (length.kind != Kind.exact) return OpenValue.init;
            if (length.form.value <= Rational(most)) return listed(g.a,length,type);
        }
        Term t;
        return r.e.closedTerm(n.a,t) ? spread(n.a,t,g.a,type) : OpenValue.init;
    }
    // What stands at a place. That there is something, or nothing, can depend on a fact.
    private bool at(OpenValue i, uint body, Data fact, string proof, out OpenValue x, out Data c) {
        Node look() { return Node(r.value(body,x,c) ? "-" : null); }
        return r.within(r.environment(i),() => fact.known ? r.under(fact,true,proof,&look) : look).known;
    }
    private static Data form(OpenValue x) { return Data.read(x.form.term); }

    private OpenValue listed(uint body, OpenValue length, string type) {
        string[] values, proofs;
        OpenValue x;
        x.kind = Kind.list;
        Data c;
        foreach (k; 0 .. length.form.value.integer) {
            OpenValue y;
            if (!at(OpenEvaluation.literal(Rational(k),Sort.natural),body,Data.init,null,y,c)) return OpenValue.init;
            if (c.known) return condition(c);
            if (!y.value.length) return OpenValue.init;
            x.parts ~= y;
            values ~= y.value;
            proofs ~= y.proof;
        }
        auto atoms = r.e.reals.atoms.length;
        auto i = r.e.exactVariable("i",Sort.natural);
        OpenValue y;
        auto found = at(i,body,Data.of(".le",form(length),form(i)),"(" ~ ns ~ "least_le hi rfl rfl)",y,c);
        r.e.reals.forget(atoms);
        if (!found || c.known || !y.absent) return OpenValue.init;
        auto all = "([" ~ values.join(", ") ~ "] : List " ~ type ~ ")", rest = "fun i hi => " ~ y.proof;
        x.value = "(" ~ ns ~ "row " ~ all ~ ")";
        x.proof = "(" ~ ns ~ "listed " ~ all ~ " " ~ length.proof ~ " rfl " ~ (proofs.length ? "⟨" ~ proofs.join(", ") ~ ", " ~ rest ~ "⟩" : "(" ~ rest ~ ")") ~ ")";
        return x;
    }
    private OpenValue spread(uint size, Term length, uint body, string type) {
        import qsym.rowproduct : lengthNames;
        FunctionSyntax syntax;
        syntax.scalar.variables = variables.dup;
        string n, N;
        if (!lengthNames(a,length,syntax,lengths,n,N)) return OpenValue.init;
        r.e.lengths = lengths;
        auto m = r.e.exactly(length);
        auto p = m.known ? r.e.evaluates(size,m) : null;
        if (!p.length) return OpenValue.init;
        OpenValue x, y, z;
        Data c;
        auto atoms = r.e.reals.atoms.length;
        auto i = r.e.exactVariable("i",Sort.natural);
        auto inside = Data.of(".le",Data.of(".add",form(i),Data(".one")),form(m)), behind = Data.of(".le",form(m),form(i));
        bool found = at(i,body,inside,"(" ~ ns ~ "next_le hn rfl " ~ m.reading ~ ")",y,c);
        // The same value stands everywhere.
        found = found && (c.known || y.value.length && !y.value.mentions("i"));
        if (found && !c.known) found = at(i,body,behind,"(" ~ ns ~ "least_le hn " ~ m.reading ~ " rfl)",z,c) && !c.known && z.absent;
        r.e.reals.forget(atoms);
        if (!found) return OpenValue.init;
        if (c.known) return condition(c);
        x.kind = Kind.spread;
        x.parts = [y];
        x.data = n;
        x.value = "(" ~ ns ~ "spread " ~ OpenEvaluation.argument(m.value) ~ " (fun _ => " ~ y.value ~ " : ℕ → " ~ type ~ "))";
        x.proof = "(" ~ ns ~ "spreads " ~ p ~ " (fun i => (Nat.lt_or_ge i " ~ OpenEvaluation.argument(m.value) ~ ").elim (fun hn => " ~ y.proof ~ ".trans (if_pos hn).symm) (fun hn => " ~
            z.proof ~ ".trans (if_neg (Nat.not_lt.2 hn)).symm)))";
        return x;
    }
}

/// A tuple with 1 and 0 for truth values.
package string numericBits(string s) {
    string all;
    size_t from;
    void add(size_t end) {
        auto x = s[from .. end];
        all ~= x == "true" ? "1" : x == "false" ? "0" : x;
        if (end < s.length) all ~= s[end];
        from = end+1;
    }
    foreach (i, c; s) if (c == '(' || c == ',' || c == ')') add(i);
    add(s.length);
    return all;
}
// Whether a word stands in an expression.
private bool mentions(string s, string word) {
    static bool letter(char c) { return c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c >= '0' && c <= '9' || c == '_' || c == '.' || c >= 0x80; }
    size_t from;
    foreach (i, c; s ~ " ") if (!letter(c)) {
        if (s[from .. i] == word) return true;
        from = i+1;
    }
    return false;
}

unittest {
    assert("(i + 1)".mentions("i") && "i".mentions("i") && !"(fin i₁ : Fin)".mentions("i") && !"ξ.i".mentions("i"));
}
