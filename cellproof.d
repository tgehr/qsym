/// Certificates for integrals of programs over real numbers. The program is data
/// in Lean, as for `cylinder.d`, but its weights can have functions in them, and
/// its draws need no bounds. The integrals are found by antiderivatives on parts
/// of the ranges, and Lean checks each of these.
module qsym.cellproof;

import qsym.cellintegral : Integral;
import qsym.celltree : Writer;
import qsym.chains : Loops;
import qsym.collected : outcomeType;
import qsym.cylinder : Leaf, Node, Reading;
import qsym.drawdata : Definitions;
import qsym.evidence : Range, Reasons, Stated, decided, nat, one, sample, zero;
import qsym.formalsum : Sum, Sums;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Rational, Sort;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.primitive : Primitive;
import qsym.realdata : Bound, Data, Fact, facts, nonnegative, nonzero, sure;
import qsym.report : ObservedTerms, Report;
import qsym.rowvalue : WrittenRows;
import qsym.types : TypeId;
import std.algorithm : any, canFind, max;
import std.array : join;
import std.conv : text, to;
import std.range : retro;

@safe:

private alias Q = Rational;

private enum ns = "Distribution.Cylinder.";

package Data mul(Data x, Data y) { return Data.of(".mul",x,y); }
package Data mask(Data c, Data x) { return Data.of(".mask",c,x); }

/// A function whose first `n` variables are integrated.
package struct Part {
    size_t n;
    Data w;
    string toString() const { return text("(",n,", ",w.toString,")"); }
}
package string list(T)(T[] xs) {
    string[] s;
    foreach (ref x; xs) s ~= x.toString;
    return "[" ~ s.join(", ") ~ "]";
}

/// `Cylinder.factors`
package Data factors(Leaf.Factor[] ws, scope Data delegate(size_t) @safe at) {
    if (!ws.length) return Data.of(".term",one);
    auto x = ws[0].data.put((i) => at(i+ws[0].behind));
    if (ws.length == 1 || !x.known) return x;
    auto y = factors(ws[1 .. $],at);
    return y.known ? mul(x,y) : y;
}

/// `Cylinder.sloped`: a number is not zero for almost all values of the first
/// variables, where this is known of the parameters.
package bool sloped(size_t n, Data t, Fact[] known) {
    switch (t.head) {
        case ".mul", ".div": if (sloped(n,t.args[0],known) && sloped(n,t.args[1],known)) return true; break;
        case ".neg", ".inv", ".pow": if (sloped(n,t.args[0],known)) return true; break;
        case ".fn": if (t.args[0].head == ".exp" || t.args[0].head == ".cosh" || t.args[0].head == ".pi") return true; break;
        default: break;
    }
    bool number(Data x) {
        auto p = x.polynomial;
        if (p.known && p.parts.length <= 1 && (!p.parts.length || !p.parts[0].monomial.length)) return p.parts.length != 0;
        return sure(known,x,Bound.apart);
    }
    if (number(t)) return true;
    foreach (p; 0 .. n) {
        Data a, b;
        if (t.put((i) => Data.atom(i < p ? i+1 : i == p ? 0 : i)).line(a,b) && a.known && number(a)) return true;
    }
    return false;
}

/// A result that is a line in the draw `p` of `n+1`, in place of this draw.
package struct Line {
    size_t n, p;
    Data slope, rest;

    static bool of(size_t n, size_t p, Data r, Fact[] known, out Line x) {
        x.n = n;
        x.p = p;
        auto behind = (size_t i) => Data.atom(i < p ? i+1 : i == p ? 0 : i <= n ? i : i+1);
        bool free(Data t) { return t.reads((i) => i != n); }
        return r.put(behind).line(x.slope,x.rest) && x.slope.known && free(x.slope) && free(x.rest) && sloped(n,x.slope,known);
    }
    /// `Cylinder.dense`: the density of the result at the variable `n`, before the others are integrated.
    Part dense(Leaf.Factor[] ws) {
        auto draw = Data.of(".div",Data.of(".sub",Data.atom(n),rest),slope);
        auto w = factors(ws,(i) => i < p ? Data.atom(i) : i == p ? draw : i <= n ? Data.atom(i-1) : Data.atom(i));
        return w.known ? Part(n,mask(nonzero(slope),mul(Data.of(".term",Data.of(".inv",Data.of(".fn",Data(".abs"),slope))),w))) : Part.init;
    }
    /// Whether it is not defined for all values of the other draws.
    bool partial() {
        static bool open(Data t) {
            Data x;
            if (t.head == ".div") x = t.args[1];
            if (t.head == ".inv") x = t.args[0];
            if (t.head == ".fn" && (t.args[0].head == ".log" || t.args[0].head == ".sqrt")) x = t.args[1];
            if (x.known && !x.closed) return true;
            foreach (y; t.args) if (open(y)) return true;
            return false;
        }
        return open(slope) || open(rest);
    }
    /// Numbers are the simplest slopes, and then products of draws.
    uint rank() {
        if (slope.closed) return 0;
        auto p = slope.polynomial;
        return p.known && p.parts.length == 1 ? 1 : 2;
    }
}

/// A function in other coordinates, where a line takes the place of one of the
/// first `n` variables. The lines are what a condition compares, and the
/// variables themselves.
package struct Moved {
    Data w;
    string before; // of the tree

    static Moved[] of(Data w, size_t n, Fact[] known) {
        Moved[] all;
        foreach (r; lines(w,n)) foreach (p; 0 .. n) {
            Line y;
            if (!Line.of(n-1,p,r,known,y) || !y.slope.closed) continue;
            all ~= Moved(y.dense([Leaf.Factor(0,w)]).w,text("(.line ",p," ",r," "));
            break;
        }
        return all;
    }
}
/// A function of a sum of at least three variables, each of which is between
/// numbers. With the partial sums in the place of the variables, every
/// integral is one of a function of a single variable.
package bool summed(Sums a, Data w, size_t n, out Moved x) {
    // The product of the terms, if every condition is on one variable.
    auto whole = a.number(1);
    bool single(Data c) {
        if ([".and",".or",".not"].canFind(c.head)) {
            foreach (x; c.args) if (!single(x)) return false;
            return true;
        }
        size_t some;
        foreach (i; 0 .. n+1) if (!c.reads((j) => j != i)) some += i < n ? 1 : 2;
        return some <= 1;
    }
    bool visit(Data t) {
        if (t.head == ".mask") return single(t.args[0]) && visit(t.args[1]);
        if (t.head == ".mul") return visit(t.args[0]) && visit(t.args[1]);
        if (t.head != ".term") return false;
        whole = a.mul(whole,a.read(t.args[0],n+1));
        return whole.known;
    }
    if (n < 3 || !visit(w)) return false;
    // The slopes of the sum, up to a factor.
    Data[] slopes;
    size_t[] vs;
    Sum first;
    foreach (i; 0 .. n+1) {
        auto v = n-i;
        Q c;
        if (!a.has(whole,v)) { if (i == n) return false; continue; }
        auto d = (new Primitive(a,v)).slope(whole);
        if (!d.known || first.known && first.parts.length && !Sums.multiple(d,first,c)) return false;
        if (!first.parts.length) { first = d; c = Q(1); }
        slopes ~= Data.number(c);
        vs ~= i;
    }
    if (vs.length < 4) return false;
    x.w = w;
    void take(size_t p, Data r) {
        Line y;
        if (!Line.of(n-1,p,r,a.known,y)) { x.w = Data.init; return; }
        x.w = y.dense([Leaf.Factor(0,x.w)]).w;
        x.before ~= text("(.line ",p," ",r," ");
        // This one is the last now.
        foreach (ref v; vs[0 .. $-1]) if (v == p) v = n-1; else if (v > p && v < n) --v;
    }
    auto sum = slopes[$-1].times(Data.atom(n));
    foreach_reverse (j; 0 .. vs.length-1) {
        if (!x.w.known) return false;
        take(vs[j],sum.plus(slopes[j].times(Data.atom(vs[j]))));
        sum = Data.atom(n-1);
    }
    // The first sums are the outer variables.
    foreach (j; 1 .. vs.length-1) if (x.w.known) take(vs[j],Data.atom(vs[j]));
    return x.w.known;
}
private Data[] lines(Data w, size_t n) {
    Data[] all;
    void add(Data r) { if (!all.canFind(r)) all ~= r; }
    void visit(Data t) {
        if (t.head == ".term") return;
        if (t.head == ".le" || t.head == ".lt") {
            auto r = Data.of(".sub",t.args[1],t.args[0]);
            size_t some;
            foreach (i; 0 .. n) some += !r.reads((j) => j != i);
            if (some > 1) add(r);
            return;
        }
        foreach (x; t.args) visit(x);
    }
    visit(w);
    foreach (i; 0 .. n-1) add(Data.atom(i));
    return all;
}

/// A program whose results are numbers, or successes that are marked, with
/// weights that are not negative.
package struct NumberProgram {
    bool markers;
    Leaf[] leaves;
    string term, proof;
    Data data;                    // of the term
    string make = ns ~ "number";  // what a result is
    string making;                // the function that makes the results from their labels, where it is given
    bool everywhere;              // Tests are defined for all values.
    string[] parameters;          // the numbers that are read and not drawn, as Lean writes them
    string claim;                 // what the certificate says of the answer, where this is something else
    Data gate;                    // That is said under this condition. Without it everything fails, or there is nothing.
    bool shutFails;
    bool boundedTests;             // A suffix is justified for bounded tests only.

    static bool of(Arena a, FunctionResult result, bool markers, out NumberProgram p, out Definitions definitions, bool density = false) {
        auto b = result.bindings;
        if (b is null || !b.integrateContinuous() || outcomeType(result,markers) != b.scalarType(Sort.real_)) return false;
        string[] parameters;
        for (;;) {
            auto r = new Reading(a,b); // It has a pointer to itself while it reads.
            r.withFunctions;
            r.parameters = parameters;
            auto loops = new Loops(r,result.reduction.output.id);
            r.call = &loops.run;
            bool bounded;
            if (density) r.totality = (string term, string args, size_t k) {
                auto tail = spelled(Data.read(term));
                if (Compact(new Sums).of(tail)) return ns ~ "Obs.defined" ~ args ~ " hF rfl";
                // Only this continuation needs the evidence. Its free inputs
                // already have values, so preserve their depth in the proof.
                auto c = Certificate(new Sums);
                c.definitions = loops.definitions;
                string evidence;
                if (!c.exist(tail,false,evidence,k)) return string.init;
                loops.definitions = c.definitions;
                bounded = true;
                return "Distribution.Cells.defined" ~ args ~ " " ~ evidence ~ " hM rfl rfl";
            };
            auto x = r.program(result.reduction.output.id,markers);
            definitions = loops.definitions;
            if (!ordered(*r,parameters)) continue;
            if (!read(x,markers,r.parameters,p,true)) return false;
            p.boundedTests = bounded;
            return !bounded || !p.parameters.length;
        }
    }
    // The parameters are in the order in which they were declared. Otherwise it is read again.
    static bool ordered(ref Reading r, ref string[] parameters) {
        import std.algorithm : isSorted, sort;
        static bool before(string x, string y) { return x.length != y.length ? x.length < y.length : x < y; }
        if (parameters.length || r.parameters.isSorted!before) return true;
        parameters = r.parameters.dup.sort!before.release;
        return false;
    }
    /// The same for finitely many results: truth values, numbers of exact sorts, constants, and tuples of them.
    /// The results can have rows in them, if there is a reader for these.
    static bool finite(Arena a, FunctionResult result, bool markers, out NumberProgram p, out OpenValue[string] values, out Reading done, out Definitions definitions, WrittenRows* rows = null) {
        auto b = result.bindings;
        if (b is null || !b.integrateContinuous() && !b.integrateDiscrete() || outcomeType(result,markers) == TypeId.init) return false;
        string[] parameters;
        Loops* loops;
        for (;;) {
            auto r = new Reading(a,b); // It has a pointer to itself while it reads.
            r.withFunctions;
            r.withConstants = true;
            r.parameters = parameters;
            loops = new Loops(r,result.reduction.output.id);
            r.call = &loops.run;
            values = null;
            if (rows !is null) {
                rows.r = r;
                rows.results = null;
                r.e.rows = &rows.read;
            }
            auto x = r.finite(result.reduction.output.id,markers,values,rows);
            if (!ordered(*r,parameters)) continue;
            if (!read(x,markers,r.parameters,p,true) || !values.length) return false;
            done = *r;
            definitions = loops.definitions;
            p.everywhere = !markers;
            if (rows !is null) {
                // The results are in a list.
                string[] vs;
                foreach (v; rows.results) vs ~= v.value;
                p.making = "(fun v => [" ~ vs.join(", ") ~ "].getD (v.getD 0 (false, 0)).2.toNat " ~ OpenEvaluation.argument(vs[0]) ~ ")";
            }
            return true;
        }
    }
    /// A part of a program with finitely many labels as its results. The claim is about the whole one.
    static bool part(Node x, bool markers, string[] parameters, string claim, string proof, out NumberProgram p) {
        x.proof = proof;
        if (!read(x,markers,parameters,p,false)) return false;
        p.claim = claim;
        p.everywhere = true;
        p.make = null;
        return true;
    }
    private static bool read(Node x, bool markers, ref string[] parameters, out NumberProgram p, bool wholeProgram) {
        if (!x.known || !x.leaves.length) return false;
        foreach (l; x.leaves) if (l.k > 12) return false; // as many integrals are too much
        p = NumberProgram(markers,x.leaves,x.term,x.proof,spelled(Data.read(x.term)));
        p.parameters = parameters;
        if (parameters.length || p.positive(null)) return true;
        if (!wholeProgram) return false;
        // As in the parameter cases, remove empty continuations before
        // asking about signs. A scale of a void branch need not have
        // a nonnegative coefficient. Keep the original test and its proof
        // for the whole program. A part has a separate enclosing claim.
        auto q = p.pruned((c) => c.closed ? decided(null,c) : -1);
        if (!q.leaves.length || !q.positive(null)) return false;
        q.proof = "let unpruned : " ~ ns ~ "Program := " ~ p.term ~ "; " ~
            "Eq.trans (b := unpruned.test F []) (" ~ p.proof ~ ") (" ~ ns ~ "Program.pruned_test (f := F) unpruned []).symm";
        p = q;
        return true;
    }
    unittest {
        enum point = "(.point [] [.one])";
        bool accepts(string left, bool whole = true) {
            string[] parameters;
            auto term = "(.add " ~ left ~ " " ~ point ~ ")";
            auto x = Node(term,"h",all(Data.read(term)));
            NumberProgram p;
            return read(x,false,parameters,p,whole);
        }
        // An actual negative summand and a partial continuation are still rejected.
        assert(accepts("(.scale (.term (.neg .one)) .void)"));
        assert(!accepts("(.scale (.term (.neg .one)) .void)",false));
        assert(!accepts("(.scale (.term (.neg .one)) " ~ point ~ ")"));
        assert(!accepts("(.scale (.term .zero) .undefined)"));
    }
    /// `Program.fails`: it has no value, whatever is drawn.
    bool fails() { return fails(data); }
    private static bool fails(Data e) {
        switch (e.head) {
            case ".undefined": return true;
            case ".scale", ".draw": return fails(e.args[1]);
            case ".choose": return fails(e.args[1]) && fails(e.args[2]);
            case ".add": return fails(e.args[0]) || fails(e.args[1]);
            default: return false;
        }
    }
    // Every part of it has a value. These are the weights in it.
    private static bool complete(Data e, ref Data[] weights) {
        switch (e.head) {
            case ".undefined": return false;
            case ".scale", ".draw": weights ~= e.args[0]; return complete(e.args[1],weights);
            case ".choose": return complete(e.args[1],weights) && complete(e.args[2],weights);
            case ".add": return complete(e.args[0],weights) && complete(e.args[1],weights);
            default: return true;
        }
    }
    /// `Program.nonneg`: no weight is negative, by its form and what is known of the parameters.
    bool positive(Fact[] known) {
        Data[] weights;
        if (!complete(data,weights)) return false;
        foreach (w; weights) if (!nonnegative(known,w)) return false;
        return true;
    }
    /// The same. A sign that does not follow is one that has to be known.
    bool positive(ref Certificate e) {
        Data[] weights;
        if (!complete(data,weights)) return e.fail("a part of the program has no value");
        if (positive(e.a.known)) return true;
        void visit(Data w) {
            if (w.head != ".term") { foreach (x; w.args[w.head == ".mask" .. $]) visit(x); return; }
            // Logarithms are read for some values of the draws.
            import std.math : isNaN;
            Sum s;
            auto at = e.a.at;
            foreach (x; [real.nan,0.3141L,1.7320L,-0.6180L,-1.7320L]) {
                e.a.at = null;
                if (!isNaN(x)) foreach (i; 0 .. 16) e.a.at ~= x*(1+0.01L*i);
                s = e.a.read(w.args[0],16);
                if (s.known) break;
            }
            e.a.at = at;
            auto open = e.least.length;
            foreach (c; e.a.coefficients(s)) if (e.a.parametric(c) && !e.closed.tries(Bound.least,e.a.data(c,0))) e.least ~= c;
            if (open == e.least.length && w.args[0].closed) e.reasoned ~= w.args[0];
        }
        foreach (w; weights) if (!nonnegative(e.a.known,w)) visit(w);
        return e.fail("a weight can be negative");
    }
    /// `Program.pruned`: without the parts that are not reached, where some conditions are decided.
    NumberProgram pruned(scope int delegate(Data) @safe holds) {
        static bool vanishes(Data t) {
            switch (t.head) {
                case ".zero": return true;
                case ".term", ".neg", ".inv": return vanishes(t.args[0]);
                case ".add", ".sub": return vanishes(t.args[0]) && vanishes(t.args[1]);
                case ".mul", ".div": return vanishes(t.args[0]) || vanishes(t.args[1]);
                default: return false;
            }
        }
        auto none = Data.of(".term",zero);
        Data weight(Data w) {
            if (w.head == ".term") return vanishes(w) ? none : w;
            if (w.head == ".mask") {
                auto k = holds(w.args[0]);
                if (!k) return none;
                auto x = weight(w.args[1]);
                return k > 0 || x == none ? x : mask(w.args[0],x);
            }
            auto x = weight(w.args[0]), y = weight(w.args[1]);
            if (w.head == ".add") return y == none ? x : Data.of(w.head,x,y);
            return x == none || y == none ? none : Data.of(w.head,x,y);
        }
        // Parts that do nothing are left out, too.
        static bool void_(Data e) { return e.head == ".void"; }
        Data visit(Data e) {
            switch (e.head) {
                case ".scale", ".draw": auto x = visit(e.args[1]); return void_(x) ? x : Data.of(e.head,weight(e.args[0]),x);
                case ".add": auto x = visit(e.args[0]), y = visit(e.args[1]); return void_(x) ? y : void_(y) ? x : Data.of(e.head,x,y);
                case ".choose":
                    auto k = holds(e.args[0]);
                    if (k >= 0) return visit(e.args[k ? 1 : 2]);
                    auto x = visit(e.args[1]), y = visit(e.args[2]);
                    return void_(x) && void_(y) ? x : Data.of(e.head,e.args[0],x,y);
                default: return e;
            }
        }
        return with_(visit(data));
    }
    /// `Program.fixed`: with a number in the place of a parameter.
    NumberProgram fixed(size_t i, Data u) { return with_(data.fixed(i,u)); }
    private NumberProgram with_(Data e) {
        if (e == data) return this;
        auto p = this;
        p.data = e;
        p.term = e.toString;
        p.leaves = all(e);
        return p;
    }
    // `Program.leaves`
    private static Leaf[] all(Data e) {
        Leaf[] times(Leaf[] ls, Data w) { foreach (ref l; ls) l = l.times(Leaf.Factor(0,w)); return ls; }
        Data when(Data c) { return mask(c,Data.of(".term",one)); }
        switch (e.head) {
            case ".point":
                string[] label;
                foreach (x; e.args[0].args) label ~= "(" ~ x.head ~ ", " ~ x.args[0].head ~ ")";
                return [Leaf(0,null,label,e.args[1].args)];
            case ".scale": return times(all(e.args[1]),e.args[0]);
            case ".choose": return times(all(e.args[1]),when(e.args[0])) ~ times(all(e.args[2]),when(Data.of(".not",e.args[0])));
            case ".add": return all(e.args[0]) ~ all(e.args[1]);
            case ".draw":
                auto ls = all(e.args[1]);
                foreach (ref l; ls) l = l.drawn(Leaf.Factor(0,e.args[0]));
                return ls;
            default: return null;
        }
    }
    // `Cylinder.when` is a weight that is one or zero.
    private static Data spelled(Data x) {
        if (x.head == ns ~ "when") return mask(x.args[0],Data.of(".term",one));
        foreach (ref y; x.args) y = spelled(y);
        return x;
    }
    /// The leaf is a failure, which has no result.
    bool fails(Leaf l) const { return markers && !l.label.length; }
    /// The function of the weights, before it is integrated over the draws.
    static Part whole(Leaf l) { return Part(l.k,factors(l.ws,(i) => Data.atom(i))); }

    /// `Reads` or `Meets`: what the certificate says of the answer.
    void evaluated(ObservedTerms* terms, string program) const {
        import std.array : replace;
        if (claim.length) {
            terms.claim = claim.replace("@program@",program);
            terms.evaluation = proof;
        } else terms.claim = (everywhere ? "Distribution.Cells.Meets (" : ns ~ (boundedTests ? "MildReads (" : "Reads (")) ~ (markers ? ns ~ "flagged " : "") ~ make ~ ") @answer@ " ~ program ~ " []";
        if (boundedTests) terms.evaluation = "(fun t F hM ht => let hF := hM.tame\n    " ~ proof ~ ")";
        else if (!claim.length) terms.evaluation = "(fun t F " ~ (everywhere ? "hy " : "") ~ "hF ht =>\n    " ~ proof ~ ")";
        if (!parameters.length) return;
        auto values = "(letI : RealTerm.Values := .of [" ~ parameters.join(", ") ~ "]; ";
        terms.claim = values ~ terms.claim ~ ")";
        terms.evaluation = values ~ terms.evaluation ~ ")";
    }
}

/* When all integrals exist. */

// `Program.compact`: every draw is between polynomials in the ones before it.
private struct Compact {
    Sums a;

    // `wholeTerm`: bounded where the variables are.
    private bool local(Data t) {
        switch (t.head) {
            case ".inv": return number(t.args[0]);
            case ".div": return local(t.args[0]) && number(t.args[1]);
            case ".fn": return ![".log",".power"].canFind(t.args[0].head) && local(t.args[1]);
            case ".neg", ".pow", ".term": return local(t.args[0]);
            case ".mask": return local(t.args[1]);
            case ".add", ".sub", ".mul": return local(t.args[0]) && local(t.args[1]);
            default: return true;
        }
    }
    // `fixed`
    private bool number(Data t) {
        auto p = t.polynomial;
        return p.known && (!p.parts.length || p.parts.length == 1 && !p.parts[0].monomial.length) || t.closed;
    }
    // An end of the innermost variable where `d` is not negative.
    private bool linear(Data d, bool upper) {
        enum many = 64;
        Sum[] c;
        Q q;
        return d.polynomial.known && a.polynomial(a.read(d,many),many-1,c) && c.length == 2 && c[1].number(q) && (upper ? q < Q(0) : q > Q(0));
    }
    private bool ended(Data w, bool upper) {
        switch (w.head) {
            case ".le", ".lt": return linear(Data.of(".sub",w.args[1],w.args[0]),upper);
            case ".not": auto c = w.args[0]; return (c.head == ".le" || c.head == ".lt") && linear(Data.of(".sub",c.args[0],c.args[1]),upper);
            case ".and", ".mask", ".mul": return ended(w.args[0],upper) || ended(w.args[1],upper);
            case ".add": return ended(w.args[0],upper) && ended(w.args[1],upper);
            default: return false;
        }
    }
    bool of(Data e) {
        switch (e.head) {
            case ".void": return true;
            case ".point":
                foreach (r; e.args[1].args) if (!local(r)) return false;
                return true;
            case ".scale": return local(e.args[0]) && of(e.args[1]);
            case ".choose": return of(e.args[1]) && of(e.args[2]);
            case ".add": return of(e.args[0]) && of(e.args[1]);
            case ".draw": return local(e.args[0]) && ended(e.args[0],false) && ended(e.args[0],true) && of(e.args[1]);
            default: return false;
        }
    }
}

/// Bounds already present in a weight, even if it contains functions.
package bool hasEnd(Data weight, bool upper) { return Compact(new Sums).ended(weight,upper); }

/// Whether all integrals of a program exist for this reason.
package bool compact(string program) { return Compact(new Sums).of(NumberProgram.spelled(Data.read(program))); }

/// `Term.growth` and `Piece.growth`: the power of the variables like which this
/// can grow, or -1 where none is known.
private int growth(Data t, Fact[] known) {
    if (capped(t,known)) return 0;
    int x(size_t i) { return growth(t.args[i],known); }
    int both(int delegate(int,int) @safe f) {
        auto m = x(0), n = m < 0 ? m : x(1);
        return n < 0 ? n : f(m,n);
    }
    switch (t.head) {
        case ".atom": return 1;
        case ".term", ".neg": return x(0);
        case ".mask": return x(1);
        case ".fn": return t.args[0].head == ".abs" || t.args[0].head == ".sqrt" ? x(1) : -1;
        case ".add", ".sub": return both((m,n) => max(m,n));
        case ".mul": return both((m,n) => m+n);
        case ".div": return t.args[1].closed ? x(0) : -1;
        case ".pow": auto m = x(0); return m < 0 ? m : m*t.args[1].head.to!int;
        default: return -1;
    }
}
// `Term.capped`: bounded for all values of the variables.
private bool capped(Data t, Fact[] known) {
    if (t.closed && t.head != ".mask" && t.head != ".term") return true;
    switch (t.head) {
        case ".mask": return capped(t.args[1],known);
        case ".term", ".neg", ".pow": return capped(t.args[0],known);
        case ".add", ".sub", ".mul": return capped(t.args[0],known) && capped(t.args[1],known);
        case ".div": return capped(t.args[0],known) && t.args[1].closed;
        case ".fn":
            if (t.args[0].head == ".exp") return sure(known,Data.of(".neg",t.args[1]),Bound.least);
            return [".sin",".cos",".tanh",".atan",".erf",".erfc",".pi"].canFind(t.args[0].head);
        default: return false;
    }
}

/* The certificate. */

package struct Certificate {
    Sums a;
    Definitions definitions;
    Reasons closed; // facts about numbers
    string failure;
    /// A mass that can be zero in this case of the parameters, and the proof for it.
    Data undecided;
    string massive;
    /// Numbers with parameters that must not be negative, as they are factors of weights.
    Sum[] least;
    /// Those for which there is a reason that a form does not show.
    Data[] reasoned;
    /// The share of the successes if there is a mean only where it is positive.
    Data successes;
    /// The name of the program, if it is the part of another one for a case of the parameters.
    string program;
    /// A law with this program, if this is not the answer.
    string source;
    /// What the certificate says of the program, and that no weight is negative.
    string reads() {
        return (source.length ? source : program.length ? "reads" : "(evaluated γ ξ ρ)") ~ " " ~ positive;
    }
    /// That no weight is negative.
    string positive() { return program.length ? definitions.claim("positive",program ~ ".nonneg = true") : "rfl"; }

    this(Sums a) {
        this.a = a;
        closed = new Reasons(a,null,null);
    }
    bool fail(string s) { if (!failure.length) failure = s; return false; }
    /// For the same program and the same case of its parameters, without facts from other integrals.
    Certificate another() {
        auto s = new Sums;
        s.parameters = a.parameters;
        s.known = a.known;
        auto e = Certificate(s);
        e.definitions = definitions;
        e.program = program;
        return e;
    }

    /// A sum of integrals.
    static struct Total {
        Sum value;
        Data raw = zero; // as Lean finds it
        string[] trees;
    }
    /// If the sum has to be positive, one of the functions is so in a cell.
    bool total(Part[] ds, out Total t, bool positive = false) {
        Data[] raws;
        foreach (d; ds) {
            a.at = null;
            Course c;
            if (!course(d.w,0,d.n,closed,positive,c)) return false;
            t.trees ~= c.tree;
            t.value = a.shortened(a.add(t.value,c.value));
            raws ~= c.raw;
        }
        foreach (x; raws.retro) t.raw = x.plus(t.raw);
        a.at = null;
        return t.value.known && (!positive || fail("nothing that is positive"));
    }
    /// The integral of a function over the variables behind the first `k` ones, at the present values of these.
    static struct Course {
        Sum value;
        Data raw; // as Lean finds it
        string tree;
        Sum[] signs; // The tree is right wherever these are positive.
    }
    private bool course(Data w, size_t k, size_t total, Reasons n, ref bool positive, out Course c) {
        uint fuel = 12;
        return course(w,k,total,n,positive,c,total-k,fuel);
    }
    // `Tree.result`: lines take the places of some variables if nothing is found otherwise.
    private bool course(Data w, size_t k, size_t total, Reasons n, ref bool positive, out Course c, size_t moves, ref uint fuel) {
        auto at = a.at.dup, old = failure, hs = n.hs, notes = n.notes, missing = n.failure, steps = n.fuel;
        auto i = new Integral(a,w,total);
        auto r = i.solve(k);
        a.at = at.dup;
        c.signs = r.signs;
        if (r.ok) {
            auto t = new Writer(a,w,total,definitions);
            t.seeking = positive;
            auto x = t.write(r.tree,n);
            a.at = at.dup;
            if (!t.failure.length && !n.failure.length) {
                definitions = t.definitions;
                positive = t.seeking;
                c.value = r.value;
                c.raw = x.value;
                c.tree = x.tree;
                return true;
            }
            fail(t.failure.length ? t.failure : n.failure);
        } else fail("no integral of " ~ w.toString ~ ": " ~ i.trouble);
        n.hs = hs;
        n.notes = notes;
        n.failure = missing;
        n.fuel = steps;
        if (moves > 1) foreach (m; Moved.of(w,total-k,a.known)) {
            if (!fuel) return false;
            --fuel;
            Course d;
            if (course(m.w,k,total,n,positive,d,moves-1,fuel)) {
                c = d;
                c.tree = m.before ~ d.tree ~ ")";
                failure = old; // of ways that were tried before
                return true;
            }
        }
        return false;
    }
    /// `Weight`: such a sum for these leaves. If its sign is needed and is not
    /// evident, it follows from the functions.
    bool weigh(Part[] leaves, bool sign, out Total t, out string shown) {
        auto old = this;
        auto hs = closed.hs;
        auto notes = closed.notes;
        void again() { definitions = old.definitions; failure = old.failure; closed.hs = hs; closed.notes = notes; closed.failure = null; t = t.init; }
        if (!total(leaves,t)) return false;
        auto M = a.data(t.value,0);
        auto positive = sign && !t.value.zero && !closed.tries(Bound.above,M);
        if (positive) {
            again();
            if (!total(leaves,t,true)) {
                positive = false;
                again();
                total(leaves,t);
            }
        }
        shown = "⟨" ~ (positive ? "true" : "false") ~ ", [" ~ t.trees.join(", ") ~ "], " ~ same(t.raw,M) ~ "⟩";
        apart();
        if (positive) closed.hs = Stated(Bound.above,M) ~ closed.hs;
        return true;
    }
    /// The notes for a mass are apart from the others, which can use its sign.
    string given;
    private void apart() { given = closed.shown; closed.notes = null; }
    string same(Data s, Data t) { a.at = null; return definitions.brief("names","Option RealTerm.Names",closed.same(s,t)); }

    /// The integral of a function over the draws behind the first `k` ones, if a
    /// tree is right for all values of these.
    static struct Inner {
        Sum value;
        string notes, tree;
        Data shown;   // the value
        string names; // for the comparison with it
    }
    private bool inner(Data w, size_t k, size_t total, bool same, out Inner d) {
        a.at = null;
        foreach (i; 0 .. k) a.at ~= [0.3141L,-0.7712L,1.6180L,-1.4142L][i%4]*(1+0.1L*i);
        Sum[] signs;
        return inner(w,k,total,same,null,d,signs,false);
    }
    // The same for values with these facts, at the present ones. The tree is right wherever the last sums are positive.
    private bool inner(Data w, size_t k, size_t total, bool same, Stated[] facts, out Inner d, out Sum[] signs, bool moves) {
        auto n = new Reasons(a,new Range[k],facts);
        bool none;
        Course c;
        uint fuel = 12;
        auto found = course(w,k,total,n,none,c,moves ? total-k : 0,fuel);
        signs = c.signs;
        d.value = c.value;
        if (found && same) {
            d.shown = a.data(c.value,k,true);
            d.names = n.same(c.raw,d.shown);
        }
        a.at = null;
        if (!found) return false;
        if (n.failure.length) return fail(n.failure);
        d.notes = n.shown;
        d.tree = c.tree;
        return true;
    }
    /// `Drawn`: the mass of one draw, or the moment for a power.
    private bool draw(Data w, size_t k, uint n, out Inner d, ref string[] ds) {
        if (!inner(n ? powered(n,w) : w,k,k+1,true,d)) return false;
        ds ~= text("⟨",n,", ",d.notes,", ",d.tree,", ",d.shown,", ",d.names,"⟩");
        return true;
    }
    /// An inline Drawn witness for omitting a coordinate from the
    /// observation. Keep the original draw if a separate block of
    /// definitions or facts about external parameters would be needed.
    static string unitDraw(Data w, size_t k) {
        import std.algorithm : startsWith;
        if (!nonnegative(null,w) || w.mentions(f => f.startsWith("(.par "))) return null;
        auto c = Certificate(new Sums);
        Inner d;
        string[] ds;
        return c.draw(w,k,0,d,ds) && d.shown == one && !c.definitions.code.length ? ds[0] : null;
    }
    /// `Program.mass`: by the masses of the draws, where both cases of a condition have the same one.
    bool drawn(Data e, size_t k, ref string[] ds, out Sum value, out Data raw) {
        Sum y;
        Data t;
        switch (e.head) {
            case ".point": value = Sums.number(1); raw = one; return true;
            case ".void": raw = zero; return true;
            case ".scale":
                auto c = e.args[0];
                if (c.head != ".term" || !c.args[0].closed || !drawn(e.args[1],k,ds,y,t)) return false;
                value = a.mul(a.read(c.args[0],0),y);
                raw = c.args[0].times(t);
                return value.known;
            case ".choose":
                return drawn(e.args[1],k,ds,y,t) && drawn(e.args[2],k,ds,value,raw) && t == raw;
            case ".add":
                Sum z;
                Data u;
                if (!drawn(e.args[0],k,ds,y,t) || !drawn(e.args[1],k,ds,z,u)) return false;
                value = a.add(y,z);
                raw = t.plus(u);
                return true;
            case ".draw":
                Inner d;
                if (!draw(e.args[0],k,0,d,ds)) return false;
                if (!d.shown.closed) return fail("a mass that is not the same everywhere");
                if (!drawn(e.args[1],k+1,ds,y,t)) return false;
                value = a.mul(d.value,y);
                raw = d.shown.times(t);
                return true;
            default: return false;
        }
    }
    /// `Program.grows`: the power of the draws before these ones like which the
    /// integrals grow, of one, or also of the results. A draw has evidence for
    /// its mass, and for a moment that is needed inside. The even ones are
    /// integrals that do not depend on the sign of the draw.
    bool grows(Data e, size_t k, bool results, ref string[] ds, out int n) {
        int x, y;
        bool power(Data t, out int n) { n = growth(t,a.known); return n >= 0 || fail("no power like which this grows: " ~ t.toString); }
        switch (e.head) {
            case ".point": return !results || !e.args[1].args.length || power(e.args[1].args[0],n);
            case ".void": return true;
            case ".scale":
                if (!grows(e.args[1],k,results,ds,x) || !power(e.args[0],y)) return false;
                n = x+y;
                return true;
            case ".choose", ".add":
                if (!grows(e.args[$-2],k,results,ds,x) || !grows(e.args[$-1],k,results,ds,y)) return false;
                n = max(x,y);
                return true;
            case ".draw":
                int m;
                Inner mass;
                if (!grows(e.args[1],k+1,results,ds,m) || !draw(e.args[0],k,0,mass,ds) || !power(mass.shown,n)) return false;
                if (!m) return true;
                foreach (i; m%2 ? [m+1,m] : [m]) {
                    Inner moment;
                    failure = null;
                    if (draw(e.args[0],k,i,moment,ds) && power(moment.shown,y)) {
                        n = max(i+n,y);
                        return true;
                    }
                }
                return false;
            default: return false;
        }
    }
    /// `Mass.shows`: the mass of a program with these leaves, by those of the
    /// draws, or as a sum of integrals that all exist. The name of the
    /// certificate is shown.
    bool mass(Data program, Part[] leaves, bool sign, out Total all, out string shown) {
        string[] draws;
        if (drawn(program,0,draws,all.value,all.raw)) {
            all.value = a.shortened(all.value);
            shown = "(.drawn [" ~ draws.join(",\n    ") ~ "] " ~ same(all.raw,a.data(all.value,0)) ~ ")";
            apart();
        } else {
            failure = null;
            all = all.init;
            string evidence;
            if (!exist(program,false,evidence) || !weigh(leaves,sign,all,shown)) return false;
            shown = "(.summed " ~ evidence ~ " " ~ shown ~ ")";
        }
        shown = definitions.add("mass","Distribution.Cells.Mass",shown);
        return true;
    }
    /// `Cause`: why the weights of a leaf times the size of its result can be
    /// integrated over its draws, whatever the `k` variables outside are.
    private bool cause(Leaf l, size_t k, bool results, out string shown) {
        auto r = results && l.results.length ? l.results[0] : Data.init;
        // Conditions with variables outside are not needed often.
        Leaf.Factor[] rest;
        bool[] left;
        foreach (f; l.ws) {
            left ~= f.data.head == ".mask" && f.data.args[1] == Data.of(".term",one) && !f.data.reads((i) => i+f.behind < l.k);
            if (!left[$-1]) rest ~= f;
        }
        while (left.length && !left[$-1]) left = left[0 .. $-1];
        auto old = failure;
        bool found(Data t) {
            foreach (all_; left.length ? [false,true] : [true]) {
                auto w = mul(Data.of(".term",t),factors(all_ ? l.ws : rest,(i) => Data.atom(i)));
                uint fuel = 12;
                auto before = definitions;
                if (cases(w,k,k+l.k,null,fuel,shown)) {
                    if (!all_) shown = text("(.free ",left," ",shown,")");
                    failure = old; // of ways that were tried before
                    return true;
                }
                definitions = before;
            }
            return false;
        }
        if (found(r.known ? Data.of(".add",one,big(l.k,r)) : one)) return true;
        string notes;
        Data b;
        if (!r.known || !bounded(l,k,r,b,notes) || !found(Data.of(".add",one,b))) return false;
        shown = "(.capped " ~ b.toString ~ " " ~ notes ~ " " ~ shown ~ ")";
        return true;
    }
    // A number that the result does not exceed where there are weights.
    private bool bounded(Leaf l, size_t k, Data r, out Data b, out string notes) {
        auto w = factors(l.ws,(i) => Data.atom(i));
        auto n = k+l.k;
        real largest = 0;
        size_t some;
        foreach (t; 0 .. 600) {
            import std.math : abs, exp, isFinite;
            a.at = null;
            foreach (i; 0 .. n) {
                auto x = (t+1)*(0.6180339887L+0.1327L*i)%1, y = exp(6*x-4);
                a.at ~= (t>>i&1) ? y : -y;
            }
            if (!alive(w,n)) continue;
            auto x = abs(a.value(a.read(r,n)));
            if (!x.isFinite) continue;
            if (x > 64) return false;
            ++some;
            largest = max(largest,x);
        }
        a.at = null;
        if (some < 8) return false;
        auto whole = cast(uint)(largest+1-1e-9L);
        b = whole < 2 ? one : nat(whole);
        // The conditions of the weights, wherever they are positive.
        Stated[] hs;
        void tells(Data w) {
            if (w.head == ".mask") foreach (f; facts(w.args[0],true)) hs ~= Stated(f.bound,f.t);
            if (w.head == ".mask") tells(w.args[1]);
            if (w.head == ".mul") foreach (x; w.args) tells(x);
        }
        tells(w);
        uint t;
        if (!sample(a,n,hs,t)) return false;
        // First as they are, then written as expressions of their own.
        foreach (simple; [false,true]) {
            auto m = new Reasons(a,new Range[n],hs);
            if (simple) foreach (h; hs) {
                auto x = a.read(h.t,n);
                m.tries(h.bound,a.data(a.sign(x) < 0 ? a.negated(x) : x,n));
            }
            if (!m.need(Bound.least,Data.of(".sub",b,r)) || !m.need(Bound.least,Data.of(".add",b,r))) continue;
            a.at = null;
            notes = m.shown;
            return true;
        }
        a.at = null;
        return false;
    }
    // Whether there are weights at the present values.
    private bool alive(Data w, size_t n) {
        bool holds(Data c) {
            real x(size_t i) { return a.value(a.read(c.args[i],n)); }
            switch (c.head) {
                case ".le": return x(0) <= x(1);
                case ".lt": return x(0) < x(1);
                case ".not": return !holds(c.args[0]);
                case ".and": return holds(c.args[0]) && holds(c.args[1]);
                case ".or": return holds(c.args[0]) || holds(c.args[1]);
                default: return c.args.length && c.args[0].head == "true";
            }
        }
        switch (w.head) {
            case ".mask": return holds(w.args[0]) && alive(w.args[1],n);
            case ".mul": return alive(w.args[0],n) && alive(w.args[1],n);
            case ".add": return alive(w.args[0],n) || alive(w.args[1],n);
            default: return true;
        }
    }
    // A tree, or trees for both signs of an expression in the variables outside.
    private bool cases(Data w, size_t k, size_t total, Stated[] known, ref uint fuel, out string shown) {
        uint t;
        if (!sample(a,k,known,t)) return fail("no values of the variables outside");
        if (!fuel) return fail("too many cases");
        --fuel;
        auto at = a.at.dup;
        Inner d;
        Sum[] signs;
        Data e;
        foreach (moves; [false,true]) {
            a.at = at.dup;
            if (inner(w,k,total,false,known,d,signs,moves)) {
                shown = "(.tree " ~ d.notes ~ " " ~ d.tree ~ ")";
                return true;
            }
            a.at = at.dup;
            auto n = new Reasons(a,new Range[k],known);
            // Rather one that can be negative than one that can only be zero.
            Data weak;
            foreach (s; signs) {
                auto y = a.data(s,k);
                if (n.tries(Bound.above,y)) continue;
                if (n.tries(Bound.least,y)) { if (!weak.known) weak = y; } else { e = y; break; }
            }
            if (!e.known) e = weak;
            if (e.known) break;
        }
        a.at = null;
        if (!e.known) return false;
        string x, y;
        if (!cases(w,k,total,Stated(Bound.above,e) ~ known,fuel,x) || !cases(w,k,total,Stated(Bound.least,Data.of(".neg",e)) ~ known,fuel,y)) return false;
        shown = "(.split " ~ e.toString ~ " " ~ x ~ " " ~ y ~ ")";
        return true;
    }
    /// `Program.traced`: a reason for every integral of one, or of one and the
    /// absolute values of the results, over a draw and those inside it.
    bool traced(Data e, size_t k, bool results, ref string[] ds, out Leaf[] leaves) {
        Leaf[] times(Leaf[] ls, Data w) { Leaf[] all; foreach (l; ls) all ~= l.times(Leaf.Factor(0,w)); return all; }
        Leaf[] p, q;
        switch (e.head) {
            case ".point": leaves = [Leaf(0,null,null,e.args[1].args)]; return true;
            case ".void": return true;
            case ".scale":
                if (!traced(e.args[1],k,results,ds,p)) return false;
                leaves = times(p,e.args[0]);
                return true;
            case ".choose", ".add":
                if (!traced(e.args[$-2],k,results,ds,p) || !traced(e.args[$-1],k,results,ds,q)) return false;
                Data when(Data c) { return mask(c,Data.of(".term",one)); }
                leaves = e.head == ".add" ? p ~ q : times(p,when(e.args[0])) ~ times(q,when(Data.of(".not",e.args[0])));
                return true;
            case ".draw":
                if (!traced(e.args[1],k+1,results,ds,p)) return false;
                foreach (l; p) {
                    leaves ~= l.drawn(Leaf.Factor(0,e.args[0]));
                    string c;
                    if (!cause(leaves[$-1],k,results,c)) return false;
                    ds ~= c;
                }
                return true;
            default: return false;
        }
    }
    /// `Evidence.shows`: all integrals exist.
    bool exist(Data e, bool results, out string shown, size_t k = 0) {
        if ((Compact(new Sums)).of(e)) { shown = ".bounds"; return true; }
        auto before = definitions;
        string[] ds;
        int n;
        auto found = grows(e,k,results,ds,n);
        if (!found) {
            failure = null;
            definitions = before;
            ds = null;
            Leaf[] ls;
            if (!traced(e,k,results,ds,ls)) return false;
        }
        shown = "(." ~ (found ? "moments" : "trees") ~ " [" ~ ds.join(",\n    ") ~ "])";
        return true;
    }
}

/// The mass of a program, and which part of it some of the leaves have.
package struct Shares {
    Part[] whole; // the weights of every leaf
    Certificate.Total all;
    string mass;  // `Mass`
    Data M, c;    // the number, and the factor of the parts
    bool normalize, everywhere, boundedTests;

    static bool of(ref Certificate e, NumberProgram p, bool normalize, out Shares s) {
        foreach (l; p.leaves) s.whole ~= p.whole(l);
        if (!e.mass(p.data,s.whole,normalize,s.all,s.mass)) return false;
        s.normalize = normalize;
        s.everywhere = p.everywhere;
        s.boundedTests = p.boundedTests;
        s.M = e.a.data(s.all.value,0);
        s.c = one;
        Q total;
        if (normalize && !e.closed.need(Bound.apart,s.M)) {
            e.undecided = s.M;
            e.massive = s.massive(e);
            return e.fail("the mass can be zero");
        }
        if (normalize) s.c = s.all.value.number(total) ? Data.number(total.inverse) :
            e.a.parametric(s.all.value) && s.all.value.parts.length == 1 ? e.a.data(e.a.inverse(s.all.value),0) : Data.of(".inv",s.M);
        return true;
    }
    /// The share of the failures, where a report is about a case of the
    /// parameters. If there are no successes, the mean is zero.
    void failures(ref Certificate e, Data lost, ref Certificate.Total t, string names, string unit, NumberProgram p, ref Report report) {
        enum ns = "(Distribution.Cells.";
        auto evidence = massive(e) ~ "\n    " ~ e.reads ~ " rfl";
        report.leanError = report.law.leanError;
        report.terms.failure = ns ~ "failure_" ~ (normalize ? "share (c := " ~ c.toString ~ ")" : "mass") ~ " (p := " ~ lost.toString ~ ") (Ts := [" ~ t.trees.join(", ") ~ "]) (N := " ~ names ~ ")" ~
            (normalize ? " (N' := " ~ unit ~ ")" : "") ~ "\n    " ~ evidence ~ (normalize ? " rfl)" : ")");
        if (!normalize || report.law.mean.length) return;
        size_t[] kept;
        foreach (i, l; p.leaves) if (!p.fails(l)) kept ~= i;
        auto rule = "no_success ";
        auto K = zero;
        if (kept.length) {
            Certificate.Total all_;
            string same;
            if (!part(e,kept,all_)) return;
            K = share(e,all_,same);
            auto none = K.head == ".zero" || e.closed.tries(Bound.least,zero.minus(K));
            if (e.closed.failure.length) return;
            if (!none) e.successes = K;
            rule = "no_success_share (c := " ~ c.toString ~ ") (K := " ~ K.toString ~ ") (Ts := [" ~ all_.trees.join(", ") ~ "]) (N := " ~ same ~ ") (N' := " ~ unit ~ ")\n    ";
            evidence = massive(e) ~ "\n    " ~ e.reads ~ " rfl rfl rfl";
        }
        if (e.successes.known) return;
        report.law.mean = report.leanMean = "0";
        report.terms.mean = "(Or.inr ⟨" ~ ns[1 .. $] ~ rule ~ evidence ~ ", rfl⟩)";
        report.terms.conditioned = true;
    }
    /// The names for `c*M = 1`.
    string unit(ref Certificate e) { return e.same(c.times(M),one); }
    /// `mass_value`: the mass of the answer, with the facts that others use.
    string massive(ref Certificate e) {
        return "(Distribution.Cells.mass_" ~ (everywhere ? "met" : boundedTests ? "bounded" : "value") ~ " (M := " ~ M.toString ~ ") (ns := " ~ e.given ~ ") (ks := " ~ e.closed.shown ~ ") (W := " ~ mass ~ ") " ~ e.reads ~ " " ~
            (e.program.length ? e.definitions.claim("weighed",mass ~ ".shows (Distribution.Cells.known " ~ e.given ~ ") " ~ e.program ~ " " ~ M.toString ~ " = true") : "rfl") ~ ")";
    }
    string facts(ref Certificate e) { return mass ~ ".facts " ~ M.toString ~ " " ~ e.given ~ " " ~ e.closed.shown; }
    /// The integrals of some of the leaves. They can be known from the mass.
    bool part(ref Certificate e, size_t[] ns, out Certificate.Total t) {
        Data[] raws;
        foreach (n; ns) {
            Certificate.Total x;
            auto before = e.definitions;
            if (!e.total([whole[n]],x)) return false;
            if (all.trees.length) { e.definitions = before; x.trees = [all.trees[n]]; }
            t.trees ~= x.trees;
            t.value = e.a.add(t.value,x.value);
            raws ~= x.raw;
        }
        foreach (x; raws.retro) t.raw = x.plus(t.raw);
        return true;
    }
    /// Their part of the mass, and the names for `scaled`.
    Data share(ref Certificate e, ref Certificate.Total t, out string names) {
        auto w = e.a.data(t.value,0), x = normalize ? quotient(e.a,t.value,all.value) : w;
        names = normalize && x == Data.of(".div",w,M) ? e.same(t.raw,w) : e.same(c.times(t.raw),x);
        return x;
    }
}

/// A quotient of numbers. If the second one is a sum, it stands below.
package Data quotient(Sums a, Sum x, Sum y) {
    Q q;
    if (!x.zero && Sums.multiple(x,y,q)) return Data.number(q);
    if (y.parts.length < 2 || x.zero) return a.data(a.over(x,y),0);
    auto z = a.cancelled(a.over(x,y));
    if (z.parts.length <= x.parts.length && !a.divides(z)) return a.data(z,0);
    auto c = Sums.scale(Sums.common(y),Sums.content(y,x));
    return Data.of(".div",a.data(a.over(x,c),0),a.data(a.over(y,c),0));
}
/// `Term.big`: an expression that is not smaller than the absolute value of
/// another one, up to a factor that does not depend on the first `k` variables.
private Data big(size_t k, Data t) {
    Data absolute(Data x) {
        return [".zero",".one",".nat"].canFind(x.head) || x.head == ".fn" && [".exp",".sqrt",".abs"].canFind(x.args[0].head) ? x : Data.of(".fn",Data(".abs"),x);
    }
    bool outside(Data t) { return t.reads((i) => i >= k); }
    Data x(size_t i) { return big(k,t.args[i]); }
    if (outside(t)) return one;
    switch (t.head) {
        case ".neg": return x(0);
        case ".add", ".sub": return Data.of(".add",x(0),x(1));
        case ".mul": return x(0).times(x(1));
        case ".div": return outside(t.args[1]) ? x(0) : Data.of(".div",x(0),absolute(t.args[1]));
        case ".inv": return Data.of(".inv",absolute(t.args[0]));
        case ".pow": return Data.of(".pow",x(0),t.args[1]);
        default: return absolute(t);
    }
}
/// `powered`: a power of the absolute value of a draw, times its weight.
private Data powered(uint n, Data w) {
    auto x = Data.atom(0);
    return mul(Data.of(".term",Data.of(".pow",n%2 ? Data.of(".fn",Data(".abs"),x) : x,Data(n.to!string))),w);
}
