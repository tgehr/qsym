module qsym.drawdata;

import qsym.ir : Rational;
import qsym.realterm : RealTerms, rationalForm;
import qsym.uniformreport : Interval;
import std.array : join;
import std.conv : text;

@safe:

package enum splineNames = "Distribution.Uniform.Spline.";

/// What a program returns with a certain weight: a place that is affine in its
/// variables, the innermost first, moved by draws from certain ranges.
struct Leaf {
    Rational weight = Rational(1), constant;
    Rational[] slopes;
    Interval[] boxes;

    Rational slope(size_t i) const { return i < slopes.length ? slopes[i] : Rational(0); }

    /// This leaf gives the value of a variable, on which `y` depends.
    Leaf then(Leaf y) {
        auto z = Leaf(weight*y.weight,y.constant,null,y.boxes);
        if (!y.slopes.length) return z;
        auto c = y.slopes[0];
        z.constant = y.constant+c*constant;
        auto n = y.slopes.length-1;
        z.slopes = new Rational[n > slopes.length ? n : slopes.length];
        foreach (i, ref s; z.slopes) s = y.slope(i+1)+c*slope(i);
        if (c.zero) return z;
        Interval[] moved;
        foreach (w; boxes) moved ~= c > Rational(0) ? Interval(c*w.lo,c*w.hi) : Interval(c*w.hi,c*w.lo);
        z.boxes = moved ~ y.boxes;
        return z;
    }
    /// The first range takes up the constant.
    Leaf gathered() {
        if (!boxes.length) return this;
        auto first = Interval(boxes[0].lo+constant,boxes[0].hi+constant);
        return Leaf(weight,Rational(0),slopes,first ~ boxes[1 .. $]);
    }
    bool same(Leaf y) const {
        if (weight != y.weight || constant != y.constant || boxes != y.boxes) return false;
        foreach (i; 0 .. slopes.length > y.slopes.length ? slopes.length : y.slopes.length) if (slope(i) != y.slope(i)) return false;
        return true;
    }
}

package bool same(Leaf[] x, Leaf[] y) {
    if (x.length != y.length) return false;
    foreach (i, ref l; x) if (!l.same(y[i])) return false;
    return true;
}

private Leaf[] weighed(Rational q, Leaf[] x) {
    auto y = x.dup;
    foreach (ref l; y) l.weight = q*l.weight;
    return y;
}

/// A program of draws as a term of the type `Draws` in Lean. The computations
/// here are those that Lean repeats, so that no certificate asks for one that
/// fails.
struct DrawData {
    enum Kind { point, draw, bind, sum, scaled }
    Kind kind;
    string term;
    Leaf[] leaves;
    DrawData[] parts; // of a bind, the source and what follows
    bool choice;      // there is a sum or a factor
    bool projected;   // the result does not depend on one of the draws
    private enum limit = 4096;

    bool known() const { return term.length != 0; }

    static DrawData draw(Interval w) { return DrawData(Kind.draw,"(.draw " ~ w.range ~ ")",[Leaf(Rational(1),Rational(0),null,[w])]); }

    /// The point `expression`, over the names of the variables, the outermost
    /// first. What is no variable is a constant and stands behind them.
    static DrawData point(string expression, const string[] places, ref string[] constants) {
        RealTerms r;
        foreach_reverse (x; places) r.atom(x,x,null);
        foreach (x; constants) r.read(x);
        auto x = r.read(expression);
        if (!x.affine || !x.poly.known) return DrawData.init;
        foreach (ref y; r.atoms[places.length+constants.length .. $]) constants ~= y.expression;
        Leaf leaf;
        leaf.slopes = new Rational[r.atoms.length];
        foreach (p; x.poly.parts) {
            auto m = p.monomial;
            if (!m.length) { leaf.constant = p.factor; continue; }
            leaf.slopes[m[0].variable/2] = p.factor;
        }
        return DrawData(Kind.point,"(.point " ~ x.term ~ ")",[leaf]);
    }

    /// The program that gives its result to `k`, which has one more variable.
    DrawData bind(DrawData k) {
        if (!known || !k.known || leaves.length*k.leaves.length > limit) return DrawData.init;
        Leaf[] all;
        auto dropped = projected || k.projected;
        foreach (x; leaves) foreach (y; k.leaves) {
            all ~= x.then(y);
            dropped |= x.boxes.length && y.slope(0).zero;
        }
        return DrawData(Kind.bind,"(.bind " ~ term ~ " " ~ k.term ~ ")",all,[this,k],choice || k.choice,dropped);
    }
    DrawData plus(DrawData y) {
        return !known || !y.known ? DrawData.init :
            DrawData(Kind.sum,"(.add " ~ term ~ " " ~ y.term ~ ")",leaves ~ y.leaves,[this,y],true,projected || y.projected);
    }
    DrawData scaled(Rational q) {
        return !known ? this : DrawData(Kind.scaled,"(.scale " ~ rationalForm(q).term ~ " " ~ term ~ ")",weighed(q,leaves),[this],true,projected);
    }

    /// `Draws.returns`: every result is a point.
    bool returns() const {
        final switch (kind) {
            case Kind.point: return true;
            case Kind.draw: return false;
            case Kind.bind: return parts[1].returns;
            case Kind.sum: return parts[0].returns && parts[1].returns;
            case Kind.scaled: return parts[0].returns;
        }
    }
    /// `Draws.agree`: the program is what the exits show.
    bool agrees(ExitData x) { return known && x.known && same(leaves,x.leaves); }
    /// `Draws.collects`: the same after the ranges have taken up the constants.
    bool collects(ExitData x) {
        Leaf[] all;
        foreach (l; leaves) all ~= l.gathered;
        return known && x.known && same(all,x.leaves);
    }
    /// `Draws.innovates`: `m` times the state plus one draw from `w`.
    bool innovates(Rational m, Interval w) {
        // A draw, and maps of it.
        static bool moving(ref const DrawData d) {
            return d.kind == Kind.draw || d.kind == Kind.bind && d.parts[1].kind == Kind.point && moving(d.parts[0]);
        }
        return known && kind == Kind.bind && moving(this) && leaves[0].gathered.same(Leaf(Rational(1),Rational(0),[m],[w]));
    }
    /// `Draws.rests`: a move by `d`, and with probability `p` by a draw from `w`
    /// as well, where the state is the first variable or the number `s`.
    bool rests(Rational d, Rational p, Interval w, bool start = false, Rational s = Rational(0)) {
        if (!known || leaves.length != 2) return false;
        Rational[] slopes;
        if (!start) slopes = [Rational(1)];
        d = d+s;
        auto rest = Leaf(Rational(1)-p,d,slopes), move = Leaf(p,Rational(0),slopes,[Interval(w.lo+d,w.hi+d)]);
        auto x = [leaves[0].gathered,leaves[1].gathered];
        return same(x,[rest,move]) || same(x,[move,rest]);
    }
    /// `Draws.walks`: a program that spells out such rounds.
    bool walks(size_t n, Rational d, Rational p, Interval w, bool start = false, Rational s = Rational(0)) {
        if (!known) return false;
        if (!n) return kind == Kind.point && !start && leaves[0].same(Leaf(Rational(1),Rational(0),[Rational(1)]));
        if (kind == Kind.bind && parts[0].rests(d,p,w,start,s) && parts[1].walks(n-1,d,p,w)) return true;
        return n == 1 && rests(d,p,w,start,s);
    }
}

/// Exits of a walk as Lean shows them, `model`, and as a term of the type
/// `Exits`, with the leaves that a program needs to have to be this, and with
/// the sum of the weights.
struct ExitData {
    string model, term, weight;
    Leaf[] leaves;
    bool known() const { return term.length != 0; }

    /// A place `c * x + d` in the state `x`, with the intervals that it adds.
    static ExitData leaf(Rational c, Rational d, Interval[] boxes) {
        string[] shown;
        foreach (w; boxes) shown ~= "(" ~ w.lo.toString ~ "," ~ w.hi.toString ~ ")";
        return ExitData(text("(.leaf (",c.toString,") (",d.toString,") [",shown.join(","),"])"),
            "(.leaf " ~ rationalForm(c).term ~ " " ~ rationalForm(d).term ~ " " ~ ranges(boxes) ~ ")",".one",[Leaf(Rational(1),d,[c],boxes)]);
    }
    /// The constant with a certain number.
    static ExitData constant(string expression, size_t index) {
        auto slopes = new Rational[index+2];
        slopes[$-1] = Rational(1);
        return ExitData("(.leaf 0 " ~ expression ~ " [])",text("(.leaf .zero (.atom ",index,") [])"),".one",[Leaf(Rational(1),Rational(0),slopes)]);
    }
    ExitData plus(ExitData y) {
        return !known || !y.known ? ExitData.init :
            ExitData("(.add " ~ model ~ " " ~ y.model ~ ")","(.add " ~ term ~ " " ~ y.term ~ ")","(.add " ~ weight ~ " " ~ y.weight ~ ")",leaves ~ y.leaves);
    }
    ExitData scaled(Rational q) {
        auto r = rationalForm(q).term;
        return !known ? this : ExitData("(.scale (" ~ q.toString ~ ") " ~ model ~ ")","(.scale " ~ r ~ " " ~ term ~ ")","(.mul " ~ r ~ " " ~ weight ~ ")",weighed(q,leaves));
    }

    /// The exits that show the leaves of a program. Without a state in the first
    /// variable the ranges take up the constants.
    static ExitData of(Leaf[] leaves, const string[] constants, bool state = false) {
        ExitData all;
        foreach_reverse (l; leaves) {
            if (!state) l = l.gathered;
            ExitData one;
            foreach (i; 1 .. l.slopes.length) if (!l.slopes[i].zero) {
                if (one.known || !l.slopes[i].one || !l.constant.zero || !l.slope(0).zero || l.boxes.length) return ExitData.init;
                one = constant(constants[i-1],i-1);
            }
            if (!one.known) one = leaf(l.slope(0),l.constant,l.boxes);
            if (!l.weight.one) one = one.scaled(l.weight);
            all = all.known ? one.plus(all) : one;
        }
        return all;
    }
}

/// Intervals as data of `Uniform.Spline.Range`.
package string ranges(const Interval[] boxes) {
    string[] e;
    foreach (w; boxes) e ~= w.range;
    return "[" ~ e.join(", ") ~ "]";
}

/// Definitions that a certificate needs before its theorems.
struct Definitions {
    string code;
    /// What is known of the parameters where the next claims are made.
    string knowledge;
    private static struct Entry { string name, type, term; }
    private Entry[] entries;

    /// The name of the definition of a term, which can have one already. Terms
    /// that have real numbers in them are not computable.
    string add(string name, string type, string term, bool computable = true, bool reducible = false) {
        foreach (ref e; entries) if (e.type == type && (e.term == term || e.name == term)) return e.name;
        name = text(name,entries.length);
        entries ~= Entry(name,type,term);
        code ~= "\n" ~ (reducible ? "@[reducible] " : "") ~ (computable ? "def " : "noncomputable def ") ~ name ~ " : " ~ type ~ " :=\n  " ~ term ~ "\n";
        return name;
    }
    /// A statement that Lean finds by computation, which is used more than once.
    string claim(string name, string statement) {
        statement = knowledge.length ? "\n    letI := " ~ knowledge ~ "\n    " ~ statement : " " ~ statement;
        foreach (ref e; entries) if (e.type == statement) return e.name;
        name = text(name,entries.length);
        entries ~= Entry(name,statement,"rfl");
        code ~= "\ntheorem " ~ name ~ " :" ~ statement ~ " := rfl\n";
        return name;
    }
    /// The same for a long term. The time in which Lean reads a definition grows
    /// with the square of its length.
    string brief(string name, string type, string term) { return term.length < 800 ? term : add(name,type,term); }
    string add(DrawData x) { return add("draws",splineNames ~ "Draws",x.term); }
    string add(ExitData x) { return add("exits",splineNames ~ "Exits",x.term); }
}

unittest {
    string[] constants;
    auto half = Rational(1)/Rational(2), one = Rational(1), none = Rational(0);
    auto u = DrawData.draw(Interval(none,one));
    // y = 1 - 2·u, and then x + y/2, where x is the variable outside.
    auto y = u.bind(DrawData.point("(1 - 2 * u)",["x","u"],constants));
    assert(y.term == "(.bind (.draw (.zero, .one)) (.point (.sub .one (.mul (.nat 2) (.atom 0)))))");
    assert(y.leaves.length == 1 && y.leaves[0].boxes == [Interval(Rational(-2),none)] && y.leaves[0].constant.one && y.returns);
    assert(!y.agrees(ExitData.leaf(none,none,[Interval(-one,one)])) && y.collects(ExitData.leaf(none,none,[Interval(-one,one)])));
    auto z = y.bind(DrawData.point("(x + 1/2 * y)",["x","y"],constants));
    assert(z.agrees(ExitData.leaf(one,half,[Interval(-one,none)])));
    assert(z.innovates(one,Interval(-half,half)) && !z.innovates(one,Interval(none,one)) && !u.innovates(none,Interval(none,one)));
    // A choice, whose second part does not depend on the draw.
    auto k = DrawData.point("u",["x","u"],constants).scaled(half).plus(DrawData.point("(3 : ℝ)",["x","u"],constants).scaled(half));
    auto e = ExitData.leaf(none,none,[Interval(none,one)]).scaled(half).plus(ExitData.leaf(none,Rational(3),null).scaled(half));
    auto c = u.bind(k);
    assert(c.agrees(e) && c.choice && c.projected && !constants.length && ExitData.of(c.leaves,null).term == e.term);
    assert(e.term == "(.add (.scale (.div .one (.nat 2)) (.leaf .zero .zero [(.zero, .one)])) (.scale (.div .one (.nat 2)) (.leaf .zero (.nat 3) [])))");
    assert(!same(c.leaves,e.leaves[1..2] ~ e.leaves[0..1]));
    // The state rests or moves by the draw.
    auto step = u.bind(DrawData.point("x",["x","u"],constants).scaled(half).plus(DrawData.point("(x + u)",["x","u"],constants).scaled(half)));
    assert(step.rests(none,half,Interval(none,one)) && !step.rests(one,half,Interval(none,one)));
    assert(step.walks(1,none,half,Interval(none,one)) && !step.walks(2,none,half,Interval(none,one)));
    assert(!DrawData.point("(u * u)",["u"],constants).known && !DrawData.point("(x * u - x * u)",["x","u"],constants).known);
    assert(DrawData.point("(u + Real.sqrt 2)",["u"],constants).term == "(.point (.add (.atom 0) (.atom 1)))" && constants == ["Real.sqrt 2"]);
    assert(ExitData.of(DrawData.point("(Real.sqrt 2)",["u"],constants).leaves,constants).term == "(.leaf .zero (.atom 0) [])");
}
