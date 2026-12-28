module qsym.mellin;

import qsym.binding : Bindings, BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Rational, Term;
import qsym.intervalproduct : Factor, Factored = Product, factorize;
import qsym.orderedpath : CountedPath;
import qsym.report : ObservedTerms, Report;
import qsym.types : TypeKind;
import qsym.uniformreport : Interval, interval;
import std.conv : text;

import qsym.loopproof : RankedLoop;
import qsym.openvalue : OpenEvaluation, OpenValue;
import qsym.realterm : RealTerms, Closed;

@safe:

private enum ns = "Distribution.Uniform.Mellin.";

package string mellinDensity(Rational scale, size_t degree, Rational weight = Rational(1)) {
    enum z = "@axis@";
    bool negative = scale < Rational(0);
    auto height = (negative ? -scale : scale).inverse;
    auto arg = height.one ? (negative ? "-" ~ z : z) :
        !negative && weight.one ? text(z,"·(",height,")") : scale.inverse.toString ~ "·" ~ z;
    auto support = negative ? (height.one ? "-1≤" ~ z ~ "∧" ~ z ~ "<0" :
        z ~ "<0∧" ~ scale.toString ~ "≤" ~ z) : "0<" ~ z ~ "∧" ~ z ~ "≤" ~ scale.toString;
    height = height * weight;
    foreach (i; 2 .. degree+1) height = height / Rational(cast(long)i);
    if (degree % 2) height = -height;
    auto power = "log(" ~ arg ~ ")" ~ (degree==1 ? "" : text("^",degree));
    auto factor = height.one ? power : height == Rational(-1) ? "-" ~ power :
        "(" ~ height.toString ~ "·" ~ power ~ ")";
    return "([" ~ support ~ "]·" ~ factor ~ ")";
}

/// A row represents its own product, without referring to the recursive
/// function. Uses are in de Bruijn order, coefficients in binder order.
/// Each bind consumes the new factor once and partitions the outer inputs.
private struct Product {
    Rational scale;
    size_t count;
    Factor[] uses;
    Interval source; // Only a primitive uniform can supply a shifted factor.
    string code, evaluation, model;

    string coefficient(bool state, size_t skip = 0) {
        auto s = text("(",scale,")");
        foreach_reverse (i; skip .. uses.length) if (uses[i].present) {
            auto j = uses.length-1-i;
            auto name = state && !j ? "x" : text("u",j-state);
            s ~= uses[i].shift.zero ? " * " ~ name : text(" * (",name," + (",uses[i].shift,"))");
        }
        return "(" ~ s ~ ")";
    }
}

private bool product(ref OpenEvaluation e, uint root, bool state, out Product value, RankedLoop loop = RankedLoop.init) {
    auto a = e.a, b = e.b;
    auto node(uint i) { return b.node(b.at(i)); }
    bool visit(uint id, uint depth, bool calls, out Product p) {
        auto x = node(id);
        p.uses = new Factor[depth+state];
        if (x.op == BoundOp.distributionBind) {
            auto k = node(x.b);
            Product left, right;
            if (k.op != BoundOp.lambda || !visit(x.a,depth,false,left)) return false;
            auto u = text("u",depth), scoped = e.reals.atoms.length;
            e.variables ~= e.realVariable(u);
            auto ok = visit(k.a,depth+1,calls,right);
            e.variables.length--;
            e.reals.forget(scoped);
            if (!ok || !right.uses[0].present || !right.model.length) return false;
            foreach (i,ref v; p.uses) {
                if (left.uses[i].present && right.uses[i+1].present) return false;
                v = left.uses[i].present ? left.uses[i] : right.uses[i+1];
            }
            auto shift = right.uses[0].shift;
            string anchored;
            if (shift.zero) {
                if (!left.model.length) return false;
            } else {
                auto box = left.source;
                auto lo = box.lo + shift, hi = box.hi + shift;
                if (box.width.zero || (!lo.zero && !hi.zero)) return false;
                left.scale = lo+hi;
                string endpoint(Rational x) {
                    return Closed.equal(text("(",x,") + (",shift,")"),text("(",x+shift,")"));
                }
                anchored = text("(",lo.zero ? "Or.inl" : "Or.inr"," ⟨",endpoint(box.lo),",",endpoint(box.hi),"⟩)");
            }
            p.count = left.count+right.count;
            p.scale = left.scale*right.scale;
            auto s = left.coefficient(state), c = right.coefficient(state,1);
            // Only the free real factors belong to this identity. The rank and
            // its bounds may be in scope when reading a row but not its model.
            RealTerms factors;
            auto l = factors.read(c ~ " * " ~ s), r = factors.read(p.coefficient(state));
            if (!l.poly.known || !r.poly.known || l.poly.key != r.poly.key) return false;
            auto bind = " (fun " ~ u ~ " => ";
            p.code = "(Distribution.GraphFibre.realBindValue " ~ left.code ~ " (some" ~ bind ~ right.code ~ ")))";
            p.evaluation = "(Known.bindReal " ~ left.evaluation ~ bind ~ right.evaluation ~ "))";
            auto eq = factors.equal(l,r);
            auto rule = calls ? ns ~ "Advance." : ns;
            if (shift.zero)
                p.model = text("(",rule,"bind ",left.count," ",right.count," ",s," ",c," ",
                    eq," ",left.model,bind,right.model,"))");
            else
                p.model = text("(",rule,"bindShift",left.source.arguments," (",shift,") ",s," ",
                    right.count," ",c," ",left.source.ordered," ",anchored," ",eq,bind,right.model,"))");
            return true;
        }
        if (calls || x.op == BoundOp.distributionDirac) {
            auto expression = x.a;
            if (calls) {
                if (x.op != BoundOp.apply || node(x.b).op != BoundOp.pair) return false;
                auto row = node(node(x.b).b);
                if (row.op != BoundOp.vectorCons) return false;
                expression = row.a;
            }
            if (b.typePool.view(b.type(b.at(expression))).kind != TypeKind.real_) return false;
            Factored image;
            if (!factorize(a,b,expression,depth+state,image,false,state)) return false;
            p.scale = image.scale;
            p.uses = image.factors;
            auto target = p.coefficient(state), t = e.reals.read(target);
            if (calls) {
                OpenValue y;
                p.evaluation = loop.called(e,RankedLoop.Rank.next,id,y,target);
                p.code = "(k " ~ target ~ ")";
                p.model = ns ~ "Advance.call";
                return p.evaluation.length != 0;
            }
            auto v = e.term(expression);
            if (!t.poly.known || v.kind != OpenValue.Kind.real_ || !v.plain ||
                !v.form.poly.known || v.form.poly.key != t.poly.key) return false;
            p.code = "(some (.dirac " ~ target ~ "))";
            p.evaluation = "(Known.dirac " ~ e.shown(v,t) ~ ")";
            p.model = "(" ~ ns ~ "point rfl)";
            return true;
        }
        Interval box;
        if (!interval(a,b,id,box)) return false;
        auto hp = e.uniform(node(x.a).a,box.lo,box.hi);
        auto h = box.ordered;
        if (!hp.length || !h.length) return false;
        p.source = box;
        p.count = 1;
        p.scale = box.lo+box.hi;
        p.code = "(Distribution.Convolution.law (Distribution.Uniform.pdf" ~ box.arguments ~ "))";
        p.evaluation = "(Known.density " ~ hp ~ ")";
        if (!box.lo.zero && !box.hi.zero) return true; // Wait for the use of this draw.
        auto side = box.lo.zero ? "Or.inl" : "Or.inr";
        p.model = "(" ~ ns ~ "interval" ~ box.arguments ~ " (" ~ side ~ " ⟨rfl,rfl," ~ h ~ "⟩))";
        return true;
    }
    return visit(root,0,loop.b !is null,value) && value.model.length &&
        (!state || (value.uses[0].present && value.uses[0].shift.zero));
}

private string row(ref RankedLoop loop, RankedLoop.Rank rank, CountedPath path, out Product p) {
    auto e = loop.within(rank);
    auto branch = e.b.node(e.b.at(loop.body));
    auto test = e.term(branch.a);
    if (test.kind != OpenValue.Kind.truth || !test.value.length) return null;
    auto id = test.holds ? branch.b : branch.c;
    string proof;
    if (rank == RankedLoop.Rank.last) {
        if (id != path.stop || !product(e,id,true,p)) return null;
        proof = p.evaluation;
    } else {
        if (id != path.row || !product(e,id,true,p,loop) || !p.count) return null;
        proof = p.evaluation;
    }
    return "(Known.chosen_" ~ test.value ~ " _ " ~ test.proof ~ " " ~ proof ~ ")";
}

private string geometric(Rational scale, Rational ratio, string n) {
    if (ratio.one) return scale.toString;
    auto power = text("(",ratio,")^",n);
    if (scale == Rational(-1)) return "-" ~ power;
    return scale.one ? power : text(scale,"·",power);
}

/// Do not expand a factorial or rational power just because the
/// repetition count is a numeral. A unit step scale makes the support
/// independent of the count; otherwise normalize the axis by s·c^n.
private Report counted(Arena a, FunctionResult result, FunctionSyntax* syntax, CountedPath path) {
    import qsym.orbit : Reader;
    import qsym.rowproduct : lengthNames;
    import std.string : indexOfAny;
    auto b = result.bindings;
    Rational seed;
    if (!Reader(a,b).constant(path.initial,seed) || seed.zero) return Report.init;
    auto symbolic = !a.isNumber(path.count);
    string n, N;
    Term[] lengths;
    if (!symbolic) n = N = a.number(path.count).re.toString;
    else {
        if (syntax is null || !lengthNames(a,path.count,*syntax,lengths,n,N)) return Report.init;
        if (n.indexOfAny("+-·^ /") != -1) n = "(" ~ n ~ ")";
    }
    RankedLoop loop;
    if (!loop.open(a,b,result.reduction.output.id,path.count,lengths)) return Report.init;
    Product stop, step;
    auto last = row(loop,RankedLoop.Rank.last,path,stop);
    if (!last.length) return Report.init;
    auto next = row(loop,RankedLoop.Rank.next,path,step);
    if (!next.length) return Report.init;
    auto scale = seed * stop.scale;
    auto draws = step.count == 1 ? n : text(step.count,"·",n);
    string degree;
    if (!symbolic) {
        auto total = Rational(cast(long)stop.count)+a.number(path.count).re*Rational(cast(long)step.count);
        if (total.zero) return Report.init;
        degree = (total-Rational(1)).toString;
    } else {
        degree = !stop.count ? draws ~ "-1" : stop.count==1 ? draws : text(draws,"+",stop.count-1);
        if (degree.indexOfAny("+-·") != -1) degree = "(" ~ degree ~ ")";
    }
    enum z = "@axis@";
    string guard, arg, weight;
    if (step.scale.one) {
        bool negative = scale < Rational(0);
        auto height = (negative ? -scale : scale).inverse;
        arg = height.one ? (negative ? "-" ~ z : z) : scale.inverse.toString ~ "·" ~ z;
        guard = negative ? z ~ "<0∧" ~ scale.toString ~ "≤" ~ z :
            "0<" ~ z ~ "∧" ~ z ~ "≤" ~ scale.toString;
        if (!height.one) weight = text(height,"·");
    } else {
        arg = text(geometric(scale.inverse,step.scale.inverse,n),"·",z);
        guard = text("0<",arg,"∧",arg,"≤1");
        auto mag = (scale < Rational(0) ? -scale : scale).inverse;
        auto ratio = (step.scale < Rational(0) ? -step.scale : step.scale).inverse;
        if (!mag.one || !ratio.one) weight = text(geometric(mag,ratio,n),"·");
    }
    auto factor = degree=="0" ? "1" : degree=="1" ? text("(-log(",arg,"))") :
        text("(-log(",arg,"))^",degree,"/",degree,"!");
    auto pdf = text("([",guard,"]·",weight,factor,")");
    auto display = pdf ~ "·λ[@axis@]";
    if (symbolic && !stop.count)
        display = text("if ",n,"=0 then δ(",scale,")[",z,"] else ",display);
    auto center = scale, drift = step.scale;
    foreach (_; 0 .. stop.count) center = center / Rational(2);
    foreach (_; 0 .. step.count) drift = drift / Rational(2);
    auto mean = geometric(center,drift,n);
    auto s = text("(",seed,")"), c = text("(",step.scale,")"), v = text("(",stop.scale,")");
    auto args = text(" (",N,") ",step.count," ",stop.count," ",c," ",v," ",s);
    auto count = text("(",stop.count,"+(",N,")*",step.count,")");
    auto extent = text("(",v,"*",c,"^(",N,")*",s,")");
    auto literal = ns ~ "law " ~ count ~ " " ~ extent;
    auto law = Collected(display,"ℝ",literal,"1","fun x => (x : ℝ)",mean,"0","1");
    if (!symbolic || stop.count) law.density = pdf;
    auto start = loop.started(s);
    auto hc = Closed.differ(c,"0"), hv = Closed.differ(v,"0"), hs = Closed.differ(s,"0");
    if (!start.length || !hc.length || !hv.length || !hs.length) return Report.init;
    auto rank = path.upward ? "(fun i : ℕ => ((" ~ N ~ " : ℕ) : ℤ) - i)" : "(fun i : ℕ => i)";
    auto terms = new ObservedTerms;
    terms.claim = ns ~ "Model @answer@ " ~ count ~ " " ~ extent;
    terms.evaluation = "(" ~ ns ~ "counted " ~ rank ~ args ~
        "\n      (fun x => " ~ stop.code ~ ") (fun x k => " ~ step.code ~ ") rfl " ~ start ~
        "\n      (fun g x => Known.same " ~ last ~ " rfl)\n      (fun i g x => Known.same " ~ next ~ " rfl)" ~
        "\n      (fun x => " ~ stop.model ~ ") (fun x => " ~ step.model ~ "))";
    auto hz = "(mul_ne_zero (mul_ne_zero " ~ hv ~ " (pow_ne_zero _ " ~ hc ~ ")) " ~ hs ~ ")";
    terms.law = "(" ~ ns ~ "Model.law " ~ hz ~ " (evaluated γ ξ ρ))";
    terms.mean = "(" ~ ns ~ "Model.mean (evaluated γ ξ ρ) rfl)";
    terms.unit = "(" ~ ns ~ "loop_mass" ~ args ~ " " ~ hc ~ " " ~ hv ~ " " ~ hs ~ ")";
    auto report = Report(law,"BoundedEq",null,null,true);
    report.terms = terms;
    report.symbolicLaw = symbolic;
    report.leanMean = extent ~ " / 2^" ~ count;
    report.scalarParameters = lengths;
    return report;
}

package Report productDensity(Arena a, FunctionResult result, FunctionSyntax* syntax) {
    auto b = result.bindings;
    if (b is null || !b.integrateContinuous() || result.lowered || result.scalarOnly || result.exhausted) return Report.init;
    auto root = result.reduction.output;
    auto ty = b.typePool.view(b.type(root));
    if (ty.kind != TypeKind.distribution || b.typePool.view(ty.fields[0]).kind != TypeKind.real_) return Report.init;
    CountedPath path;
    import qsym.randomwalkchecked : Walk;
    auto walk = Walk(a,b);
    uint ignored;
    if (path.scalarHeader(walk,root.id) && !path.vector && walk.pair(walk.node(root.id).b,ignored,path.initial))
        return counted(a,result,syntax,path);
    // A nested independent draw can be a whole product. Its syntax need
    // not be a flat sequence of primitive samplers.
    Product p;
    auto e = OpenEvaluation(a,b,new RealTerms,null);
    if (product(e,root.id,false,p) && p.count >= 2) {
        auto mean = p.scale;
        foreach (_; 0 .. p.count) mean = mean/Rational(2);
        auto s = text("(",p.scale,")"), hz = Closed.differ(s,"0");
        if (!hz.length) return Report.init;
        auto args = text(" ",p.count-1," ",s);
        auto pdf = mellinDensity(p.scale,p.count-1);
        auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",
            "Distribution.Convolution.law (" ~ ns ~ "density" ~ args ~ ")",
            "1","fun x => (x : ℝ)",mean.toString,"0","1");
        law.density = pdf;
        auto report = Report(law,"BoundedEq",null,null,true);
        auto terms = new ObservedTerms;
        auto model = text(" ",p.count," ",s);
        terms.claim = ns ~ "Model @answer@" ~ model;
        terms.evaluation = "(Known.transport (P := fun d => " ~ ns ~ "Model d" ~ model ~
            ") (b := " ~ p.code ~ ") " ~ p.evaluation ~ " " ~ p.model ~ ")";
        terms.law = "(" ~ ns ~ "report" ~ args ~ " " ~ hz ~ " (evaluated γ ξ ρ))";
        auto center = Closed.equal(text(s," / 2^",p.count),text("(",mean,")"));
        terms.mean = "(" ~ ns ~ "Model.mean (evaluated γ ξ ρ) " ~ center ~ ")";
        terms.unit = "(" ~ ns ~ "density_mass" ~ args ~ " " ~ hz ~ ")";
        report.terms = terms;
        return report;
    }
    return Report.init;
}

unittest {
    import qsym.ir : Session;
    auto session = Session.open();
    auto a = session.arena;
    enum u = "weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD())";
    enum v = "weightD(λ(t:ℝ).[2≤t∧t≤3],lebesgueD())";
    Report analyze(string body, string second = u) @safe {
        FunctionSyntax syntax;
        auto result = syntax.run(a,"bindD(" ~ u ~ ",λ(x:ℝ).bindD(" ~ second ~ ",λ(y:ℝ).δ(" ~ body ~ ")))");
        return productDensity(a,result,null);
    }
    assert(analyze("x*y").law.mean == "1/4");
    assert(analyze("x*y-2*x",v).law.mean == "1/4");
    // The zero endpoint must be established after the translation.
    assert(!analyze("x*y-x",v).available);
    // Reusing an input is not another independent draw.
    assert(!analyze("x*x*y").available);
    assert(!analyze("x*(x+y)").available);
}
