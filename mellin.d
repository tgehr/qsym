module qsym.mellin;

import qsym.binding : Bindings, BoundOp;
import qsym.collected : Collected;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.ir : Arena, Number, Op, Rational, Term;
import qsym.orderedpath : CountedPath;
import qsym.report : Report;
import qsym.types : TypeKind;
import qsym.uniformreport : Interval, interval;
import std.conv : text;

@safe:

private struct Cut {
    bool present, strict, reversed;
    Rational limit;
    Rational mass = Rational(1);
}

/// A monomial on enclosing binders times a product of fresh unit uniforms.
/// Each binder must occur once, including inside draws made by a nested
/// expression. Reusing a coordinate would introduce dependence.
package struct Product {
    size_t count;
    Rational scale;
    bool[] uses;
    string proof;
    Cut cut;

    string coefficient(size_t skip = 0) const {
        string s = "(" ~ scale.toString ~ ")";
        foreach (i; skip .. uses.length)
            if (uses[i]) s ~= text("*u",uses.length-i-1);
        return "(" ~ s ~ ")";
    }
}

/// Products have a power of the logarithm as their density. The open end
/// at zero keeps its logarithm off the singular point. Retain the outer
/// reflection when the interval product is negative.
package string mellinDensity(Rational scale, size_t degree, Rational weight = Rational(1)) {
    auto height = (scale < Rational(0) ? -scale : scale).inverse * weight;
    foreach (i; 2 .. degree+1) height = height / Rational(cast(long)i);
    return scaledLogDensity(scale,degree,degree % 2 ? -height : height);
}

package string scaledLogDensity(Rational scale, size_t degree, Rational height) {
    enum z = "@axis@";
    bool negative = scale < Rational(0);
    auto arg = (negative ? -scale : scale).one ? (negative ? "-" ~ z : z) : scale.inverse.toString ~ "·" ~ z;
    auto support = negative ? z ~ "<0∧" ~ scale.toString ~ "≤" ~ z :
        "0<" ~ z ~ "∧" ~ z ~ "≤" ~ scale.toString;
    auto power = "log(" ~ arg ~ ")" ~ (degree==1 ? "" : text("^",degree));
    auto factor = height.one ? power : height == Rational(-1) ? "-" ~ power :
        "(" ~ height.toString ~ "·" ~ power ~ ")";
    return "([" ~ support ~ "]·" ~ factor ~ ")";
}

package bool product(Arena a, Bindings b, uint root, bool state, out Product value,
                     bool reflect = false, uint enclosing = 0) {
    import qsym.randomwalkchecked : Walk;
    auto w = Walk(a,b);
    auto node(uint i) { return b.node(b.at(i)); }

    bool visit(uint id, uint depth, out Product p) {
        auto x = node(id);
        p.uses = new bool[depth+state];
        if (x.op == BoundOp.distributionBind) {
            auto k = node(x.b);
            Product left, right;
            if (k.op != BoundOp.lambda || !visit(x.a,depth,left) || left.cut.present) return false;
            // A restriction clips this draw only. The surviving mass
            // belongs to the query, not to the value of the product.
            auto branch = node(k.a);
            bool clip = branch.op == BoundOp.conditional;
            Rational bound;
            if (clip) {
                import qsym.orbit : Reader;
                import std.algorithm : any;
                auto reader = Reader(a,b);
                auto test = node(branch.a);
                if (left.count != 1 || left.uses.any || node(branch.c).op != BoundOp.distributionZero ||
                    test.op != BoundOp.primitive || a.view(a.at(test.data)).op != Op.le ||
                    !w.variable(test.a,0) || !reader.constant(test.b,bound) ||
                    bound <= Rational(0) || bound > left.scale) return false;
            }
            if (!visit(clip ? branch.b : k.a,depth+1,right) || !right.uses[0] ||
                (clip && !right.cut.present)) return false;
            foreach (i,ref v; p.uses) {
                if (left.uses[i] && right.uses[i+1]) return false;
                v = left.uses[i] || right.uses[i+1];
            }
            p.count = left.count+right.count;
            p.scale = (clip ? bound : left.scale)*right.scale;
            p.cut = right.cut;
            if (clip) {
                p.cut.mass = p.cut.mass*bound/left.scale;
                p.proof = text("\n  qsym_mellin_restrict u",depth+state," (",left.scale,") (",bound,") ",
                    right.count," ",right.coefficient(1)," (",right.cut.mass,")",left.proof,right.proof);
            } else {
                auto tactic = p.cut.present ? "qsym_mellin_threshold_bind" : "qsym_mellin_bind";
                p.proof = text("\n  ",tactic," u",depth+state," ",left.count," ",right.count,
                    " ",left.coefficient()," ",right.coefficient(1),left.proof,right.proof);
            }
            return true;
        }
        if (x.op == BoundOp.distributionDirac) {
            auto monomial = x.a;
            if (b.typePool.view(b.type(b.at(x.a))).kind == TypeKind.boolean) {
                import qsym.orbit : Reader;
                auto reader = Reader(a,b);
                auto test = node(x.a);
                if (test.op != BoundOp.primitive) return false;
                auto op = a.view(a.at(test.data)).op;
                if (op != Op.lt && op != Op.le) return false;
                bool reversed = !reader.constant(test.a,p.cut.limit);
                if (reversed && !reader.constant(test.b,p.cut.limit)) return false;
                monomial = reversed ? test.a : test.b;
                p.cut.present = true;
                p.cut.reversed = reversed != reflect;
                p.cut.strict = (op == Op.lt) != p.cut.reversed;
                if (reflect) p.cut.limit = -p.cut.limit;
            }
            if (b.typePool.view(b.type(b.at(monomial))).kind != TypeKind.real_) return false;
            uint[] factors = [monomial];
            p.scale = Rational(p.cut.present && reflect ? -1 : 1);
            while (factors.length) {
                auto child = factors[$-1];
                auto factor = node(child);
                factors.length--;
                if (factor.op == BoundOp.primitive && a.view(a.at(factor.data)).op == Op.mul) {
                    factors ~= factor.a;
                    factors ~= factor.b;
                } else if (factor.op == BoundOp.scalar) {
                    Number value;
                    if (!b.literalNumber(a.at(factor.data),value) || !value.im.zero || value.re.zero)
                        return false;
                    p.scale = p.scale*value.re;
                } else if (factor.op == BoundOp.variable && factor.data < depth && !p.uses[factor.data])
                    p.uses[factor.data] = true;
                else if (state && w.parameter(child,depth) && !p.uses[depth])
                    p.uses[depth] = true;
                else return false;
            }
            p.proof = p.cut.present ? "\n  qsym_mellin_threshold_point" : "\n  qsym_mellin_point";
            return true;
        }
        Interval w;
        if (!interval(a,b,id,w) || (!w.lo.zero && !w.hi.zero)) return false;
        p.count = 1;
        p.scale = w.lo+w.hi;
        p.proof = "\n  qsym_mellin_draw" ~ w.arguments;
        return true;
    }

    return visit(root,enclosing,value) && (!state || value.uses[0]);
}

private struct Loop {
    Product step, stop;
    Rational seed;
    CountedPath path;

    bool read(Arena a, FunctionResult result) {
        import qsym.orbit : Reader;
        auto b = result.bindings;
        auto r = Reader(a,b);
        return path.read(a,b,result.reduction.output.id) &&
            r.constant(path.initial,seed) && !seed.zero &&
            product(a,b,path.transition,true,step) && step.count &&
            product(a,b,path.stop,true,stop) && !stop.cut.present;
    }
}

private string geometric(Rational scale, Rational ratio, string n) {
    if (ratio.one) return scale.toString;
    auto power = text("(",ratio,")^",n);
    return scale.one ? power : text(scale,"·",power);
}

/// Do not expand a factorial or rational power just because the
/// repetition count is a numeral. A unit step scale makes the support
/// independent of the count; otherwise normalize the axis by s·c^n.
private Report counted(Arena a, Loop loop, FunctionSyntax* syntax) {
    import qsym.rowproduct : lengthNames;
    import std.string : indexOfAny;
    auto path = loop.path;
    auto step = loop.step, stop = loop.stop;
    auto symbolic = !a.isNumber(path.count);
    string n, N;
    Term[] lengths;
    if (!symbolic) n = N = a.number(path.count).re.toString;
    else {
        if (syntax is null || !lengthNames(a,path.count,*syntax,lengths,n,N)) return Report.init;
        if (n.indexOfAny("+-·^ /") != -1) n = "(" ~ n ~ ")";
    }
    auto scale = loop.seed * stop.scale;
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
    enum ns = "Distribution.Uniform.Mellin.";
    auto s = text("(",loop.seed,")"), c = text("(",step.scale,")"), v = text("(",stop.scale,")");
    auto args = text(" (",N,") ",step.count," ",stop.count," ",c," ",v," ",s);
    auto count = text("(",stop.count,"+(",N,")*",step.count,")");
    auto extent = text("(",v,"*",c,"^(",N,")*",s,")");
    auto literal = ns ~ "law " ~ count ~ " " ~ extent;
    auto law = Collected(display,"ℝ",literal,"1","fun x => (x : ℝ)",mean,"0","1");
    if (!symbolic || stop.count) law.density = pdf;
    auto tactic = (path.upward ? "qsym_mellin_up" : "qsym_mellin_down") ~ args ~ " u0" ~ stop.proof ~ step.proof;
    auto mass = "exact " ~ ns ~ "loop_mass" ~ args ~ " (by norm_num) (by norm_num) (by norm_num)";
    auto report = Report(law,"BoundedEq",tactic,tactic,true,mass);
    report.symbolicLaw = symbolic;
    report.leanMean = extent ~ " / 2^" ~ count;
    report.scalarParameters = lengths;
    return report;
}

/// A threshold on a product has a finite CDF. Label the two sides
/// separately so reflection and reversal never require a second model.
private Report threshold(Arena a, Product p, bool normalize) {
    auto bound = p.cut;
    auto t = bound.limit / p.scale;
    if (t <= Rational(0) || t > Rational(1)) return Report.init;
    import qsym.ir : Builtin;
    import qsym.simplify : simplify;
    import qsym.text : Syntax;
    Syntax syntax;
    auto logarithm = a.call(Builtin.logR,[a.real_(t.inverse)]);
    auto cdf = a.real_(t);
    if (!t.one) {
        auto factor = t;
        foreach (i; 1 .. p.count) {
            factor = factor/Rational(cast(long)i);
            cdf = a.add(cdf,a.mul(a.real_(factor),a.pow(logarithm,cast(uint)i)));
        }
    }
    auto q = bound.mass.toString;
    auto massTerm = a.real_(normalize ? Rational(1) : bound.mass);
    string chance(Term prob) {
        auto raw = a.mul(massTerm,prob);
        auto answer = simplify(a,raw);
        return syntax.format(a,answer.exhausted ? raw : answer.output);
    }
    auto below = chance(cdf);
    auto above = chance(a.sub(a.real_(1),cdf));
    auto label = bound.reversed ? "Bool.not" : "id";
    auto args = text(" ",p.count-1," (",p.scale,") ",bound.strict," (",bound.limit,") ",label);
    auto tail = text("Distribution.Uniform.Mellin.cdf ",p.count-1," ((",bound.limit,")/(",p.scale,"))");
    auto literal = "some ((" ~ tail ~ ") •ᵐ δᵐ (" ~ label ~ " false) +ᵐ (1-(" ~ tail ~ ")) •ᵐ δᵐ (" ~ label ~ " true))";
    auto low = bound.reversed ? above : below, high = bound.reversed ? below : above;
    if (!normalize) literal = text("Distribution.scaleValue (some (",q,")) (",literal,")");
    auto mass = normalize ? "1" : q;
    auto law = Collected("","Bool",literal,mass,"fun x => if x then 1 else 0",high,"0",mass);
    foreach (i,weight; [low,high]) {
        if (weight=="0") continue;
        auto point = i ? "(true)" : "(false)";
        auto factor = weight=="1" ? "" : weight==q ? q ~ "·" : "(" ~ weight ~ ")·";
        law.factors ~= factor;
        law.values ~= point;
        law.atoms ~= factor ~ "δ" ~ point;
    }
    import std.array : join;
    law.display = law.atoms.join("+");
    auto tactic = "qsym_mellin_threshold" ~ args ~ " (" ~ q ~ ")" ~ p.proof;
    auto report = Report(law,normalize ? "Normalized" : "TotalEq",tactic,
        "qsym_mellin_probability (reported γ ξ ρ) displayed average");
    report.meanFromLaw = true;
    report.leanMean = bound.reversed ? tail : "1-(" ~ tail ~ ")";
    if (!normalize) report.leanMean = text("(",q,")*(",report.leanMean,")");
    return report;
}

Report productDensity(Arena a, FunctionResult result, FunctionSyntax* syntax, bool normalize = true) {
    auto b = result.bindings;
    if (b is null || !b.integrateContinuous() || result.lowered || result.scalarOnly || result.exhausted) return Report.init;
    auto root = result.reduction.output;
    auto ty = b.typePool.view(b.type(root));
    if (ty.kind != TypeKind.distribution || b.context(root) != b.empty()) return Report.init;
    auto kind = b.typePool.view(ty.fields[0]).kind;
    if (kind != TypeKind.real_ && kind != TypeKind.boolean) return Report.init;

    if (!normalize && kind != TypeKind.boolean) return Report.init;
    Loop loop;
    if (loop.read(a,result)) return counted(a,loop,syntax);
    Product p;
    if (!product(a,b,root.id,false,p) || p.count < 2) {
        import qsym.intervalproduct : intervalProduct;
        return kind == TypeKind.real_ ? intervalProduct(a,b,root.id) : Report.init;
    }
    if (p.cut.present) {
        if (p.scale < Rational(0) && !product(a,b,root.id,false,p,true)) return Report.init;
        return threshold(a,p,normalize);
    }
    auto mean = p.scale;
    foreach (_; 0 .. p.count) mean = mean/Rational(2);
    auto args = text(" ",p.count-1," (",p.scale,")");
    auto pdf = mellinDensity(p.scale,p.count-1);
    enum ns = "Distribution.Uniform.Mellin.";
    auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",
        "Distribution.Convolution.law (" ~ ns ~ "density" ~ args ~ ")",
        "1","fun x => (x : ℝ)",mean.toString,"0","1");
    law.density = pdf;
    auto tactic = "qsym_mellin" ~ args ~ p.proof;
    return Report(law,"BoundedEq",tactic,tactic,true,"exact " ~ ns ~ "density_mass" ~ args ~ " (by norm_num)");
}

unittest {
    import qsym.ir : Session;
    auto session = Session.open(), a = session.arena;
    Report image(string body, string lo = "0", string hi = "1") {
        FunctionSyntax syntax;
        auto draws = "bindD(weightD(λ(t:ℝ).[" ~ lo ~ "≤t∧t≤" ~ hi ~ "],lebesgueD()),λ(x:ℝ)." ~
            "bindD(weightD(λ(t:ℝ).[0≤t∧t≤1],lebesgueD()),λ(y:ℝ).δ(" ~ body ~ ")))";
        return productDensity(a,syntax.run(a,draws),null);
    }
    assert(image("y*x").law.mean == "1/4");
    assert(image("x*y","-1","0").law.mean == "-1/4");
    assert(!image("x*x*y").tactic.length); // a draw cannot be used twice
    assert(!image("x*x").tactic.length);
    assert(image("x*y","1","2").law.mean == "3/4");
    assert(!image("x+y").tactic.length);
    auto expanded = image("x*y+x+y+1");
    assert(expanded.law.mean == "9/4");
    assert(expanded.law.density == image("(x+1)*(y+1)").law.density);
    assert(image("x*(1+y)+x*y").law.mean == "1");
    assert(!image("x*y+1").tactic.length);
    assert(!image("x*y-x*y+y").tactic.length);
}
