module qsym.intervalproduct;

import qsym.binding : Bindings, BoundOp;
import qsym.functional : FunctionResult;
import qsym.collected : Collected;
import qsym.ir : Arena, Number, Op, Rational;
import qsym.report : Report, ObservedTerms;
import qsym.openvalue : OpenEvaluation, pointProof;
import qsym.realterm : Closed, RealTerms;
import qsym.types : TypeKind;
import qsym.uniformreport : Interval, interval;
import std.conv : text;

@safe:

/// A product is normalized to scale * ∏ (x_i + shift_i), with absent
/// coordinates denoting a factor of one. An input may occur in both
/// summands, but never on both sides of a multiplication.
package struct Factor {
    bool present;
    Rational shift;
}

package struct Product {
    Rational scale;
    Factor[] factors;
}

/// Factor common coordinates out of a sum. In the only differing slot
/// add the two affine forms, normalizing a nonconstant result to monic
/// form. A zero slope leaves a constant, so that slot becomes absent.
private bool combine(Product x, Product y, bool add, out Product z) {
    z.factors = new Factor[x.factors.length];
    size_t slot = size_t.max;
    foreach (i, ref factor; z.factors) {
        auto l = x.factors[i], r = y.factors[i];
        if (!add) {
            if (l.present && r.present) return false;
            factor = l.present ? l : r;
        } else if (l == r) {
            factor = l;
        } else {
            if (slot != size_t.max) return false;
            slot = i;
        }
    }
    if (!add) z.scale = x.scale*y.scale;
    else if (slot == size_t.max) z.scale = x.scale+y.scale;
    else {
        auto l = x.factors[slot], r = y.factors[slot];
        auto slope = (l.present ? x.scale : Rational(0)) + (r.present ? y.scale : Rational(0));
        auto offset = (l.present ? x.scale*l.shift : x.scale) + (r.present ? y.scale*r.shift : y.scale);
        z.scale = slope.zero ? offset : slope;
        if (!slope.zero) z.factors[slot] = Factor(true,offset/slope);
    }
    return true;
}

/// An expanded product can be parenthesized in any order. Collect
/// summands with a common factor in every coordinate but one, then
/// repeat until no further collection is possible. Never distribute
/// a product over its factors to expose an exponential set of terms.
private bool collect(Product[] terms, out Product result) {
    if (!terms.length) return false;
    if (terms.length == 1) { result = terms[0]; return true; }
    if (terms.length == 2) return combine(terms[0],terms[1],true,result);
    auto dimensions = terms[0].factors.length;
    while (terms.length > 1) {
        auto before = terms.length;
        foreach (slot; 0..dimensions) {
            size_t[string] groups;
            Product[] next;
            foreach (term; terms) {
                if (term.scale.zero) continue;
                string key;
                foreach (i,f; term.factors) if (i != slot && f.present)
                    key ~= text(i,":",f.shift,";");
                if (auto index = key in groups) {
                    Product sum;
                    if (!combine(next[*index],term,true,sum)) return false;
                    next[*index] = sum;
                } else {
                    groups[key] = next.length;
                    next ~= term;
                }
            }
            terms = next;
            if (!terms.length) return false;
            if (terms.length == 1) break;
        }
        if (terms.length == before) return false;
    }
    result = terms[0];
    return true;
}

/// Share repeated subexpressions and defer factorization of an additive
/// block until its product is needed. A complete box consumes every
/// variable here. Under nested binds the caller tracks the free factors,
/// and checks each one when closing its own binder.
package bool factorize(Arena a, Bindings b, uint id, size_t count, out Product product,
                       bool complete = true, bool state = false) {
    import qsym.randomwalkchecked : Walk;
    auto walk = Walk(a,b);
    size_t coordinate(uint key) {
        auto n = b.node(b.at(key));
        if (n.op == BoundOp.variable && n.data < count-state) return n.data;
        if (state && walk.parameter(key,cast(uint)(count-1))) return count-1;
        return count;
    }
    struct Form {
        Product term;
        Rational[uint] sum;
    }
    Form[uint] forms;
    bool read(uint key, out Product p) {
        auto v = forms[key];
        if (!v.sum.length) { p = v.term; return true; }
        Product[] terms;
        foreach (i,c; v.sum) {
            auto term = forms[i].term;
            term.scale = term.scale*c;
            terms ~= term;
        }
        return collect(terms,p);
    }
    // A product using every coordinate has a nonzero monomial of
    // degree count. Check this upper bound in one DAG walk before
    // allocating any coefficient vectors, especially for long sums.
    import std.algorithm : max, min;
    uint[] pending = [id], order;
    size_t[uint] degree;
    while (pending.length) {
        auto key = pending[$-1];
        if (key in degree) { pending.length--; continue; }
        auto n = b.node(b.at(key));
        if (n.op == BoundOp.primitive) {
            auto op = a.view(a.at(n.data)).op;
            if (op != Op.mul && op != Op.add) return false;
            if (n.a !in degree) { pending ~= n.a; continue; }
            if (n.b !in degree) { pending ~= n.b; continue; }
            auto l = degree[n.a], r = degree[n.b];
            degree[key] = op == Op.mul ? min(count,l+r) : max(l,r);
        } else if (coordinate(key) < count) degree[key] = 1;
        else if (n.op == BoundOp.scalar) degree[key] = 0;
        else return false;
        order ~= key;
        pending.length--;
    }
    if (complete && degree[id] < count) return false;
    foreach (key; order) {
        auto n = b.node(b.at(key));
        Form value;
        if (n.op == BoundOp.primitive) {
            auto op = a.view(a.at(n.data)).op;
            if (op == Op.mul) {
                Product left, right;
                if (!read(n.a,left) || !read(n.b,right) ||
                    !combine(left,right,false,value.term)) return false;
            } else foreach (child; [n.a,n.b]) {
                auto other = forms[child].sum;
                if (!other.length)
                    value.sum[child] = value.sum.get(child,Rational(0)) + Rational(1);
                else foreach (i,c; other)
                    value.sum[i] = value.sum.get(i,Rational(0)) + c;
            }
        } else {
            value.term.factors = new Factor[count];
            auto i = coordinate(key);
            if (i < count) {
                value.term.factors[i].present = true;
                value.term.scale = Rational(1);
            } else if (n.op == BoundOp.scalar) {
                Number x;
                if (!b.literalNumber(a.at(n.data),x) || !x.im.zero) return false;
                value.term.scale = x.re;
            } else return false;
        }
        forms[key] = value;
    }
    if (!read(id,product)) return false;
    if (complete) foreach (f; product.factors) if (!f.present) return false;
    return !product.scale.zero;
}

private struct Endpoint {
    Rational value, mass;
}

/// The interval average on [u,v] is the difference of the two averages
/// anchored at zero, weighted by v/(v-u) and -u/(v-u). Group coincident
/// products after every draw so repeated intervals share all their knots.
private Endpoint[] expand(Interval[] boxes, Rational scale) {
    import std.algorithm : sort;
    auto terms = [Endpoint(scale,Rational(1))];
    foreach (box; boxes) {
        Endpoint[] next;
        foreach (term; terms) {
            auto mass = term.mass/box.width;
            if (!box.lo.zero) next ~= Endpoint(term.value*box.lo,-mass*box.lo);
            if (!box.hi.zero) next ~= Endpoint(term.value*box.hi,mass*box.hi);
        }
        next.sort!((x,y) => x.value < y.value);
        size_t count;
        foreach (e; next) {
            if (count && next[count-1].value == e.value) {
                auto prev = &next[count-1];
                prev.mass = prev.mass + e.mass;
                if (prev.mass.zero) count--;
            } else next[count++] = e;
        }
        // Bound the cost of genuinely distinct knots after coalescing.
        if (count > 128) return null;
        terms = next[0..count];
    }
    return terms;
}

private string density(Interval[] boxes, Rational scale) {
    import qsym.mellin : mellinDensity;
    auto terms = expand(boxes,scale);
    if (!terms.length) return null;
    enum z = "@axis@";
    // With two draws and two knots of equal sign, the log singularities
    // cancel exactly. Clamp the moving endpoint before taking the log.
    if (boxes.length == 2 && terms.length == 2) {
        bool negative = terms[1].value < Rational(0);
        auto low = terms[negative ? 1 : 0], high = terms[negative ? 0 : 1];
        auto a = negative ? -low.value : low.value, b = negative ? -high.value : high.value;
        if (a > Rational(0) && low.mass*b == -high.mass*a) {
            auto c = high.mass/b;
            auto coeff = c.one ? "" : c.toString ~ "·";
            auto support = negative ? text(-b,"≤",z,"∧",z,"≤0") : text("0≤",z,"∧",z,"≤",b);
            auto end = b.one ? "" : text(coeff,"log(",b,")");
            auto start = text(coeff,"log(max(",negative ? "-" : "",z,",",a,"))");
            return text("([",support,"]·(",end,"-",start,"))");
        }
    }
    string pdf;
    foreach (e; terms) {
        auto weight = e.mass;
        if (weight < Rational(0)) { pdf ~= "-"; weight = -weight; }
        else if (pdf.length) pdf ~= "+";
        pdf ~= mellinDensity(e.value,boxes.length-1,weight);
    }
    return terms.length > 1 ? "(" ~ pdf ~ ")" : pdf;
}

package Report intervalProduct(Arena a, FunctionResult result) {
    import std.array : join;
    auto b = result.bindings;
    if (b is null || result.exhausted || result.lowered || result.scalarOnly || !b.integrateContinuous())
        return Report.init;
    auto root = result.reduction.output.id;
    auto n = b.node(b.at(root));
    Interval[] inputs;
    uint[] weights;
    while (n.op == BoundOp.distributionBind) {
        Interval box;
        auto k = b.node(b.at(n.b));
        if (k.op != BoundOp.lambda || !interval(a,b,n.a,box)) return Report.init;
        inputs ~= box;
        weights ~= b.node(b.at(b.node(b.at(n.a)).a)).a;
        root = k.a;
        n = b.node(b.at(root));
    }
    if (inputs.length < 2 || n.op != BoundOp.distributionDirac ||
        b.typePool.view(b.type(b.at(n.a))).kind != TypeKind.real_) return Report.init;
    Product p;
    if (!factorize(a,b,n.a,inputs.length,p)) return Report.init;
    Interval[] boxes;
    enum ns = "Distribution.Uniform.Mellin.";
    string[] pairs, names;
    auto target = text("(",p.scale,")");
    string steps, close;
    auto mean = p.scale;
    auto e = OpenEvaluation(a,b,new RealTerms,null);
    foreach (i,x; inputs) {
        auto shift = p.factors[inputs.length-1-i].shift;
        auto box = Interval(x.lo+shift,x.hi+shift);
        boxes ~= box;
        pairs ~= text("((",box.lo,"),(",box.hi,"))");
        auto y = text("u",i);
        auto hp = e.uniform(weights[i],x.lo,x.hi);
        auto hab = x.ordered;
        if (!hp.length || !hab.length) return Report.init;
        auto hu = Closed.equal(text("(",x.lo,") + (",shift,")"),text("(",box.lo,")"));
        auto hv = Closed.equal(text("(",x.hi,") + (",shift,")"),text("(",box.hi,")"));
        steps ~= text("(",ns,"boxBind",x.arguments," (",shift,") ",hab," ",hu," ",hv," ",hp," (fun ",y," => ");
        close ~= "))";
        target ~= text(" * (",y," + (",shift,"))");
        names ~= y;
        e.variables ~= e.realVariable(y);
        mean = mean*(box.lo+box.hi)/Rational(2);
    }
    auto hp = pointProof(a,b,root,names,target);
    if (!hp.length) return Report.init;
    auto proof = steps ~ "(" ~ ns ~ "boxValue " ~ hp ~ ")" ~ close;
    auto proper = ns ~ "properNil";
    foreach_reverse (box; boxes) {
        auto h = box.ordered;
        if (!h.length) return Report.init;
        proper = "(" ~ ns ~ "properCons " ~ h ~ " " ~ proper ~ ")";
    }
    auto args = text(" [",pairs.join(","),"] (",p.scale,")");
    auto pdf = density(boxes,p.scale);
    if (!pdf.length) return Report.init;
    auto literal = ns ~ "boxLaw" ~ args;
    auto law = Collected(pdf ~ "·λ[@axis@]","ℝ",literal,"1","fun x => (x : ℝ)",mean.toString,"0","1");
    law.density = pdf;
    auto report = Report(law,"BoundedEq",null,null,true);
    auto terms = new ObservedTerms;
    terms.claim = ns ~ "Box @answer@" ~ args;
    terms.evaluation = proof;
    terms.law = "(" ~ ns ~ "boxReport" ~ args ~ " (Nat.zero_lt_succ _) (evaluated γ ξ ρ))";
    terms.unit = "(" ~ ns ~ "boxMass " ~ proper ~ ")";
    string prod = "1";
    foreach_reverse (box; boxes) prod = text("((",box.lo,") + (",box.hi,")) * (",prod,")");
    auto expr = text("1 / 2^",boxes.length," * (",p.scale,") * (",prod,")");
    terms.mean = "(" ~ ns ~ "boxMean" ~ args ~ " " ~ proper ~ " " ~
        Closed.equal(expr,"(" ~ mean.toString ~ ")") ~ " (evaluated γ ξ ρ))";
    report.terms = terms;
    return report;
}

unittest {
    auto box = Interval(Rational(1),Rational(2));
    auto terms = expand([box,box,box],Rational(1));
    assert(terms.length == 4);
    foreach (i,m; [-1,6,-12,8]) {
        assert(terms[i].value == Rational(1 << i));
        assert(terms[i].mass == Rational(m));
    }
    box = Interval(Rational(-1),Rational(1));
    terms = expand([box,box],Rational(1));
    assert(terms.length == 2);
    assert(terms[0] == Endpoint(Rational(-1),Rational(1)/Rational(2)));
    assert(terms[1] == Endpoint(Rational(1),Rational(1)/Rational(2)));
}
