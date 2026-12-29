module qsym.boxradius;

import qsym.binding : BoundOp;
import qsym.collected : Collected, outcomeType;
import qsym.functional : FunctionResult;
import qsym.ir : Arena, Builtin, Op, Rational, Sort;
import qsym.normalreport : Amount;
import qsym.openvalue : OpenValue;
import qsym.report : ObservedTerms, Report;
import qsym.sampletrace : SampleTrace;
import qsym.uniformreport : Interval;
import std.conv : text;

@safe:
private alias Q = Rational;
private enum ns = "Distribution.BoxRadius.";
private enum trace = SampleTrace.ns;

private string times(Q q) { return q.one ? "" : q.toString ~ "·"; }

/// Normalize the quadrant integral and subtract a circular cap for each
/// side the radius has crossed. The total formula is symmetric in a and b.
private string density(Q a, Q b, string r) {
    auto half = (Q(2)*a*b).inverse;
    string cap(Q c) {
        return text("+[",c,"<",r,"]·",a == b ? "2·" : "","(-",times(half),"(",r,"-",c,")^2+",
            times(c.inverse),"sqrt(",r,"^2-",c*c,")-acos(",times(c),r,"⁻¹))");
    }
    auto d = Amount.radical(a*a+b*b).display;
    auto scale = Q(4)/(a*b);
    auto poly = text(times(half),r,"^2-",r,"·(",(a+b)/(a*b),")",cap(a),a == b ? "" : cap(b),"+1/2·π");
    return text("([0<",r,"∧",r,"<",d,"]·(",r,"·(",poly,")",
                scale.one ? "" : "·(" ~ scale.toString ~ ")", "))");
}

private string mean(Q a, Q b) {
    auto d = Amount.radical(a*a+b*b);
    auto diagonal = (Q(3)-a*a/(b*b)-b*b/(a*a))/Q(15);
    auto constant = (a*a*a/(b*b)+b*b*b/(a*a))/Q(15);
    string part(Q x, Q y) {
        auto arg = Amount.number(x/y);
        arg.add(d.times(y.inverse));
        return text(times(y*y/(Q(6)*x)),"log(",arg.display,")");
    }
    string s = a == b ? text(times(a/Q(3)),"log(1+sqrt(2))") : part(a,b) ~ "+" ~ part(b,a);
    auto rest = d.times(diagonal);
    rest.add(Amount.number(constant));
    auto result = rest.display;
    return result == "0" ? s : s ~ (result[0]=='-' ? "" : "+") ~ result;
}

/// Quadratic identity after substitution determines the pairing, even
/// when all four inputs have the same marginal. A separate certificate
/// transports each order through integrations on compact intervals.
package Report boxRadius(Arena a, FunctionResult program, bool checked, string axis, bool normalize) {
    auto b = program.bindings;
    if (b is null || outcomeType(program,checked) != b.scalarType(Sort.real_)) return Report.init;
    SampleTrace p;
    if (!p.read(a,program,checked,4) || p.boxes.length != 4 || !p.builtin(p.result,Builtin.sqrtR))
        return Report.init;
    auto e = p.evaluation;
    auto input = e.term(p.node(p.result).a);
    if (!input.plain || input.kind != OpenValue.Kind.real_ || !input.form.poly.known) return Report.init;
    foreach (i, order; [[0,1,2,3],[0,2,1,3],[0,3,1,2]]) {
        auto x = p.boxes[0], y = p.boxes[order[2]];
        if (x != p.boxes[order[1]] || y != p.boxes[order[3]]) continue;
        auto s = x.width, t = y.width;
        if (s.words > 32 || t.words > 32 || s <= Q(0) || t <= Q(0)) continue;
        string delta(int j) { return text("(",p.names[order[j]]," - ",p.names[order[j+1]],")"); }
        auto arg = e.reals.read(delta(0) ~ "^2 + " ~ delta(2) ~ "^2");
        if (!arg.poly.known || arg.poly.key != input.form.poly.key) continue;
        string condition;
        if (p.guard != p.absent) {
            if (!p.primitive(p.guard,Op.le)) continue;
            auto g = p.node(p.guard);
            auto lo = e.term(g.a), hi = e.term(g.b);
            auto zero = e.reals.read("0");
            if (!lo.plain || !hi.plain || lo.kind != OpenValue.Kind.real_ ||
                hi.kind != OpenValue.Kind.real_ || !lo.form.poly.known || !hi.form.poly.known ||
                lo.form.poly.key != zero.poly.key || hi.form.poly.key != arg.poly.key) continue;
            condition = text("(",trace,"nonnegative ",delta(0)," ",delta(2)," ",
                e.shown(lo,zero)," ",e.shown(hi,arg),")");
        }
        auto proof = p.finish(text("(",trace,"norm ",delta(0)," ",delta(2)," ",
            e.shown(input,arg),")"),condition);
        if (!proof.length) return Report.init;
        auto args = x.arguments ~ y.arguments;
        auto sizes = text(" ((",x.hi,") - (",x.lo,")) ((",y.hi,") - (",y.lo,"))");
        auto model = ["model","interleaved","nested"][i];
        auto samples = ["sample","interleaved_samples","nested_samples"][i];
        auto support = x.ordered ~ " " ~ y.ordered;
        if (!x.ordered.length || !y.ordered.length) continue;
        auto read = text("(",ns,samples,args,")");
        auto image = text("(",read,".law ",support,")");
        auto mass = text("(",read,".mass ",support,")");
        auto first = text("(",read,".first ",support,")");
        auto c = new ObservedTerms;
        c.claim = text("Distribution.",checked ? "Marks" : "TotalEq"," @answer@ (",ns,model,args,")");
        c.evaluation = proof;
        auto eq = "(evaluated γ ξ ρ)";
        c.law = checked ? "(" ~ eq ~ ".bounded " ~ image ~ ")" : text("(",trace,"bounded ",eq," ",image,")");
        if (checked && !normalize) {
            // The checked source has two masses. Pull the raw moment
            // through the successful projection itself.
            c.mean = text("(",trace,"raw ",eq,".project ",first,")");
        } else {
            c.mean = text("(",trace,"mean ",eq,checked ? ".project " : " ",mass," ",first,")");
            auto unit = text("(",image,".mass.symm.trans ",mass,")");
            c.unit = checked ? "(Distribution.Marks.mass.trans " ~ unit ~ ")" : unit;
        }
        auto pdf = density(s,t,axis);
        auto law = Collected(pdf ~ "·λ[" ~ axis ~ "]","ℝ",
            text("Distribution.Convolution.law (",ns,"density",sizes,")"),
            "1","fun x => (x : ℝ)",mean(s,t),"0","1");
        law.density = pdf;
        auto report = Report(law,checked ? "MarkedBoundedEq" : "BoundedEq",null,null,true);
        report.terms = c;
        report.leanMean = ns ~ "mean" ~ sizes;
        return report;
    }
    return Report.init;
}
