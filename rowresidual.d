module qsym.rowresidual;

import qsym.collected : Collected;
import qsym.functional : FunctionResult, FunctionSyntax;
import qsym.randomwalkchecked : Walk;
import qsym.readable : capturedExit;
import qsym.report : Report;
import qsym.rowexit : Factor;
import std.conv : text;
import std.string : replace;

@safe:

/// Factor out every completed prefix even if a later computation cannot
/// be collected. The continuation is the original checked syntax. This
/// equality needs neither totality of the continuation nor independence
/// of its result from the prefixes.
package Report rowResidual(Walk w, FunctionResult r, ref FunctionSyntax syntax, uint exitId,
                           Factor[] factors, string delegate(string) @safe fresh) {
    string[] names, arguments, locals, packed;
    string tactic;
    foreach (j, ref f; factors) {
        auto name = fresh(text("draw",j));
        names ~= name;
        auto sample = f.sample(j);
        if (f.N.length) {
            auto count = "((" ~ f.N ~ " : ℕ) : ℤ)";
            auto state = text("(",count,", ![",sample,"])");
            auto shown = text("(",f.n,",",name,")");
            auto p = f.fill;
            if (p.carried) {
                auto reg = p.geometric ? text(p.seed," * ",p.step,"^",f.N) : text(p.seed," + ",f.N," * ",p.step);
                auto val = p.geometric ? text(p.seed,"·",p.step,"^(",f.n,")") : text(p.seed,"+(",f.n,")·",p.step);
                state = p.rowLast ? text("(",count,", ",reg,", ![",sample,"])") :
                    text("(",count,", ",sample,", ![",reg,"])");
                shown = p.rowLast ? text("(",f.n,",",val,",",name,")") : text("(",f.n,",",name,",",val,")");
            }
            arguments ~= [string.init,state];
            locals = [text("@state",j,"@"),name] ~ locals;
            packed ~= shown;
        } else {
            arguments ~= sample;
            locals = [name] ~ locals;
            packed ~= "";
        }
        tactic ~= f.step ~ "\n  ";
    }
    string carrier;
    auto literal = capturedExit(w.a,w.b,exitId,arguments,carrier);
    if (!literal.length) return Report.init;
    auto display = syntax.formatScoped(w.a,r,exitId,locals);
    foreach_reverse (j,ref f; factors) {
        auto name = names[j];
        if (f.N.length) {
            auto state = text("@state",j,"@");
            auto length = "(" ~ f.n ~ ")";
            auto access = text("get(",state,",",f.fill.carried && f.fill.rowLast ? 2 : 1,")");
            display = display.replace("get(" ~ state ~ ",0)",length)
                .replace("get(" ~ access ~ ",0)",length)
                .replace("get(" ~ access ~ ",1)",name).replace(access,name).replace(state,packed[j]);
        }
        auto product = f.display.replace("@axis@",name);
        auto checked = f.cell !is null && f.cell.checked;
        display = text(checked ? "bindChecked((" : "bindD((",product,"),λ(",name,"). ",display,")");
        literal = text(checked ? f.literal ~ " (fun " : "Distribution.bindValue (" ~ f.literal ~ ") (some fun ",
            f.sample(j)," =>\n  ",literal,")");
    }
    auto law = Collected(display,carrier,literal);
    auto result = Report(law,"Factored",tactic ~ "all_goals rfl",null,true);
    foreach (f; factors) if (f.cell !is null) {
        import qsym.report : ProductProof;
        if (result.composition is null) result.composition = new ProductProof;
        result.composition.cells ~= f.cell;
    }
    result.symbolicLaw = true;
    result.readableLaw = true;
    return result;
}
