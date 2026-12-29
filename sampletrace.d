module qsym.sampletrace;

import qsym.binding : BoundOp;
import qsym.functional : FunctionResult;
import qsym.gaussianreport : Gaussian, weight;
import qsym.ir : Arena, Sort;
import qsym.openvalue : OpenEvaluation, OpenValue, gaussianWeight;
import qsym.randomwalkchecked : Walk;
import qsym.realterm : RealTerms;
import qsym.uniformreport : Interval, interval;
import std.conv : text;

@safe:

/// A proof of a sequence of independent draws. Read each source in its
/// lexical environment, then pass its result to the suspended continuation.
/// Checked intermediate returns introduce two binders, a marker and a
/// value. Only a proved Dirac may pass the success test. No draw is dropped
/// or commuted and the final observation need not be affine.
package struct SampleTrace {
    enum ns = "Distribution.SampleTrace.";
    Walk w;
    alias w this;

    Interval[] boxes;
    Gaussian[] normals;
    bool[] normalDraw; // order when an image contains both kinds of draw
    string[] names;
    OpenEvaluation evaluation;
    uint terminal, result, guard = Walk.absent;
    private string prefix, suffix;
    private bool marked;

    string finish(string proof, string condition = null) {
        if (!proof.length || guard != absent && !condition.length) return null;
        if (guard != absent) {
            prefix ~= "(" ~ ns ~ "choose " ~ condition ~ " ";
            suffix ~= ")";
        }
        return prefix ~ (marked ? "(" ~ ns ~ "give (Known.dirac (Known.dirac " ~ proof ~ ")) (ok _))"
                              : "(" ~ ns ~ "give (Known.dirac " ~ proof ~ ") rfl)") ~ suffix;
    }

    /// Preserve the last marker (including possible failure) when the
    /// observation can prove equality only after integration.
    string finishMarked(string proof) {
        return prefix ~ "(" ~ ns ~ "finish " ~ proof ~ ")" ~ suffix;
    }

    bool read(Arena arena, FunctionResult program, bool checked, uint limit,
              bool preserveMarkers = false, bool structured = false) {
        auto bindings = program.bindings;
        if (bindings is null || program.exhausted || program.lowered || program.scalarOnly ||
            !bindings.integrateContinuous()) return false;
        w = Walk(arena,bindings);
        auto reals = new RealTerms;
        marked = checked;
        prefix = "(" ~ ns ~ (preserveMarkers ? "same (fun f => " : checked ? "marked (fun f g ok => " : "total (fun g => ");
        if (structured && checked)
            prefix = "(Distribution.RowImage.capture (fun f g ok => ";
        suffix = "))";
        struct Frame {
            uint body;
            OpenValue[] env;
            bool checked, output;
        }
        Frame[] stack;
        uint id = program.reduction.output.id;
        bool marker = checked;
        OpenValue[] env;
        // Avoid exploring arbitrarily long or shared programs speculatively.
        foreach (_; 0 .. 64) {
            auto n = node(id);
            if (n.op == BoundOp.distributionBind) {
                // A real graph fibre is equivalent on total probes only.
                if ((!marker && stack.length) || node(n.b).op != BoundOp.lambda) return false;
                uint src, body;
                bool wrapped = marker && checkedBind(id,src,body);
                stack ~= Frame(wrapped ? body : node(n.b).a,env,wrapped,marker);
                prefix ~= text("(",ns,marker || structured ? "step " : "realStep ");
                suffix ~= ")";
                id = n.a;
                marker = wrapped;
                continue;
            }
            auto e = OpenEvaluation(a,b,reals,null);
            e.variables = env;
            if (!stack.length) {
                if (!names.length) return false;
                if (preserveMarkers) {
                    terminal = id;
                    evaluation = e;
                    return marker;
                }
                // A guard on the final result must be justified in the
                // substituted environment, even if its failure arm is zero.
                if (n.op == BoundOp.conditional) {
                    guard = n.a;
                    n = node(n.b);
                }
                if (n.op != BoundOp.distributionDirac) return false;
                result = marker ? inside(n.a,BoundOp.distributionDirac) : n.a;
                if (result == absent || !structured && b.type(b.at(result)) != b.scalarType(Sort.real_)) return false;
                evaluation = e;
                return true;
            }
            auto next = stack[$-1];
            stack.length--;
            OpenValue v;
            if (n.op == BoundOp.distributionDirac) {
                auto p = marker ? inside(n.a,BoundOp.distributionDirac) : n.a;
                if (p == absent) return false;
                v = e.term(p);
                if (v.kind == OpenValue.Kind.real_ && v.plain)
                    v.value = "(" ~ v.form.expression ~ " : ℝ)";
                else if (!marker || (v.kind != OpenValue.Kind.pair && v.kind != OpenValue.Kind.row))
                    return false;
                if (!v.value.length || !v.proof.length || v.proof.length > 32768) return false;
                auto leaf = "(Known.dirac " ~ v.proof ~ ")";
                prefix ~= text("(",ns,"give ",marker ? "(Known.dirac " ~ leaf ~ ")" : leaf," ");
                suffix ~= ")";
                if (marker) {
                    prefix ~= "(" ~ ns ~ "resume ";
                    suffix ~= ")";
                }
                // The point proof transports the continuation to this value.
                v = OpenEvaluation.bound(v);
            } else {
                if (marker || names.length >= limit) return false;
                string name = text("u",names.length);
                string hp;
                Interval box;
                Gaussian normal;
                if (interval(a,b,id,box)) {
                    hp = e.uniform(node(n.a).a,box.lo,box.hi,"t");
                    boxes ~= box;
                    if (structured) normalDraw ~= false;
                } else if (weight(a,b,n,normal)) {
                    hp = gaussianWeight(a,b,node(n.a).a,cast(uint)env.length,normal.mean,normal.variance);
                    normals ~= normal;
                    if (structured) normalDraw ~= true;
                } else return false;
                if (!hp.length) return false;
                prefix ~= text("(",ns,"draw ",hp,"\n      (fun ",name," => ");
                suffix ~= "))";
                v = e.realVariable(name);
                names ~= name;
            }
            env = next.env.dup;
            if (next.checked) env ~= OpenValue.init;
            env ~= v;
            id = next.body;
            marker = next.output;
        }
        return false;
    }
}
