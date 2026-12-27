/// Compile a function of clipped endpoints into ordinary real pieces.
/// The cell checker verifies the resulting expression on every open cell.
/// No independent assumptions about the source of an endpoint are needed.
module qsym.clipprofile;

import qsym.realdata : Data;
import std.array : join;
import std.conv : text;
@safe:

package struct Profile {
    enum ns = "Distribution.Cells.Profile.";
    string display;
    string[] inputs, formulas;
    Data[] pieces, cuts;
    // Expanding nested comparisons can otherwise duplicate subtrees exponentially.
    uint fuel = 128;

    // Atom zero is the coordinate, atom one the endpoint. The tree
    // keeps choices above all arithmetic, even a non-polynomial body.
    void add(Data body, Data edge) {
        if (!fuel) return;
        auto t = cases(edge);
        if (!fuel) return;
        pieces ~= use(t,body);
        if (!fuel) return;
        inputs ~= text("(",body,", ",edge,")");
        formulas ~= body.written(["x",shown(edge)]);
    }

    string list() { return "[" ~ inputs.join(",\n    ") ~ "]"; }
    string literal() {
        string z = "0";
        foreach_reverse (f; formulas) z = "(" ~ f ~ ") + (" ~ z ~ ")";
        return "Distribution.Convolution.law (fun x : ℝ => " ~ z ~ ")";
    }
    Data piece() {
        Data p = Data.of(".term",Data(".zero"));
        foreach_reverse (f; pieces) p = Data.of(".add",f,p);
        return p;
    }
    private static string shown(Data t) {
        auto x = t.args;
        switch (t.head) {
            case ".plain": return x[0].written(["x"]);
            case ".choose":
                return text("(if ",x[0].written(["x"])," then ",shown(x[1])," else ",shown(x[2]),")");
            default:
                return text("(",t.head == ".lower" ? "max" : "min"," (",shown(x[0]),") (",shown(x[1]),"))");
        }
    }
    private Data use(Data t, Data body) {
        if (!fuel) return Data.init;
        --fuel;
        auto x = t.args;
        if (t.head == ".plain")
            return Data.of(".term",body.put(i => i == 0 ? Data.atom(0) : i == 1 ? x[0] : Data(".zero")));
        auto p = x[0];
        cuts ~= p.args[0].minus(p.args[1]);
        return Data.of(".add",Data.of(".mask",p,use(x[1],body)),
            Data.of(".mask",Data.of(".not",p),use(x[2],body)));
    }
    private Data compare(bool lower, Data a, Data b) {
        if (!fuel) return Data.init;
        --fuel;
        auto x = a.args, y = b.args;
        if (a.head == ".choose") return Data.of(".choose",x[0],compare(lower,x[1],b),compare(lower,x[2],b));
        if (b.head == ".choose") return Data.of(".choose",y[0],compare(lower,a,y[1]),compare(lower,a,y[2]));
        return Data.of(".choose",Data.of(".le",x[0],y[0]),lower ? b : a,lower ? a : b);
    }
    private Data cases(Data e) {
        if (!fuel) return Data.init;
        --fuel;
        auto x = e.args;
        switch (e.head) {
            case ".plain": return e;
            case ".choose": return Data.of(".choose",x[0],cases(x[1]),cases(x[2]));
            default: return compare(e.head == ".lower",cases(x[0]),cases(x[1]));
        }
    }
}
