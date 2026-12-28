/// A proposed compact formula and the real expression checked on the cells.
/// Computing a proposal never changes the program or its evaluation proof.
module qsym.endpointprofile;

import qsym.realdata : Data;
import std.array : join;
import std.conv : text;

@safe:

package struct Shape {
    string display, density, literal, ns, type, argument;
    Data piece;
    Data[] cuts;
}

/// An arbitrary body at all vertices of a translated box. The box can
/// have repeated widths. Its empty vertex has positive sign.
package Shape differences(string shown, Data scale, Data start, Data body, Data[] ws) {
    import std.algorithm : all;
    enum ns = "Distribution.Cells.Differences.";
    // Expansion is confined to the proof. Bound the number of terms
    // before building a binary tree for an optional presentation.
    enum maxVertices = 64;
    if (!ws.length || ws.length >= size_t.sizeof * 8 || (size_t(1) << ws.length) > maxVertices)
        return Shape.init;
    Data expand(size_t i, Data z) {
        if (i == ws.length) return body.put(j => j == 0 ? z : Data(".zero"));
        return Data.of(".sub", expand(i+1,z), expand(i+1,Data.of(".sub",z,ws[i])));
    }
    string step;
    if (ws.all!(w => w == ws[0])) step = text("(.equal ",ws.length," ",ws[0],")");
    else {
        string[] args;
        foreach (w; ws) args ~= w.toString;
        step = "(.box [" ~ args.join(", ") ~ "])";
    }
    auto t = text("⟨",scale,", ",start,", ",body,", ",step,"⟩");
    auto piece = Data.of(".term",Data.of(".mul",scale,expand(0,start)));
    return Shape("(" ~ shown ~ ")·λ[@axis@]",shown,ns ~ "law " ~ t,ns,ns ~ "Formula",t,piece);
}
