module qsym.intervalimage;

import qsym.uniformreport : Interval;
import std.conv : text;

@safe:

/// The report on one source interval. Its proof has type
/// ImageDensity.Chart a b f pdf ray. Joining intervals only requires
/// agreement on the map f. Their output supports need not be disjoint.
package struct IntervalImage {
    Interval source;
    string density, cumulative; // printed forms
    string pdf, ray, proof;      // Lean functions and their chart
    enum ns = "Distribution.ImageDensity.Chart.";

    /// Join at an arbitrary real cut, independent of the display of
    /// the two mixture probabilities. Chart.join checks adjacency.
    void joinProof(IntervalImage piece, string a, string b, string c) {
        auto mix = text("(",ns,"mix ",a," ",b," ",c," ");
        pdf = mix ~ pdf ~ " " ~ piece.pdf ~ ")";
        ray = mix ~ ray ~ " " ~ piece.ray ~ ")";
        proof = "(" ~ ns ~ "join " ~ proof ~ "\n      " ~ piece.proof ~ ")";
    }

    /// Assemble the Lean term by binary joins. Display the flattened
    /// mixture with all probabilities relative to the whole input.
    static IntervalImage combine(IntervalImage[] parts) {
        if (!parts.length) return IntervalImage.init;
        auto whole = parts[0];
        if (!whole.proof.length || parts.length == 1) return whole;
        foreach (piece; parts[1..$]) {
            if (!piece.proof.length || whole.source.hi != piece.source.lo)
                return IntervalImage.init;
            whole.joinProof(piece,text("(",whole.source.lo,")"),text("(",whole.source.hi,")"),
                            text("(",piece.source.hi,")"));
            whole.source.hi = piece.source.hi;
        }
        whole.density = whole.cumulative = null;
        foreach (i, piece; parts) {
            auto factor = text(i ? "+" : "",piece.source.width / whole.source.width,"·");
            whole.density ~= factor ~ piece.density;
            whole.cumulative ~= factor ~ "(" ~ piece.cumulative ~ ")";
        }
        whole.density = "(" ~ whole.density ~ ")";
        return whole;
    }
}
