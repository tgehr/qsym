// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module qsym.realaxis;

import std.exception : enforce;

@safe:

/// A view of one node of a real coordinate, in the client's own expression
/// language. In particular, offsets can include binders or opaque functions.
enum AxisOp { output, neg, add, sub, other }
struct AxisNode(T) {
    AxisOp op;
    T left, right;
}

/// Pull a Dirac point back along a composition of translations and reflections.
/// Only unit absolute Jacobians are admissible. The caller supplies a lexical
/// dependency check (including shadowing), and receives an unsimplified term.
/// See QSym.RealAxis.inverse_iff for the graph of this construction.
T pullbackPoint(T)(T point, T axis, scope AxisNode!T delegate(T) @safe view,
        scope bool delegate(T) @safe depends, scope T delegate(AxisNode!T) @safe build) {
    alias Node = AxisNode!T;
    enforce(!depends(point), "a Dirac location cannot depend on its output");
    while (true) {
        auto x = view(axis);
        final switch (x.op) {
            case AxisOp.output:
                return point;
            case AxisOp.neg:
                point = build(Node(AxisOp.neg, point));
                axis = x.left;
                break;
            case AxisOp.add, AxisOp.sub:
                bool left = depends(x.left);
                enforce(left != depends(x.right), "a coordinate must use its output exactly once");
                if (x.op == AxisOp.add)
                    point = build(Node(AxisOp.sub, point, left ? x.right : x.left));
                else
                    point = build(left ? Node(AxisOp.add, point, x.right) : Node(AxisOp.sub, x.left, point));
                axis = left ? x.left : x.right;
                break;
            case AxisOp.other:
                throw new Exception("expected a translation or reflection of the output coordinate");
        }
    }
}
