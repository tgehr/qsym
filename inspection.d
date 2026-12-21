module qsym.inspection;

import qsym.number : Rational;

@safe:

// A finite atomic row before normalization. A rejection has no marker.
// Only positive-probability choices are combined so every visited marker
// has a positive weight. This matters for partial continuations.
struct Marker(Value) {
    Value value;
    bool fault;

    bool opEquals(Marker b) {
        return fault ? b.fault : !b.fault && value==b.value;
    }
}

struct InspectionRow(Value) {
    alias Atom=Marker!Value;
    struct Entry { Atom marker; Rational weight; }
    Entry[] entries;

    static InspectionRow point(Atom x) {
        return InspectionRow([Entry(x,Rational(1))]);
    }

    private Rational mass(Atom x) {
        foreach(e;entries) if(e.marker==x) return e.weight;
        return Rational();
    }

    bool canFail() {
        foreach(e;entries) if(e.marker.fault) return true;
        return false;
    }

    bool below(InspectionRow y) {
        foreach(e;entries) if(e.weight>y.mass(e.marker)) return false;
        return true;
    }

    private void accumulate(Atom x,Rational w) {
        foreach(ref e;entries) if(e.marker==x) {
            e.weight=e.weight+w;
            return;
        }
        entries~=Entry(x,w);
    }

    static InspectionRow choose(Rational p,InspectionRow yes,InspectionRow no) {
        import std.exception : enforce;
        enforce(Rational(0)<p && p<Rational(1),"a finite stochastic branch requires two positive arms");
        InspectionRow result;
        foreach(e;yes.entries) result.accumulate(e.marker,p*e.weight);
        foreach(e;no.entries) result.accumulate(e.marker,(Rational(1)-p)*e.weight);
        return result;
    }
}

enum InspectionKind { unknown, impossible, incomparable, initial, second }

// A lower test reports no error and an upper test reports a positive
// error. Compare both mass and support before choosing either row.
// If the first row fails with positive weight, the next application
// takes the upper arm. Its error weight cannot decrease, so it is stable.
InspectionKind inspectRows(T)(InspectionRow!T lo, InspectionRow!T hi) {
    if(lo.canFail && !hi.canFail) return InspectionKind.impossible;
    if(!lo.below(hi)) {
        if(!lo.canFail && hi.canFail && !hi.below(lo)) return InspectionKind.incomparable;
        return InspectionKind.unknown;
    }
    return lo.canFail ? InspectionKind.second : InspectionKind.initial;
}

unittest {
    alias Row=InspectionRow!int;
    auto yes=Row.point(Row.Atom(5)),fail=Row.point(Row.Atom(0,true)),reject=Row.init;
    auto third=Rational(1)/Rational(3);
    auto lo=Row.choose(third,yes,reject);
    auto hi=Row.choose(third,yes,fail);
    assert(inspectRows(lo,hi)==InspectionKind.initial);
    assert(inspectRows(yes,hi)==InspectionKind.incomparable);
    assert(inspectRows(fail,yes)==InspectionKind.impossible);
    assert(inspectRows(reject,fail)==InspectionKind.initial);
    assert(inspectRows(fail,hi)==InspectionKind.unknown);
    assert(inspectRows(fail,fail)==InspectionKind.second);
    auto rareFailure=Row.choose(third,fail,reject);
    assert(inspectRows(rareFailure,hi)==InspectionKind.second);
    assert(inspectRows(hi,rareFailure)==InspectionKind.unknown);
    auto other=Row.choose(third,fail,Row.point(Row.Atom(8)));
    assert(inspectRows(hi,other)==InspectionKind.unknown);
    assert(Row.choose(third,yes,yes).entries.length==1);
}
