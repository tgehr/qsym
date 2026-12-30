module qsym.inspection;

import qsym.number : Rational;

@safe:

// A finite atomic row before normalization. A rejection has no marker.
// Only positive-probability choices are combined so every visited marker
// has a positive weight. This matters for partial continuations.
struct Marker(Value) {
    Value value;
    bool fault;
    size_t parameter=size_t.max;

    bool opEquals(Marker b) {
        return fault ? b.fault : !b.fault && parameter==b.parameter && value==b.value;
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

    // Inference normalizes all retained outcomes, including faults.
    // Rejected branches carry no weight. The caller checks for a retained
    // anchor before dividing, even at the zero approximation.
    Rational errorProbability() {
        import std.exception : enforce;
        Rational total, error;
        foreach(e;entries) {
            total=total+e.weight;
            if(e.marker.fault) error=error+e.weight;
        }
        enforce(!total.zero, "an empty inspection has no normalized law");
        return error/total;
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

// A finite sequence of atomic approximants is admissible only if no
// marker is forgotten and no mass is lost. A fixed row determines every
// future normalized test, irrespective of the shape of the previous tree.
enum RowStep { decrease, grow, equal }

RowStep rowStep(T)(InspectionRow!T from, InspectionRow!T to) {
    if(!from.below(to)) return RowStep.decrease;
    return to.below(from) ? RowStep.equal : RowStep.grow;
}

// A decision on one normalized reading is piecewise constant. Include
// singletons as well as the open intervals. Revisit the partition if
// evaluation exposes a previously hidden comparison.
struct ReadingPartition {
    private Rational[] cuts;

    void include(Rational cut) {
        if(cut<=Rational(0) || cut>=Rational(1)) return;
        foreach(x;cuts) if(x==cut) return;
        cuts~=cut;
    }

    Rational[] probes() {
        import std.algorithm : sort;
        cuts.sort;
        Rational[] samples=[Rational(0)];
        foreach(x;cuts ~ Rational(1)) {
            samples~=(x+samples[$-1])/Rational(2);
            samples~=x;
        }
        return samples;
    }
}

// Only actual fixed rows belong here. A least element must be below
// *every* solution, independent of the order in which they were found.
size_t leastRow(T)(InspectionRow!T[] rows) {
    outer: foreach(i,x;rows) {
        foreach(y;rows) if(!x.below(y)) continue outer;
        return i;
    }
    return size_t.max;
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
    assert(lo.errorProbability.zero);
    assert(hi.errorProbability==Rational(1)-third);
    assert(Row.choose(third,hi,reject).errorProbability==hi.errorProbability);
    assert(rowStep(lo,hi)==RowStep.grow && rowStep(hi,lo)==RowStep.decrease);
    assert(rowStep(yes,Row.choose(third,yes,yes))==RowStep.equal);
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

unittest {
    ReadingPartition cuts;
    cuts.include(Rational(1)/Rational(4));
    cuts.include(Rational(1)/Rational(4));
    cuts.include(Rational(2));
    auto p=cuts.probes();
    assert(p.length==5 && p[1]==Rational(1)/Rational(8) && p[3]==Rational(5)/Rational(8));
    alias Row=InspectionRow!int;
    auto x=Row.point(Row.Atom(0,false,1)), y=Row.point(Row.Atom(0,false,2));
    assert(leastRow([x,y])==size_t.max);
    assert(leastRow([x,x,Row.init,y])==2);
}

/// An observation with two possible readings induces an orbit on whole
/// rows. Keep the exceptional initial value, even if it has the same
/// reading as another row. Close the cycle only on equality of rows.
struct BinaryOrbit(T) {
    T base, odd, positiveEven;
    bool skipBase, flat;

    static BinaryOrbit solve(T start, scope T delegate(T) @safe next) {
        auto one = next(start), two = next(one);
        if (next(two) != one) return BinaryOrbit.init;
        return BinaryOrbit(start,one,two,start == two,one == two);
    }

    string render(string rank, scope string delegate(T) @safe emit) {
        auto tail = emit(odd);
        if (!flat)
            tail = "(if 2·divN(" ~ rank ~ ",2)=" ~ rank ~ " then " ~ emit(positiveEven) ~ " else " ~ tail ~ ")";
        return skipBase ? tail : "(if " ~ rank ~ "=0 then " ~ emit(base) ~ " else " ~ tail ~ ")";
    }
}
