/// Regions of the parameters as they are shown: conditions that all hold. Those
/// that follow from others are left out, and two regions with the same result
/// are shown as one where this is as simple.
module qsym.regions;

import qsym.realdata : Bound, Data, Fact, facts, isParameter, parameterIndex, sure;
import std.algorithm : canFind;

@safe:

/// Beside the conditions that Lean has, two numbers can be equal or not.
private enum equal = ".eq", unequal = ".ne";

package struct Region {
    Data[] conditions;

    /// Where this holds, too.
    Region with_(Data x) {
        auto r = Region(conditions.dup);
        r.add(plain(x));
        return r;
    }
    /// All points of both regions, if one condition says this.
    static bool joined(Region a, Region b, out Region both) {
        foreach (x; a.conditions) if (follows(b.known,x)) both.add(x);
        foreach (x; b.conditions) if (follows(a.known,x)) both.add(x);
        Data rest(Region r) {
            Data all;
            foreach (x; r.conditions) if (!follows(both.known,x)) all = all.known ? Data.of(".and",all,x) : x;
            return all;
        }
        auto x = rest(a), y = rest(b), hs = both.known;
        if (!x.known || !y.known) return true;
        if (x.head == ".and" || y.head == ".and") return false;
        if (follows(hs ~ says(opposite(x)),y)) return true;
        foreach (i; 0 .. 2) {
            // Both may hold for the same points as these.
            if (x.head == ".lt") foreach (s; [Data.of(".lt",x.args[1],x.args[0]),Data.of(equal,x.args[0],x.args[1])])
                if (follows(hs ~ says(s),y) && follows(hs ~ says(y),s)) {
                    both.add(s.head == equal ? Data.of(".le",x.args[0],x.args[1]) : Data.of(unequal,x.args[0],x.args[1]));
                    return true;
                }
            auto z = x; x = y; y = z;
        }
        both.add(Data.of(".or",x,y));
        return true;
    }
    /// With texts for numbers and for other conditions.
    string shown(scope string delegate(Data) @safe number, scope string delegate(Data) @safe condition) {
        string s;
        auto all = conditions.dup;
        // A number below a parameter comes before one that is above it.
        static bool order(Data x) { return x.head == ".le" || x.head == ".lt"; }
        foreach (i, ref x; all) foreach (ref y; all[i+1 .. $])
            if (order(x) && order(y) && single(x.args[0]) && x.args[1].closed && y.args[1] == x.args[0] && y.args[0].closed) { auto z = x; x = y; y = z; }
        string text(Data x, bool factor) {
            switch (x.head) {
                case equal: return number(x.args[0]) ~ "=" ~ number(x.args[1]);
                case unequal: return number(x.args[0]) ~ "≠" ~ number(x.args[1]);
                case ".and": return text(x.args[0],true) ~ "∧" ~ text(x.args[1],true);
                case ".or": auto y = text(x.args[0],false) ~ "∨" ~ text(x.args[1],false); return factor ? "(" ~ y ~ ")" : y;
                default: return condition(x);
            }
        }
        foreach (x; all) s ~= (s.length ? "∧" : "") ~ text(x,all.length > 1);
        return s;
    }

    private Fact[] known() { Fact[] hs; foreach (x; conditions) hs ~= says(x); return hs; }
    private void add(Data x) {
        if (x.head == ".and") { add(x.args[0]); add(x.args[1]); return; }
        auto hs = known;
        if (follows(hs,x)) return;
        bool also(string head, Data y) { return follows(hs,Data.of(head,y.args[0],y.args[1])); }
        auto back = [".le",".lt",unequal].canFind(x.head) ? Data.of(x.head,x.args[1],x.args[0]) : x;
        if (x.head == ".le") {
            if (also(".le",back)) x = equation(x.args[0],x.args[1]);
            else if (also(unequal,x)) x = Data.of(".lt",x.args[0],x.args[1]);
        } else if (x.head == unequal) {
            if (also(".le",x)) x = Data.of(".lt",x.args[0],x.args[1]);
            else if (also(".le",back)) x = Data.of(".lt",back.args[0],back.args[1]);
        }
        // It can take the place of others.
        auto parameter = x.head == equal && x.args[0].head == ".fn" && isParameter(x.args[0].args[0].head);
        auto old = conditions;
        conditions = null;
        bool placed;
        foreach (i, y; old) {
            Fact[] rest;
            foreach (z; conditions ~ old[i+1 .. $]) rest ~= says(z);
            if (follows(says(x) ~ rest,y)) {
                if (!placed) conditions ~= x;
                placed = true;
            } else conditions ~= parameter ? y.fixed(parameterIndex(x.args[0].args[0].head),x.args[1]) : y;
        }
        if (!placed) conditions ~= x;
    }
    private static bool single(Data x) { return x.head == ".fn" && isParameter(x.args[0].head); }
    // An equation for a parameter. A difference that is zero has equal sides.
    private static Data equation(Data a, Data b) {
        if (a.head == ".zero") { auto c = a; a = b; b = c; }
        if (b.head == ".zero") {
            Data[2] sides;
            void add(Data t, bool minus) {
                auto one = Data(".one"), other = Data.of(".neg",one);
                if (t.head == ".add" || t.head == ".sub") { add(t.args[0],minus); add(t.args[1],minus != (t.head == ".sub")); }
                else if (t.head == ".neg") add(t.args[0],!minus);
                else if (t.head == ".mul" && t.args[0] == other) add(t.args[1],!minus);
                else if (t.head == ".mul" && t.args[1] == other) add(t.args[0],!minus);
                else sides[minus] = sides[minus].known ? Data.of(".add",sides[minus],t) : t;
            }
            add(a,false);
            if (sides[0].known && sides[1].known) { a = sides[0]; b = sides[1]; }
        }
        return !single(a) && single(b) ? Data.of(equal,b,a) : Data.of(equal,a,b);
    }
    // In terms of what is shown.
    private static Data plain(Data x) {
        switch (x.head) {
            case ".not": return opposite(plain(x.args[0]));
            case ".and", ".or":
                auto a = plain(x.args[0]), b = plain(x.args[1]);
                auto head = x.head == ".and" ? ".le" : ".lt";
                if (a.head == head && b.head == head && a.args[0] == b.args[1] && a.args[1] == b.args[0]) {
                    auto e = equation(a.args[0],a.args[1]);
                    return head == ".le" ? e : Data.of(unequal,e.args[0],e.args[1]);
                }
                return Data.of(x.head,a,b);
            default: return x;
        }
    }
    package static Data opposite(Data x) {
        switch (x.head) {
            case ".truth": return Data.of(".truth",Data(x.args[0].head == "true" ? "false" : "true"));
            case ".le": return Data.of(".lt",x.args[1],x.args[0]);
            case ".lt": return Data.of(".le",x.args[1],x.args[0]);
            case ".not": return x.args[0];
            case ".and": return Data.of(".or",opposite(x.args[0]),opposite(x.args[1]));
            case ".or": return Data.of(".and",opposite(x.args[0]),opposite(x.args[1]));
            default: return Data.of(x.head == equal ? unequal : equal,x.args[0],x.args[1]);
        }
    }
    private static Data gap(Data x) { return Data.of(".sub",x.args[1],x.args[0]); }
    private static Fact[] says(Data x) {
        if (x.head == ".and") return says(x.args[0]) ~ says(x.args[1]);
        if (x.head == unequal) return [Fact.of(Bound.apart,gap(x))];
        return x.head == equal ? facts(Data.of(".le",x.args[0],x.args[1]),true) ~ facts(Data.of(".le",x.args[1],x.args[0]),true) : facts(x,true);
    }
    private static bool follows(Fact[] hs, Data x) {
        switch (x.head) {
            case ".truth": return x.args[0].head == "true";
            case ".le", ".lt", unequal: return sure(hs,gap(x),x.head == ".le" ? Bound.least : x.head == ".lt" ? Bound.above : Bound.apart);
            case equal: return sure(hs,gap(x),Bound.least) && sure(hs,gap(x).negated,Bound.least);
            case ".and": return follows(hs,x.args[0]) && follows(hs,x.args[1]);
            case ".or": return follows(hs,x.args[0]) || follows(hs,x.args[1]);
            default: return false;
        }
    }
}

unittest {
    string number(Data t) { return t.head == ".fn" ? ["p","q"][parameterIndex(t.args[0].head)] : t.head == ".zero" ? "0" : t.head == ".one" ? "1" : t.args[0].head; }
    string condition(Data x) {
        if (x.head == ".or") return condition(x.args[0]) ~ "∨" ~ condition(x.args[1]);
        return x.head == ".truth" ? x.args[0].head : number(x.args[0]) ~ (x.head == ".le" ? "≤" : "<") ~ number(x.args[1]);
    }
    Region of(string[] all...) {
        import std.array : replace;
        Region r;
        foreach (s; all) r = r.with_(Data.read(s.replace("p","(.fn (.par 0) .zero)").replace("q","(.fn (.par 1) .zero)")));
        return r;
    }
    void check(Region r, string s, size_t line = __LINE__) {
        import core.exception : AssertError;
        auto t = r.shown(&number,&condition);
        if (t != s) throw new AssertError(t,__FILE__,line);
    }
    void union_(Region a, Region b, string s, size_t line = __LINE__) {
        Region r;
        assert(Region.joined(a,b,r) == (s !is null));
        if (s !is null) check(r,s,line);
    }
    enum positive = "(.lt .zero p)", below = "(.lt p .one)", unit = "(.and (.le .zero p) (.le p .one))";
    // Conditions that follow from others.
    check(of(unit),"0≤p∧p≤1");
    check(of(unit,positive),"0<p∧p≤1");
    check(of(positive,"(.le .one p)"),"1≤p");
    check(of(positive,"(.lt p q)","(.lt .zero q)"),"0<p∧p<q");
    // One value, which takes the place of the parameter.
    check(of(unit,"(.not " ~ positive ~ ")"),"p=0");
    check(of("(.lt p q)","(.le .one p)","(.le p .one)"),"1<q∧p=1");
    check(of("(.not (.and (.le p .zero) (.le .zero p)))"),"p≠0");
    check(of("(.not (.not (.and (.le p .zero) (.le .zero p))))"),"p=0");
    check(of("(.not (.and (.le p .zero) (.le .zero p)))","(.le .zero p)"),"0<p");
    enum difference = "(.add p (.mul q (.neg .one)))";
    check(of("(.and (.le " ~ difference ~ " .zero) (.le .zero " ~ difference ~ "))"),"p=q");
    check(of("(.not (.and (.le " ~ difference ~ " .zero) (.le .zero " ~ difference ~ ")))"),"p≠q");
    check(of("(.not " ~ unit ~ ")","(.lt q p)"),"(p<0∨1<p)∧q<p");
    // Two regions.
    union_(of(positive,below),of("(.lt .one p)"),"0<p∧p≠1");
    union_(of(positive,below),of("(.le .one p)"),"0<p");
    union_(of(positive,below),of("(.le .one p)","(.le p .one)"),"0<p∧p≤1");
    union_(of("(.lt p .zero)"),of("(.lt .one p)"),"p<0∨1<p");
    union_(of("(.lt .zero p)","(.lt p q)"),of("(.lt q p)","(.lt .zero q)"),"0<p∧0<q∧p≠q");
    union_(of(positive,"(.lt q .zero)"),of("(.lt p .zero)","(.lt .zero q)"),null);
}
