/// Regions of the parameters as they are shown: conditions that all hold. Those
/// that follow from others are left out, and two regions with the same result
/// are shown as one where this is as simple.
module qsym.regions;

import qsym.realdata : Bound, Data, Fact, facts, isParameter, parameterIndex, sure;
import std.algorithm : canFind, fold, map, max;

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
    /// Its part in another region, without what holds in the whole of that one.
    Region inside(Region r) {
        auto both = Region(conditions.dup), hs = r.known;
        foreach (c; r.conditions) both.add(c);
        Region x;
        foreach (c; both.conditions) if (!r.conditions.canFind(c) && !follows(hs,c)) x.conditions ~= c;
        return x;
    }
    /// That all of them hold, for Lean.
    Data condition() {
        static Data written(Data x) {
            if (x.head == equal || x.head == unequal) {
                auto e = Data.of(".and",Data.of(".le",x.args[0],x.args[1]),Data.of(".le",x.args[1],x.args[0]));
                return x.head == equal ? e : Data.of(".not",e);
            }
            return x.head == ".and" || x.head == ".or" ? Data.of(x.head,written(x.args[0]),written(x.args[1])) : x;
        }
        Data all;
        foreach (x; conditions) all = all.known ? Data.of(".and",all,written(x)) : written(x);
        return all.known ? all : Data.of(".truth",Data("true"));
    }
    /// That one of the conditions does not hold.
    Data opposite() {
        Data any;
        foreach (x; conditions) any = any.known ? Data.of(".or",any,opposite(x)) : opposite(x);
        return any;
    }
    /// All points of both regions, if one condition says this.
    static bool joined(Region a, Region b, out Region both) {
        // With the values that parameters have in the other one.
        static bool there(Region r, Data x) {
            foreach (c; r.conditions) if (valued(c)) x = x.fixed(parameterIndex(c.args[0].args[0].head),c.args[1]);
            return follows(r.known,x);
        }
        foreach (x; a.conditions) if (there(b,x)) both.add(x);
        foreach (x; b.conditions) if (there(a,x)) both.add(x);
        Data rest(Region r) {
            Data all;
            foreach (x; r.conditions) if (!follows(both.known,x)) all = all.known ? Data.of(".and",all,x) : x;
            return all;
        }
        auto x = rest(a), y = rest(b), hs = both.known;
        if (!x.known || !y.known) return true;
        if (x.head == ".and" || y.head == ".and") return false;
        auto one = either(hs,x,y);
        both.add(one.known ? one : Data.of(".or",x,y));
        return true;
    }
    // One condition that says that one of two holds, if it is as simple as these.
    private static Data either(Fact[] hs, Data x, Data y) {
        if (follows(hs ~ says(opposite(x)),y)) return Data.of(".truth",Data("true"));
        foreach (_; 0 .. 2) {
            if (follows(hs ~ says(x),y)) return y;
            // Both may hold for the same points as these.
            if (x.head == ".lt") foreach (s; [Data.of(".lt",x.args[1],x.args[0]),Data.of(equal,x.args[0],x.args[1])])
                if (follows(hs ~ says(s),y) && follows(hs ~ says(y),s))
                    return s.head == equal ? Data.of(".le",x.args[0],x.args[1]) : apart(x.args[0],x.args[1]);
            // Or one of them with a part of the other one.
            if (y.head == ".or") foreach (i; 0 .. 2) {
                auto z = either(hs,x,y.args[i]), rest = y.args[1-i];
                if (!z.known) continue;
                auto all = either(hs,z,rest);
                return all.known ? all : i ? Data.of(".or",rest,z) : Data.of(".or",z,rest);
            }
            auto z = x; x = y; y = z;
        }
        return Data.init;
    }
    /// The conditions by the last parameters that they read. Values that are left out come after the others.
    Data[] ordered() {
        static size_t last(Data x) {
            size_t n;
            if (x.head == ".fn" && isParameter(x.args[0].head)) n = parameterIndex(x.args[0].head)+1;
            foreach (y; x.args) n = max(n,last(y));
            return n;
        }
        Data[] all;
        foreach (n; 0 .. conditions.map!last.fold!max(size_t(0))+1) foreach (other; [false,true])
            foreach (x; conditions) if (last(x) == n && (x.head == unequal) == other) all ~= x;
        // A number below a parameter comes before one that is above it.
        static bool order(Data x) { return x.head == ".le" || x.head == ".lt"; }
        foreach (i, ref x; all) foreach (ref y; all[i+1 .. $])
            if (order(x) && order(y) && single(x.args[0]) && x.args[1].closed && y.args[1] == x.args[0] && y.args[0].closed) { auto z = x; x = y; y = z; }
        return all;
    }
    /// With texts for numbers and for other conditions.
    string shown(scope string delegate(Data) @safe number, scope string delegate(Data) @safe condition, bool factor = false) {
        string s;
        auto all = ordered;
        string text(Data x, bool factor) {
            switch (x.head) {
                case equal: return number(x.args[0]) ~ "=" ~ number(x.args[1]);
                case unequal: return number(x.args[0]) ~ "≠" ~ number(x.args[1]);
                case ".and": return text(x.args[0],true) ~ "∧" ~ text(x.args[1],true);
                case ".or": auto y = text(x.args[0],false) ~ "∨" ~ text(x.args[1],false); return factor ? "(" ~ y ~ ")" : y;
                default: return condition(x);
            }
        }
        foreach (x; all) s ~= (s.length ? "∧" : "") ~ text(x,factor || all.length > 1);
        return s;
    }

    private Fact[] known() { Fact[] hs; foreach (x; conditions) hs ~= says(x); return hs; }
    private void add(Data x) {
        if (conditions.canFind(x)) return;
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
        auto parameter = valued(x);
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
    private static bool valued(Data x) { return x.head == equal && single(x.args[0]); }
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
        return single(b) && (!single(a) || parameterIndex(b.args[0].head) < parameterIndex(a.args[0].head)) ? Data.of(equal,b,a) : Data.of(equal,a,b);
    }
    private static Data apart(Data a, Data b) { auto e = equation(a,b); return Data.of(unequal,e.args[0],e.args[1]); }
    // In terms of what is shown. An inverse has the sign of the number.
    private static Data plain(Data x) {
        switch (x.head) {
            case ".not": return opposite(plain(x.args[0]));
            case ".and", ".or":
                auto a = plain(x.args[0]), b = plain(x.args[1]);
                auto head = x.head == ".and" ? ".le" : ".lt";
                if (a.head == head && b.head == head && a.args[0] == b.args[1] && a.args[1] == b.args[0]) {
                    return head == ".le" ? equation(a.args[0],a.args[1]) : apart(a.args[0],a.args[1]);
                }
                return Data.of(x.head,a,b);
            case ".le", ".lt":
                auto a = x.args[0], b = x.args[1];
                while (a.head == ".zero" && b.head == ".inv") b = b.args[0];
                while (b.head == ".zero" && a.head == ".inv") a = a.args[0];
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
    import std.array : replace;
    string number(Data t) {
        if (t.head == ".mul") return number(t.args[0]) ~ "·" ~ number(t.args[1]);
        return t.head == ".fn" ? ["p","q"][parameterIndex(t.args[0].head)] : t.head == ".zero" ? "0" : t.head == ".one" ? "1" : t.args[0].head;
    }
    string condition(Data x) {
        if (x.head == ".or") return condition(x.args[0]) ~ "∨" ~ condition(x.args[1]);
        return x.head == ".truth" ? x.args[0].head : number(x.args[0]) ~ (x.head == ".le" ? "≤" : "<") ~ number(x.args[1]);
    }
    Region of(string[] all...) {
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
    check(of("(.lt p q)","(.le .one p)","(.le p .one)"),"p=1∧1<q");
    check(of("(.not (.and (.le p .zero) (.le .zero p)))"),"p≠0");
    check(of("(.not (.not (.and (.le p .zero) (.le .zero p))))"),"p=0");
    check(of("(.not (.and (.le p .zero) (.le .zero p)))","(.le .zero p)"),"0<p");
    enum difference = "(.add p (.mul q (.neg .one)))";
    check(of("(.and (.le " ~ difference ~ " .zero) (.le .zero " ~ difference ~ "))"),"p=q");
    check(of("(.not (.and (.le " ~ difference ~ " .zero) (.le .zero " ~ difference ~ ")))"),"p≠q");
    check(of("(.not " ~ unit ~ ")","(.lt q p)"),"(p<0∨1<p)∧q<p");
    enum gap = "(.add q (.mul p (.neg .one)))";
    // Two regions.
    union_(of(positive,below),of("(.lt .one p)"),"0<p∧p≠1");
    union_(of(positive,below),of("(.le .one p)"),"0<p");
    union_(of(positive,below),of("(.le .one p)","(.le p .one)"),"0<p∧p≤1");
    union_(of("(.lt p .zero)"),of("(.lt .one p)"),"p<0∨1<p");
    union_(of("(.and (.le p .zero) (.le .zero p))"),of("(.not " ~ unit ~ ")"),"p≤0∨1<p");
    union_(of("(.not " ~ unit ~ ")"),of("(.le .one p)"),"p<0∨1≤p");
    union_(of("(.not " ~ unit ~ ")"),of("(.le .zero p)"),"");
    union_(of("(.lt .zero p)","(.lt p q)"),of("(.lt q p)","(.lt .zero q)"),"0<p∧0<q∧p≠q");
    union_(of(positive,"(.lt q .zero)"),of("(.lt p .zero)","(.lt .zero q)"),null);
    union_(of(positive,"(.le .zero q)"),of("(.le .zero p)","(.not " ~ positive ~ ")","(.le .zero q)"),"0≤p∧0≤q");
    union_(of("(.lt p q)"),of("(.not (.not (.and (.le " ~ difference ~ " .zero) (.le .zero " ~ difference ~ "))))","(.not (.lt p q))"),"p≤q");
    union_(of("(.lt p q)"),of("(.not (.and (.le (.sub q p) .zero) (.le .zero (.sub q p))))","(.not (.lt p q))"),"p≠q");
    enum other = "(.not (.and (.le (.mul p q) .one) (.le .one (.mul p q))))";
    union_(of(other,"(.lt .zero q)",positive),of("(.le .zero q)","(.le q .zero)",positive),"0<p∧0≤q∧p·q≠1");
    enum differ = "(.not (.and (.le " ~ gap ~ " .zero) (.le .zero " ~ gap ~ ")))";
    check(of(differ),"p≠q");
    check(of(differ,"(.lt q p)"),"q<p");
    check(of(differ,"(.not (.lt q p))"),"p<q");
    union_(of(differ,"(.lt q p)"),of(differ,"(.not (.lt q p))"),"p≠q");
    // Conditions with an inverse.
    check(of("(.lt (.inv p) .zero)"),"p<0");
    // Not the whole region.
    check(of(unit).inside(of("(.lt p .one)")),"0≤p");
    check(of("(.not " ~ positive ~ ")").inside(of(unit)),"p=0");
    check(of("(.not (.lt q .zero))").inside(of("(.not (.and (.le q .zero) (.le .zero q)))")),"0<q");
    check(of("(.and (.le p q) (.le q p))").inside(of("(.or (.lt p .zero) (.lt .zero q))")),"p=q");
    assert(of(unit).condition.toString == "(.and (.le .zero p) (.le p .one))".replace("p","(.fn (.par 0) .zero)"));
}
