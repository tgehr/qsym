module qsym.rowrun;

import qsym.automaton : Automaton, exactMachineLength, machineLaw;
import qsym.binding : BoundOp, BoundTerm;
import qsym.booleanevent : BooleanEvent;
import qsym.ir : Builtin, Number, Op, Rational, Sort, Term;
import qsym.machineproof : machineCertificate;
import qsym.randomwalkchecked : Walk;
import std.conv : text, to;
import std.string : join;

@safe:

/// Extract a finite machine from a scalar state scan. For each
/// reachable state, simplify the two updates and their exit tests in qsym.
/// An early return is absorbing. Only continuing states need a counter
/// value, so even an unbounded counter type can have a finite table.
package struct RunScan {
    Walk w;
    alias w this;
    Automaton machine;
    private struct State {
        Term value;  // Counter in an active state, Boolean answer in a sink.
        bool stopped;
    }
    private State[] states;
    private Sort counterSort;

    @property bool available() const { return machine.next.length != 0; }

    private bool literal(uint i, Term t) {
        return i != absent && node(i).op == BoundOp.scalar && node(i).data == t.id;
    }

    // A homogeneous (ℤ × ℤ) tuple is represented as a vector.
    private bool register(uint id, uint slot, uint position) {
        if (counterSort != Sort.integer)
            return position ? parameter(id,slot) : variable(inside(id,BoundOp.first),slot);
        auto n = node(id);
        return n.op == BoundOp.get && variable(n.a,slot) && literal(n.b,a.natural_(position));
    }

    private bool fields(uint id, out uint index, out uint value) {
        if (pair(id,index,value)) return true;
        auto n = node(id), tail = node(n.b);
        if (n.op != BoundOp.vectorCons || tail.op != BoundOp.vectorCons ||
            node(tail.b).op != BoundOp.vectorNil) return false;
        index = n.a;
        value = tail.a;
        return true;
    }

    /// Require the same in-bounds read in the comparison, domain
    /// predicate, mass check and selected branch. The current loop state
    /// is (i,t) at index 0 and the sampled row is at index 2.
    private bool update(uint i, out uint[2] branches, out uint slot) {
        uint source, body;
        bool bind = checkedBind(i,source,body);
        auto bounds = node(bind ? source : i), test = node(bounds.a);
        if (bounds.op != BoundOp.conditional || !failure(bounds.c) ||
            !builtin(bounds.a,Builtin.ltN) || !variable(inside(test.b,BoundOp.first),2)) return false;
        auto index = test.a, realArg = node(index).a, ratio = node(realArg).a;
        if (!builtin(index,Builtin.floorN) || !builtin(realArg,Builtin.castQR) ||
            !builtin(ratio,Builtin.castZQ) || !register(node(ratio).a,0,0)) return false;
        auto mask = node(bounds.b), domain = node(mask.a);
        auto lookup = inside(domain.a,BoundOp.domain);
        if (mask.op != BoundOp.guard || domain.op != BoundOp.member || domain.b != index ||
            node(lookup).op != BoundOp.get || !variable(inside(node(lookup).a,BoundOp.rest),2) ||
            !literal(node(lookup).b,a.natural_(0))) return false;
        auto checked = node(mask.b), nz = node(checked.a).a;
        auto mass = node(node(nz).a), ok = node(checked.c);
        if (checked.op != BoundOp.conditional || !failure(checked.b) ||
            !primitive(checked.a,Op.not_) || !primitive(nz,Op.nonzero) ||
            mass.op != BoundOp.guard || mass.a != mask.a || !realLiteral(mass.b,1) ||
            ok.op != BoundOp.guard || ok.a != mask.a) return false;

        // A transformed bit, e.g. negation, can be returned first and
        // then bound to the test. Follow the extra bind if present.
        auto choice = node(bind ? body : ok.b);
        if (choice.op != BoundOp.conditional || (bind && !variable(choice.a,0))) return false;
        auto bit = bind ? success(ok.b) : choice.a;
        bool invert = primitive(bit,Op.not_);
        auto get = node(invert ? node(bit).a : bit);
        if (get.op != BoundOp.apply || get.a != lookup || get.b != index) return false;
        slot = bind ? 2 : 0;
        branches[0] = invert ? choice.b : choice.c;
        branches[1] = invert ? choice.c : choice.b;
        return true;
    }

    /// The update may inspect the counter but never the index, other row
    /// positions or a previous draw. The exit test sees the new value.
    private bool local(uint i, uint slot, bool counter) {
        uint fuel = 256;
        bool visit(uint id) {
            if (!fuel || id == absent) return false;
            --fuel;
            if (counter ? register(id,slot,1) : variable(id,slot)) return true;
            auto n = node(id);
            switch (n.op) {
            case BoundOp.scalar:
                Number value;
                return b.literalNumber(a.at(n.data),value) || a.view(a.at(n.data)).op == Op.boolLit;
            case BoundOp.primitive, BoundOp.conditional, BoundOp.guard, BoundOp.distributionDirac:
                foreach (child; [n.a,n.b,n.c])
                    if (child != absent && !visit(child)) return false;
                return true;
            default:
                return false;
            }
        }
        return visit(i);
    }

    private uint specialize(uint i, uint slot, BoundTerm value) {
        auto t = b.at(i), ctx = b.context(t);
        BoundTerm[] env;
        foreach (j; 0 .. b.depth(ctx)) {
            auto ty = b.type(b.variable(ctx,j));
            if (j == slot && ty != b.type(value)) return absent;
            env ~= j == slot ? value : b.bottom(b.empty(),ty);
        }
        auto result = b.normalize(b.substitute(t,b.empty(),env),512,true);
        return result.exhausted ? absent : result.output.id;
    }

    private bool decode(uint i, out Term value) {
        if (i == absent || node(i).op != BoundOp.scalar) return false;
        auto t = a.at(node(i).data);
        if (a.sort(t) != counterSort) return false;
        if (counterSort == Sort.boolean) {
            if (a.view(t).op != Op.boolLit) return false;
            value = t;
        } else {
            Number n;
            if (!b.literalNumber(t,n)) return false;
            value = a.number(n,counterSort);
        }
        return true;
    }

    private struct Scan {
        uint[2] branches;
        uint slot, finish, test = uint.max, early;
        bool invert;
    }

    private bool evaluate(uint i, BoundTerm value, out bool result) {
        auto answer = specialize(i,0,value);
        result = boolean(answer,true);
        return result || boolean(answer,false);
    }

    /// Close the reachable set under both inputs, using qsym's existing
    /// ground simplifier. In particular a partially defined update cannot
    /// silently count as a transition, even on a zero-probability edge.
    private bool explore(Term start, Scan row) {
        import std.algorithm : countUntil;
        if (!local(row.finish,0,true) || !local(row.branches[0],row.slot,true) ||
            !local(row.branches[1],row.slot,true)) return false;
        if (row.test != absent && (!local(row.test,0,false) || !local(row.early,0,false))) return false;
        // Bound the search even for counters with an infinite orbit.
        enum stateLimit = 128;
        State[] pending = [State(start)];
        uint[][] transitions;
        bool[] accepting;
        auto ctx = b.empty();
        for (uint j; j < pending.length; ++j) {
            auto state = pending[j];
            if (state.stopped) {
                accepting ~= state.value == a.boolean(true);
                transitions ~= [j,j];
                continue;
            }
            // The first field cannot be inspected by a local update or exit.
            auto pair = b.tuple(ctx,[b.scalar(ctx,a.integer(0)),b.scalar(ctx,state.value)]);
            bool accept;
            if (!evaluate(row.finish,pair,accept)) return false;
            accepting ~= accept;
            uint[] edges;
            foreach (branch; row.branches) {
                auto next = success(specialize(branch,row.slot,pair));
                State dest;
                if (!decode(next,dest.value)) return false;
                if (row.test != absent) {
                    bool selected;
                    if (!evaluate(row.test,b.at(next),selected)) return false;
                    if (selected != row.invert) {
                        bool result;
                        if (!evaluate(row.early,b.at(next),result)) return false;
                        dest = State(a.boolean(result),true);
                    }
                }
                auto found = pending.countUntil(dest);
                if (found == -1) {
                    if (pending.length >= stateLimit) return false;
                    found = pending.length;
                    pending ~= dest;
                }
                edges ~= cast(uint)found;
            }
            transitions ~= edges;
        }
        machine = Automaton(transitions,accepting);
        states = pending;
        return true;
    }

    private bool advances(uint i) {
        auto call = node(i);
        uint index, value;
        return call.op == BoundOp.apply && variable(call.a,3) && fields(call.b,index,value) &&
            variable(value,0) && builtin(index,Builtin.addZ) &&
            register(node(index).a,2,0) && literal(node(index).b,a.integer(1));
    }

    private bool bounds(uint i, Term count) {
        auto test = node(i);
        if (!register(test.a,0,0)) return false;
        if (builtin(i,Builtin.ltZ)) return literal(test.b,a.call(Builtin.castNZ,[count]));
        if (!builtin(i,Builtin.leZ) || !a.isNumber(count)) return false;
        auto n = a.number(count).re;
        return n.small && literal(test.b,a.integer(n.integer - 1));
    }

    bool read(uint i, Term count) {
        machine = Automaton.init;
        auto app = node(i);
        uint index, initial;
        Term start;
        if (count == Term.init || a.sort(count) != Sort.natural ||
            app.op != BoundOp.apply || !fields(app.b,index,initial) || node(initial).op != BoundOp.scalar ||
            !literal(index,a.call(Builtin.castNZ,[a.natural_(0)]))) return false;
        counterSort = a.sort(a.at(node(initial).data));
        if (counterSort != Sort.natural && counterSort != Sort.boolean && counterSort != Sort.integer) return false;
        if (!decode(initial,start)) return false;
        auto loop = node(inside(inside(inside(app.a,BoundOp.distributionKernel),BoundOp.lambda),BoundOp.lambda));
        uint step, after;
        if (loop.op != BoundOp.conditional || !bounds(loop.a,count) ||
            !checkedBind(loop.b,step,after)) return false;
        Scan row;
        row.finish = success(loop.c);
        if (!advances(after)) {
            auto exit = node(after);
            if (exit.op != BoundOp.conditional) return false;
            row.invert = advances(exit.b);
            if (!row.invert && !advances(exit.c)) return false;
            row.early = success(row.invert ? exit.c : exit.b);
            row.test = exit.a;
        }
        return update(step,row.branches,row.slot) && explore(start,row);
    }

    BooleanEvent event(string n, string N, bool symbolic, Rational p, bool joined = false) {
        auto weights = machineLaw(machine,[Rational(1)-p,p]);
        auto c = machineCertificate(machine,p,symbolic ? N : n,"",false,!symbolic);
        BooleanEvent e;
        e.symbolic = symbolic;
        auto steps = symbolic ? 0UL : n.to!ulong;
        if (!symbolic && exactMachineLength(machine.next.length,p,steps))
            e.exact(weights.probability(steps));
        else e.expression(weights.formula(n),c.value);
        e.leanHit = c.value;
        e.leanMiss = c.miss;
        string[] values, flags;
        foreach (s; states) {
            auto value = s.stopped ? states[0].value : s.value;
            values ~= counterSort == Sort.boolean ? (value == a.boolean(true)).to!string : a.number(value).re.toString;
            flags ~= s.stopped.to!string;
        }
        auto verify = counterSort == Sort.integer ? "qsym_verify_scan_int" : "qsym_verify_scan_with";
        e.proof = c.proof ~ text("\n  let stop : Fin ",states.length," → Bool := ![",flags.join(", "),"]") ~
            "\n  apply Distribution.Automaton.report_raw result\n  " ~
            (joined ? "qsym_rows_steps " : "qsym_sampled_row ") ~ N ~ " " ~ c.q ~ " " ~ c.p ~ " " ~ c.event ~
            text("\n  ",verify," step accept stop (0 : Fin ",states.length,") ![",values.join(", "),"]");
        return e;
    }
}

@system unittest {
    import qsym.functional : FunctionSyntax;
    import qsym.ir : Session;
    import std.string : replace;
    auto session = Session.open(), a = session.arena;
    enum access = "(get(xs,1))(floorN(get(s,0)))";
    enum read = "(if floorN(get(s,0))<get(xs,0) then δ(δ(" ~ access ~ ")) else δ(zeroD(𝔹)))";
    enum advance = "k(((get(s,0)+1),v))";
    string loop(string ty, string yes, string no, string next, string done) {
        auto state = "(ℤ×" ~ ty ~ ")";
        auto step = "bindD(" ~ read ~ ",λ(d:Distribution(𝔹)).if massD(d)=0 then δ(zeroD(" ~ ty ~ ")) else " ~
            "bindD(d,λ(b:𝔹).if b then δ(δ(" ~ yes ~ ")) else δ(δ(" ~ no ~ "))))";
        auto initial = ty == "𝔹" ? "false" : "(0:" ~ ty ~ ")";
        return "λ(xs:(ℕ×(ℕ→𝔹))).(μ₀(k:(" ~ state ~ "→Distribution(Distribution(𝔹)))).λ(s:" ~ state ~ ")." ~
            "if get(s,0)<n then bindD(" ~ step ~ ",λ(h:Distribution(" ~ ty ~ ")).if massD(h)=0 then δ(zeroD(𝔹)) else " ~
            "bindD(h,λ(v:" ~ ty ~ ")." ~ next ~ ")) else δ(δ(" ~ done ~ ")))((((0:ℕ):ℤ)," ~ initial ~ "))";
    }
    RunScan scan;
    bool matches(string source, long size = -1) {
        FunctionSyntax syntax;
        syntax.declare("n:ℕ");
        auto r = syntax.run(a,source);
        scan = RunScan(Walk(a,r.bindings));
        auto count = size < 0 ? a.variable(Sort.natural,0) : a.natural_(size);
        return scan.read(scan.inside(r.reduction.output.id,BoundOp.lambda),count);
    }
    enum stop = "if v≥(3:ℕ) then δ(δ(true)) else " ~ advance;
    auto kernel = loop("ℕ","get(s,1)+(1:ℕ)","(0:ℕ)",stop,"false");
    assert(matches(kernel));
    assert(scan.machine.next == [[0u,1],[0u,2],[0u,3],[3u,3]]);
    assert(scan.machine.accepting == [false,false,false,true]);
    assert(matches(loop("ℕ","get(s,1)+(1:ℕ)","get(s,1)",stop,"false")));
    assert(scan.machine.next == [[0u,1],[1u,2],[2u,3],[3u,3]]);
    assert(matches(kernel.replace("<n","≤4"),5));
    auto law = scan.event("5","5",false,Rational(1)/Rational(3));
    assert(law.concrete && law.probability == Rational(7)/Rational(81));
    assert(!matches(kernel.replace("<n","≤5"),5));
    assert(!matches(kernel.replace(access,"(get(xs,1))((0:ℕ))")));
    assert(!matches(kernel.replace("get(s,0)+1","get(s,0)+2")));
    assert(!matches(kernel.replace("<n","<n+1")));
    assert(!matches(kernel.replace("get(s,1)+(1:ℕ)","get(s,1) sub (1:ℕ)")));
    assert(!matches(kernel.replace("get(s,1)+(1:ℕ)","floorN(get(s,0))")));

    assert(matches(loop("𝔹","¬get(s,1)","get(s,1)",advance,"get(s,1)")));
    assert(scan.machine.next == [[0u,1],[1u,0]] && scan.machine.accepting == [false,true]);
    // A homogeneous integer pair has vector projections and this loop
    // tests the final state, with no early exit or absorbing state.
    assert(matches(loop("ℤ","-1-get(s,1)","get(s,1)",advance,"get(s,1)= -1")));
    assert(scan.machine.next == [[0u,1],[1u,0]] && scan.machine.accepting == [false,true]);
}
