module qsym.rowsearch;

import qsym.automaton : exactMachineLength, machineLaw, substringAutomaton;
import qsym.binding : BoundOp;
import qsym.collected : Collected;
import qsym.ir : Builtin, Op, Rational, Sort, Term;
import qsym.machineproof : machineCertificate;
import qsym.randomwalkchecked : Walk;
import qsym.report : Report;
import std.conv : text, to;

@safe:

/// A total comparison of a window of an independent Boolean row against
/// a fixed word. A match returns immediately. A miss advances one position.
/// Check the actual index arithmetic, partial domains and both exits before
/// replacing the loop by a finite-state observer.
package struct RowSearch {
    Walk w;
    alias w this;
    uint[] word;
    bool prefix;

    private bool literal(uint i, Term t) {
        return node(i).op == BoundOp.scalar && node(i).data == t.id;
    }
    private uint floor(uint i) {
        if (!builtin(i,Builtin.floorN)) return absent;
        auto q = node(i).a;
        if (!builtin(q,Builtin.castQR) || !builtin(node(q).a,Builtin.castZQ)) return absent;
        return node(node(q).a).a;
    }
    private bool conjunction(ref uint i, out uint head) {
        if (primitive(i,Op.and_)) {
            head = node(i).a;
            i = node(i).b;
        } else {
            head = i;
            i = absent;
        }
        return head != absent;
    }

    private bool comparison(uint i, uint base, uint row, uint width) {
        auto mask = node(i), test = node(mask.b);
        if (mask.op != BoundOp.guard || test.op != BoundOp.conditional || !failure(test.b) ||
            !primitive(test.a,Op.not_) || !primitive(node(test.a).a,Op.nonzero)) return false;
        auto mass = node(node(node(test.a).a).a), ok = node(test.c);
        if (mass.op != BoundOp.guard || mass.a != mask.a || !realLiteral(mass.b,1) ||
            ok.op != BoundOp.guard || ok.a != mask.a) return false;

        // Each component is read at base+j. In the simplified conjunction
        // each read may also be guarded by the domains of the *other*
        // components. Every such domain must be true in the window.
        uint[] domains;
        auto condition = mask.a;
        foreach (j; 0 .. width) {
            uint guard;
            if (!conjunction(condition,guard)) return false;
            auto membership = inside(guard,BoundOp.holds);
            if (node(membership).op != BoundOp.member) return false;
            auto access = inside(node(membership).a,BoundOp.domain);
            auto offset = node(membership).b, pos = floor(node(offset).a);
            if (node(access).op != BoundOp.get || inside(node(access).a,BoundOp.rest) != row ||
                !literal(node(access).b,a.natural_(0)) || !builtin(offset,Builtin.addN) ||
                !builtin(pos,Builtin.castNZ) || node(pos).a != base ||
                !literal(node(offset).b,a.natural_(j))) return false;
            domains ~= membership;
        }
        if (condition != absent) return false;
        auto formula = success(ok.b);
        foreach (j,member; domains) {
            uint eq;
            if (!conjunction(formula,eq) || !builtin(eq,Builtin.eqB)) return false;
            auto read = node(eq).a, bit = node(eq).b;
            if (node(read).op == BoundOp.guard) {
                auto guards = node(read).a;
                foreach (k,domain; domains) if (k != j) {
                    uint check;
                    if (!conjunction(guards,check) || (check != domain && inside(check,BoundOp.holds) != domain)) return false;
                }
                if (guards != absent) return false;
                read = node(read).b;
            }
            if (node(read).op != BoundOp.apply || node(read).a != inside(node(member).a,BoundOp.domain) ||
                node(read).b != node(member).b || !scalar(bit,Op.boolLit,Sort.boolean)) return false;
            word ~= boolean(bit,true) ? 1u : 0u;
        }
        return formula == absent;
    }

    private bool bounds(uint i, Term count, uint width) {
        auto end = node(i).b;
        if (!variable(node(i).a,0)) return false;
        if (a.isNumber(count)) {
            auto n = a.number(count).re;
            if (!n.small || !builtin(i,Builtin.leZ)) return false;
            if (literal(end,a.integer(n.integer - width))) return true;
            prefix = true;
            return literal(end,a.integer(n.integer - width - 1));
        }
        if (!builtin(i,Builtin.ltZ)) return false;
        auto shift = a.integer(-cast(long)width);
        auto start = a.call(Builtin.castNZ,[count]);
        auto plus = a.call(Builtin.addZ,[shift,a.integer(1)]);
        if (literal(end,a.call(Builtin.addZ,[start,plus]))) return true;
        prefix = true;
        return literal(end,a.call(Builtin.addZ,[start,shift]));
    }

    bool read(uint i, Term count) {
        auto app = node(i);
        if (app.op != BoundOp.apply || !literal(app.b,a.call(Builtin.castNZ,[a.natural_(0)]))) return false;
        auto loop = node(inside(inside(inside(app.a,BoundOp.distributionKernel),BoundOp.lambda),BoundOp.lambda));
        uint slice, branch;
        if (loop.op != BoundOp.conditional || !boolean(success(loop.c),false) ||
            !checkedBind(loop.b,slice,branch)) return false;
        auto next = node(branch), recur = node(next.c);
        if (next.op != BoundOp.conditional || !variable(next.a,0) || !boolean(success(next.b),true) ||
            recur.op != BoundOp.apply || !variable(recur.a,3) || !builtin(recur.b,Builtin.addZ) ||
            !variable(node(recur.b).a,2) || !literal(node(recur.b).b,a.integer(1))) return false;
        auto guard = node(slice), range = node(guard.a);
        if (guard.op != BoundOp.conditional || !failure(guard.c) || !builtin(guard.a,Builtin.leZ) ||
            !builtin(range.a,Builtin.castNZ) || !builtin(range.b,Builtin.castNZ)) return false;
        auto sum = node(range.a).a, row = inside(node(range.b).a,BoundOp.first);
        uint width;
        if (!variable(row,2) || !builtin(sum,Builtin.addN) || !variable(floor(node(sum).a),0) ||
            !natural(node(sum).b,width) || !width || width >= 128 || !bounds(loop.a,count,width)) return false;
        return comparison(guard.b,node(sum).a,row,width);
    }

    Report observe(string n, string N, bool symbolic, Rational p, bool normalize, string axis) {
        auto machine = substringAutomaton(word);
        auto weights = machineLaw(machine,[Rational(1)-p,p]);
        string bits;
        foreach (b; word) bits ~= b ? '1' : '0';
        auto steps = symbolic ? 0UL : N.to!ulong;
        if (prefix && steps) --steps;
        string length = symbolic ? (prefix ? "floorN(" ~ n ~ "-1)" : n) : steps.to!string;
        string exponent = symbolic ? (prefix ? "(" ~ N ~ " - 1)" : N) : length;
        string hit, miss;
        if (!symbolic && exactMachineLength(machine.next.length,p,steps)) {
            auto r = weights.probability(steps);
            hit = r.toString;
            miss = (Rational(1)-r).toString;
        } else {
            hit = weights.formula(length);
            miss = "(1-" ~ hit ~ ")";
        }
        auto c = machineCertificate(machine,p,exponent,bits,true,!symbolic);
        auto display = miss ~ "·δ(0)[@axis@]+" ~ hit ~ "·δ(1)[@axis@]";
        auto law = Collected(display,"Bool",c.displayed,"1",null,null,"0","1");
        law.latticePMF = miss ~ "·[" ~ axis ~ "=0]+" ~ hit ~ "·[" ~ axis ~ "=1]";
        auto tactic = c.proof ~ "\n  apply Distribution.Automaton." ~
            (normalize ? "report" : "report_raw") ~ " result\n  " ~
            (prefix ? "qsym_recursive_prefix_substring " : "qsym_recursive_substring ") ~
            N ~ " " ~ c.q ~ " " ~ c.p ~ " " ~ c.word;
        auto report = Report(law,normalize ? "Normalized" : "TotalEq",tactic,null,true);
        report.symbolicLaw = symbolic;
        return report;
    }
}
