module qsym.rowsearch;

import qsym.automaton : exactMachineLength, machineLaw, substringAutomaton;
import qsym.binding : BoundOp;
import qsym.booleanevent : BooleanEvent;
import qsym.ir : Builtin, Op, Rational, Sort, Term;
import qsym.machineproof : machineCertificate;
import qsym.randomwalkchecked : Walk;

import std.conv : text, to;

@safe:

/// A total comparison of a window of an independent Boolean row against
/// a fixed or independently sampled word. A match returns immediately. A miss advances one position.
/// Check the actual index arithmetic, partial domains and both exits before
/// replacing the loop by a finite-state observer.
package struct RowSearch {
    Walk w;
    alias w this;
    uint[] word;
    bool prefix, single;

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

    private bool comparison(uint i, uint base, uint row, uint width, bool sampled) {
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
            auto membership = node(guard).op == BoundOp.holds ? node(guard).a : guard;
            if (node(membership).op != BoundOp.member) return false;
            auto access = inside(node(membership).a,BoundOp.domain);
            auto offset = node(membership).b;
            if (node(access).op != BoundOp.get || inside(node(access).a,BoundOp.rest) != row ||
                !literal(node(access).b,a.natural_(0))) return false;
            if (single) {
                if (!literal(offset,a.natural_(j))) return false;
            } else {
                // A zero displacement may disappear during normalization.
                // Keep checking the common base and every nonzero offset.
                auto start = offset;
                if (builtin(offset,Builtin.addN)) {
                    if (!literal(node(offset).b,a.natural_(j))) return false;
                    start = node(offset).a;
                } else if (j != 0) return false;
                auto pos = floor(start);
                if (!builtin(pos,Builtin.castNZ) || node(pos).a != base) return false;
            }
            domains ~= membership;
        }
        if (condition != absent) return false;
        auto formula = success(ok.b);
        uint outer = single ? 2 : 4;
        foreach (j,member; domains) {
            if (sampled) {
                uint bound;
                if (!conjunction(formula,bound) || !builtin(bound,Builtin.ltN) ||
                    !literal(node(bound).a,a.natural_(j)) ||
                    !variable(inside(node(bound).b,BoundOp.first),outer)) return false;
            }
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
                node(read).b != node(member).b) return false;
            if (sampled) {
                auto load = node(bit), access = node(load.a);
                if (load.op != BoundOp.apply || !literal(load.b,a.natural_(j)) ||
                    access.op != BoundOp.get || !variable(inside(access.a,BoundOp.rest),outer) ||
                    !literal(access.b,a.natural_(0))) return false;
            } else {
                if (!scalar(bit,Op.boolLit,Sort.boolean)) return false;
                word ~= boolean(bit,true) ? 1u : 0u;
            }
        }
        if (sampled) {
            // Equality also checks the length of the sampled row. In this
            // context the pattern is bound one checked draw outside the haystack.
            auto nz = node(formula).a, diff = node(nz).a, neg = node(diff).b;
            auto size = node(neg).b;
            return primitive(formula,Op.not_) && builtin(nz,Builtin.nonzeroZ) &&
                builtin(diff,Builtin.addZ) && literal(node(diff).a,a.integer(width)) &&
                builtin(neg,Builtin.mulZ) && literal(node(neg).a,a.integer(-1)) &&
                builtin(size,Builtin.castNZ) && variable(inside(node(size).a,BoundOp.first),outer);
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
        // The scalar normalizer may combine -width+1 before the bound
        // is closed, and eliminate a resulting zero offset altogether.
        auto offset = a.integer(1-cast(long)width);
        if (literal(end,a.call(Builtin.addZ,[start,plus])) ||
            literal(end,a.call(Builtin.addZ,[start,offset])) ||
            (width == 1 && literal(end,start))) return true;
        prefix = true;
        return literal(end,a.call(Builtin.addZ,[start,shift]));
    }

    bool read(uint i, Term count, uint sampledWidth = 0) {
        auto app = node(i);
        if (app.op == BoundOp.distributionBind) {
            // A single iteration can reduce to a guarded comparison at
            // offset zero. Validate the same reads and both Boolean exits.
            uint slice, branch;
            if (!a.isNumber(count) || !checkedBind(i,slice,branch)) return false;
            auto guard = node(slice), range = node(guard.a), next = node(branch);
            if (next.op != BoundOp.conditional || !variable(next.a,0) ||
                !boolean(success(next.b),true) || !boolean(success(next.c),false) ||
                guard.op != BoundOp.conditional || !failure(guard.c) || !builtin(guard.a,Builtin.leZ) ||
                !builtin(range.b,Builtin.castNZ)) return false;
            auto row = inside(node(range.b).a,BoundOp.first);
            if (!scalar(range.a,Op.builtin,Sort.integer)) return false;
            auto length = a.view(a.at(node(range.a).data));
            if (length.value != Builtin.castNZ || !a.isNumber(a.at(length.a))) return false;
            auto size = a.number(a.at(length.a)).re;
            if (!size.small || size.integer < 1 || size.integer >= 128) return false;
            auto width = cast(uint)size.integer;
            if (a.number(count).re < Rational(width) ||
                (sampledWidth && sampledWidth != width)) return false;
            single = true;
            return variable(row,0) && comparison(guard.b,absent,row,width,sampledWidth != 0);
        }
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
        if (sampledWidth && sampledWidth != width) return false;
        return comparison(guard.b,node(sum).a,row,width,sampledWidth != 0);
    }

    BooleanEvent event(string n, string N, bool symbolic, Rational p, bool joined = false, bool observation = false) {
        if (single) {
            import std.array : join;
            string[] flags;
            auto q = Rational(1)-p, prob = Rational(1);
            foreach (bit; word) {
                flags ~= bit ? "true" : "false";
                prob = prob*(bit ? p : q);
            }
            BooleanEvent hit;
            hit.exact(prob);
            hit.proof = text("qsym_fixed_window_search ",N," (",q,") (",p,") [",flags.join(", "),"]");
            return hit;
        }
        auto machine = substringAutomaton(word);
        auto weights = machineLaw(machine,[Rational(1)-p,p]);
        string bits;
        foreach (b; word) bits ~= b ? '1' : '0';
        auto steps = symbolic ? 0UL : n.to!ulong;
        if (prefix && steps) --steps;
        string length = symbolic ? (prefix ? "floorN(" ~ n ~ "-1)" : n) : steps.to!string;
        string exponent = symbolic ? (prefix ? "(" ~ N ~ " - 1)" : N) : length;
        auto c = machineCertificate(machine,p,exponent,bits,true,!symbolic);
        BooleanEvent e;
        e.symbolic = symbolic;
        if (!symbolic && exactMachineLength(machine.next.length,p,steps))
            e.exact(weights.probability(steps));
        else e.expression(weights.formula(length),c.value);
        e.leanHit = c.value;
        e.leanMiss = c.miss;
        e.proof = c.proof ~ "\n  apply Distribution.Automaton.report_raw result\n  " ~
            (prefix ? "qsym_recursive_prefix_substring " : "qsym_recursive_substring ") ~
            N ~ " " ~ c.q ~ " " ~ c.p ~ " " ~ c.word;
        if (observation) {
            e.proof = "exact Distribution.Automaton.report_raw (" ~ c.term ~ ") (fun _ => rfl)";
        } else if (joined) {
            auto args = N ~ " " ~ c.q ~ " " ~ c.p;
            auto accepts = "Distribution.Automaton.contains " ~ c.word;
            e.proof = c.proof ~ "\n  apply Distribution.Automaton.report_raw result\n  ";
            if (prefix) e.proof ~= "apply Distribution.Automaton.report_raw (Distribution.Automaton.product_drop " ~
                args ~ " (" ~ accepts ~ ") " ~ c.sum ~ ")\n  ";
            auto predicate = prefix ? "(fun xs => " ~ accepts ~ " xs.dropLast)" : "(" ~ accepts ~ ")";
            e.proof ~= "qsym_rows_steps " ~ args ~ " " ~ predicate ~ "\n  qsym_verify_search " ~ c.word;
        }
        return e;
    }

    // Condition on the pattern once. The haystack is integrated out by
    // the word automaton, including matches which overlap earlier ones.
    BooleanEvent randomEvent(uint width, string M, Rational v,
            string n, string N, bool symbolic, Rational p) {
        auto u = Rational(1)-v, q = Rational(1)-p;
        auto args = text(M," ",N," (",u,") (",v,") (",q,") (",p,")");
        if (single) {
            auto match = u*q+v*p, prob = Rational(1);
            foreach (_; 0 .. width) prob = prob*match;
            BooleanEvent e;
            e.exact(prob);
            e.proof = text("qsym_random_window_search ",args,
                "\n  refine Distribution.Automaton.matching_words ",M," ",N," (",u,") (",v,") (",q,") (",p,")",
                " (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)");
            return e;
        }
        word.length = width;
        BooleanEvent visit(uint j) {
            if (j == width) return event(n,N,symbolic,p,false,true);
            word[j] = 0;
            auto x = visit(j+1);
            word[j] = 1;
            auto y = visit(j+1);
            return BooleanEvent.mix(u,v,x,y,true);
        }
        auto e = visit(0);
        if (e.proof.length) e.proof = text(prefix ? "qsym_random_prefix_search " : "qsym_random_search ",
            args,"\n  ",e.proof);
        return e;
    }
}

// A one-window search can simplify before the loop reader sees a
// fixed point. Inspect each cell against a fresh row, proving all
// surviving domain tests wherever the simplifier placed them. The
// comparison and the source of the two rows are independent evidence.
package struct SingleWindow {
    import qsym.report : Report, ObservedTerms;

    Walk w;
    alias w this;
    uint width;
    private enum ns = "Distribution.Automaton.Window.";
    private enum yes = " (of_decide_eq_true rfl)";
    private uint fuel;

    private bool size(uint id, uint slot) {
        return variable(inside(id,BoundOp.first),slot);
    }

    private bool readAt(uint id, uint slot, uint index) {
        auto x = node(id);
        uint j;
        return x.op == BoundOp.apply && parameter(x.a,slot) && natural(x.b,j) && j == index;
    }

    // All these clauses hold for every row of its declared length.
    // They may guard a formula or occur as one of its conjuncts.
    private string valid(uint id) {
        if (!fuel) return null;
        --fuel;
        auto x = node(id);
        uint j;
        if (x.op == BoundOp.member && parameter(inside(x.a,BoundOp.domain),0) &&
            natural(x.b,j) && j < width)
            return text("(",ns,"member ",j,yes,")");
        if (builtin(id,Builtin.nonzeroN) && size(x.a,2)) return text("(",ns,"starts",yes,")");
        if (builtin(id,Builtin.ltN) && natural(x.a,j) && j < width && size(x.b,2))
            return text("(",ns,"bound ",j,yes,")");
        if (!primitive(id,Op.and_)) return null;
        auto left = valid(x.a), right = valid(x.b);
        if (!left.length || !right.length) return null;
        return text("(",ns,"both ",left," ",right,")");
    }

    private string suffix(uint id, uint i) {
        if (!fuel) return null;
        --fuel;
        auto x = node(id);
        if (primitive(id,Op.and_) || x.op == BoundOp.guard) {
            if (primitive(id,Op.and_) && builtin(x.a,Builtin.eqB)) {
                auto eq = node(x.a);
                if (i >= width || !readAt(eq.a,0,i) || !readAt(eq.b,2,i)) return null;
                auto rest = suffix(x.b,i+1);
                if (!rest.length) return null;
                return text("(",ns,"cell ",i,yes,yes," ",rest,")");
            }
            auto check = valid(x.a), rest = suffix(x.b,i);
            if (!check.length || !rest.length) return null;
            return text("(",ns,x.op == BoundOp.guard ? "guard " : "require ",check," ",rest,")");
        }
        // Equality of the runtime length, after all compared positions.
        auto nz = x.a, sum = node(nz).a, len = node(sum).a, neg = node(node(sum).b);
        if (i != width || !primitive(id,Op.not_) || !builtin(nz,Builtin.nonzeroZ) ||
            !builtin(sum,Builtin.addZ) || !builtin(len,Builtin.castNZ) || !size(node(len).a,2) ||
            neg.op != BoundOp.scalar || neg.data != a.integer(-cast(long)width).id) return null;
        return ns ~ "done";
    }

    Report observe(uint id, string M, string N, Rational v, Rational p, string left, string right,
                   string axis, bool normalize, bool mean) {
        if (!left.length || !right.length || (mean && !normalize)) return Report.init;
        auto pre = node(id), test = node(pre.a);
        uint k, draw, body;
        if (pre.op != BoundOp.conditional || !failure(pre.c) || !builtin(pre.a,Builtin.leN) ||
            !natural(test.a,k) || k != width || !size(test.b,0)) return Report.init;
        // Both a returned comparison and a test with two Boolean
        // exits observe the same checked predicate.
        bool branch = checkedBind(pre.b,draw,body);
        if (branch) {
            auto answer = node(inside(body,BoundOp.distributionDirac));
            if (answer.op != BoundOp.conditional || !variable(answer.a,0) ||
                !boolean(inside(answer.b,BoundOp.distributionDirac),true) ||
                !boolean(inside(answer.c,BoundOp.distributionDirac),false)) return Report.init;
        }
        auto guard = node(branch ? draw : pre.b);
        if (guard.op != BoundOp.guard) return Report.init;
        fuel = 64*width;
        auto check = valid(guard.a), comparison = suffix(success(guard.b),0);
        if (!check.length || !comparison.length) return Report.init;

        auto u = Rational(1)-v, q = Rational(1)-p;
        auto match = u*q+v*p, prob = Rational(1);
        foreach (_; 0..width) prob = prob*match;
        BooleanEvent e;
        e.exact(prob);
        auto law = text("(",ns,"rational ",M," ",N," (",u,") (",v,") (",q,") (",p,") (",
            e.miss,") (",e.hit,") ",check," ",comparison,yes," ",left," ",right,yes,yes,yes,yes,branch ? ")" : " false)");
        e.leanHit = text("((",e.hit," : ℚ) : ℝ)");
        e.leanMiss = text("((",e.miss," : ℚ) : ℝ)");
        e.proof = law;
        auto report = mean ? e.expectation(axis) : e.report(axis,normalize);
        auto terms = new ObservedTerms;
        terms.program = true;
        terms.law = law ~ (normalize ? ".1.1" : ".2");
        terms.failure = law ~ ".1.2.2";
        if (mean) terms.mean = "(Distribution.Automaton.projectedMean " ~ law ~ ".1)";
        report.leanError = "0";
        report.relation = normalize ? "Normalized" : "TotalEq";
        report.tactic = report.meanTactic = null;
        report.terms = terms;
        return report;
    }
}
