"""Run `python3 test_machine.py build/qsym [certificate_directory]`."""
from fractions import Fraction
from itertools import product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from export_audit import audit_export  # noqa: E402

cmd = [sys.argv[1], "automaton"]

def query(*args, error=False):
    proc = run([*cmd, *args], text=True, capture_output=True, timeout=15)
    if error:
        assert proc.returncode == 1 and not proc.stdout and proc.stderr, (args, proc)
        return
    assert proc.returncode == 0, (args, proc)
    law, probability = proc.stdout.splitlines()
    assert law in ("p[r|n] = (1-P)·δ(0)[r]+P·δ(1)[r]", "p[r] = (1-P)·δ(0)[r]+P·δ(1)[r]")
    assert probability.startswith("P = ")
    return probability[4:]

pattern = ("--contains", "101")
table = ("--table", "0,1;2,1;0,3;3,3", "--accept", "3")
symbolic = "get(((1,1,0,0),(0,1,1,0),(1,0,0,1),(0,0,0,2))^n@(0,0,0,1),0)/2^n"
assert query(*pattern) == query(*table, "--length", "n") == symbolic
assert query(*pattern, "--length", "05") == query(*table, "--length", "5") == "11/32"
assert query(*pattern, "--length", "5", "--bias", "01/03") == "50/243"

# Compare with direct enumeration for short inputs including patterns
# longer than the input, repeated symbols, overlaps, and the empty word.
for word, n, p in product(["", "0", "11", "101", "0101"], [0, 1, 3, 6], [Fraction(0), Fraction(1, 3), Fraction(1)]):
    mass = sum(p**s.count("1") * (1-p)**s.count("0")
               for s in product("01", repeat=n) if word in "".join(s))
    assert query("--contains", word, "--length", str(n), "--bias", str(p)) == str(mass)
assert query("--table", "0,1;1,0", "--start", "1", "--accept", "1",
             "--length", "3", "--bias", "1/3") == "14/27"
assert query("--table", "0,1;1,0", "--accept", "0,1", "--length", "8") == "1"
assert query("--table", "0,1;1,0", "--accept", "", "--length", "8") == "0"

# Fixed finite recurrence for avoiding 101 with fair bits.
a, b, c = 1, 2, 4
for _ in range(3, 10001):
    a, b, c = b, c, 2*c-b+a
exact = str(1-Fraction(c, 2**10000))
assert query(*pattern, "--length", "10000") == exact
huge = str(2**64-1)
assert query(*pattern, "--length", huge) == symbolic.replace("^n", "^"+huge)

for args in [[], ["--contains"], [*pattern, *pattern], [*pattern, *table],
             [*pattern, "--start", "0"], [*pattern, "--accept", "1"], ["--contains", "102"],
             ["--contains", "1"*128], ["--table", "0,0"], ["--table", "0,0;1", "--accept", "1"],
             ["--table", "0,0", "--accept", "1"], ["--table", "0,1", "--accept", "0"],
             ["--table", "0,0", "--accept", "0,0"], [*table, "--start", "4"],
             [*pattern, "--lean", ""], [*pattern, "--invalid", "1"], [*pattern, "--bias", "--lean"]]:
    query(*args, error=True)
for opt, invalid in [("--bias", ["", "2", "1/0", "-1/2", "1/-1", "1/2/3", "1e-2", "2/1", "1"*65]),
                     ("--length", ["", "-1", "n+1", "1/2", str(2**64)])]:
    for value in invalid:
        query(*pattern, opt, value, error=True)

with TemporaryDirectory() as tmp:
    root = Path(sys.argv[2]) if len(sys.argv) > 2 else Path(tmp)
    root.mkdir(parents=True, exist_ok=True)
    for name, args, expected in [
        ("Symbolic", pattern, symbolic), ("Table", (*table, "--length", "5"), "11/32"),
        ("Biased", (*pattern, "--length", "5", "--bias", "1/3"), "50/243"),
        ("Empty", ("--contains", "", "--length", "0"), "1"),
        ("Merged", ("--table", "1,1;0,0", "--start", "1", "--accept", "0", "--bias", "1/3"),
         "get(((0,3),(3,0))^n@(1,0),1)/3^n"),
        ("Deterministic", ("--contains", "0", "--length", huge, "--bias", "1"), "0"),
        ("Long", (*pattern, "--length", "10000"), exact),
        ("BeyondBudget", (*pattern, "--length", huge), symbolic.replace("^n", "^"+huge)),
    ]:
        path = root / (name+".lean")
        assert query(*args, "--lean", str(path)) == expected
        source = path.read_text()
        assert "theorem reported" in source and "#qsym_check_axioms reported" in source
        audit_export(source, str(path))
print("automaton CLI checks passed")
