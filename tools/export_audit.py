#!/usr/bin/env python3
"""Fail closed on tactic syntax and unchecked escape hatches in exported Lean.

    export_audit.py [PATH...]

audits exported files, and all of them below the directories among the paths.
Without a path it takes the directories that the suites of `make test` write.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
FORBIDDEN = re.compile(r"\b(by|decreasing_by|sorry|admit|native_decide)\b|\bqsym_\w+%")


def audit_export(source, name="certificate"):
    match = FORBIDDEN.search(source)
    if match:
        raise RuntimeError(f"tactic or unchecked proof in {name}: {match.group()}")


def suites():
    """The directories that the recipes of the Makefile pass to the suites."""
    named = re.findall(r"^\t\./build/[\w-]+-tests\b.* (build/[\w-]+)$", (ROOT / "Makefile").read_text(), re.M)
    return [ROOT / path for path in dict.fromkeys(named)]


def main():
    failed = count = 0
    for path in [Path(p) for p in sys.argv[1:]] or suites():
        files = [path] if path.is_file() else sorted(path.rglob("*.lean"))
        if not files:
            raise SystemExit(f"no exported file in {path}")
        for file in files:
            count += 1
            try:
                audit_export(file.read_text(), str(file))
            except RuntimeError as error:
                failed += 1
                print(error)
    print(f"{count} exported files, {failed} with a tactic or an unchecked proof")
    return int(failed > 0)


if __name__ == "__main__":
    raise SystemExit(main())
