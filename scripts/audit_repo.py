#!/usr/bin/env python3
"""Audit a Lean 4 repository for zero sorrys, zero custom axioms, and standard-only axioms."""

from __future__ import annotations

import argparse
import pathlib
import re
import subprocess
import sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments(source: str) -> str:
    """Remove `--` line comments and nested `/- ... -/` block comments."""
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    in_string = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if depth == 0 and not in_string and ch == '"':
            in_string = True
            out.append(ch)
            i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            else:
                if ch == '"':
                    in_string = False
                out.append(ch)
                i += 1
        elif depth == 0 and ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "-":
            depth += 1
            i += 2
        elif depth > 0 and ch == "-" and nxt == "/":
            depth -= 1
            i += 2
        elif depth > 0:
            if ch == "\n":
                out.append("\n")
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def scan_forbidden_tokens(roots: list[pathlib.Path]) -> list[str]:
    issues: list[str] = []
    token_re = re.compile(r"\b(sorry|admit|axiom)\b")
    for root in roots:
        files = [root] if root.is_file() else sorted(root.rglob("*.lean"))
        for path in files:
            raw = path.read_text(encoding="utf-8")
            cleaned = strip_lean_comments(raw)
            for lineno, line in enumerate(cleaned.splitlines(), start=1):
                if m := token_re.search(line):
                    issues.append(f"{path}:{lineno}: forbidden token `{m.group(1)}`")
    return issues


def run_axiom_audit(audit_file: pathlib.Path, cwd: pathlib.Path) -> list[str]:
    proc = subprocess.run(
        ["lake", "env", "lean", str(audit_file)],
        cwd=cwd,
        capture_output=True,
        text=True,
    )
    issues: list[str] = []
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if proc.returncode != 0:
        issues.append(f"Axiom audit failed (exit {proc.returncode}):\n{combined.strip()}")
        return issues

    # Parse blocks like:
    # 'Name' depends on axioms: [propext, Classical.choice, Quot.sound]
    # or: 'Name' does not depend on any axioms
    joined = re.sub(r"\r?\n\s+", " ", combined)
    checked = 0
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", joined):
        checked += 1
        decl = m.group(1)
        axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
        bad = axioms - ALLOWED_AXIOMS
        if bad:
            issues.append(f"{decl}: disallowed axioms {sorted(bad)}")
    for _ in re.finditer(r"'([^']+)' does not depend on any axioms", joined):
        checked += 1
    if checked == 0:
        issues.append("Axiom audit produced 0 `#print axioms` lines.")
    else:
        print(f"Verified {checked} declarations depend only on standard axioms {sorted(ALLOWED_AXIOMS)}.")
    return issues


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--root",
        type=pathlib.Path,
        default=pathlib.Path("."),
        help="Repository root directory.",
    )
    parser.add_argument(
        "--paths",
        nargs="+",
        default=["TimeScales.lean", "TimeScales"],
        help="Lean files/directories to scan for sorry/admit/axiom.",
    )
    parser.add_argument(
        "--audit-file",
        type=pathlib.Path,
        default=pathlib.Path("scripts/audit_axioms.lean"),
        help="Lean file containing `#print axioms` statements.",
    )
    args = parser.parse_args()

    roots = [args.root / p for p in args.paths if (args.root / p).exists()]
    if not roots:
        print("ERROR: No Lean source paths found to scan.", file=sys.stderr)
        return 1

    issues = scan_forbidden_tokens(roots)
    if args.audit_file and (args.root / args.audit_file).exists():
        issues.extend(run_axiom_audit(args.audit_file, args.root))

    if issues:
        print("AUDIT FAILED:", file=sys.stderr)
        for item in issues:
            print(f"  - {item}", file=sys.stderr)
        return 1

    print("AUDIT PASSED: 0 sorrys, 0 admits, 0 custom axioms, standard axioms only.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
