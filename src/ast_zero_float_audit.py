#!/usr/bin/env python3
"""AST zero-float audit for exact verification modules and tests.

Ensures zero floating-point literals, zero float() conversions, zero complex
literals, and zero floating-point libraries (math, numpy, scipy, mpmath) in
the exact verification codebase.
"""
from __future__ import annotations

import ast
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
TARGET_FILES = [
    ROOT / "src" / "exact_verify.py",
    ROOT / "tests" / "test_recurrence_amos_fh.py",
]
FORBIDDEN_IMPORTS = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
FORBIDDEN_CALLS = {"float", "complex", "evalf"}


def audit_file(path: pathlib.Path) -> list[str]:
    violations: list[str] = []
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"{path.name}:{node.lineno}: forbidden literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top in FORBIDDEN_IMPORTS:
                    violations.append(f"{path.name}:{node.lineno}: forbidden import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom):
            top = (node.module or "").split(".")[0]
            if top in FORBIDDEN_IMPORTS:
                violations.append(f"{path.name}:{node.lineno}: forbidden from-import '{node.module}'")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"{path.name}:{node.lineno}: forbidden call '{node.func.id}()'")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                violations.append(f"{path.name}:{node.lineno}: forbidden method '.{node.func.attr}()'")
    return violations


def main() -> int:
    all_violations: list[str] = []
    for p in TARGET_FILES:
        if not p.exists():
            all_violations.append(f"Missing target file: {p}")
            continue
        all_violations.extend(audit_file(p))
    if all_violations:
        for v in all_violations:
            print("AST ZERO-FLOAT VIOLATION:", v, file=sys.stderr)
        return 1
    print(f"AST ZERO-FLOAT AUDIT PASS: {len(TARGET_FILES)} files audited, 0 float/mpmath/numpy violations.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
