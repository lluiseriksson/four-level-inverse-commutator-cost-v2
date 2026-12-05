"""AST auditor certifying zero floating-point literals, types, or numeric libraries."""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath", "decimal", "mpmath", "matplotlib"}
FORBIDDEN_CALLS = {"float", "complex", "Decimal"}


def audit_file(path: pathlib.Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"Line {node.lineno}: forbidden literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"Line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root in FORBIDDEN_IMPORTS:
                violations.append(f"Line {node.lineno}: forbidden import-from {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"Line {node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "N"}:
                violations.append(f"Line {node.lineno}: forbidden numeric eval .{node.func.attr}()")
    return violations


def main() -> int:
    target = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else (
        pathlib.Path(__file__).resolve().parent / "verify_commutator_cost_v2.py"
    )
    errs = audit_file(target)
    if errs:
        for e in errs:
            print(f"AST_AUDIT_FAIL: {e}", file=sys.stderr)
        return 1
    print(f"ZERO_FLOAT_AST_CLEAN: {target.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
