#!/usr/bin/env python3
"""Lint production Lean sources before compilation.

This lexical check is not a security boundary or a mathematical fidelity audit.
The subsequent kernel replay and axiom scan provide separate proof evidence.
Comment/string masking comes from the pinned LeanAutoformalizationSkills package.
"""
from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools/LeanAutoformalizationSkills/skills/lean-project-architecture/scripts"))
from check_lean_modules import code_mask, is_import_only  # noqa: E402

FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|unsafe|native_decide|"
    r"elab|elab_rules|macro|macro_rules|syntax|"
    r"run_cmd|run_elab|run_meta|run_tac|by_elab|addDecl|"
    r"initialize|builtin_initialize|command_elab|term_elab)\b"
    r"|#\s*(?:eval|check|print|reduce)\b"
    r"|\b(?:exact|apply|simp|simp_all|aesop|omega|grind|fun_prop|library_search)\?"
    r"|\bset_option\s+(?:debug\.|maxHeartbeats\b|maxRecDepth\b)"
)


def violations(text: str) -> list[tuple[int, str]]:
    """Return line numbers and forbidden snippets, ignoring comments and strings."""
    masked = code_mask(text)
    return [(masked.count("\n", 0, m.start()) + 1, m.group())
            for m in FORBIDDEN.finditer(masked)]


def self_test() -> int:
    """Small mutation checks for the actual patterns, including mid-line code."""
    rejected = [
        "theorem t : True := by sorry",
        "theorem t : True := by admit",
        "axiom fake : False",
        "open Lean in elab \"bad\" : term => pure ()",
        "theorem t : True := by run_tac pure ()",
        "set_option debug.skipKernelTC true in theorem t : False := by trivial",
        "unsafe def f : Nat := 0",
        "#eval 1",
        "theorem t : True := by exact?",
        "theorem t : True := by native_decide",
    ]
    accepted = [
        '/- sorry /- axiom -/ unsafe -/\n-- #eval\ndef message := "admit"',
        "theorem t : True := by trivial",
    ]
    if not all(violations(s) for s in rejected) or any(violations(s) for s in accepted):
        raise RuntimeError("source guard mutation check failed")
    aggregator = "module\npublic import SpaceTimeHWI.Algebra.Quadratic\n"
    if not is_import_only(aggregator) or is_import_only(aggregator + "theorem t : True := by trivial\n"):
        raise RuntimeError("import-only root mutation check failed")
    return len(rejected) + len(accepted) + 2


def git_paths(*flags: str) -> list[str]:
    output = subprocess.check_output(
        ["git", "ls-files", "-z", *flags, "--", "SpaceTimeHWI.lean", "SpaceTimeHWI/*.lean",
         "vendor/atlas/MathlibExt/*.lean"],
        cwd=ROOT,
    )
    return [p for p in output.decode().split("\0") if p]


def main() -> int:
    mutation_count = self_test()
    files = git_paths()
    untracked = git_paths("--others", "--exclude-standard")
    if untracked:
        print("SOURCE_LINT: FAIL; stage new production modules: " + ", ".join(untracked))
        return 1
    if not files:
        print("SOURCE_LINT: FAIL; no tracked production modules")
        return 1
    problems = []
    for name in files:
        path = ROOT / name
        if path.is_symlink() or not path.is_file():
            problems.append(f"{name}: expected a regular file")
            continue
        text = path.read_text()
        if name == "SpaceTimeHWI.lean" and not is_import_only(text):
            problems.append(f"{name}: the root must remain an import-only aggregator")
        for line, token in violations(text):
            problems.append(f"{name}:{line}: forbidden production construct {token!r}")
    if problems:
        print("SOURCE_LINT: FAIL\n" + "\n".join(problems))
        return 1
    print(f"SOURCE_LINT: PASS ({len(files)} files; {mutation_count} mutation checks)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
