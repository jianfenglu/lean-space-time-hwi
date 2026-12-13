#!/usr/bin/env python3
"""Fetch or verify the complete skills checkout pinned in docs/SOURCES.json.

Existing directories are only inspected. A wrong revision, origin, or modified
tracked file is an error; this script never resets or overwrites existing work.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def git_output(checkout: Path, *args: str) -> str:
    return subprocess.check_output(
        ["git", "-C", str(checkout), *args], text=True, stderr=subprocess.STDOUT
    ).strip()


def normalize_url(url: str) -> str:
    return url.rstrip("/").removesuffix(".git")


def verify(checkout: Path, repository: str, commit: str) -> None:
    if checkout.is_symlink() or not checkout.is_dir():
        raise ValueError(f"{checkout} must be a regular checkout directory")
    if Path(git_output(checkout, "rev-parse", "--show-toplevel")).resolve() != checkout.resolve():
        raise ValueError(f"{checkout} is not the root of its own Git checkout")
    actual = git_output(checkout, "rev-parse", "HEAD")
    if actual != commit:
        raise ValueError(f"skills revision mismatch: expected {commit}, found {actual}")
    origin = git_output(checkout, "config", "--get", "remote.origin.url")
    if normalize_url(origin) != normalize_url(repository):
        raise ValueError("skills origin differs from docs/SOURCES.json")
    if git_output(checkout, "status", "--porcelain=v1", "--untracked-files=no"):
        raise ValueError("skills checkout has modified tracked files; preserve and review them")
    required = ["LICENSE", "THIRD_PARTY_NOTICES.md", "skills/lean-workflow/SKILL.md",
                "skills/lean-orchestrator/scripts/axiom_check.py"]
    if any(not (checkout / name).is_file() for name in required):
        raise ValueError("skills checkout is incomplete; required instructions, scripts, or notices missing")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify only; never fetch missing files")
    args = parser.parse_args()
    try:
        pin = json.loads((ROOT / "docs/SOURCES.json").read_text())["skills"]
        repository, commit = pin["repository"], pin["commit"]
        if not re.fullmatch(r"[0-9a-f]{40}", commit):
            raise ValueError("skills pin must be a full lowercase upstream commit SHA")
        if not repository.startswith("https://github.com/"):
            raise ValueError("skills repository must be an HTTPS GitHub URL")
        checkout = ROOT / pin["path"]
        if not checkout.resolve().is_relative_to(ROOT) or checkout.resolve() == ROOT:
            raise ValueError("skills checkout path must be inside this project")
        if not checkout.exists() and not checkout.is_symlink():
            if args.check:
                raise ValueError("skills are missing; run python3 scripts/bootstrap_skills.py")
            checkout.parent.mkdir(parents=True, exist_ok=True)
            # Reserve a new empty directory atomically; never use an existing one.
            checkout.mkdir()
            subprocess.run(["git", "clone", "--no-checkout", "--", repository, str(checkout)], check=True)
            subprocess.run(["git", "-C", str(checkout), "checkout", "--detach", commit], check=True)
        verify(checkout, repository, commit)
        print(f"SKILLS_CHECK: PASS ({commit})")
        return 0
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as exc:
        print(f"SKILLS_CHECK: FAIL: {exc}", file=sys.stderr)
        print("Existing files were not reset or overwritten. Inspect any partial checkout before retrying.",
              file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
