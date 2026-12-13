#!/usr/bin/env python3
"""Verify the exact source identity of the vendored Atlas import closure."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main() -> None:
    manifest = json.loads((ROOT / "docs/ATLAS_IMPORT_MANIFEST.json").read_text())
    patches = json.loads((ROOT / "docs/ATLAS_LOCAL_PATCHES.json").read_text())["patches"]
    patch_by_path = {patch["path"]: patch for patch in patches}
    vendor = ROOT / "vendor/atlas"
    expected = {entry["path"] for entry in manifest["files"]}
    actual = {p.relative_to(vendor).as_posix() for p in vendor.rglob("*.lean")}
    if expected != actual:
        raise SystemExit(f"VENDOR_CHECK: FAIL; file set differs: {sorted(expected ^ actual)}")
    for entry in manifest["files"]:
        path = vendor / entry["path"]
        content = path.read_bytes()
        patch = patch_by_path.get(entry["path"])
        if patch:
            if (hashlib.sha256(content).hexdigest() != patch["local_sha256"]
                    or patch["upstream_sha256"] != entry["sha256"]):
                raise SystemExit(f"VENDOR_CHECK: FAIL; local patch identity: {entry['path']}")
            old, new = patch["old"].encode(), patch["new"].encode()
            if content.count(new) != patch["occurrences"]:
                raise SystemExit(f"VENDOR_CHECK: FAIL; patch reconstruction: {entry['path']}")
            content = content.replace(new, old)
        if path.is_symlink() or hashlib.sha256(content).hexdigest() != entry["sha256"]:
            raise SystemExit(f"VENDOR_CHECK: FAIL; source identity: {entry['path']}")
    license_path = vendor / "LICENSE"
    if license_path.is_symlink() or hashlib.sha256(license_path.read_bytes()).hexdigest() != manifest["license_sha256"]:
        raise SystemExit("VENDOR_CHECK: FAIL; license identity")
    if (ROOT / "lean-toolchain").read_text().strip() != manifest["lean_toolchain"]:
        raise SystemExit("VENDOR_CHECK: FAIL; Lean toolchain differs from upstream pin")
    lake = json.loads((ROOT / "lake-manifest.json").read_text())
    mathlib = next(package for package in lake["packages"] if package["name"] == "mathlib")
    if mathlib["rev"] != manifest["mathlib_commit"]:
        raise SystemExit("VENDOR_CHECK: FAIL; Mathlib revision differs from upstream pin")
    if not set(patch_by_path) <= expected or len(patch_by_path) != len(patches):
        raise SystemExit("VENDOR_CHECK: FAIL; invalid patch file set")
    print(f"VENDOR_CHECK: PASS ({len(expected)} Atlas modules; {len(patches)} recorded alias patch; exact license and pins)")


if __name__ == "__main__":
    main()
