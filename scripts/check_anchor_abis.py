#!/usr/bin/env python3
"""Compare the compiled frozen types with their author-approved canonical ABI.

Run only on the reviewed project tree, after the local Lake build. The pinned
skill driver loads module constants without executing project initializers.
The separate frozen-anchor guard checks every non-proof source byte.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools/LeanAutoformalizationSkills/skills/lean-orchestrator/scripts"))
import stmt_check  # noqa: E402


def canonical_type(data: dict, name: str) -> dict:
    theorem = data["theorems"].get(name)
    if theorem is None:
        raise RuntimeError(f"missing compiled declaration: {name}")
    return {key: theorem[key] for key in ("kind", "levels", "type")}


def digest(canonical: dict) -> str:
    raw = json.dumps(canonical, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
    return hashlib.sha256(raw).hexdigest()


def main() -> int:
    manifest = json.loads((ROOT / "docs/FROZEN_ANCHORS.json").read_text())
    anchors = manifest["anchors"]
    with tempfile.TemporaryDirectory() as td:
        private = Path(td)
        side, _ = stmt_check.prepare(ROOT, None, None, None, private)
        for anchor in anchors:
            if anchor["state"] != "SEALED":
                raise RuntimeError(f"unsealed anchor in production gate: {anchor['id']}")
            module = anchor["path"].removesuffix(".lean").replace("/", ".")
            modules = [module]
            names = [anchor["export"]]
            if anchor["kind"] == "theorem":
                modules.append(anchor["implementation"]["module"])
                names.append(anchor["implementation"]["export"])
            stale = side.stale(modules)
            if stale:
                raise RuntimeError(stale)
            err, data = side.dump(private, [], modules, names, side.project_dirs, True)
            if data is None:
                raise RuntimeError(err)
            approved = canonical_type(data, anchor["export"])
            if digest(approved) != anchor["abi_sha256"]:
                raise RuntimeError(f"approved elaborated type drift: {anchor['id']}")
            if anchor["kind"] == "theorem":
                provider = canonical_type(data, anchor["implementation"]["export"])
                if provider != approved:
                    raise RuntimeError(f"provider has a different type: {anchor['id']}")
            for name in names:
                unexpected = set(data["axioms"][name]) - {"propext", "Classical.choice", "Quot.sound"}
                if unexpected:
                    raise RuntimeError(f"unexpected axioms for {name}: {sorted(unexpected)}")
            print(f"ANCHOR_ABI: PASS ({anchor['id']}; {anchor['abi_sha256']})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
