# Validation

The verified source snapshot uses Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The local verification on 13 December 2026 recorded:

- A warning-free build of all 284 production Lean files, including 17 vendored Atlas modules.
- 22 matches to the approved, elaborated statement types.
- Kernel replay of all 283 declaration-bearing modules; the root file is imports only.
- A passing axiom audit over 1,379 declarations. The allowed axioms were `propext`, `Classical.choice`, and `Quot.sound`.

This release copies all 284 checked Lean files byte-for-byte. [`LEAN_SOURCES.sha256`](LEAN_SOURCES.sha256) records their SHA-256 checksums. The public statement manifest keeps the approved ABI and frozen source hashes. The release does not redistribute private development graphs or approval conversations. Its [check script](../scripts/check.sh) retains the vendor, production-source, frozen-anchor, module, strict-build, exact-type, kernel and axiom checks. The build numbers above describe the verified source snapshot, not a new build triggered by publishing this copy.
