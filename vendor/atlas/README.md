# Pinned Atlas mathematics

These seventeen Lean files are copied from
[facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean),
commit `b9bdf93605d2e160502a74e19ff7c196a77133bf`.

They contain the complete local import closure of the Brenier,
Wasserstein-convergence, Otto–Villani, and multivariate-Gaussian-density/KL
modules, the localized line-Hessian chain rule, and the four-module smooth
ODE existence/dependence closure. All other imports resolve
to the project's existing pinned Mathlib. This source uses exactly the same
Lean 4.36.0 and Mathlib commit as this project; no version upgrade is involved.

The original copyright headers and the complete upstream [LICENSE](LICENSE)
are preserved. The license contains the Apache License 2.0 text and the
upstream statement concerning ML-model development intent; it is reproduced
without alteration. These files are used as mathematics dependencies for the
formalization of arXiv:2611.04831v2.

The manifest at `docs/ATLAS_IMPORT_MANIFEST.json` records exact source paths,
imports, and upstream SHA-256 hashes. Fifteen files are unchanged. The two local
compatibility edits replace the deprecated alias `enorm_eq_self` with
`eNorm_eq_self` in `Wasserstein.lean`, and
`lipschitzOnWith_of_nnnorm_hasDerivWithin_le` with
`lipschitzOnWith_of_nnNorm_hasDerivWithin_le` in `MaximalSolution.lean`.
`docs/ATLAS_LOCAL_PATCHES.json` records each exact replacement and both hashes.
`scripts/check_vendor.py` verifies each local file and reconstructs its original bytes to check the upstream
identity before the local build. The project builds and kernel-replays every included
module and includes all their declarations in the axiom scan. The unproved
HWI declarations elsewhere in Atlas are not in this import closure.

See `docs/STATUS.md` for the latest completed validation run and the distinct
status of the paper's theorems. Reusing these results does not prove the
paper's transport-stability or weak kinetic arguments. In particular, smooth
global ODE existence and dependence do not supply the rough radial
superposition theorem or identify a prescribed weak probability curve.
