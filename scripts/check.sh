#!/usr/bin/env bash
# Run on a reviewed checkout. Downloading the Mathlib cache is optional.
# Keep this checkout and its dependencies quiescent for the replay and axiom scan.
set -euo pipefail

project_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$project_root"
skills_root=tools/LeanAutoformalizationSkills/skills

if [[ ! -f "$skills_root/lean-orchestrator/scripts/axiom_check.py" ]]; then
  echo "Initialize the pinned skills: python3 scripts/bootstrap_skills.py" >&2
  exit 1
fi

python3 scripts/bootstrap_skills.py --check
python3 scripts/check_vendor.py
python3 scripts/check_source.py
python3 "$skills_root/lean-orchestrator/scripts/check_frozen_anchors.py" \
  --root . --manifest docs/FROZEN_ANCHORS.json
# Private development dependency-graph notes are not part of this release.
python3 "$skills_root/lean-project-architecture/scripts/check_lean_modules.py" --root .

modules=()
while IFS= read -r -d '' source_path; do
  module_name=${source_path%.lean}
  module_name=${module_name#vendor/atlas/}
  modules+=("${module_name//\//.}")
done < <(git ls-files -z -- SpaceTimeHWI.lean 'SpaceTimeHWI/*.lean' 'vendor/atlas/MathlibExt/*.lean')
if (( ${#modules[@]} == 0 )); then
  echo "No tracked production modules; stage the project files before checking." >&2
  exit 1
fi

lake --wfail build "${modules[@]}"
python3 scripts/check_anchor_abis.py
# leanchecker treats names as prefixes and replays matching modules concurrently.
# Replay each helper separately: the pinned binary crashed on the combined prefix
# in this environment. check_source.py enforces that the skipped root has no code.
replay_count=0
for module_name in "${modules[@]}"; do
  if [[ "$module_name" != SpaceTimeHWI ]]; then
    LEAN_NUM_THREADS=1 lake env leanchecker -v "$module_name"
    ((replay_count += 1))
  fi
done
echo "KERNEL_REPLAY: PASS ($replay_count declaration-bearing modules; root is import-only)"

# This is a reviewed project-tree check, not a sandbox for untrusted build code.
# The upstream scanner allows only propext, Classical.choice, and Quot.sound.
python3 "$skills_root/lean-orchestrator/scripts/axiom_check.py" \
  --production-root-is-trusted-base --root . "${modules[@]}"
