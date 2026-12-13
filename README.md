# Space-time HWI in Lean

A Lean formalization of Bowen Li and Jianfeng Lu, [*Space-Time HWI Inequalities and the Wasserstein Current for Kinetic Equations*](https://arxiv.org/abs/2611.04831v2), pinned to **arXiv v2 (6 December 2026)**.

**All 22 numbered statements in v2 are formalized.** Their author-approved statements are imported by [`SpaceTimeHWI.lean`](SpaceTimeHWI.lean). See the [statement index](docs/STATEMENTS.md) for the exact declarations and TeX line references.

| Paper result | Lean declaration (namespace `SpaceTimeHWI.Paper`) |
| --- | --- |
| Theorem 1.1: Space-time HWI | `space_time_hwi` |
| Theorem 1.2: Kinetic EVI | `kinetic_evi` |
| Theorem 5.2: Boundary-free space-time LSI | `space_time_lsi_boundary_free` |
| Corollary 6.3: Langevin entropy decay | `langevin_entropy_decay` |

## Build and verify

Install [elan](https://github.com/leanprover/elan), clone this repository, and run from its root:

```bash
lake exe cache get   # optional
lake build
```

Lean is pinned to **v4.36.0**. Mathlib and other dependencies are pinned in [`lake-manifest.json`](lake-manifest.json). To verify the copied source bytes and run the full Lean proof checks locally:

```bash
sha256sum -c docs/LEAN_SOURCES.sha256
python3 scripts/bootstrap_skills.py
bash scripts/check.sh
```

The [validation summary](docs/STATUS.md) describes the verified source snapshot and the checks readers can reproduce. The release contains the Lean sources, not the manuscript or the development history. For the exact paper revision, use the [v2 PDF](https://arxiv.org/pdf/2611.04831v2) or [v2 source archive](https://arxiv.org/src/2611.04831v2).

## License and credits

The project is released under the [Apache License 2.0](LICENSE). The 17 vendored [Atlas modules](vendor/atlas/README.md) keep their [upstream license](vendor/atlas/LICENSE) and documented attribution. Verification uses Scott Armstrong’s [LeanAutoformalizationSkills](https://github.com/scottnarmstrong/LeanAutoformalizationSkills) at `ad66167fc8997111c3e227a50bdbca622ce69d20`, under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
