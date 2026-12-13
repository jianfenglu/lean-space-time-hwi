/-
Actual compact spacetime tests for the Galilean convolution kernels.
-/
module

public import SpaceTimeHWI.Analysis.GalileanApproximation
public import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Abel

/-!
# Compact tests for actual moving Galilean kernels

A single smooth compact time cutoff gives literal compact spacetime tests
for every observation point. Their input supports lie in one proved compact
set when the observations range over a compact phase region. The set is an
explicit continuous image of the observation set and the two kernel supports.

A cutoff equal to one near a prescribed closed interval makes these actual
tests agree with the raw moving kernel on neighborhoods of every time in
the interval, including both endpoints. This establishes support and test
admissibility for the source smoothing argument; it assumes no regularity
of the density or current and no global force bound.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped ContDiff Distributions Topology

namespace SpaceTimeHWI.Analysis

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- One fixed smooth compact time cutoff gives an actual family of compact
smooth spacetime tests with the displayed literal joint formula. -/
theorem exists_galilean_kernel_test_family
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    {k : P → ℝ} (hk : ContDiff ℝ ∞ k) (hck : HasCompactSupport k) :
    ∃ Φ : P → 𝓓((⊤ : Opens Z), ℝ), ∀ z q,
      Φ z q = χ q.1 * k (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2) := by
  let A (z : P) (q : Z) : P :=
    (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2)
  let B (z : P) (q : Z) : Z :=
    (q.1, (z.1 - q.2.1 - q.1 • q.2.2, z.2 - q.2.2))
  have hA (z : P) : ContDiff ℝ ∞ (A z) :=
    ((contDiff_const.sub contDiff_snd.fst).sub
      (contDiff_fst.smul (contDiff_const.sub contDiff_snd.snd))).prodMk
      (contDiff_const.sub contDiff_snd.snd)
  have hB (z : P) : Continuous (B z) :=
    continuous_fst.prodMk
      (((continuous_const.sub continuous_snd.fst).sub
        (continuous_fst.smul continuous_snd.snd)).prodMk
        (continuous_const.sub continuous_snd.snd))
  have hBA (z : P) (q : Z) : B z (q.1, A z q) = q := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · dsimp [B, A]
        abel
      · dsimp [B, A]
        abel
  have hcompact (z : P) :
      HasCompactSupport (fun q : Z => χ q.1 * k (A z q)) := by
    apply HasCompactSupport.of_support_subset_isCompact ((hcχ.prod hck).image (hB z))
    intro q hq
    have hχq : χ q.1 ≠ 0 := fun heq => hq (by simp [heq])
    have hkq : k (A z q) ≠ 0 := fun heq => hq (by simp [heq])
    exact ⟨(q.1, A z q),
      ⟨subset_tsupport χ hχq, subset_tsupport k hkq⟩, hBA z q⟩
  let Φ (z : P) : 𝓓((⊤ : Opens Z), ℝ) :=
    ⟨fun q => χ q.1 * k (A z q),
      (hχ.comp contDiff_fst).mul (hk.comp (hA z)), hcompact z, subset_univ _⟩
  exact ⟨Φ, fun _ _ => rfl⟩

/-- On a compact observation region, the literal common-cutoff kernels all
have support in one actual compact input region. No force growth premise is
involved; the region is an explicit continuous image of compact sets. -/
theorem exists_compact_galilean_kernel_input_support
    {χ : ℝ → ℝ} (hcχ : HasCompactSupport χ)
    {k : P → ℝ} (hck : HasCompactSupport k) {Q : Set P} (hQ : IsCompact Q) :
    ∃ L : Set Z, IsCompact L ∧ ∀ z ∈ Q,
      tsupport (fun q : Z => χ q.1 *
        k (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2)) ⊆ L := by
  let B (p : P × Z) : Z :=
    (p.2.1, (p.1.1 - p.2.2.1 - p.2.1 • p.2.2.2, p.1.2 - p.2.2.2))
  have hB : Continuous B :=
    continuous_snd.fst.prodMk
      (((continuous_fst.fst.sub continuous_snd.snd.fst).sub
        (continuous_snd.fst.smul continuous_snd.snd.snd)).prodMk
        (continuous_fst.snd.sub continuous_snd.snd.snd))
  let L := B '' (Q ×ˢ (tsupport χ ×ˢ tsupport k))
  have hL : IsCompact L := (hQ.prod (hcχ.prod hck)).image hB
  refine ⟨L, hL, ?_⟩
  intro z hz
  apply closure_minimal _ hL.isClosed
  intro q hq
  let y : P := (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2)
  have hχq : χ q.1 ≠ 0 := fun heq => hq (by simp [heq])
  have hkq : k y ≠ 0 := fun heq => hq (by
    change χ q.1 * k y = 0
    rw [heq, mul_zero])
  refine ⟨(z, (q.1, y)), ⟨hz, subset_tsupport χ hχq, subset_tsupport k hkq⟩, ?_⟩
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · dsimp [B, y]
      abel
    · dsimp [B, y]
      abel

/-- A compact smooth spacetime test agrees locally with the literal moving
Galilean kernel at every point of the prescribed closed time interval. The
neighborhood agreement also identifies all classical derivatives there. -/
theorem exists_testFunction_galilean_kernel_near_interval
    {k : P → ℝ} (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (a b : ℝ) (z : P) :
    ∃ Φ : 𝓓((⊤ : Opens Z), ℝ), ∀ t ∈ Icc a b, ∀ w : P,
      (Φ : Z → ℝ) =ᶠ[𝓝 (t, w)]
        (fun q : Z => k (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2)) := by
  obtain ⟨R, hR, hIR⟩ :=
    (isCompact_Icc : IsCompact (Icc a b)).isBounded.subset_ball_lt 0 (0 : ℝ)
  let χ : ContDiffBump (0 : ℝ) :=
    { rIn := R
      rOut := R + 1
      rIn_pos := hR
      rIn_lt_rOut := lt_add_one R }
  obtain ⟨Φ, hΦ⟩ := exists_galilean_kernel_test_family χ.contDiff χ.hasCompactSupport hk hkc
  refine ⟨Φ z, ?_⟩
  intro t ht w
  have hχt : (χ : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => 1 :=
    χ.eventuallyEq_one_of_mem_ball (hIR ht)
  have hχtw : (fun q : Z => χ q.1) =ᶠ[𝓝 (t, w)] fun _ => 1 :=
    hχt.comp_tendsto continuous_fst.continuousAt
  filter_upwards [hχtw] with q hq
  rw [hΦ, hq, one_mul]

/-- The same actual compact test exists for the paper's literal positive-scale
phase kernel, including every time at the two endpoints. -/
theorem exists_testFunction_scaled_galilean_kernel_near_interval
    {θ : P → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    {ε : ℝ} (hε : 0 < ε) (a b : ℝ) (z : P) :
    ∃ Φ : 𝓓((⊤ : Opens Z), ℝ), ∀ t ∈ Icc a b, ∀ w : P,
      (Φ : Z → ℝ) =ᶠ[𝓝 (t, w)]
        (fun q : Z => (ε ^ (2 * d))⁻¹ *
          θ (ε⁻¹ • (z.1 - q.2.1 - q.1 • (z.2 - q.2.2), z.2 - q.2.2))) := by
  have hk : ContDiff ℝ ∞ (scaledPhaseKernel θ ε) :=
    contDiff_const.mul (hθ.comp (contDiff_id.const_smul ε⁻¹))
  have hkc : HasCompactSupport (scaledPhaseKernel θ ε) :=
    (hc.comp_smul (inv_ne_zero hε.ne')).mul_left
  simpa only [scaledPhaseKernel] using
    exists_testFunction_galilean_kernel_near_interval hk hkc a b z

end SpaceTimeHWI.Analysis

end
