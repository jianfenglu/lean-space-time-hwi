/-
Li--Lu, arXiv:2611.04831v2, Lemma A.2.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import SpaceTimeHWI.Analysis.WeightedActionConvergence

public section

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace SpaceTimeHWI.Paper

/-- Lemma A.2: strong convergence of the actual normalized weighted fields. -/
theorem weighted_fields_convergence {d m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {r : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {s : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {B₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hr : ∀ n, Integrable (r n) (volume.restrict Ω))
    (hs : Integrable s (volume.restrict Ω))
    (hrn : ∀ n, ∀ᵐ x ∂volume.restrict Ω, 0 ≤ r n x)
    (hsn : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ s x)
    (hB : ∀ n, LocallyIntegrableOn (B n) Ω volume)
    (hB₀ : LocallyIntegrableOn B₀ Ω volume)
    (hrconv : Tendsto (fun n => (hr n).toL1 (r n)) atTop (𝓝 (hs.toL1 s)))
    (hdist : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      Tendsto (fun n => ∫ x in Ω, φ x • B n x) atTop (𝓝 (∫ x in Ω, φ x • B₀ x)))
    (hzero : ∀ n, ∀ᵐ x ∂volume.restrict Ω, r n x = 0 → B n x = 0)
    (hzero₀ : ∀ᵐ x ∂volume.restrict Ω, s x = 0 → B₀ x = 0)
    (henergy : Tendsto
      (fun n => ∫⁻ x in Ω,
        (‖B n x‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (r n x)) atTop
      (𝓝 (∫⁻ x in Ω, (‖B₀ x‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (s x))))
    (hfinite : (∫⁻ x in Ω,
      (‖B₀ x‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (s x)) < ⊤) :
    Tendsto
      (fun n => eLpNorm
        (fun x => (Real.sqrt (r n x))⁻¹ • B n x - (Real.sqrt (s x))⁻¹ • B₀ x)
        2 (volume.restrict Ω)) atTop (𝓝 0) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpaceTimeHWI.Analysis.weighted_fields_convergence hΩ hr hs hrn hsn hB hB₀ hrconv hdist hzero hzero₀ henergy hfinite
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpaceTimeHWI.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
