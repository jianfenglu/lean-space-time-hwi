/-
Smooth normalized time cutoffs and their scaling laws.
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Time rescaling

These ordinary analytic lemmas supply the normalized smooth cutoff in (5.8)
and the scaling powers in (5.9) of Li--Lu, arXiv:2611.04831v2. Integrals here
are over the real line; the support lemmas justify restricting them to the
time interval. No controlled-path estimate is assumed or proved here.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace SpaceTimeHWI.Analysis

/-- The rescaling used for a normalized cutoff on a time interval of length `L`.
All analytic scaling results below require a positive interval length.
-/
@[expose] noncomputable def timeRescale (L : ℝ) (χ : ℝ → ℝ) (t : ℝ) : ℝ :=
  L⁻¹ * χ (t / L)

/-- A genuine nonnegative smooth cutoff with integral one and support strictly
inside the unit interval. -/
theorem exists_normalized_time_cutoff :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Set.Ioo 0 1 ∧ (∀ t, 0 ≤ χ t) ∧ Integrable χ ∧
      (∫ t, χ t) = 1 := by
  let b : ContDiffBump (1 / 2 : ℝ) :=
    { rIn := 1 / 8
      rOut := 1 / 4
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, ?_,
    b.nonneg_normed, b.integrable_normed, b.integral_normed⟩
  rw [b.tsupport_normed_eq]
  intro t ht
  have hdist : |t - 1 / 2| ≤ 1 / 4 := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, b] using ht
  have hb := abs_le.mp hdist
  constructor <;> linarith only [hb.1, hb.2]

/-- Smoothness is preserved by rescaling. -/
theorem contDiff_timeRescale {χ : ℝ → ℝ} {n : ℕ∞}
    (hχ : ContDiff ℝ n χ) (L : ℝ) : ContDiff ℝ n (timeRescale L χ) := by
  exact contDiff_const.mul (hχ.comp (contDiff_id.div_const L))

/-- Nonnegativity is preserved on positive time intervals. -/
theorem timeRescale_nonneg {χ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hχ : ∀ t, 0 ≤ χ t) (t : ℝ) : 0 ≤ timeRescale L χ t :=
  mul_nonneg (inv_nonneg.mpr hL.le) (hχ _)

/-- The closed support of a rescaled cutoff lies inside the rescaled interval. -/
theorem tsupport_timeRescale_subset {χ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hχ : tsupport χ ⊆ Set.Ioo 0 1) :
    tsupport (timeRescale L χ) ⊆ Set.Ioo 0 L := by
  intro t ht
  have hc : t ∈ tsupport (fun s => χ (s / L)) :=
    tsupport_mul_subset_right ht
  have hm : t / L ∈ tsupport χ :=
    tsupport_comp_subset_preimage χ (continuous_id.div_const L) hc
  have hi := hχ hm
  exact ⟨(div_pos_iff_of_pos_right hL).mp hi.1,
    (div_lt_one hL).mp hi.2⟩

/-- Compact support is preserved by nonzero time rescaling. -/
theorem hasCompactSupport_timeRescale {χ : ℝ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hχ : HasCompactSupport χ) : HasCompactSupport (timeRescale L χ) := by
  have hc : HasCompactSupport (fun t => χ (t / L)) := by
    simpa only [Function.comp_def, Homeomorph.mulRight₀_symm_apply, div_eq_mul_inv] using
      hχ.comp_isClosedEmbedding (Homeomorph.mulRight₀ L hL).symm.isClosedEmbedding
  exact hc.mul_left

/-- Integrability is preserved by nonzero time rescaling. -/
theorem integrable_timeRescale {χ : ℝ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (hχ : Integrable χ) : Integrable (timeRescale L χ) :=
  (hχ.comp_div hL).const_mul L⁻¹

/-- Normalized rescaling leaves the total integral unchanged. -/
theorem integral_timeRescale (χ : ℝ → ℝ) {L : ℝ} (hL : 0 < L) :
    (∫ t, timeRescale L χ t) = ∫ t, χ t := by
  unfold timeRescale
  rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos hL,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]

/-- The squared cutoff has the inverse-length scaling of (5.9). -/
theorem integral_sq_timeRescale (χ : ℝ → ℝ) {L : ℝ} (hL : 0 < L) :
    (∫ t, (timeRescale L χ t) ^ 2) = L⁻¹ * ∫ t, (χ t) ^ 2 := by
  simp_rw [timeRescale, mul_pow]
  rw [integral_const_mul, Measure.integral_comp_div (fun t => (χ t) ^ 2),
    abs_of_pos hL, smul_eq_mul]
  field_simp

/-- The derivative gains a second inverse power of the interval length. -/
theorem deriv_timeRescale {χ : ℝ → ℝ} (L : ℝ)
    (hχ : Differentiable ℝ χ) (t : ℝ) :
    deriv (timeRescale L χ) t = (L⁻¹) ^ 2 * deriv χ (t / L) := by
  have hd := ((hχ (t / L)).hasDerivAt.comp t
    ((hasDerivAt_id t).div_const L)).const_mul L⁻¹
  calc
    deriv (timeRescale L χ) t = L⁻¹ * (deriv χ (t / L) * (1 / L)) := hd.deriv
    _ = (L⁻¹) ^ 2 * deriv χ (t / L) := by rw [one_div]; ring

/-- The squared derivative has the inverse-cubic scaling of (5.9). -/
theorem integral_sq_deriv_timeRescale {χ : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hχ : Differentiable ℝ χ) :
    (∫ t, (deriv (timeRescale L χ) t) ^ 2) = (L⁻¹) ^ 3 * ∫ t, (deriv χ t) ^ 2 := by
  simp_rw [deriv_timeRescale L hχ, mul_pow]
  rw [integral_const_mul, Measure.integral_comp_div (fun t => (deriv χ t) ^ 2),
    abs_of_pos hL, smul_eq_mul]
  field_simp

end SpaceTimeHWI.Analysis

end
