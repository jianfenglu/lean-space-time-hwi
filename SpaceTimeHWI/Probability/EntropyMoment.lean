/-
Moment transfer from finite relative entropy for the space-time HWI project.
-/
module

public import SpaceTimeHWI.Probability.Entropy
import Mathlib.Tactic.Linarith

/-!
# Exponential moments and finite relative entropy

These ordinary measure-theoretic lemmas prove that a nonnegative observable has
a finite moment under a normalized density of finite KL divergence whenever its
exponential is integrable under the reference probability measure.

The integrability conclusion is proved from the scalar entropy inequality before
the moment integral is used. The sharp logarithmic bound then follows from
Mathlib's exponential tilt and log-likelihood-ratio identities. Every use of the
real value of KL retains an explicit finite-KL hypothesis.

This is a generic entropy-to-moment estimate. It does not establish the spatial
Talagrand inequality or the exact second-moment estimate (2.12) of
Li--Lu, arXiv:2611.04831v2.
-/

public section

open MeasureTheory InformationTheory Filter
open scoped ENNReal

namespace SpaceTimeHWI.Probability

/-- The scalar entropy inequality, including a zero density. -/
theorem mul_le_mul_log_sub_add_exp {a b : ℝ} (ha : 0 ≤ a) :
    a * b ≤ a * Real.log a - a + Real.exp b := by
  rcases eq_or_lt_of_le ha with h_zero | h_pos
  · subst a
    simpa only [zero_mul, sub_zero, zero_add] using Real.exp_nonneg b
  · have h_bound := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (b - Real.log a)) ha
    rw [Real.exp_sub, Real.exp_log h_pos, mul_div_cancel₀ _ h_pos.ne'] at h_bound
    nlinarith only [h_bound]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {g φ : α → ℝ}

/-- Finite entropy and an exponential moment imply integrability of the weighted
nonnegative observable; its integrability is not assumed. -/
theorem integrable_mul_of_klDiv_ne_top_of_integrable_exp
    (hg : AEMeasurable g μ) (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_mass : ∫ x, g x ∂μ = 1)
    (h_finite : klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) μ ≠ ∞)
    (hφ : AEMeasurable φ μ) (hφ_nonneg : ∀ᵐ x ∂μ, 0 ≤ φ x)
    (h_exp : Integrable (fun x ↦ Real.exp (φ x)) μ) :
    Integrable (fun x ↦ g x * φ x) μ := by
  have h_entropy :=
    (klDiv_withDensity_ofReal_ne_top_iff_integrable hg hg_nonneg hg_mass).mp h_finite
  have h_density := integrable_of_integral_eq_one hg_mass
  refine ((h_entropy.sub h_density).add h_exp).mono_nonneg
    (hg.mul hφ).aestronglyMeasurable ?_ ?_
  · filter_upwards [hg_nonneg, hφ_nonneg] with x h_g h_φ
    exact mul_nonneg h_g h_φ
  · filter_upwards [hg_nonneg] with x h_g
    exact mul_le_mul_log_sub_add_exp h_g

/-- The moment is finite under the actual probability measure with density `g`. -/
theorem integrable_withDensity_of_klDiv_ne_top_of_integrable_exp
    (hg : AEMeasurable g μ) (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_mass : ∫ x, g x ∂μ = 1)
    (h_finite : klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) μ ≠ ∞)
    (hφ : AEMeasurable φ μ) (hφ_nonneg : ∀ᵐ x ∂μ, 0 ≤ φ x)
    (h_exp : Integrable (fun x ↦ Real.exp (φ x)) μ) :
    Integrable φ (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
  rw [integrable_withDensity_iff_integrable_smul₀' hg.ennreal_ofReal
    (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (integrable_mul_of_klDiv_ne_top_of_integrable_exp hg hg_nonneg hg_mass
    h_finite hφ hφ_nonneg h_exp).congr ?_
  filter_upwards [hg_nonneg] with x h_g
  simp only [ENNReal.toReal_ofReal h_g, smul_eq_mul]

/-- The sharp logarithmic moment bound under the actual density measure.
Integrability of the observable follows from the hypotheses above. -/
theorem integral_withDensity_le_toReal_klDiv_add_log_integral_exp
    (hg : AEMeasurable g μ) (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_mass : ∫ x, g x ∂μ = 1)
    (h_finite : klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) μ ≠ ∞)
    (hφ : AEMeasurable φ μ) (hφ_nonneg : ∀ᵐ x ∂μ, 0 ≤ φ x)
    (h_exp : Integrable (fun x ↦ Real.exp (φ x)) μ) :
    ∫ x, φ x ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) ≤
      (klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) μ).toReal +
        Real.log (∫ x, Real.exp (φ x) ∂μ) := by
  let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_withDensity_ofReal hg_nonneg hg_mass
  have h_moment : Integrable φ ν :=
    integrable_withDensity_of_klDiv_ne_top_of_integrable_exp hg hg_nonneg hg_mass
      h_finite hφ hφ_nonneg h_exp
  obtain ⟨h_ac, h_llr⟩ := klDiv_ne_top_iff.mp h_finite
  have : IsProbabilityMeasure (μ.tilted φ) := isProbabilityMeasure_tilted h_exp
  have h_ac_tilt := h_ac.trans (absolutelyContinuous_tilted h_exp)
  have h_llr_tilt := integrable_llr_tilted_right h_ac h_moment h_llr h_exp
  have h_nonneg : 0 ≤ ∫ x, llr ν (μ.tilted φ) x ∂ν := by
    simpa only [probReal_univ, add_sub_cancel_right] using
      integral_llr_add_sub_measure_univ_nonneg h_ac_tilt h_llr_tilt
  have h_tilt := integral_llr_tilted_right h_ac h_moment h_exp h_llr
  have h_entropy : (klDiv ν μ).toReal = ∫ x, llr ν μ x ∂ν := by
    simpa only [probReal_univ, add_sub_cancel_right] using toReal_klDiv h_ac h_llr
  change ∫ x, φ x ∂ν ≤ (klDiv ν μ).toReal + Real.log (∫ x, Real.exp (φ x) ∂μ)
  rw [h_entropy]
  linarith only [h_tilt, h_nonneg]

/-- The same sharp moment bound in the real density integral convention. -/
theorem integral_mul_le_toReal_klDiv_add_log_integral_exp
    (hg : AEMeasurable g μ) (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_mass : ∫ x, g x ∂μ = 1)
    (h_finite : klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) μ ≠ ∞)
    (hφ : AEMeasurable φ μ) (hφ_nonneg : ∀ᵐ x ∂μ, 0 ≤ φ x)
    (h_exp : Integrable (fun x ↦ Real.exp (φ x)) μ) :
    ∫ x, g x * φ x ∂μ ≤
      (klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) μ).toReal +
        Real.log (∫ x, Real.exp (φ x) ∂μ) := by
  have h_change : ∫ x, φ x ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) =
      ∫ x, g x * φ x ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hg.ennreal_ofReal
      (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hg_nonneg] with x h_g
    simp only [ENNReal.toReal_ofReal h_g, smul_eq_mul]
  rw [← h_change]
  exact integral_withDensity_le_toReal_klDiv_add_log_integral_exp hg hg_nonneg hg_mass
    h_finite hφ hφ_nonneg h_exp

end SpaceTimeHWI.Probability

end
