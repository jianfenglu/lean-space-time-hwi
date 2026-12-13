/-
Signed observables in the entropy variational inequality.
-/
module

public import SpaceTimeHWI.Probability.EntropyMoment
import Mathlib.Tactic.Linarith

/-!
# Signed entropy-to-moment estimates

For a signed observable, an exponential moment controls the positive part.
Its negative part must also be integrable under the input law. This file
proves full integrability before using the sharp variational bound.

The intended application in Lemma A.6 is `U(x) - ‖x‖²`. Semiconvexity and
the second moment must supply its negative-part integrability; those source
steps are not asserted by the generic estimates below.
-/

public section

open MeasureTheory InformationTheory Filter
open scoped ENNReal

namespace SpaceTimeHWI.Probability

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {g φ : α → ℝ}

/-- Finite entropy and a finite exponential moment control the positive part
of a signed observable once its negative part is integrable. -/
theorem integrable_mul_signed_of_klDiv_ne_top_of_integrable_exp
    (hg : AEMeasurable g μ) (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_mass : ∫ x, g x ∂μ = 1)
    (h_finite : klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) μ ≠ ∞)
    (hφ : AEMeasurable φ μ)
    (h_negative : Integrable (fun x ↦ g x * max (-φ x) 0) μ)
    (h_exp : Integrable (fun x ↦ Real.exp (φ x)) μ) :
    Integrable (fun x ↦ g x * φ x) μ := by
  have h_entropy :=
    (klDiv_withDensity_ofReal_ne_top_iff_integrable hg hg_nonneg hg_mass).mp h_finite
  have h_density := integrable_of_integral_eq_one hg_mass
  have h_positive : Integrable (fun x ↦ g x * max (φ x) 0) μ := by
    refine (((h_entropy.sub h_density).add h_exp).add h_negative).mono_nonneg
      (hg.mul (hφ.max aemeasurable_const)).aestronglyMeasurable ?_ ?_
    · filter_upwards [hg_nonneg] with x h_g
      exact mul_nonneg h_g (le_max_right _ _)
    · filter_upwards [hg_nonneg] with x h_g
      have h_bound := mul_le_mul_log_sub_add_exp (b := φ x) h_g
      have h_parts := congrArg (g x * ·) (max_zero_sub_max_neg_zero_eq_self (φ x))
      rw [mul_sub] at h_parts
      change g x * max (φ x) 0 ≤
        (g x * Real.log (g x) - g x + Real.exp (φ x)) + g x * max (-φ x) 0
      linarith only [h_bound, h_parts]
  refine (h_positive.sub h_negative).congr ?_
  exact Eventually.of_forall (fun x ↦ by
    change g x * max (φ x) 0 - g x * max (-φ x) 0 = g x * φ x
    rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self])

/-- The signed observable is integrable under the actual density law; its
positive part is not assumed integrable. -/
theorem integrable_signed_withDensity_of_klDiv_ne_top_of_integrable_exp
    (hg : AEMeasurable g μ) (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_mass : ∫ x, g x ∂μ = 1)
    (h_finite : klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) μ ≠ ∞)
    (hφ : AEMeasurable φ μ)
    (h_negative : Integrable (fun x ↦ max (-φ x) 0)
      (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))))
    (h_exp : Integrable (fun x ↦ Real.exp (φ x)) μ) :
    Integrable φ (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
  have h_neg : Integrable (fun x ↦ g x * max (-φ x) 0) μ := by
    have h := (integrable_withDensity_iff_integrable_smul₀' hg.ennreal_ofReal
      (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top)).mp h_negative
    refine h.congr ?_
    filter_upwards [hg_nonneg] with x hx
    simp only [ENNReal.toReal_ofReal hx, smul_eq_mul]
  rw [integrable_withDensity_iff_integrable_smul₀' hg.ennreal_ofReal
    (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (integrable_mul_signed_of_klDiv_ne_top_of_integrable_exp hg hg_nonneg hg_mass
    h_finite hφ h_neg h_exp).congr ?_
  filter_upwards [hg_nonneg] with x hx
  simp only [ENNReal.toReal_ofReal hx, smul_eq_mul]

/-- The sharp entropy variational bound for a signed observable. Full
integrability is a conclusion derived before this real integral is used. -/
theorem integral_signed_withDensity_le_toReal_klDiv_add_log_integral_exp
    (hg : AEMeasurable g μ) (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_mass : ∫ x, g x ∂μ = 1)
    (h_finite : klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) μ ≠ ∞)
    (hφ : AEMeasurable φ μ)
    (h_negative : Integrable (fun x ↦ max (-φ x) 0)
      (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))))
    (h_exp : Integrable (fun x ↦ Real.exp (φ x)) μ) :
    ∫ x, φ x ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) ≤
      (klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) μ).toReal +
        Real.log (∫ x, Real.exp (φ x) ∂μ) := by
  let ν := μ.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_withDensity_ofReal hg_nonneg hg_mass
  have h_moment : Integrable φ ν :=
    integrable_signed_withDensity_of_klDiv_ne_top_of_integrable_exp hg hg_nonneg hg_mass
      h_finite hφ h_negative h_exp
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

end SpaceTimeHWI.Probability

end
