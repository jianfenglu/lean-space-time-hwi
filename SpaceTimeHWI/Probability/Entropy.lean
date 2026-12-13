/-
Density representations of relative entropy for the space-time HWI project.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Relative entropy and probability densities

These ordinary measure-theoretic lemmas connect Mathlib's extended-valued
`InformationTheory.klDiv` with the density formula in the setting section of
Li--Lu, arXiv:2611.04831v2. They do not assert a kinetic or transport theorem.

The measure with density `g` is the actual `Measure.withDensity` construction.
Nonnegativity is required almost everywhere. Normalization implies integrability
of `g`; it is not an additional assumption. The nonnegative `klFun` formula
retains infinite entropy, and every conversion of entropy to a real integral
below carries a finite-KL premise. No separate real-valued entropy is defined.
-/

public section

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal

namespace SpaceTimeHWI.Probability

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}

/-- A nonnegative normalized density defines a probability measure. -/
theorem isProbabilityMeasure_withDensity_ofReal
    (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x) (hg_mass : ∫ x, g x ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hg_mass) hg_nonneg,
    hg_mass, ENNReal.ofReal_one]

/-- The real Radon--Nikodym derivative recovers a real density almost everywhere. -/
theorem toReal_rnDeriv_withDensity_ofReal [SigmaFinite μ]
    (hg : AEMeasurable g μ) (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x) :
    (fun x ↦ ((μ.withDensity (fun y ↦ ENNReal.ofReal (g y))).rnDeriv μ x).toReal)
      =ᵐ[μ] g := by
  filter_upwards [Measure.rnDeriv_withDensity₀ μ hg.ennreal_ofReal, hg_nonneg]
    with x hx h_nonneg
  rw [hx, ENNReal.toReal_ofReal h_nonneg]

variable [IsProbabilityMeasure μ]

/-- A nonnegative-integrand representation that remains valid at infinite entropy. -/
theorem klDiv_withDensity_ofReal_eq_lintegral_klFun
    (hg : AEMeasurable g μ) (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_mass : ∫ x, g x ∂μ = 1) :
    klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) μ =
      ∫⁻ x, ENNReal.ofReal (klFun (g x)) ∂μ := by
  let := isProbabilityMeasure_withDensity_ofReal hg_nonneg hg_mass
  rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous μ _)]
  apply lintegral_congr_ae
  filter_upwards [toReal_rnDeriv_withDensity_ofReal hg hg_nonneg] with x hx
  rw [hx]

/-- Finite entropy is equivalent to integrability of the density entropy integrand. -/
theorem klDiv_withDensity_ofReal_ne_top_iff_integrable
    (hg : AEMeasurable g μ) (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_mass : ∫ x, g x ∂μ = 1) :
    klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) μ ≠ ∞ ↔
      Integrable (fun x ↦ g x * Real.log (g x)) μ := by
  let := isProbabilityMeasure_withDensity_ofReal hg_nonneg hg_mass
  have h_ac := withDensity_absolutelyContinuous μ (fun x ↦ ENNReal.ofReal (g x))
  rw [klDiv_ne_top_iff, and_iff_right h_ac]
  refine (integrable_rnDeriv_mul_log_iff h_ac).symm.trans (integrable_congr ?_)
  filter_upwards [toReal_rnDeriv_withDensity_ofReal hg hg_nonneg] with x hx
  rw [hx]

/-- Nonintegrability of `g log g` is recorded as infinite entropy, never as zero. -/
theorem klDiv_withDensity_ofReal_eq_top_iff_not_integrable
    (hg : AEMeasurable g μ) (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_mass : ∫ x, g x ∂μ = 1) :
    klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) μ = ∞ ↔
      ¬ Integrable (fun x ↦ g x * Real.log (g x)) μ := by
  simpa only [ne_eq, not_not] using
    not_congr (klDiv_withDensity_ofReal_ne_top_iff_integrable hg hg_nonneg hg_mass)

/-- The paper's real density integral, with finiteness proved before `toReal` is used. -/
theorem toReal_klDiv_withDensity_ofReal
    (hg : AEMeasurable g μ) (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_mass : ∫ x, g x ∂μ = 1)
    (h_finite : klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) μ ≠ ∞) :
    (klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) μ).toReal =
      ∫ x, g x * Real.log (g x) ∂μ := by
  let := isProbabilityMeasure_withDensity_ofReal hg_nonneg hg_mass
  have h_ac := withDensity_absolutelyContinuous μ (fun x ↦ ENNReal.ofReal (g x))
  have h_llr := (klDiv_ne_top_iff.mp h_finite).2
  calc
    (klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) μ).toReal =
        ∫ x, llr (μ.withDensity (fun y ↦ ENNReal.ofReal (g y))) μ x
          ∂(μ.withDensity (fun y ↦ ENNReal.ofReal (g y))) := by
      simpa only [probReal_univ, add_sub_cancel_right] using toReal_klDiv h_ac h_llr
    _ = ∫ x, ((μ.withDensity (fun y ↦ ENNReal.ofReal (g y))).rnDeriv μ x).toReal *
        Real.log ((μ.withDensity (fun y ↦ ENNReal.ofReal (g y))).rnDeriv μ x).toReal ∂μ :=
      (integral_rnDeriv_mul_log h_ac).symm
    _ = ∫ x, g x * Real.log (g x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [toReal_rnDeriv_withDensity_ofReal hg hg_nonneg] with x hx
      rw [hx]

/-- The finite density integral represents the original extended-valued KL divergence. -/
theorem klDiv_withDensity_ofReal_eq_ofReal_integral_mul_log
    (hg : AEMeasurable g μ) (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_mass : ∫ x, g x ∂μ = 1)
    (h_finite : klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) μ ≠ ∞) :
    klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) μ =
      ENNReal.ofReal (∫ x, g x * Real.log (g x) ∂μ) := by
  rw [← toReal_klDiv_withDensity_ofReal hg hg_nonneg hg_mass h_finite]
  exact (ENNReal.ofReal_toReal h_finite).symm

/-- Gibbs' inequality for the actual finite density integral. -/
theorem integral_mul_log_nonneg_of_klDiv_ne_top
    (hg : AEMeasurable g μ) (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_mass : ∫ x, g x ∂μ = 1)
    (h_finite : klDiv (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) μ ≠ ∞) :
    0 ≤ ∫ x, g x * Real.log (g x) ∂μ := by
  rw [← toReal_klDiv_withDensity_ofReal hg hg_nonneg hg_mass h_finite]
  exact ENNReal.toReal_nonneg

end SpaceTimeHWI.Probability

end
