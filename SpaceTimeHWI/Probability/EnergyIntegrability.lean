/-
Energy integrability from finite entropy for the actual Gibbs phase law.
-/
module

public import SpaceTimeHWI.Probability.GibbsExponential
public import SpaceTimeHWI.Probability.SignedEntropyMoment
public import SpaceTimeHWI.Analysis.PotentialIntegrability
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Tactic.Linarith

/-!
# The energy-integrability argument

The reference law is the literal spatial Gibbs measure times the standard
Gaussian velocity measure. A normalized nonnegative density defines the input
law. Its actual Euclidean phase second moment and finite KL, together with the
source's smoothness and lower Hessian bound, imply integrability of the
potential. Neither its negative part nor its exponential test moment is added
as an assumption.

These proved providers implement the argument of Li--Lu,
arXiv:2611.04831v2, Lemma A.6. A source-facing frozen declaration still requires
the separate exact-statement audit and author approval.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SpaceTimeHWI.Probability

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem integrable_coordinate_squares {ν : Measure (E × E)}
    (h2 : Integrable (fun z : E × E => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ν) :
    Integrable (fun z : E × E => ‖z.1‖ ^ 2) ν ∧
      Integrable (fun z : E × E => ‖z.2‖ ^ 2) ν := by
  constructor
  · apply h2.mono' ((continuous_fst.norm.pow 2).aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro z
    change ‖(‖z.1‖ ^ 2 : ℝ)‖ ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply h2.mono' ((continuous_snd.norm.pow 2).aestronglyMeasurable)
    apply Filter.Eventually.of_forall
    intro z
    change ‖(‖z.2‖ ^ 2 : ℝ)‖ ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- Finite entropy and the actual phase second moment imply integrability of
the potential and the source's explicit entropy upper bound. -/
theorem gibbs_potential_integrable_and_entropy_bound
    (U : E → ℝ) (h_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) U) {K : ℝ}
    (hK : ∀ x v : E, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (g : E × E → ℝ) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian E)
    let ν := μ.withDensity (fun z => ENNReal.ofReal (g z))
    AEMeasurable g μ → (∀ᵐ z ∂μ, 0 ≤ g z) → (∫ z, g z ∂μ = 1) →
    Integrable (fun z : E × E => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ν →
    klDiv ν μ ≠ ∞ →
    Integrable (fun z : E × E => U z.1) ν ∧
      (∫ z, U z.1 ∂ν) ≤ (klDiv ν μ).toReal + (∫ z, ‖z.1‖ ^ 2 ∂ν) +
        Real.log ((∫ x, Real.exp (-U x))⁻¹ * (∫ x : E, Real.exp (-‖x‖ ^ 2))) := by
  dsimp only
  intro hg hg_nonneg hg_mass h2 hKL
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian E)
  let ν := μ.withDensity (fun z => ENNReal.ofReal (g z))
  let φ := fun z : E × E => U z.1 - ‖z.1‖ ^ 2
  have : IsProbabilityMeasure μ := inferInstance
  have : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_ofReal hg_nonneg hg_mass
  have hU2 : ContDiff ℝ 2 U := h_smooth.of_le (by simp)
  have hx2 : Integrable (fun z : E × E => ‖z.1‖ ^ 2) ν :=
    (integrable_coordinate_squares h2).1
  have hx2m : Integrable (fun x : E => ‖x‖ ^ 2) ν.fst :=
    (integrable_map_measure ((continuous_norm.pow 2).aestronglyMeasurable)
      measurable_fst.aemeasurable).2 hx2
  have hnegm := SpaceTimeHWI.Analysis.integrable_neg_part_sub_norm_sq_of_hessian_lower_bound
    hU2 hK hx2m
  have hneg : Integrable (fun z => max (-φ z) 0) ν :=
    hnegm.comp_aemeasurable measurable_fst.aemeasurable
  have hφ : AEMeasurable φ μ :=
    ((h_smooth.continuous.measurable.comp measurable_fst).sub
      (measurable_fst.norm.pow_const 2)).aemeasurable
  obtain ⟨h_exp, h_exp_value⟩ :=
    gibbs_product_exp_potential_sub_norm_sq U hZ (stdGaussian E)
  have hφint : Integrable φ ν :=
    integrable_signed_withDensity_of_klDiv_ne_top_of_integrable_exp
      hg hg_nonneg hg_mass hKL hφ hneg h_exp
  have hUint : Integrable (fun z : E × E => U z.1) ν :=
    (hφint.add hx2).congr
      (Filter.Eventually.of_forall (fun z => sub_add_cancel (U z.1) _))
  have hbound := integral_signed_withDensity_le_toReal_klDiv_add_log_integral_exp
    hg hg_nonneg hg_mass hKL hφ hneg h_exp
  change (∫ z, φ z ∂ν) ≤ (klDiv ν μ).toReal + Real.log (∫ z, Real.exp (φ z) ∂μ) at hbound
  change (∫ z, Real.exp (φ z) ∂μ) =
    (∫ x : E, Real.exp (-‖x‖ ^ 2)) / (∫ x, Real.exp (-U x)) at h_exp_value
  rw [div_eq_inv_mul] at h_exp_value
  rw [h_exp_value] at hbound
  have hsplit : (∫ z, U z.1 ∂ν) = (∫ z, φ z ∂ν) + (∫ z, ‖z.1‖ ^ 2 ∂ν) := by
    rw [← integral_add hφint hx2]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun z => (sub_add_cancel (U z.1) _).symm)
  refine ⟨hUint, ?_⟩
  change (∫ z, U z.1 ∂ν) ≤ (klDiv ν μ).toReal + (∫ z, ‖z.1‖ ^ 2 ∂ν) +
    Real.log ((∫ x, Real.exp (-U x))⁻¹ * (∫ x : E, Real.exp (-‖x‖ ^ 2)))
  rw [hsplit]
  linarith only [hbound]

/-- The literal modified Hamiltonian energy is integrable for every pair of
finite quadratic/constant coefficients. Its potential integrability is
derived from the entropy assumptions. -/
theorem gibbs_modified_energy_integrable
    (U : E → ℝ) (h_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) U) {K : ℝ}
    (hK : ∀ x v : E, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (g : E × E → ℝ) (c C₀ : ℝ) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian E)
    let ν := μ.withDensity (fun z => ENNReal.ofReal (g z))
    AEMeasurable g μ → (∀ᵐ z ∂μ, 0 ≤ g z) → (∫ z, g z ∂μ = 1) →
    Integrable (fun z : E × E => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ν →
    klDiv ν μ ≠ ∞ →
    Integrable (fun z : E × E =>
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2) ν := by
  dsimp only
  intro hg hg_nonneg hg_mass h2 hKL
  let μ := (gibbsMeasure volume U hZ).prod (stdGaussian E)
  let ν := μ.withDensity (fun z => ENNReal.ofReal (g z))
  have : IsProbabilityMeasure ν := isProbabilityMeasure_withDensity_ofReal hg_nonneg hg_mass
  have hUint := (gibbs_potential_integrable_and_entropy_bound U h_smooth hK hZ g
    hg hg_nonneg hg_mass h2 hKL).1
  obtain ⟨hx2, hv2⟩ := integrable_coordinate_squares h2
  exact ((hUint.add (hx2.const_mul c)).add (integrable_const C₀)).add
    (hv2.const_mul (1 / 2 : ℝ))

/-- The source assumptions produce coefficients for a coercive, integrable
modified Hamiltonian energy. The same literal expression occurs in both
conclusions. -/
theorem exists_coercive_integrable_gibbs_energy
    (U : E → ℝ) (h_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) U) {K : ℝ}
    (hK : ∀ x v : E, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (hZ : Integrable (fun x => Real.exp (-U x)) volume)
    (g : E × E → ℝ) :
    let μ := (gibbsMeasure volume U hZ).prod (stdGaussian E)
    let ν := μ.withDensity (fun z => ENNReal.ofReal (g z))
    AEMeasurable g μ → (∀ᵐ z ∂μ, 0 ≤ g z) → (∫ z, g z ∂μ = 1) →
    Integrable (fun z : E × E => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ν →
    klDiv ν μ ≠ ∞ →
    ∃ c C₀ : ℝ, 0 ≤ c ∧ 0 ≤ C₀ ∧
      (∀ z : E × E, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤
        U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2) ∧
      Integrable (fun z : E × E =>
        U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2) ν := by
  dsimp only
  intro hg hg_nonneg hg_mass h2 hKL
  obtain ⟨c, C₀, hc, hC₀, hbound⟩ :=
    SpaceTimeHWI.Analysis.exists_coercive_quadratic_correction_of_hessian_lower_bound
      (h_smooth.of_le (by simp) : ContDiff ℝ 2 U) hK
  refine ⟨c, C₀, hc, hC₀, ?_,
    gibbs_modified_energy_integrable U h_smooth hK hZ g c C₀
      hg hg_nonneg hg_mass h2 hKL⟩
  intro z
  linarith only [hbound z.1]

end SpaceTimeHWI.Probability

end
