/-
Gaussian change of reference for the space-time HWI project.
-/
module

public import SpaceTimeHWI.Probability.GaussianCovariance
import MathlibExt.InformationTheory.VectorGaussianKL
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian entropy decomposition

This development uses the actual mean and covariance of a Euclidean probability
measure, Mathlib's extended-valued KL divergence, and Mathlib's multivariate
Gaussian law. Positive definiteness and finite entropy relative to the fitted
Gaussian are proved from the source hypotheses before real entropy values are
compared.

The Gaussian density and likelihood-ratio formulas are supplied by the pinned,
locally checked Atlas provider. The moment computations and the change of
reference for the arbitrary input law are proved in this project.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix WithLp Filter
open scoped ENNReal RealInnerProductSpace BigOperators

namespace SpaceTimeHWI.Probability

private theorem llr_eq_add_of_absolutelyContinuous
    {α : Type*} [MeasurableSpace α] {η ν κ : Measure α}
    [IsFiniteMeasure η] [IsFiniteMeasure ν] [IsFiniteMeasure κ]
    (hην : η ≪ ν) (hνκ : ν ≪ κ) :
    llr η κ =ᵐ[η] fun x ↦ llr η ν x + llr ν κ x := by
  have hηκ := hην.trans hνκ
  filter_upwards [hηκ.ae_le (Measure.rnDeriv_mul_rnDeriv hην),
    Measure.rnDeriv_pos hην, hην.ae_le (Measure.rnDeriv_lt_top η ν),
    hην.ae_le (Measure.rnDeriv_pos hνκ),
    hηκ.ae_le (Measure.rnDeriv_lt_top ν κ)] with x h_mul h_ηpos h_ηfinite h_νpos h_νfinite
  simp only [Pi.mul_apply] at h_mul
  change Real.log ((η.rnDeriv κ x).toReal) =
    Real.log ((η.rnDeriv ν x).toReal) + Real.log ((ν.rnDeriv κ x).toReal)
  rw [← h_mul, ENNReal.toReal_mul]
  exact Real.log_mul (ENNReal.toReal_ne_zero.mpr ⟨h_ηpos.ne', h_ηfinite.ne⟩)
    (ENNReal.toReal_ne_zero.mpr ⟨h_νpos.ne', h_νfinite.ne⟩)

/-- A finite change of reference, with finiteness of the new KL divergence
proved from the original KL and the integrable reference log-likelihood ratio. -/
theorem klDiv_change_reference
    {α : Type*} [MeasurableSpace α] {η ν κ : Measure α}
    [IsProbabilityMeasure η] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    (hην : η ≪ ν) (hνκ : ν ≪ κ) (h_finite : klDiv η κ ≠ ∞)
    (h_reference : Integrable (llr ν κ) η) :
    klDiv η ν ≠ ∞ ∧
      (klDiv η κ).toReal - (klDiv η ν).toReal = ∫ x, llr ν κ x ∂η := by
  have h_chain := llr_eq_add_of_absolutelyContinuous hην hνκ
  have h_integrable := (klDiv_ne_top_iff.mp h_finite).2
  have h_new_integrable : Integrable (llr η ν) η := by
    refine (h_integrable.sub h_reference).congr ?_
    filter_upwards [h_chain] with x hx
    change llr η κ x - llr ν κ x = llr η ν x
    linarith only [hx]
  refine ⟨klDiv_ne_top_iff.mpr ⟨hην, h_new_integrable⟩, ?_⟩
  have h_original_real : (klDiv η κ).toReal = ∫ x, llr η κ x ∂η := by
    simpa only [probReal_univ, add_sub_cancel_right] using
      toReal_klDiv (hην.trans hνκ) h_integrable
  have h_new_real : (klDiv η ν).toReal = ∫ x, llr η ν x ∂η := by
    simpa only [probReal_univ, add_sub_cancel_right] using
      toReal_klDiv hην h_new_integrable
  have h_integral := integral_congr_ae h_chain
  rw [integral_add h_new_integrable h_reference] at h_integral
  rw [h_original_real, h_new_real]
  linarith only [h_integral]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {η : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure η]

/-- The exact Gaussian entropy decomposition for a law of finite second moment
and finite entropy relative to the standard Gaussian. The fitted covariance is
positive definite, and the fitted-Gaussian entropy is finite. -/
theorem gaussian_entropy_decomposition (hη : MemLp id 2 η)
    (h_finite : klDiv η (stdGaussian (EuclideanSpace ℝ ι)) ≠ ∞) :
    let m := ∫ x, x ∂η
    let S := covarianceMatrix η hη
    S.PosDef ∧ klDiv η (multivariateGaussian m S) ≠ ∞ ∧
      2 * (klDiv η (stdGaussian (EuclideanSpace ℝ ι))).toReal -
        2 * (klDiv η (multivariateGaussian m S)).toReal =
        ‖m‖ ^ 2 + S.trace - (Fintype.card ι : ℝ) - Real.log S.det := by
  let m := ∫ x, x ∂η
  let S := covarianceMatrix η hη
  let κ := stdGaussian (EuclideanSpace ℝ ι)
  let G := multivariateGaussian m S
  have hS : S.PosDef := covarianceMatrix_posDef_of_klDiv_ne_top hη h_finite
  have hηκ : η ≪ κ := (klDiv_ne_top_iff.mp h_finite).1
  have hκG : κ ≪ G := by
    simpa only [multivariateGaussian_zero_one] using
      MathlibExt.InformationTheory.VectorGaussianKL.multivariateGaussian_absolutelyContinuous
        0 m (1 : Matrix ι ι ℝ) S Matrix.PosDef.one hS
  have hGκ : G ≪ κ := by
    simpa only [multivariateGaussian_zero_one] using
      MathlibExt.InformationTheory.VectorGaussianKL.multivariateGaussian_absolutelyContinuous
        m 0 S (1 : Matrix ι ι ℝ) hS Matrix.PosDef.one
  have hηG : η ≪ G := hηκ.trans hκG
  have h_dot (x : EuclideanSpace ℝ ι) : ofLp x ⬝ᵥ ofLp x = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have h_formula : llr G κ =ᵐ[η] fun x ↦
      (-Real.log S.det - ofLp (x - m) ⬝ᵥ S⁻¹ *ᵥ ofLp (x - m) + ‖x‖ ^ 2) / 2 := by
    have h := hηG.ae_le
      (MathlibExt.InformationTheory.VectorGaussianKL.llr_multivariateGaussian_ae
        m 0 S (1 : Matrix ι ι ℝ) hS Matrix.PosDef.one)
    filter_upwards [h] with x hx
    simpa only [G, κ, multivariateGaussian_zero_one, det_one, one_div, Real.log_inv,
      sub_zero, inv_one, one_mulVec, h_dot] using hx
  have h_quadratic := integrable_quadratic_of_memLp hη m S⁻¹
  have h_norm : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) η :=
    (memLp_two_iff_integrable_sq_norm hη.aestronglyMeasurable).mp hη
  have h_sub : Integrable (fun x : EuclideanSpace ℝ ι ↦
      -Real.log S.det - ofLp (x - m) ⬝ᵥ S⁻¹ *ᵥ ofLp (x - m)) η :=
    (integrable_const (-Real.log S.det)).sub h_quadratic
  have h_reference : Integrable (llr G κ) η :=
    ((h_sub.add h_norm).div_const 2).congr h_formula.symm
  have h_reference_integral : ∫ x, llr G κ x ∂η =
      (‖m‖ ^ 2 + S.trace - (Fintype.card ι : ℝ) - Real.log S.det) / 2 := by
    rw [integral_congr_ae h_formula, integral_div,
      integral_add h_sub h_norm,
      integral_sub (integrable_const (-Real.log S.det)) h_quadratic,
      integral_const, probReal_univ, one_smul,
      integral_centered_quadratic_eq_trace_mul hη,
      integral_norm_sq_eq_trace_covariance_add_norm_mean_sq hη]
    change (-Real.log S.det - (S⁻¹ * S).trace + (S.trace + ‖m‖ ^ 2)) / 2 = _
    rw [nonsing_inv_mul S hS.det_pos.ne'.isUnit, trace_one]
    ring
  obtain ⟨h_fitted_finite, h_difference⟩ :=
    klDiv_change_reference hηG hGκ h_finite h_reference
  refine ⟨hS, h_fitted_finite, ?_⟩
  change 2 * (klDiv η κ).toReal - 2 * (klDiv η G).toReal =
    ‖m‖ ^ 2 + S.trace - (Fintype.card ι : ℝ) - Real.log S.det
  linarith only [h_difference, h_reference_integral]

end SpaceTimeHWI.Probability

end
