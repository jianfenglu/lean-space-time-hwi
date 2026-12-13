/-
Covariance and Gaussian nondegeneracy for the space-time HWI project.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Covariance of an actual Euclidean probability measure

The covariance matrix is defined for probability measures with a finite second
moment, as the matrix of Mathlib's centered covariance bilinear form in the
Euclidean standard basis. Its entries are proved to be the centered integrals used in Li--Lu,
arXiv:2611.04831v2. Absolute continuity with respect to the standard Gaussian
forces strict positive definiteness; this conclusion is not an assumption.

These ordinary measure-theoretic lemmas supply moment computations for the
Gaussian entropy decomposition. They do not themselves assert that identity.
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal RealInnerProductSpace BigOperators

namespace SpaceTimeHWI.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The centered covariance of a Euclidean probability law with finite second
moment, in its standard coordinates. The finite-moment proof restricts the
definition's domain to the source's probability laws. -/
@[expose] noncomputable def covarianceMatrix
    (η : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure η]
    (_hη : MemLp id 2 η) : Matrix ι ι ℝ :=
  (covarianceBilin η).toBilinForm.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis

variable {η : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure η]

/-- Covariance entries evaluate the centered bilinear form on basis vectors. -/
theorem covarianceMatrix_apply (hη : MemLp id 2 η) (i j : ι) :
    covarianceMatrix η hη i j = covarianceBilin η
      (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j) :=
  LinearMap.BilinForm.toMatrix_apply (EuclideanSpace.basisFun ι ℝ).toBasis
    (covarianceBilin η).toBilinForm i j

/-- The centered covariance matrix is symmetric. -/
theorem covarianceMatrix_apply_comm (hη : MemLp id 2 η) (i j : ι) :
    covarianceMatrix η hη i j = covarianceMatrix η hη j i := by
  rw [covarianceMatrix_apply, covarianceMatrix_apply]
  exact covarianceBilin_comm _ _

/-- The covariance entries are the source's actual centered integrals. -/
theorem covarianceMatrix_apply_eq_integral (hη : MemLp id 2 η) (i j : ι) :
    covarianceMatrix η hη i j =
      ∫ x, (x i - (∫ y, y ∂η) i) * (x j - (∫ y, y ∂η) j) ∂η := by
  rw [covarianceMatrix_apply, covarianceBilin_apply hη]
  simp only [EuclideanSpace.basisFun_inner, PiLp.sub_apply, id_eq]

omit [DecidableEq ι] in
/-- A nonzero directional projection has positive variance under a law
absolutely continuous with respect to the standard Gaussian. -/
theorem covarianceBilin_self_pos_of_absolutelyContinuous_stdGaussian
    (hη : MemLp id 2 η) (h_ac : η ≪ stdGaussian (EuclideanSpace ℝ ι))
    {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    0 < covarianceBilin η v v := by
  by_contra h_not_pos
  have h_zero : covarianceBilin η v v = 0 :=
    le_antisymm (le_of_not_gt h_not_pos) (covarianceBilin_self_nonneg v)
  have h_variance : Var[fun x ↦ ⟪v, x⟫; η] = 0 := by
    rw [← covarianceBilin_self hη v]
    exact h_zero
  have h_constant := ae_eq_integral_of_variance_eq_zero (hη.const_inner v) h_variance
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ v
  let c : ℝ := ∫ x, ⟪v, x⟫ ∂η
  have h_map : (stdGaussian (EuclideanSpace ℝ ι)).map L =
      gaussianReal 0 (‖v‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian]
    simp only [L, innerSL_apply_norm]
  have h_variance_ne : (‖v‖ ^ 2).toNNReal ≠ 0 :=
    ne_of_gt (Real.toNNReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hv)))
  have h_null : stdGaussian (EuclideanSpace ℝ ι) (L ⁻¹' {c}) = 0 := by
    rw [← Measure.map_apply L.continuous.measurable (measurableSet_singleton c), h_map]
    let := nullSingletonClass_gaussianReal (μ := 0) h_variance_ne
    exact measure_singleton c
  have h_one : η (L ⁻¹' {c}) = 1 :=
    (mem_ae_iff_prob_eq_one
      ((measurableSet_singleton c).preimage L.continuous.measurable)).mp h_constant
  exact zero_ne_one ((h_ac h_null).symm.trans h_one)

/-- Absolute continuity with respect to the standard Gaussian makes the actual
finite covariance positive definite. -/
theorem covarianceMatrix_posDef_of_absolutelyContinuous_stdGaussian
    (hη : MemLp id 2 η) (h_ac : η ≪ stdGaussian (EuclideanSpace ℝ ι)) :
    (covarianceMatrix η hη).PosDef := by
  apply (LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix
    (EuclideanSpace.basisFun ι ℝ).toBasis (covarianceBilin η).toBilinForm
    ⟨fun x y ↦ covarianceBilin_comm x y⟩).mp
  intro v hv
  exact covarianceBilin_self_pos_of_absolutelyContinuous_stdGaussian hη h_ac hv

/-- Finite KL supplies the absolute continuity needed for strict covariance
positivity; positive definiteness is a conclusion. -/
theorem covarianceMatrix_posDef_of_klDiv_ne_top
    (hη : MemLp id 2 η)
    (h_finite : InformationTheory.klDiv η (stdGaussian (EuclideanSpace ℝ ι)) ≠ ∞) :
    (covarianceMatrix η hη).PosDef :=
  covarianceMatrix_posDef_of_absolutelyContinuous_stdGaussian hη
    (InformationTheory.klDiv_ne_top_iff.mp h_finite).1

omit [DecidableEq ι] in
private theorem quadratic_eq_sum (v : ι → ℝ) (A : Matrix ι ι ℝ) :
    v ⬝ᵥ A *ᵥ v = ∑ i, ∑ j, A i j * (v i * v j) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

omit [DecidableEq ι] in
/-- Every quadratic polynomial is integrable under a law with finite second
moment. -/
theorem integrable_quadratic_of_memLp (hη : MemLp id 2 η)
    (q : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) :
    Integrable (fun x ↦ ofLp (x - q) ⬝ᵥ A *ᵥ ofLp (x - q)) η := by
  have h_coord (i : ι) : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i - q i) 2 η :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hη).sub (memLp_const (q i))
  simp_rw [quadratic_eq_sum]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  simp only [ofLp_sub, Pi.sub_apply]
  exact ((h_coord i).integrable_mul (h_coord j)).const_mul (A i j)

/-- The expectation of a centered quadratic form is its covariance trace. -/
theorem integral_centered_quadratic_eq_trace_mul (hη : MemLp id 2 η)
    (A : Matrix ι ι ℝ) :
    ∫ x, ofLp (x - ∫ y, y ∂η) ⬝ᵥ A *ᵥ ofLp (x - ∫ y, y ∂η) ∂η =
      (A * covarianceMatrix η hη).trace := by
  let m := ∫ x, x ∂η
  have h_coord (i : ι) : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i - m i) 2 η :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hη).sub (memLp_const (m i))
  have h_term (i j : ι) :
      Integrable (fun x : EuclideanSpace ℝ ι ↦ A i j * ((x i - m i) * (x j - m j))) η :=
    ((h_coord i).integrable_mul (h_coord j)).const_mul (A i j)
  have h_integral (i j : ι) :
      ∫ x : EuclideanSpace ℝ ι, A i j * ((x i - m i) * (x j - m j)) ∂η =
        A i j * covarianceMatrix η hη i j := by
    rw [integral_const_mul]
    exact congrArg (A i j * ·) (covarianceMatrix_apply_eq_integral hη i j).symm
  simp_rw [quadratic_eq_sum, ofLp_sub, Pi.sub_apply]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h_term i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ h_term _ j, h_integral]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply,
    covarianceMatrix_apply_comm hη]

/-- The uncentered second moment splits into covariance trace and squared mean. -/
theorem integral_norm_sq_eq_trace_covariance_add_norm_mean_sq (hη : MemLp id 2 η) :
    ∫ x, ‖x‖ ^ 2 ∂η = (covarianceMatrix η hη).trace + ‖∫ x, x ∂η‖ ^ 2 := by
  have h_coord (i : ι) : MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 η :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hη
  have h_mean (i : ι) : ∫ x : EuclideanSpace ℝ ι, x i ∂η = (∫ x, x ∂η) i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_id_comm (hη.integrable (by simp))
  have h_diag (i : ι) : covarianceMatrix η hη i i =
      (∫ x : EuclideanSpace ℝ ι, (x i) ^ 2 ∂η) - ((∫ x, x ∂η) i) ^ 2 := by
    rw [covarianceMatrix_apply, covarianceBilin_apply_eq_cov hη]
    simp only [EuclideanSpace.basisFun_inner]
    rw [covariance_eq_sub (h_coord i) (h_coord i), h_mean i]
    simp only [Pi.mul_apply, pow_two]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ fun i _ ↦ (h_coord i).integrable_sq]
  simp only [Matrix.trace, Matrix.diag]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linarith only [h_diag i]

end SpaceTimeHWI.Probability

end
