/-
Integral formulation of Gaussian entropy decomposition.
-/
module

public import SpaceTimeHWI.Probability.GaussianEntropy

/-!
# Gaussian entropy with explicit moment integrals

This provider writes both source moments literally, and uses integrability of
the squared Euclidean norm as the finite-second-moment premise. The general
finite-index proof also proves finiteness of the fitted-Gaussian entropy before
any real-valued entropy difference is used.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SpaceTimeHWI.Probability

/-- Gaussian entropy decomposition with the source's centered covariance
integral and Euclidean dimension written explicitly. -/
theorem gaussian_entropy_decomposition_integral {d : ℕ}
    (η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure η]
    (h_second : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) η)
    (h_entropy : klDiv η (stdGaussian (EuclideanSpace ℝ (Fin d))) ≠ ∞) :
    let m := ∫ x, x ∂η
    let S : Matrix (Fin d) (Fin d) ℝ :=
      fun i j ↦ ∫ x, (x i - m i) * (x j - m j) ∂η
    S.PosDef ∧ klDiv η (multivariateGaussian m S) ≠ ∞ ∧
      2 * (klDiv η (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal -
        2 * (klDiv η (multivariateGaussian m S)).toReal =
        ‖m‖ ^ 2 + S.trace - (d : ℝ) - Real.log S.det := by
  have hη : MemLp id 2 η :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr h_second
  have hS : (fun i j : Fin d ↦
      ∫ x, (x i - (∫ y, y ∂η) i) * (x j - (∫ y, y ∂η) j) ∂η) =
      covarianceMatrix η hη := by
    funext i j
    exact (covarianceMatrix_apply_eq_integral hη i j).symm
  change (let S : Matrix (Fin d) (Fin d) ℝ :=
      fun i j ↦ ∫ x, (x i - (∫ y, y ∂η) i) * (x j - (∫ y, y ∂η) j) ∂η
    S.PosDef ∧ klDiv η (multivariateGaussian (∫ x, x ∂η) S) ≠ ∞ ∧
      2 * (klDiv η (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal -
        2 * (klDiv η (multivariateGaussian (∫ x, x ∂η) S)).toReal =
        ‖∫ x, x ∂η‖ ^ 2 + S.trace - (d : ℝ) - Real.log S.det)
  rw [hS]
  simpa only [Fintype.card_fin] using gaussian_entropy_decomposition hη h_entropy

end SpaceTimeHWI.Probability

end
