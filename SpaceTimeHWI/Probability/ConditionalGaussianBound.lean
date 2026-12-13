/-
Pointwise conditional-Gaussian trace / log-determinant entropy bound for Lemma 4.2.
-/
module

public import SpaceTimeHWI.Algebra.MatrixLogDet
public import SpaceTimeHWI.Frozen.GaussianEntropy
import Mathlib.Tactic.Linarith

/-!
# Conditional Gaussian entropy trace/log-det bound

Combines the positive-definite matrix inequality (`SpaceTimeHWI.Algebra.MatrixLogDet`)
with the frozen Gaussian entropy decomposition (`SpaceTimeHWI.Paper.gaussian_entropy_decomposition`)
to establish the pointwise inequality (Li--Lu `arXiv:2611.04831v2`, lines 906–910):
`|m|² + tr Σ - tr(Σ G) + log det G ≤ |m|² + tr Σ - d - log det Σ ≤ 2 Ent_κ(η)`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix
open scoped ENNReal

namespace SpaceTimeHWI.Probability

/-- Gaussian entropy decomposition trace lower bound:
`‖m‖² + tr S - d - log det S ≤ 2 Ent(η ‖ stdGaussian)`. -/
theorem norm_sq_add_trace_sub_card_sub_log_det_le_two_klDiv {d : ℕ}
    (η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure η]
    (h_second : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) η)
    (h_entropy : klDiv η (stdGaussian (EuclideanSpace ℝ (Fin d))) ≠ ∞) :
    let m := ∫ x, x ∂η
    let S : Matrix (Fin d) (Fin d) ℝ :=
      fun i j ↦ ∫ x, (x i - m i) * (x j - m j) ∂η
    S.PosDef ∧
      ‖m‖ ^ 2 + S.trace - (d : ℝ) - Real.log S.det ≤
        2 * (klDiv η (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal := by
  intro m S
  obtain ⟨hS, _, h_id⟩ := SpaceTimeHWI.Paper.gaussian_entropy_decomposition η h_second h_entropy
  have h_kl_nonneg : 0 ≤ (klDiv η (multivariateGaussian m S)).toReal := ENNReal.toReal_nonneg
  exact ⟨hS, by linarith⟩

/-- Pointwise trace and log-determinant bound against a positive-definite matrix `G`:
`|m|² + tr S - tr(S G) + log det G ≤ |m|² + tr S - d - log det S ≤ 2 Ent(η ‖ stdGaussian)`. -/
theorem norm_sq_add_trace_sub_trace_mul_add_log_det_le_two_klDiv {d : ℕ}
    (η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure η]
    (h_second : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) η)
    (h_entropy : klDiv η (stdGaussian (EuclideanSpace ℝ (Fin d))) ≠ ∞)
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) :
    let m := ∫ x, x ∂η
    let S : Matrix (Fin d) (Fin d) ℝ :=
      fun i j ↦ ∫ x, (x i - m i) * (x j - m j) ∂η
    ‖m‖ ^ 2 + S.trace - (S * G).trace + Real.log G.det ≤
        ‖m‖ ^ 2 + S.trace - (d : ℝ) - Real.log S.det ∧
      ‖m‖ ^ 2 + S.trace - (d : ℝ) - Real.log S.det ≤
        2 * (klDiv η (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal := by
  intro m S
  obtain ⟨hS, h_gauss⟩ := norm_sq_add_trace_sub_card_sub_log_det_le_two_klDiv η h_second h_entropy
  have h_mat := SpaceTimeHWI.Algebra.trace_sub_trace_mul_add_log_det_le_fin hS hG
  exact ⟨by linarith, h_gauss⟩

/-- Pointwise trace and log-determinant bound for positive-semidefinite `G` with `0 < G.det`. -/
theorem norm_sq_add_trace_sub_trace_mul_add_log_det_le_two_klDiv_of_posSemidef {d : ℕ}
    (η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure η]
    (h_second : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) η)
    (h_entropy : klDiv η (stdGaussian (EuclideanSpace ℝ (Fin d))) ≠ ∞)
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosSemidef) (hG_det : 0 < G.det) :
    let m := ∫ x, x ∂η
    let S : Matrix (Fin d) (Fin d) ℝ :=
      fun i j ↦ ∫ x, (x i - m i) * (x j - m j) ∂η
    ‖m‖ ^ 2 + S.trace - (S * G).trace + Real.log G.det ≤
      2 * (klDiv η (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal := by
  intro m S
  obtain ⟨h_step1, h_step2⟩ := norm_sq_add_trace_sub_trace_mul_add_log_det_le_two_klDiv
    η h_second h_entropy (hG.posDef_iff_det_ne_zero.mpr hG_det.ne')
  exact h_step1.trans h_step2

end SpaceTimeHWI.Probability

end
