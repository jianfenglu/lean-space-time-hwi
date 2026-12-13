/-
Li--Lu, arXiv:2611.04831v2, Lemma 2.1.
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import SpaceTimeHWI.Probability.GaussianEntropyIntegral

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SpaceTimeHWI.Paper

/-- Lemma 2.1: Gaussian entropy decomposition, with actual moment integrals. -/
theorem gaussian_entropy_decomposition {d : ℕ}
    (η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure η]
    (h_second : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) η)
    (h_entropy : klDiv η (stdGaussian (EuclideanSpace ℝ (Fin d))) ≠ ∞) :
    let m := ∫ x, x ∂η
    let S : Matrix (Fin d) (Fin d) ℝ :=
      fun i j ↦ ∫ x, (x i - m i) * (x j - m j) ∂η
    S.PosDef ∧ klDiv η (multivariateGaussian m S) ≠ ∞ ∧
      2 * (klDiv η (stdGaussian (EuclideanSpace ℝ (Fin d)))).toReal -
        2 * (klDiv η (multivariateGaussian m S)).toReal =
        ‖m‖ ^ 2 + S.trace - (d : ℝ) - Real.log S.det :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpaceTimeHWI.Probability.gaussian_entropy_decomposition_integral η h_second h_entropy
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpaceTimeHWI.Paper

end
-- FROZEN_ANCHOR_SUFFIX_END
