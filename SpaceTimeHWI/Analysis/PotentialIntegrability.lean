/-
Negative-part integrability for potentials with a lower Hessian bound.
-/
module

public import SpaceTimeHWI.Analysis.Semiconvex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Semiconvex potentials under finite-moment laws

The paper's lower Hessian bound yields the negative-part integrability used
in Appendix A.6. These providers derive that fact from the actual second
moment; it is not added as a new premise of the eventual energy theorem.
-/

public section

open MeasureTheory

namespace SpaceTimeHWI.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsFiniteMeasure ν]

/-- A lower Hessian bound and finite second moment make the potential's
negative part integrable. -/
theorem integrable_neg_part_of_hessian_lower_bound {U : E → ℝ} {K : ℝ}
    (hU : ContDiff ℝ 2 U)
    (hK : ∀ x v : E, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (h2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) ν) :
    Integrable (fun x ↦ max (-U x) 0) ν := by
  obtain ⟨C, _, hC⟩ := exists_quadratic_bound_neg_part_of_hessian_lower_bound hU hK
  apply (((integrable_const (1 : ℝ)).add h2).const_mul C).mono'
    (hU.continuous.neg.max continuous_const).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact hC x

/-- The entropy test observable `U(x) - ‖x‖²` also has integrable negative
part under the source's finite second-moment assumption. -/
theorem integrable_neg_part_sub_norm_sq_of_hessian_lower_bound {U : E → ℝ} {K : ℝ}
    (hU : ContDiff ℝ 2 U)
    (hK : ∀ x v : E, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (h2 : Integrable (fun x : E ↦ ‖x‖ ^ 2) ν) :
    Integrable (fun x ↦ max (-(U x - ‖x‖ ^ 2)) 0) ν := by
  have hneg := integrable_neg_part_of_hessian_lower_bound hU hK h2
  apply (hneg.add h2).mono'
    (((hU.continuous.sub (continuous_norm.pow 2)).neg).max
      continuous_const).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x ↦ by
    change ‖max (-(U x - ‖x‖ ^ 2)) 0‖ ≤ max (-U x) 0 + ‖x‖ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    apply max_le
    · linarith only [le_max_left (-U x) 0]
    · exact add_nonneg (le_max_right _ _) (sq_nonneg _)

end SpaceTimeHWI.Analysis

end
