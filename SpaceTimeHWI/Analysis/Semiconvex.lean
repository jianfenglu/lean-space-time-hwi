/-
Global quadratic lower bounds from a Hessian lower bound.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import MathlibExt.Analysis.Calculus.LineHessian
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semiconvex potentials

The Hessian lower bound is stated directly on the actual second Fréchet
derivative. Restriction to a line gives the quadratic Taylor lower bound.
No global upper bound on the Hessian or gradient is assumed.
-/

public section

open Set

namespace SpaceTimeHWI.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A global lower Hessian bound implies the corresponding quadratic
first-order lower bound between any two points. -/
theorem quadratic_lower_bound_of_hessian_lower_bound {U : E → ℝ} {K : ℝ}
    (hU : ContDiff ℝ 2 U)
    (hK : ∀ x v : E, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v)
    (x y : E) :
    U x + fderiv ℝ U x (y - x) + K / 2 * ‖y - x‖ ^ 2 ≤ U y := by
  let v := y - x
  let g : ℝ → ℝ := fun t ↦ U (x + t • v)
  let f : ℝ → ℝ := fun t ↦ g t - (K / 2 * ‖v‖ ^ 2) * t ^ 2
  let f' : ℝ → ℝ := fun t ↦ fderiv ℝ U (x + t • v) v - K * ‖v‖ ^ 2 * t
  let f'' : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ U) (x + t • v) v v - K * ‖v‖ ^ 2
  have hline (t : ℝ) : HasDerivAt (fun t : ℝ ↦ x + t • v) v t := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add x
  have hg (t : ℝ) : HasDerivAt g (fderiv ℝ U (x + t • v) v) t :=
    (hU.differentiable (by decide) (x + t • v)).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hg' : deriv g = fun t ↦ fderiv ℝ U (x + t • v) v :=
    funext fun t ↦ (hg t).deriv
  have hf (t : ℝ) : HasDerivAt f (f' t) t := by
    convert (hg t).sub (((hasDerivAt_id t).pow 2).const_mul (K / 2 * ‖v‖ ^ 2)) using 1
    · rfl
    · dsimp only [f', id_eq]
      norm_num
      ring
  have hf' (t : ℝ) : HasDerivAt f' (f'' t) t := by
    have hgg := LineHessian.hasDerivAt_deriv_line U x v (hU.contDiffAt (x := x + t • v))
    change HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ U) (x + t • v) v v) t at hgg
    rw [hg'] at hgg
    convert hgg.sub ((hasDerivAt_id t).const_mul (K * ‖v‖ ^ 2)) using 1
    · rfl
    · dsimp only [f'', id_eq]
      rw [mul_one]
  have hdiff : Differentiable ℝ f := fun t ↦ (hf t).differentiableAt
  have hfc : ConvexOn ℝ univ f := by
    apply convexOn_of_hasDerivWithinAt2_nonneg convex_univ
      hdiff.continuous.continuousOn
      (fun t _ ↦ (hf t).hasDerivWithinAt)
      (fun t _ ↦ (hf' t).hasDerivWithinAt)
    intro t _
    exact sub_nonneg.mpr (hK (x + t • v) v)
  have hs := hfc.le_slope_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    zero_lt_one (hf 0)
  simp only [f', f, g, slope, smul_eq_mul, zero_smul, add_zero, mul_zero,
    sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), one_smul, one_pow,
    mul_one, inv_one, one_mul, vsub_eq_sub] at hs
  have hxy : x + v = y := by dsimp only [v]; abel
  rw [hxy] at hs
  change U x + fderiv ℝ U x v + K / 2 * ‖v‖ ^ 2 ≤ U y
  linarith only [hs]

/-- The negative part of a semiconvex potential has a global quadratic bound.
The coefficient is obtained from the actual value and derivative at the origin. -/
theorem exists_quadratic_bound_neg_part_of_hessian_lower_bound {U : E → ℝ} {K : ℝ}
    (hU : ContDiff ℝ 2 U)
    (hK : ∀ x v : E, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, max (-U x) 0 ≤ C * (1 + ‖x‖ ^ 2) := by
  let C := |U 0| + ‖fderiv ℝ U 0‖ + |K| / 2 + 1
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, fun x ↦ max_le ?_ (mul_nonneg hC.le (by positivity))⟩
  have hTaylor := quadratic_lower_bound_of_hessian_lower_bound hU hK 0 x
  simp only [sub_zero] at hTaylor
  have hlinear : -(fderiv ℝ U 0) x ≤ ‖fderiv ℝ U 0‖ * ‖x‖ := by
    apply (neg_le_abs _).trans
    simpa only [Real.norm_eq_abs] using (ContinuousLinearMap.le_opNorm (fderiv ℝ U 0) x)
  have hKsq := mul_le_mul_of_nonneg_right (neg_abs_le K) (sq_nonneg ‖x‖)
  have hbase : -U x ≤ |U 0| + ‖fderiv ℝ U 0‖ * ‖x‖ + |K| / 2 * ‖x‖ ^ 2 := by
    nlinarith only [hTaylor, hlinear, hKsq, neg_abs_le (U 0)]
  have hnorm : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
  calc
    -U x ≤ |U 0| + ‖fderiv ℝ U 0‖ * ‖x‖ + |K| / 2 * ‖x‖ ^ 2 := hbase
    _ ≤ |U 0| * (1 + ‖x‖ ^ 2) + ‖fderiv ℝ U 0‖ * (1 + ‖x‖ ^ 2) +
        |K| / 2 * (1 + ‖x‖ ^ 2) := by
      apply add_le_add
      · apply add_le_add
        · nlinarith [mul_nonneg (abs_nonneg (U 0)) (sq_nonneg ‖x‖)]
        · exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ C * (1 + ‖x‖ ^ 2) := by
      dsimp only [C]
      nlinarith [sq_nonneg ‖x‖]

/-- A quadratic correction makes the potential control the squared norm,
as required by the energy used in Appendix A. -/
theorem exists_coercive_quadratic_correction_of_hessian_lower_bound {U : E → ℝ} {K : ℝ}
    (hU : ContDiff ℝ 2 U)
    (hK : ∀ x v : E, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v) :
    ∃ c C₀ : ℝ, 0 ≤ c ∧ 0 ≤ C₀ ∧
      ∀ x : E, 1 + ‖x‖ ^ 2 ≤ U x + c * ‖x‖ ^ 2 + C₀ := by
  obtain ⟨C, hC, hbound⟩ := exists_quadratic_bound_neg_part_of_hessian_lower_bound hU hK
  refine ⟨C + 1, C + 1, by positivity, by positivity, fun x ↦ ?_⟩
  have hx := (le_max_left (-U x) 0).trans (hbound x)
  nlinarith only [hx]

end SpaceTimeHWI.Analysis

end
