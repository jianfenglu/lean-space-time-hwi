/-
Literal modified Hamiltonian energy and its pointwise derivative bounds.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Modified energy along the controlled Hamiltonian drift

These ordinary providers concern the literal formula from Appendix A,
equations `energy` and `energyderivatives`, and the pointwise estimates used
in the proof of Lemma A.5. They do not assert existence of trajectories or
a superposition measure. All radii use the physical sum of coordinate
squares; the norm on the ordinary Lean product is not used as that radius.
-/

public section

open scoped RealInnerProductSpace

namespace SpaceTimeHWI.Kinetic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The actual Fréchet derivative of the literal modified energy in an
arbitrary phase-space direction. -/
theorem fderiv_modified_energy_apply {U : H → ℝ} {x : H}
    (hU : DifferentiableAt ℝ U x) (c C₀ : ℝ) (v dx dv : H) :
    fderiv ℝ (fun z : H × H ↦
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
      (x, v) (dx, dv) =
      fderiv ℝ U x dx + 2 * c * ⟪x, dx⟫ + ⟪v, dv⟫ := by
  have hposition :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, v))).norm_sq.const_mul c
  have hvelocity :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, v))).norm_sq.const_mul (1 / 2 : ℝ)
  have hpotential : HasFDerivAt (fun z : H × H ↦ U z.1)
      ((fderiv ℝ U x).comp (ContinuousLinearMap.fst ℝ H H)) (x, v) :=
    hU.hasFDerivAt.comp (x, v) (hasFDerivAt_fst (𝕜 := ℝ))
  have henergy := ((hpotential.add hposition).add_const C₀).add hvelocity
  change HasFDerivAt (fun z : H × H ↦
    U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2) _ (x, v) at henergy
  rw [henergy.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_apply, smul_eq_mul, two_smul, innerSL_apply_apply]
  ring

variable [CompleteSpace H]

/-- Differentiation in the velocity coordinate gives the actual velocity. -/
theorem gradient_modified_energy_velocity (U : H → ℝ) (c C₀ : ℝ) (x v : H) :
    gradient (fun w : H ↦
      U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖w‖ ^ 2) v = v := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlinear : (1 / 2 : ℝ) • (2 • innerSL ℝ v) =
      InnerProductSpace.toDual ℝ H v := by
    ext w
    simp only [smul_apply, smul_eq_mul, two_smul, add_apply,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
    ring
  rw [← hlinear]
  exact ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (1 / 2 : ℝ)).const_add
    (U x + c * ‖x‖ ^ 2 + C₀)

/-- The potential force cancels exactly in the derivative of modified energy
along the actual controlled Hamiltonian drift. -/
theorem fderiv_modified_energy_controlled_drift {U : H → ℝ} {x : H}
    (hU : DifferentiableAt ℝ U x) (c C₀ : ℝ) (v A : H) :
    fderiv ℝ (fun z : H × H ↦
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
      (x, v) (v, -gradient U x + A) =
      2 * c * ⟪x, v⟫ + ⟪v, A⟫ := by
  rw [fderiv_modified_energy_apply hU c C₀ v v (-gradient U x + A)]
  rw [inner_add_right, inner_neg_right, real_inner_comm (gradient U x) v,
    inner_gradient_left]
  ring

omit [CompleteSpace H] in
private theorem abs_twice_real_inner_le (x v : H) :
    |2 * ⟪x, v⟫| ≤ ‖x‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    2 * |⟪x, v⟫| ≤ 2 * (‖x‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v) (by norm_num)
    _ = 2 * ‖x‖ * ‖v‖ := by ring
    _ ≤ ‖x‖ ^ 2 + ‖v‖ ^ 2 := two_mul_le_add_sq _ _

omit [CompleteSpace H] in
private theorem abs_modified_energy_hamiltonian_expression_le
    (x v : H) {c e : ℝ} (hc : 0 ≤ c)
    (he : 1 + ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ e) :
    |2 * c * ⟪x, v⟫| ≤ 2 * c * e := by
  have hsum : ‖x‖ ^ 2 + ‖v‖ ^ 2 ≤ 2 * e := by
    nlinarith only [he, sq_nonneg ‖x‖]
  rw [show 2 * c * ⟪x, v⟫ = c * (2 * ⟪x, v⟫) by ring,
    abs_mul, abs_of_nonneg hc]
  calc
    c * |2 * ⟪x, v⟫| ≤ c * (‖x‖ ^ 2 + ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (abs_twice_real_inner_le x v) hc
    _ ≤ c * (2 * e) := mul_le_mul_of_nonneg_left hsum hc
    _ = 2 * c * e := by ring

/-- The Hamiltonian derivative is controlled by the literal coercive energy,
with an explicit coefficient independent of the potential's upper Hessian. -/
theorem abs_fderiv_modified_energy_hamiltonian_le {U : H → ℝ} {x : H}
    (hU : DifferentiableAt ℝ U x) {c : ℝ} (hc : 0 ≤ c) (C₀ : ℝ) (v : H)
    (he : 1 + ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
      U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖v‖ ^ 2) :
    |fderiv ℝ (fun z : H × H ↦
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
      (x, v) (v, -gradient U x)| ≤
      2 * c * (U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖v‖ ^ 2) := by
  have hidentity := fderiv_modified_energy_controlled_drift hU c C₀ v 0
  simp only [add_zero, inner_zero_right] at hidentity
  rw [hidentity]
  exact abs_modified_energy_hamiltonian_expression_le x v hc he

/-- The controlled derivative satisfies the pointwise energy/action estimate
used before the pathwise Gronwall argument in Lemma A.5. -/
theorem abs_fderiv_modified_energy_controlled_drift_le {U : H → ℝ} {x : H}
    (hU : DifferentiableAt ℝ U x) {c : ℝ} (hc : 0 ≤ c) (C₀ : ℝ) (v A : H)
    (he : 1 + ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
      U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖v‖ ^ 2) :
    |fderiv ℝ (fun z : H × H ↦
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
      (x, v) (v, -gradient U x + A)| ≤
      (2 * c + 1) * (U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖v‖ ^ 2) +
        (1 / 2 : ℝ) * ‖A‖ ^ 2 := by
  rw [fderiv_modified_energy_controlled_drift hU c C₀ v A]
  have hham := abs_modified_energy_hamiltonian_expression_le x v hc he
  have hcontrol : |⟪v, A⟫| ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / 2 : ℝ) * ‖A‖ ^ 2 := by
    nlinarith only [abs_real_inner_le_norm v A, two_mul_le_add_sq ‖v‖ ‖A‖]
  have hv : (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
      U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    nlinarith only [he, sq_nonneg ‖x‖]
  calc
    |2 * c * ⟪x, v⟫ + ⟪v, A⟫| ≤ |2 * c * ⟪x, v⟫| + |⟪v, A⟫| := abs_add_le _ _
    _ ≤ 2 * c * (U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖v‖ ^ 2) +
        ((1 / 2 : ℝ) * ‖v‖ ^ 2 + (1 / 2 : ℝ) * ‖A‖ ^ 2) := add_le_add hham hcontrol
    _ ≤ (2 * c + 1) * (U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖v‖ ^ 2) +
        (1 / 2 : ℝ) * ‖A‖ ^ 2 := by nlinarith only [hv]

/-- The derivative normalized by the radius with squared norm `4 E` grows
at most linearly in the control. No lifted drift or superposition is assumed. -/
theorem modified_energy_radial_growth_le {U : H → ℝ} {x : H}
    (hU : DifferentiableAt ℝ U x) {c : ℝ} (hc : 0 ≤ c) (C₀ : ℝ) (v A : H)
    (he : 1 + ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
      U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖v‖ ^ 2) :
    |2 * fderiv ℝ (fun z : H × H ↦
      U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
      (x, v) (v, -gradient U x + A)| /
      (1 + Real.sqrt (4 * (U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖v‖ ^ 2))) ^ 2 ≤
      c + ‖A‖ := by
  rw [fderiv_modified_energy_controlled_drift hU c C₀ v A]
  let e := U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖v‖ ^ 2
  have he' : 1 + ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ e := he
  have hepos : 0 < e := by nlinarith only [he', sq_nonneg ‖x‖, sq_nonneg ‖v‖]
  have hv : ‖v‖ ≤ e := by
    nlinarith only [he', sq_nonneg ‖x‖, sq_nonneg (‖v‖ - 1)]
  have hham := abs_modified_energy_hamiltonian_expression_le x v hc he'
  have hcontrol : |⟪v, A⟫| ≤ e * ‖A‖ :=
    (abs_real_inner_le_norm v A).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg A))
  have hnum : |2 * (2 * c * ⟪x, v⟫ + ⟪v, A⟫)| ≤ (4 * e) * (c + ‖A‖) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * |2 * c * ⟪x, v⟫ + ⟪v, A⟫| ≤
          2 * (|2 * c * ⟪x, v⟫| + |⟪v, A⟫|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
      _ ≤ 2 * (2 * c * e + e * ‖A‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hham hcontrol) (by norm_num)
      _ ≤ (4 * e) * (c + ‖A‖) := by
        nlinarith only [mul_nonneg hepos.le (norm_nonneg A)]
  have hsqrt := Real.sq_sqrt (by positivity : 0 ≤ 4 * e)
  have hden : 4 * e ≤ (1 + Real.sqrt (4 * e)) ^ 2 := by
    nlinarith only [hsqrt, Real.sqrt_nonneg (4 * e)]
  have hdenpos : 0 < (1 + Real.sqrt (4 * e)) ^ 2 := lt_of_lt_of_le (by positivity) hden
  change |2 * (2 * c * ⟪x, v⟫ + ⟪v, A⟫)| / (1 + Real.sqrt (4 * e)) ^ 2 ≤ c + ‖A‖
  apply (div_le_iff₀ hdenpos).2
  exact hnum.trans (by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hden (add_nonneg hc (norm_nonneg A)))

end SpaceTimeHWI.Kinetic

end
