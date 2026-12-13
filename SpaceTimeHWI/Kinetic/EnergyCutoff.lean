module

public import SpaceTimeHWI.Analysis.EnergyCutoff
public import SpaceTimeHWI.Kinetic.EnergyDynamics
public import SpaceTimeHWI.Analysis.Semiconvex
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Kinetic derivatives of compact modified-energy cutoffs

These ordinary providers construct the literal tests used in the cutoff removal
of Proposition A.1 (arXiv:2611.04831v2, source lines 1600–1625). A lower Hessian
bound supplies coercivity, while Hamiltonian cancellation and the actual velocity
gradient give one constant before every scale. They do not assert the entropy
chain rule.
-/

public section

open MeasureTheory Filter Set
open SpaceTimeHWI.Analysis
open scoped Topology ContDiff RealInnerProductSpace

namespace SpaceTimeHWI.Kinetic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The actual velocity gradient of the composed modified-energy cutoff. -/
theorem gradient_modified_energy_cutoff_velocity
    (U : H → ℝ) (c C₀ : ℝ) (x v : H) {χ : ℝ → ℝ} {R : ℝ}
    (hχ : DifferentiableAt ℝ χ
      ((U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖v‖ ^ 2) / R)) :
    gradient (fun w : H =>
      χ ((U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖w‖ ^ 2) / R)) v =
      (deriv χ ((U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖v‖ ^ 2) / R) / R) • v := by
  have hE : DifferentiableAt ℝ (fun w : H =>
      U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖w‖ ^ 2) v :=
    ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (1 / 2 : ℝ)).const_add
      (U x + c * ‖x‖ ^ 2 + C₀) |>.differentiableAt
  apply (InnerProductSpace.toDual ℝ H).injective
  ext w
  rw [toDual_gradient, fderiv_energy_cutoff_apply hE hχ]
  rw [← toDual_gradient, gradient_modified_energy_velocity]
  simp only [map_smul, smul_apply, smul_eq_mul]

/-- The Hamiltonian derivative of the literal energy cutoff is uniformly
bounded on its receding energy tail. -/
theorem abs_hamiltonian_modified_energy_cutoff_le
    {U : H → ℝ} {x : H} (hU : DifferentiableAt ℝ U x)
    {c : ℝ} (hc : 0 ≤ c) (C₀ : ℝ) (v : H)
    (henergy : 1 + ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
      U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖v‖ ^ 2)
    {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ s, |deriv χ s| ≤ C)
    (hzero : ∀ s, s < 1 ∨ 2 < s → deriv χ s = 0)
    {R : ℝ} (hR : 0 < R) :
    |fderiv ℝ (fun z : H × H =>
      χ ((U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2) / R))
      (x, v) (v, -gradient U x)| ≤
      (if R ≤ U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖v‖ ^ 2 then 4 * c * C else 0) := by
  let E : H × H → ℝ := fun z => U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2
  have hE : DifferentiableAt ℝ E (x, v) := by
    exact (((hU.comp (x, v) differentiableAt_fst).add
      ((differentiableAt_fst.norm_sq (𝕜 := ℝ)).const_mul c)).add_const C₀).add
      ((differentiableAt_snd.norm_sq (𝕜 := ℝ)).const_mul (1 / 2 : ℝ))
  change |fderiv ℝ (fun z => χ (E z / R)) (x, v) (v, -gradient U x)| ≤
    if R ≤ E (x, v) then 4 * c * C else 0
  rw [fderiv_energy_cutoff_apply hE (hχ _)]
  by_cases hlow : R ≤ E (x, v)
  · rw [ite_eq_left hlow]
    by_cases hupp : E (x, v) ≤ 2 * R
    · have hham := abs_fderiv_modified_energy_hamiltonian_le hU hc C₀ v henergy
      change |fderiv ℝ E (x, v) (v, -gradient U x)| ≤ 2 * c * E (x, v) at hham
      rw [abs_mul, abs_div, abs_of_pos hR]
      have hnum : |deriv χ (E (x, v) / R)| *
          |fderiv ℝ E (x, v) (v, -gradient U x)| ≤ (4 * c * C) * R := by
        calc
          _ ≤ C * (2 * c * E (x, v)) :=
            mul_le_mul (hbound _) hham (abs_nonneg _) hC
          _ ≤ C * (2 * c * (2 * R)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hupp (by positivity)) hC
          _ = _ := by ring
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hR).mpr hnum
    · rw [hzero _ (Or.inr ((lt_div_iff₀ hR).mpr (lt_of_not_ge hupp))), zero_div, zero_mul, abs_zero]
      positivity
  · rw [ite_eq_right hlow, hzero _ (Or.inl ((div_lt_one hR).mpr (lt_of_not_ge hlow))),
      zero_div, zero_mul, abs_zero]

/-- The actual velocity-gradient cutoff has the inverse-square-root scale
bound on its receding energy tail. -/
theorem norm_velocity_modified_energy_cutoff_le
    (U : H → ℝ) (c C₀ : ℝ) (x v : H)
    (henergy : 1 + ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
      U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖v‖ ^ 2)
    {χ : ℝ → ℝ} (hχ : Differentiable ℝ χ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ s, |deriv χ s| ≤ C)
    (hzero : ∀ s, s < 1 ∨ 2 < s → deriv χ s = 0)
    {R : ℝ} (hR : 0 < R) :
    ‖gradient (fun w : H =>
      χ ((U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖w‖ ^ 2) / R)) v‖ ≤
      (if R ≤ U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖v‖ ^ 2
        then 2 * C / Real.sqrt R else 0) := by
  let e := U x + c * ‖x‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖v‖ ^ 2
  rw [gradient_modified_energy_cutoff_velocity U c C₀ x v (hχ _)]
  change ‖(deriv χ (e / R) / R) • v‖ ≤ if R ≤ e then 2 * C / Real.sqrt R else 0
  by_cases hlow : R ≤ e
  · rw [ite_eq_left hlow]
    by_cases hupp : e ≤ 2 * R
    · have hs : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
      have hsq := Real.sq_sqrt hR.le
      have hv : ‖v‖ ≤ 2 * Real.sqrt R := by
        change 1 + ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ e at henergy
        nlinarith [sq_nonneg ‖x‖, norm_nonneg v]
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hR]
      calc
        _ ≤ (C / R) * (2 * Real.sqrt R) :=
          mul_le_mul (div_le_div_of_nonneg_right (hbound _) hR.le) hv
            (norm_nonneg v) (div_nonneg hC hR.le)
        _ = 2 * C / Real.sqrt R := by
          field_simp
          nlinarith [hsq]
    · rw [hzero _ (Or.inr ((lt_div_iff₀ hR).mpr (lt_of_not_ge hupp))), zero_div, zero_smul, norm_zero]
      positivity
  · rw [ite_eq_right hlow, hzero _ (Or.inl ((div_lt_one hR).mpr (lt_of_not_ge hlow))),
      zero_div, zero_smul, norm_zero]

/-- A lower Hessian bound constructs actual compact smooth energy tests and
one constant for both kinetic cutoff derivative bounds at every positive scale. -/
theorem exists_kinetic_energy_cutoffs_of_hessian_lower_bound
    {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ContDiff ℝ ∞ U)
    {K : ℝ} (hK : ∀ x v, K * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ U) x v v) :
    ∃ c C₀ C : ℝ, ∃ χ : ℝ → ℝ,
      0 ≤ c ∧ 0 ≤ C ∧ ContDiff ℝ ∞ χ ∧ Antitone χ ∧
      (∀ s, 0 ≤ χ s ∧ χ s ≤ 1) ∧
      (∀ s, s ≤ 1 → χ s = 1) ∧ (∀ s, 2 ≤ s → χ s = 0) ∧
      let E : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
        U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2
      (∀ z, 1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤ E z) ∧
      ∀ R : ℝ, 0 < R →
        HasCompactSupport (fun z => χ (E z / R)) ∧
        ContDiff ℝ ∞ (fun z => χ (E z / R)) ∧
        (∀ z, |fderiv ℝ (fun y => χ (E y / R)) z (z.2, -gradient U z.1)| ≤
          if R ≤ E z then C else 0) ∧
        (∀ z, ‖gradient (fun v => χ (E (z.1, v) / R)) z.2‖ ≤
          if R ≤ E z then C / Real.sqrt R else 0) := by
  obtain ⟨c, C₀, hc, _, hEc⟩ := exists_coercive_quadratic_correction_of_hessian_lower_bound
    (hU.of_le (by simp)) hK
  obtain ⟨χ, D, hD, hχ, hχanti, hχrange, hχ1, hχ0, hd0, hdb⟩ :=
    exists_smooth_energy_cutoff_profile
  let E : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
    U z.1 + c * ‖z.1‖ ^ 2 + C₀ + (1 / 2 : ℝ) * ‖z.2‖ ^ 2
  have hEs : ContDiff ℝ ∞ E := by
    exact (((hU.comp contDiff_fst).add
      (contDiff_const.mul (contDiff_fst.norm_sq (𝕜 := ℝ)))).add contDiff_const).add
      (contDiff_const.mul (contDiff_snd.norm_sq (𝕜 := ℝ)))
  have hcoercive (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
      1 + ‖z.1‖ ^ 2 + (1 / 2 : ℝ) * ‖z.2‖ ^ 2 ≤ E z := by
    dsimp only [E]
    linarith [hEc z.1]
  have hcompact (R : ℝ) : IsCompact {z | E z ≤ R} := by
    apply (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      (Real.sqrt (2 * max R 0))).of_isClosed_subset (isClosed_le hEs.continuous continuous_const)
    intro z hz
    have he := hcoercive z
    change E z ≤ R at hz
    rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff]
    constructor <;> apply Real.le_sqrt_of_sq_le <;>
      nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖, le_max_left R 0]
  refine ⟨c, C₀, 4 * c * D + 2 * D, χ, hc, by positivity,
    hχ, hχanti, hχrange, hχ1, hχ0, hcoercive, ?_⟩
  intro R hR
  refine ⟨hasCompactSupport_energy_cutoff hcompact hχ0 hR,
    hχ.comp (hEs.div_const R), ?_, ?_⟩
  · intro z
    have h := abs_hamiltonian_modified_energy_cutoff_le
      (hU.differentiable (by simp) |>.differentiableAt) hc C₀ z.2 (hcoercive z)
      (hχ.differentiable (by simp)) hD hdb hd0 hR
    refine h.trans ?_
    change (if R ≤ E z then 4 * c * D else 0) ≤ if R ≤ E z then 4 * c * D + 2 * D else 0
    split_ifs <;> linarith
  · intro z
    have h := norm_velocity_modified_energy_cutoff_le U c C₀ z.1 z.2 (hcoercive z)
      (hχ.differentiable (by simp)) hD hdb hd0 hR
    refine h.trans ?_
    change (if R ≤ E z then 2 * D / Real.sqrt R else 0) ≤
      if R ≤ E z then (4 * c * D + 2 * D) / Real.sqrt R else 0
    split_ifs
    · exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hc hD]) (Real.sqrt_nonneg R)
    · rfl

end SpaceTimeHWI.Kinetic
