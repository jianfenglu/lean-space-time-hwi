/-
Extended action of the actual score built from a square-root gradient.
-/
module

public import SpaceTimeHWI.Analysis.WeightedAction
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ordinary score action is bounded by square-root energy

For a nonnegative weight `w`, the current `2 * w * u • G` has density
`w * u²`. Its literal extended quadratic action is bounded by `4 * w * ‖G‖²`,
including at zero density. Integrating uses the actual measure with density
`w`; no infinite energy is converted to a real number.

The square-root specialization applies to a.e.-nonnegative real density
representatives. These inequalities do not assume or establish locality of
the weak gradient on its zero set, which is needed for an exact equality.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace SpaceTimeHWI.Analysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
private theorem ofReal_norm_sq_eq (B : V) :
    ENNReal.ofReal (‖B‖ ^ 2) = (‖B‖₊ : ℝ≥0∞) ^ 2 := by
  change ENNReal.ofReal ((‖B‖₊ : ℝ) ^ 2) = _
  rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _) 2, ENNReal.ofReal_coe_nnreal]

/-- The literal extended score action is bounded by the square-root gradient
energy, including zero density. The weight is explicitly nonnegative. -/
theorem real_action_square_le (w u : ℝ) (G : V) (hw : 0 ≤ w) :
    (‖(2 * w * u) • G‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (w * u ^ 2) ≤
      ENNReal.ofReal (4 * w * ‖G‖ ^ 2) := by
  rw [← ofReal_norm_sq_eq]
  by_cases hw0 : w = 0
  · simp [hw0]
  by_cases hu0 : u = 0
  · simp [hu0]
  have hwp : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
  have hr : 0 < w * u ^ 2 := mul_pos hwp (sq_pos_of_ne_zero hu0)
  rw [← ENNReal.ofReal_div_of_pos hr]
  apply le_of_eq
  congr 1
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

/-- The constructed score vanishes whenever its density is zero. No
pointwise vanishing of the proposed gradient is needed for this fact. -/
theorem square_root_score_zero_of_density_zero (w g : ℝ) (G : V)
    (hzero : w * g = 0) : (2 * w * Real.sqrt g) • G = 0 := by
  rcases mul_eq_zero.mp hzero with hw | hg
  · simp [hw]
  · simp [hg]

/-- The constructed current is the density times the literal square-root
score, including at vacuum. No zero-set property of `G` is assumed. -/
theorem weighted_sqrt_score_eq (w g : ℝ) (G : V) (hg : 0 ≤ g) :
    (2 * w * Real.sqrt g) • G = (w * g) • ((2 / Real.sqrt g) • G) := by
  by_cases hg0 : g = 0
  · simp [hg0]
  have hs : Real.sqrt g ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne hg (Ne.symm hg0))).ne'
  have hcoeff : w * g * (2 / Real.sqrt g) = 2 * w * Real.sqrt g := by
    calc
      _ = w * (Real.sqrt g) ^ 2 * (2 / Real.sqrt g) :=
        congrArg (fun r => w * r * (2 / Real.sqrt g)) (Real.sq_sqrt hg).symm
      _ = _ := by field_simp
  rw [smul_smul, hcoeff]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The actual integrated action of a weighted square is bounded by the
extended energy under the actual weighted measure. -/
theorem lintegral_real_action_square_le {w u : α → ℝ} {G : α → V}
    (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hG : AEStronglyMeasurable G μ) :
    (∫⁻ x, (‖(2 * w x * u x) • G x‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (w x * u x ^ 2) ∂μ) ≤
        (4 : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (‖G x‖ ^ 2)
          ∂μ.withDensity (fun x => ENNReal.ofReal (w x)) := by
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (4 * w x * ‖G x‖ ^ 2) ∂μ :=
      lintegral_mono_ae (hw0.mono fun x hx => real_action_square_le (w x) (u x) (G x) hx)
    _ = _ := by
      have hnorm : AEMeasurable (fun x => ENNReal.ofReal (‖G x‖ ^ 2)) μ := by
        simpa only [Pi.pow_apply] using (hG.norm.pow 2).aemeasurable.ennreal_ofReal
      rw [lintegral_withDensity_eq_lintegral_mul₀ hw.ennreal_ofReal
        hnorm,
        ← lintegral_const_mul' (4 : ℝ≥0∞) _ (by simp)]
      apply lintegral_congr_ae
      filter_upwards [hw0] with x hx
      rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hx),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      simp only [ENNReal.ofReal_ofNat, mul_assoc, Pi.mul_apply]

/-- Square-root density representatives give the literal ordinary score
action bound without discarding their a.e. nonnegativity premise. -/
theorem lintegral_real_action_sqrt_le {w g : α → ℝ} {G : α → V}
    (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hG : AEStronglyMeasurable G μ) :
    (∫⁻ x, (‖(2 * w x * Real.sqrt (g x)) • G x‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (w x * g x) ∂μ) ≤
        (4 : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (‖G x‖ ^ 2)
          ∂μ.withDensity (fun x => ENNReal.ofReal (w x)) := by
  have heq : (∫⁻ x, (‖(2 * w x * Real.sqrt (g x)) • G x‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (w x * (Real.sqrt (g x)) ^ 2) ∂μ) =
      ∫⁻ x, (‖(2 * w x * Real.sqrt (g x)) • G x‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (w x * g x) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hg0] with x hx
    rw [Real.sq_sqrt hx]
  rw [← heq]
  exact lintegral_real_action_square_le hw hw0 hG

/-- Finite genuine square-root energy proves finite ordinary score action.
The conclusion retains the extended quotient and its vacuum convention. -/
theorem real_action_sqrt_ne_top {w g : α → ℝ} {G : α → V}
    (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hg0 : ∀ᵐ x ∂μ, 0 ≤ g x) (hG : AEStronglyMeasurable G μ)
    (hfinite : (4 : ℝ≥0∞) * (∫⁻ x, ENNReal.ofReal (‖G x‖ ^ 2)
      ∂μ.withDensity (fun x => ENNReal.ofReal (w x))) ≠ ∞) :
    (∫⁻ x, (‖(2 * w x * Real.sqrt (g x)) • G x‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (w x * g x) ∂μ) ≠ ∞ :=
  ne_top_of_le_ne_top hfinite (lintegral_real_action_sqrt_le hw hw0 hg0 hG)

end SpaceTimeHWI.Analysis

end
