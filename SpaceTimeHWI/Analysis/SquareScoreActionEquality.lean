/-
Exact extended score action from genuine weak-gradient locality.
-/
module

public import SpaceTimeHWI.Analysis.SquareScoreAction
public import SpaceTimeHWI.Analysis.WeakGradientEnergy
import SpaceTimeHWI.Analysis.WeakGradientLocality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact extended action of a square-root score

The actual weak gradient vanishes almost everywhere on the zero set of
its scalar input. This proved locality result upgrades the earlier score
bound to equality with the true weighted squared-gradient energy.

The literal extended quotient retains zero-density and infinite-energy
cases. Nonnegative weights and a.e.-nonnegative real densities are explicit;
no finiteness or zero-set conclusion is assumed in the weak-gradient
specializations. This ordinary packet does not define source Fisher
information or assert existence of a weak derivative when none exists.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter TopologicalSpace
open scoped NNReal ENNReal RealInnerProductSpace

namespace SpaceTimeHWI.Analysis

section Pointwise

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
private theorem ofReal_norm_sq_eq_nnnorm_sq (B : V) :
    ENNReal.ofReal (‖B‖ ^ 2) = (‖B‖₊ : ℝ≥0∞) ^ 2 := by
  change ENNReal.ofReal ((‖B‖₊ : ℝ) ^ 2) = _
  rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _) 2, ENNReal.ofReal_coe_nnreal]

/-- The literal extended action equals the square-root energy when the
field vanishes on the zero set of the square root. This includes zero
weight and zero density. -/
theorem real_action_square_eq (w u : ℝ) (G : V) (hw : 0 ≤ w)
    (hzero : u = 0 → G = 0) :
    (‖(2 * w * u) • G‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (w * u ^ 2) =
      ENNReal.ofReal (4 * w * ‖G‖ ^ 2) := by
  rw [← ofReal_norm_sq_eq_nnnorm_sq]
  by_cases hw0 : w = 0
  · simp [hw0]
  by_cases hu0 : u = 0
  · simp [hu0, hzero hu0]
  have hwp : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
  have hr : 0 < w * u ^ 2 := mul_pos hwp (sq_pos_of_ne_zero hu0)
  rw [← ENNReal.ofReal_div_of_pos hr]
  congr 1
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

/-- The actual weighted-measure energy equals the extended score action
under the a.e. zero-set condition. Infinite energies are retained. -/
theorem lintegral_real_action_square_eq
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w u : α → ℝ} {G : α → V}
    (hw : AEMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hG : AEStronglyMeasurable G μ)
    (hzero : ∀ᵐ x ∂μ, u x = 0 → G x = 0) :
    (∫⁻ x, (‖(2 * w x * u x) • G x‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (w x * u x ^ 2) ∂μ) =
        (4 : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (‖G x‖ ^ 2)
          ∂μ.withDensity (fun x => ENNReal.ofReal (w x)) := by
  calc
    _ = ∫⁻ x, ENNReal.ofReal (4 * w x * ‖G x‖ ^ 2) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hw0, hzero] with x hx hz
      exact real_action_square_eq (w x) (u x) (G x) hx hz
    _ = _ := by
      have hnorm : AEMeasurable (fun x => ENNReal.ofReal (‖G x‖ ^ 2)) μ := by
        simpa only [Pi.pow_apply] using (hG.norm.pow 2).aemeasurable.ennreal_ofReal
      rw [lintegral_withDensity_eq_lintegral_mul₀ hw.ennreal_ofReal hnorm,
        ← lintegral_const_mul' (4 : ℝ≥0∞) _ (by simp)]
      apply lintegral_congr_ae
      filter_upwards [hw0] with x hx
      rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hx),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
      simp only [ENNReal.ofReal_ofNat, mul_assoc, Pi.mul_apply]

end Pointwise

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]
  [Measure.IsNegInvariant (volume : Measure X)]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Actual weak-gradient locality discharges the zero-set premise of the
extended score-action equality. No finite-energy premise is needed. -/
theorem HasWeakGradientAlong.lintegral_real_action_square_eq
    {L : V →L[ℝ] X} {w u : X → ℝ} {G : X → V}
    (h : HasWeakGradientAlong (⊤ : Opens X) L u G)
    (hw : AEMeasurable w volume) (hw0 : ∀ᵐ x ∂volume, 0 ≤ w x) :
    (∫⁻ x, (‖(2 * w x * u x) • G x‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (w x * u x ^ 2)) =
        (4 : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (‖G x‖ ^ 2)
          ∂volume.withDensity (fun x => ENNReal.ofReal (w x)) :=
  Analysis.lintegral_real_action_square_eq hw hw0
    (locallyIntegrableOn_univ.mp h.2.1).aestronglyMeasurable h.ae_eq_zero_on_zero

/-- For an explicitly a.e.-nonnegative real density, the literal score
action equals four times the actual extended weak-gradient carrier. The
weak relation supplies locality; neither equality nor vacuum vanishing
of the gradient is an input. -/
theorem HasWeakGradientAlong.lintegral_real_action_sqrt_eq_energy
    {L : V →L[ℝ] X} {w g : X → ℝ} {G : X → V}
    (h : HasWeakGradientAlong (⊤ : Opens X) L (fun x => Real.sqrt (g x)) G)
    (hw : AEMeasurable w volume) (hw0 : ∀ᵐ x ∂volume, 0 ≤ w x)
    (hg0 : ∀ᵐ x ∂volume, 0 ≤ g x) :
    (∫⁻ x, (‖(2 * w x * Real.sqrt (g x)) • G x‖₊ : ℝ≥0∞) ^ 2 /
      ENNReal.ofReal (w x * g x)) =
        (4 : ℝ≥0∞) * weakGradientEnergy
          (volume.withDensity (fun x => ENNReal.ofReal (w x)))
          (withDensity_absolutelyContinuous volume _) L (fun x => Real.sqrt (g x)) := by
  rw [weakGradientEnergy_eq_lintegral _ _ h]
  calc
    _ = ∫⁻ x, (‖(2 * w x * Real.sqrt (g x)) • G x‖₊ : ℝ≥0∞) ^ 2 /
        ENNReal.ofReal (w x * Real.sqrt (g x) ^ 2) := by
      apply lintegral_congr_ae
      filter_upwards [hg0] with x hx
      rw [Real.sq_sqrt hx]
    _ = _ := h.lintegral_real_action_square_eq hw hw0

end SpaceTimeHWI.Analysis

end
