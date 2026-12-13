/-
Positive weights and the actual weak gradient of a weighted square.
-/
module

public import SpaceTimeHWI.Analysis.WeakSquareLocal
public import Mathlib.Analysis.InnerProductSpace.Dual
import SpaceTimeHWI.Analysis.WeakGradientProduct
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Ring

/-!
# Positive-weight transfer and the weak weighted square rule

An actual continuous positive reference density transfers its integrable
functions to locally Lebesgue-integrable functions by multiplication with
the continuous reciprocal weight. Weighted L2 hypotheses therefore supply
the local square integrability required by the genuine weak square rule.
For a smooth weight, the constructed gradient includes its literal Riesz
derivative along the same selected directions.

These ordinary providers do not define Fisher information or identify a
jointly measurable time-dependent weak gradient. Zero-set locality, needed
for an exact Fisher/action equality, is a separate obligation.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology ContDiff Distributions RealInnerProductSpace

namespace SpaceTimeHWI.Analysis

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]
  [Measure.IsNegInvariant (volume : Measure X)]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [Measure.IsAddHaarMeasure (volume : Measure X)]
    [Measure.IsNegInvariant (volume : Measure X)] in
/-- Integrability for an actual continuous positive density gives local
Lebesgue integrability, by multiplication with its continuous reciprocal. -/
theorem locallyIntegrable_of_integrable_withDensity_pos
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : X → ℝ} {f : X → F} (hw : Continuous w) (hw0 : ∀ x, 0 < w x)
    (hf : Integrable f (volume.withDensity (fun x => ENNReal.ofReal (w x)))) :
    LocallyIntegrable f volume := by
  have hweighted : Integrable (fun x => w x • f x) volume := by
    have hi := (integrable_withDensity_iff_integrable_smul'
      hw.measurable.ennreal_ofReal (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)).mp hf
    simpa only [ENNReal.toReal_ofReal (le_of_lt (hw0 _))] using hi
  have hlocal := hweighted.locallyIntegrable.continuous_smul
    (hw.inv₀ fun x => (hw0 x).ne')
  refine hlocal.congr (Eventually.of_forall fun x => ?_)
  change (w x)⁻¹ • (w x • f x) = f x
  rw [smul_smul, inv_mul_cancel₀ (hw0 x).ne', one_smul]

/-- A positive continuous reference density removes the extra global
Lebesgue L2 premises from the actual weak square rule. -/
theorem HasWeakGradientAlong.square_of_memLp_withDensity_pos
    {L : V →L[ℝ] X} {u w : X → ℝ} {G : X → V}
    (h : HasWeakGradientAlong (⊤ : Opens X) L u G)
    (hw : Continuous w) (hw0 : ∀ x, 0 < w x)
    (hu : MemLp u 2 (volume.withDensity (fun x => ENNReal.ofReal (w x))))
    (hG : MemLp G 2 (volume.withDensity (fun x => ENNReal.ofReal (w x)))) :
    HasWeakGradientAlong (⊤ : Opens X) L (fun x => u x ^ 2)
      (fun x => (2 * u x) • G x) :=
  h.square_of_locallyIntegrable_sq
    (locallyIntegrable_of_integrable_withDensity_pos hw hw0 hu.integrable_sq)
    (locallyIntegrable_of_integrable_withDensity_pos hw hw0 hG.norm.integrable_sq)

/-- The actual weak gradient of the Lebesgue density obtained from a
positive smooth weight and a square. The correction is the literal Riesz
representative of the weight derivative along the selected directions. -/
theorem HasWeakGradientAlong.weighted_square_of_memLp_withDensity_pos
    {L : V →L[ℝ] X} {u w : X → ℝ} {G : X → V}
    (h : HasWeakGradientAlong (⊤ : Opens X) L u G)
    (hw : ContDiff ℝ ∞ w) (hw0 : ∀ x, 0 < w x)
    (hu : MemLp u 2 (volume.withDensity (fun x => ENNReal.ofReal (w x))))
    (hG : MemLp G 2 (volume.withDensity (fun x => ENNReal.ofReal (w x)))) :
    HasWeakGradientAlong (⊤ : Opens X) L (fun x => w x * u x ^ 2)
      (fun x => (2 * w x * u x) • G x +
        (u x ^ 2) • (InnerProductSpace.toDual ℝ V).symm ((fderiv ℝ w x).comp L)) := by
  have hs := (h.square_of_memLp_withDensity_pos hw.continuous hw0 hu hG).mul_smooth hw
  refine hs.congr_ae (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_smul]
  have hcoeff : w x * (2 * u x) = 2 * w x * u x := by ring
  rw [hcoeff]

/-- A normalized a.e.-nonnegative density and a genuine weak gradient of its
square root with finite extended energy give the actual Lebesgue-density
gradient. Both weighted L2 memberships are derived here. -/
theorem HasWeakGradientAlong.weighted_density_of_finite_sqrt_energy
    {L : V →L[ℝ] X} {g w : X → ℝ} {G : X → V}
    (h : HasWeakGradientAlong (⊤ : Opens X) L (fun x => Real.sqrt (g x)) G)
    (hw : ContDiff ℝ ∞ w) (hw0 : ∀ x, 0 < w x)
    (hg0 : ∀ᵐ x ∂volume.withDensity (fun x => ENNReal.ofReal (w x)), 0 ≤ g x)
    (hmass : (∫ x, g x ∂volume.withDensity (fun x => ENNReal.ofReal (w x))) = 1)
    (hfinite : (4 : ℝ≥0∞) *
      (∫⁻ x, ENNReal.ofReal (‖G x‖ ^ 2)
        ∂volume.withDensity (fun x => ENNReal.ofReal (w x))) ≠ (∞ : ℝ≥0∞)) :
    HasWeakGradientAlong (⊤ : Opens X) L (fun x => w x * g x)
      (fun x => (2 * w x * Real.sqrt (g x)) • G x +
        g x • (InnerProductSpace.toDual ℝ V).symm ((fderiv ℝ w x).comp L)) := by
  let μ : Measure X := volume.withDensity (fun x => ENNReal.ofReal (w x))
  have hμ : μ ≪ volume := withDensity_absolutelyContinuous volume _
  have hback : volume ≪ μ := withDensity_absolutelyContinuous'
    hw.continuous.measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun x => (ENNReal.ofReal_pos.mpr (hw0 x)).ne')
  have hg : Integrable g μ := integrable_of_integral_eq_one hmass
  have hsqrt_meas : AEStronglyMeasurable (fun x => Real.sqrt (g x)) μ :=
    hg.aemeasurable.sqrt.aestronglyMeasurable
  have hsqrt : MemLp (fun x => Real.sqrt (g x)) 2 μ := by
    apply (memLp_two_iff_integrable_sq hsqrt_meas).mpr
    exact hg.congr (hg0.mono fun x hx => (Real.sq_sqrt hx).symm)
  have hG_meas : AEStronglyMeasurable G μ :=
    (locallyIntegrableOn_univ.mp h.2.1).aestronglyMeasurable.mono_ac hμ
  have henergy : (∫⁻ x, ENNReal.ofReal (‖G x‖ ^ 2) ∂μ) ≠ (∞ : ℝ≥0∞) := by
    intro htop
    apply hfinite
    change (4 : ℝ≥0∞) * (∫⁻ x, ENNReal.ofReal (‖G x‖ ^ 2) ∂μ) = (∞ : ℝ≥0∞)
    rw [htop]
    simp
  have hG : MemLp G 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hG_meas).mpr
    exact (lintegral_ofReal_ne_top_iff_integrable (hG_meas.norm.pow 2)
      (Eventually.of_forall fun x => sq_nonneg ‖G x‖)).mp henergy
  have hs := h.weighted_square_of_memLp_withDensity_pos hw hw0 hsqrt hG
  have hg0vol' : ∀ᵐ x ∂volume, 0 ≤ g x := hback.ae_le hg0
  have hg0vol : ∀ᵐ x ∂volume.restrict (⊤ : Opens X), 0 ≤ g x := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hg0vol'
  refine hs.congr_ae ?_ ?_
  · filter_upwards [hg0vol] with x hx
    exact congrArg (w x * ·) (Real.sq_sqrt hx)
  · filter_upwards [hg0vol] with x hx
    rw [Real.sq_sqrt hx]

end SpaceTimeHWI.Analysis

end
