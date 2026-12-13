/-
The actual smooth multiplier rule for a weak directional gradient.
-/
module

public import SpaceTimeHWI.Analysis.WeakGradient
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth multiplication of genuine weak gradients

The selected directions remain those of the original linear map. The added
field is the actual Riesz representative of the smooth multiplier's
derivative along those directions. This supplies compact localization for
weak-gradient approximation, without requiring any smoothness of the
original function or its weak gradient.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter TopologicalSpace
open scoped Distributions RealInnerProductSpace ContDiff

namespace SpaceTimeHWI.Analysis

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Multiplication by a smooth scalar function gives the actual weak
product gradient. The added field is the Riesz representative of the
weight's classical derivative along the same selected directions. -/
theorem HasWeakGradientAlong.mul_smooth {Ω : Opens X} {L : V →L[ℝ] X}
    {u w : X → ℝ} {G : X → V} (h : HasWeakGradientAlong Ω L u G)
    (hw : ContDiff ℝ ∞ w) :
    HasWeakGradientAlong Ω L (fun x => w x * u x)
      (fun x => w x • G x +
        u x • (InnerProductSpace.toDual ℝ V).symm ((fderiv ℝ w x).comp L)) := by
  let H : X → V := fun x =>
    (InnerProductSpace.toDual ℝ V).symm ((fderiv ℝ w x).comp L)
  have hH : Continuous H :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp
      ((hw.continuous_fderiv (by simp)).clm_comp_const L)
  refine ⟨h.1.continuousOn_mul hw.continuous.continuousOn
      Ω.isOpen.isLocallyClosed,
    (h.2.1.continuousOn_smul Ω.isOpen.isLocallyClosed
      hw.continuous.continuousOn).add
      (h.1.smul_continuousOn Ω.isOpen.isLocallyClosed hH.continuousOn), ?_⟩
  intro φ v
  obtain ⟨hG, -, huDw, heq⟩ := h.weighted_test hw φ v
  have hsum : (∫ x in Ω, φ x * ⟪w x • G x + u x • H x, v⟫) =
      (∫ x in Ω, w x * φ x * ⟪G x, v⟫) +
        ∫ x in Ω, u x * φ x * fderiv ℝ w x (L v) := by
    calc
      _ = ∫ x in Ω, (w x * φ x * ⟪G x, v⟫ +
          u x * φ x * fderiv ℝ w x (L v)) := by
        apply integral_congr_ae
        filter_upwards with x
        simp only [inner_add_left, inner_smul_left, conj_trivial, H,
          InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply]
        ring
      _ = _ := integral_add hG huDw
  change (∫ x in Ω, w x * u x * fderiv ℝ φ x (L v)) =
    -(∫ x in Ω, φ x * ⟪w x • G x + u x • H x, v⟫)
  rw [hsum]
  linarith

end SpaceTimeHWI.Analysis

end
