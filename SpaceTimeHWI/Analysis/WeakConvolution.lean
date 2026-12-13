/-
Weak gradients of genuine smooth convolutions.
-/
module

public import SpaceTimeHWI.Analysis.WeakGradient
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Convolution of genuine weak gradients

A reflected compact kernel is a legitimate test in the distributional
derivative relation. Its derivative sign cancels the integration-by-parts
sign, identifying the actual classical derivative of the smoothed density
with the smoothed weak derivative. The original density and weak gradient
need only be locally integrable. These ordinary providers do not assume or
prove the source Fisher square-chain rule.
-/

public section

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology Convolution ContDiff Distributions RealInnerProductSpace

namespace SpaceTimeHWI.Analysis

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]
  [Measure.IsNegInvariant (volume : Measure X)]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {L : V →L[ℝ] X} {r : X → ℝ} {G : X → V}

/-- The directional derivative of an actual compact-kernel convolution is
the actual integral against the derivative of the kernel. -/
theorem fderiv_convolution_apply_eq_integral
    {θ : X → ℝ} (hθ : ContDiff ℝ 1 θ) (hc : HasCompactSupport θ)
    (hr : LocallyIntegrable r volume) (x w : X) :
    fderiv ℝ (θ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] r) x w =
      ∫ y, r y * fderiv ℝ θ (x - y) w := by
  have hcomm : (θ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] r) =
      (r ⋆[ContinuousLinearMap.lsmul ℝ ℝ] θ) := by
    have hsymm : (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip =
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) := by
      apply ContinuousLinearMap.ext
      intro a
      apply ContinuousLinearMap.ext
      intro b
      exact mul_comm b a
    exact convolution_symm (ContinuousLinearMap.lsmul ℝ ℝ) hsymm
  have hd := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hr hθ x
  rw [hcomm, hd.fderiv,
    convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hr (hc.fderiv ℝ)
      (hθ.continuous_fderiv one_ne_zero) x w, convolution_lsmul]
  rfl

omit [FiniteDimensional ℝ X] [BorelSpace X] [Measure.IsNegInvariant (volume : Measure X)]
    [CompleteSpace V] in
/-- The reflected compact kernel is a valid weak-gradient test, and the
two derivative signs cancel in the resulting actual integral identity. -/
theorem HasWeakGradientAlong.integral_reflected_kernel_derivative
    (h : HasWeakGradientAlong (⊤ : Opens X) L r G)
    {θ : X → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (x : X) (v : V) :
    (∫ w, r w * fderiv ℝ θ (x - w) (L v)) = ∫ w, θ (x - w) * ⟪G w, v⟫ := by
  have hθone : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  let ψ : 𝓓((⊤ : Opens X), ℝ) :=
    ⟨fun w => θ (x - w), hθ.comp (contDiff_const.sub contDiff_id),
      hc.comp_homeomorph (Homeomorph.subLeft x), by simp⟩
  have hD (w : X) : fderiv ℝ ψ w (L v) = -(fderiv ℝ θ (x - w) (L v)) := by
    have hd := (hθone.differentiable one_ne_zero (x - w)).hasFDerivAt.comp w
      ((hasFDerivAt_const x w).sub (hasFDerivAt_id w))
    have hd' : HasFDerivAt (fun w => θ (x - w))
        ((fderiv ℝ θ (x - w)).comp (0 - ContinuousLinearMap.id ℝ X)) w := by
      simpa only [Function.comp_def] using hd
    change fderiv ℝ (fun w => θ (x - w)) w (L v) = _
    rw [hd'.fderiv]
    simp only [ContinuousLinearMap.comp_apply, zero_sub, neg_apply,
      ContinuousLinearMap.id_apply, map_neg]
  have hweak := h.2.2 ψ v
  simp only [Opens.coe_top, Measure.restrict_univ] at hweak
  have hleft : (∫ w, r w * fderiv ℝ ψ w (L v)) =
      -(∫ w, r w * fderiv ℝ θ (x - w) (L v)) := by
    simp_rw [hD, mul_neg]
    rw [integral_neg]
  rw [hleft] at hweak
  exact neg_inj.mp hweak

/-- Convolution differentiates the genuine weak gradient. The density is
only locally integrable; all differentiability belongs to the compact kernel. -/
theorem HasWeakGradientAlong.fderiv_convolution
    (h : HasWeakGradientAlong (⊤ : Opens X) L r G)
    {θ : X → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (x : X) (v : V) :
    fderiv ℝ (θ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] r) x (L v) =
      ⟪(θ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] G) x, v⟫ := by
  have hr : LocallyIntegrable r volume := locallyIntegrableOn_univ.mp h.1
  have hG : LocallyIntegrable G volume := locallyIntegrableOn_univ.mp h.2.1
  have hiG : Integrable (fun w => θ (x - w) • G w) volume :=
    convolutionExistsAt_iff_integrable_swap.mp
      (hc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hθ.continuous hG x)
  calc
    _ = ∫ w, r w * fderiv ℝ θ (x - w) (L v) := by
      exact fderiv_convolution_apply_eq_integral (hθ.of_le (by simp)) hc hr x (L v)
    _ = ∫ w, θ (x - w) * ⟪G w, v⟫ := h.integral_reflected_kernel_derivative hθ hc x v
    _ = ⟪(θ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] G) x, v⟫ := by
      rw [convolution_lsmul_swap, real_inner_comm]
      rw [← integral_inner hiG v]
      apply integral_congr_ae
      filter_upwards with w
      rw [inner_smul_right]
      congr 1
      exact real_inner_comm _ _

/-- The actual smooth convolution represents the same weak-gradient
operation, rather than a separately postulated derivative. -/
theorem HasWeakGradientAlong.convolution
    (h : HasWeakGradientAlong (⊤ : Opens X) L r G)
    {θ : X → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) :
    HasWeakGradientAlong (⊤ : Opens X) L
      (θ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] r)
      (θ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] G) := by
  have hr := locallyIntegrableOn_univ.mp h.1
  have hG := locallyIntegrableOn_univ.mp h.2.1
  exact hasWeakGradientAlong_of_contDiff
    (hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hθ.of_le (by simp)) hr)
    (hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hθ hG).continuous
    (h.fderiv_convolution hθ hc)

end SpaceTimeHWI.Analysis

end
