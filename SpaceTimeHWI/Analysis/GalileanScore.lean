/-
The actual weak velocity derivative and ordinary score after smoothing.
-/
module

public import SpaceTimeHWI.Analysis.WeakConvolution
public import SpaceTimeHWI.Analysis.GalileanVelocity
public import SpaceTimeHWI.Analysis.WeightedActionSmoothing
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Abel

/-!
# The ordinary score of Galilean smoothing

The classical velocity gradient of the smoothed density is identified from
its genuine weak velocity gradient. The velocity commutator is the actual
parameter moment already controlled in L2. No spatial derivative or smooth
original density is required. A source-facing Fisher-to-ordinary-score bridge
must still derive the weak derivative relation used by these providers.
-/

public section

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology Convolution ContDiff Distributions RealInnerProductSpace

namespace SpaceTimeHWI.Analysis

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The phase volume is the actual product of the two Euclidean Lebesgue
volumes, hence is additive Haar measure. This proved instance makes the
source's weak velocity derivative available in public theorem statements. -/
instance instIsAddHaarMeasurePhaseVolume : (volume : Measure P).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

private instance phaseVolume_isNegInvariant : (volume : Measure P).IsNegInvariant where
  neg_eq_self := by
    change Measure.map (fun z : P => (-z.1, -z.2)) volume = volume
    simpa [Measure.volume_eq_prod, Prod.map_def] using
      (((volume : Measure V).measurePreserving_neg).prod
        ((volume : Measure V).measurePreserving_neg)).map_eq

/-- The genuine weak velocity gradient gives the actual classical velocity
gradient of a compact smooth convolution. -/
theorem HasWeakGradientAlong.gradient_velocity_convolution
    {r : P → ℝ} {G : P → V}
    (h : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V) r G)
    {θ : P → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (x v : V) :
    gradient (fun w : V => (θ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] r) (x, w)) v =
      (θ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] G) (x, v) := by
  have hr : LocallyIntegrable r volume := locallyIntegrableOn_univ.mp h.1
  have hconv : ContDiff ℝ 1 (θ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] r) :=
    hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hθ.of_le (by simp)) hr
  have hslice : HasFDerivAt
      (fun w : V => (θ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] r) (x, w))
      ((fderiv ℝ (θ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] r) (x, v)).comp
        (ContinuousLinearMap.inr ℝ V V)) v := by
    simpa only [Function.comp_def] using
      (hconv.differentiable one_ne_zero (x, v)).hasFDerivAt.comp v
        (hasFDerivAt_prodMk_right x v)
  apply ext_inner_right ℝ
  intro a
  rw [inner_gradient_left, hslice.fderiv, ContinuousLinearMap.comp_apply]
  exact h.fderiv_convolution hθ hc (x, v) a

/-- Smoothness of the actual scaled Galilean kernel follows from its
literal scalar dilation and shear. -/
theorem contDiff_scaled_galilean_kernel {θ : P → ℝ} (hθ : ContDiff ℝ ∞ θ) (ε t : ℝ) :
    ContDiff ℝ ∞ (fun y : P => scaledPhaseKernel θ ε (y.1 - t • y.2, y.2)) := by
  exact contDiff_const.mul (hθ.comp (ContDiff.const_smul ε⁻¹
    ((contDiff_fst.sub (ContDiff.const_smul t contDiff_snd)).prodMk contDiff_snd)))

/-- The actual ordinary score of the smoothed density is the convolution
of the genuine weak score plus the actual velocity moment. Every integral
split is justified by compact support and local integrability. -/
theorem galilean_score_identity_of_weak_gradient
    {k : P → ℝ} (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    {r : Z → ℝ} (t : ℝ) {G : P → V}
    (hweak : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
      (fun w => r (t, w)) G) (z : P) :
    gradient (fun v : V =>
      ((fun y : P => k (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => r (t, w))) (z.1, v)) z.2 +
      (((fun y : P => k (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => r (t, w))) z) • z.2 =
      ((fun y : P => k (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => G w + r (t, w) • w.2)) z + galileanVelocityMoment k r (t, z) := by
  let kt (y : P) := k (y.1 - t • y.2, y.2)
  have hkt : ContDiff ℝ ∞ kt := hk.comp
    ((contDiff_fst.sub (ContDiff.const_smul t contDiff_snd)).prodMk contDiff_snd)
  have hct : HasCompactSupport kt := hc.comp_homeomorph (galileanShear t).symm
  have hr : LocallyIntegrable (fun w => r (t, w)) volume := locallyIntegrableOn_univ.mp hweak.1
  have hG : LocallyIntegrable G volume := locallyIntegrableOn_univ.mp hweak.2.1
  have hiG := hct.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hkt.continuous hG z
  have hiV := hct.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hkt.continuous
    (LocallyIntegrable.smul_continuous continuous_snd hr) z
  have hgrad := hweak.gradient_velocity_convolution hkt hct z.1 z.2
  have hmoment := galilean_velocity_commutator_eq_moment hk.continuous hc t hr z
  change gradient (fun v : V => (kt ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
      (fun w => r (t, w))) (z.1, v)) z.2 +
    ((kt ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (t, w))) z) • z.2 =
    (kt ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (G + fun w => r (t, w) • w.2)) z + _
  rw [hgrad, hiG.distrib_add hiV, ← hmoment]
  abel

/-- If the ordinary score is represented through a genuine weak velocity
derivative, smoothing gives its classical gradient expression plus the
explicit velocity moment. The displayed weak relation still has to be
derived from the square-root Fisher hypotheses at the source interface. -/
theorem galilean_score_identity_of_weak_score
    {k : P → ℝ} (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    {r : Z → ℝ} {S : Z → V} (t : ℝ)
    (hweak : HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
      (fun w => r (t, w)) (fun w => S (t, w) - r (t, w) • w.2)) (z : P) :
    gradient (fun v : V =>
      ((fun y : P => k (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => r (t, w))) (z.1, v)) z.2 +
      (((fun y : P => k (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => r (t, w))) z) • z.2 =
      ((fun y : P => k (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => S (t, w))) z + galileanVelocityMoment k r (t, z) := by
  simpa only [sub_add_cancel] using galilean_score_identity_of_weak_gradient hk hc t hweak z

/-- Actual normalized ordinary scores converge in global L2 along the full
positive-scale limit. The weak derivative premise identifies the literal
classical smoothed score; both its convolution convergence and its vanishing
velocity correction are proved. No convergence premise is imposed. -/
theorem tendsto_normalized_galilean_score_zero_right
    {ν : Measure ℝ} [SFinite ν] [IsLocallyFiniteMeasure ν]
    {θ : P → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (hθn : ∀ y, 0 ≤ θ y) (hmass : ∫ y, θ y = 1)
    {r : Z → ℝ} (hr : Integrable r (ν.prod volume))
    (hrn : ∀ᵐ z ∂ν.prod volume, 0 ≤ r z)
    {S : Z → V} (hS : AEStronglyMeasurable S (ν.prod volume))
    (hfinite : (∫⁻ z, (‖S z‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (r z) ∂ν.prod volume) ≠ ⊤)
    (hweak : ∀ᵐ t ∂ν, HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
      (fun w => r (t, w)) (fun w => S (t, w) - r (t, w) • w.2)) :
    Tendsto (fun ε : ℝ => eLpNorm (fun z : Z =>
      (Real.sqrt (((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2))⁻¹ •
      (gradient (fun v : V =>
        ((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) (z.2.1, v)) z.2.2 +
        (((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2) • z.2.2) -
      (Real.sqrt (r z))⁻¹ • S z) 2 (ν.prod volume)) (𝓝[>] 0) (𝓝 0) := by
  let k (ε t : ℝ) (y : P) := scaledPhaseKernel θ ε (y.1 - t • y.2, y.2)
  let R (ε : ℝ) (z : Z) :=
    (k ε z.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2
  let C (ε : ℝ) (z : Z) :=
    (k ε z.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => S (z.1, w))) z.2
  let A (ε : ℝ) (z : Z) := (Real.sqrt (R ε z))⁻¹ • C ε z - (Real.sqrt (r z))⁻¹ • S z
  let D (ε : ℝ) (z : Z) :=
    (Real.sqrt (R ε z))⁻¹ • galileanVelocityMoment (scaledPhaseKernel θ ε) r z
  have hconv : Tendsto (fun ε : ℝ => eLpNorm (A ε) 2 (ν.prod volume))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_normalized_galilean_convolution_zero_right hθ.continuous hc hθn hmass hr hrn hS hfinite
  have hmoment : Tendsto (fun ε : ℝ => eLpNorm (D ε) 2 (ν.prod volume))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_normalized_galilean_velocity_moment_zero_right hθ.continuous hc hθn hmass hr hrn
  have hsum : Tendsto (fun ε : ℝ => eLpNorm (A ε + D ε) 2 (ν.prod volume))
      (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (a := (0 : ℝ≥0∞)) tendsto_const_nhds
      (by simpa only [add_zero] using hconv.add hmoment) (fun _ => bot_le)
    intro ε
    exact eLpNorm_add_le (by norm_num)
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply eLpNorm_congr_ae
  have hgood : ∀ᵐ z : Z ∂ν.prod volume,
      HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
        (fun w => r (z.1, w)) (fun w => S (z.1, w) - r (z.1, w) • w.2) :=
    Measure.quasiMeasurePreserving_fst.ae hweak
  filter_upwards [hgood] with z hz
  have hkernel : ContDiff ℝ ∞ (scaledPhaseKernel θ ε) :=
    contDiff_const.mul (hθ.comp (ContDiff.const_smul ε⁻¹ contDiff_id))
  have hsupport : HasCompactSupport (scaledPhaseKernel θ ε) :=
    (hc.comp_smul (inv_ne_zero hε.ne')).mul_left
  have hidentity := galilean_score_identity_of_weak_score hkernel hsupport z.1 hz z.2
  dsimp only [A, D, C, R, k, Pi.add_apply]
  rw [show gradient (fun v : V =>
      ((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) (z.2.1, v)) z.2.2 +
      (((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2) • z.2.2 = _ from hidentity]
  simp only [smul_add, scaledPhaseKernel, Prod.mk.eta]
  abel

end SpaceTimeHWI.Analysis

end
