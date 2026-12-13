/-
Genuine L2 membership of the literal Galilean smoothed normalized fields.
-/
module

public import SpaceTimeHWI.Analysis.GalileanFields
public import SpaceTimeHWI.Analysis.GalileanScore

/-!
# Membership of the actual normalized approximants

Finite source action and normalization give global L2 membership of every
positive-scale uncorrected normalized convolution. The literal force-corrected
current has local L2 membership at every positive scale at most one. The
literal classical ordinary score has global L2 membership at every positive
scale, using its genuine weak-gradient identity and the actual velocity-moment
correction.

These results make the function-space membership of the already convergent
normalized approximants explicit. They introduce no action, derivative, or
convergence premise beyond the ordinary finite-action/weak-score input packet.
The original narrow Gibbs curve supplies that packet in separate source
bridges. These are ordinary providers, not numbered source conclusions.
-/

public section

set_option autoImplicit false
open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal ContDiff Convolution Topology

namespace SpaceTimeHWI.Analysis

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- Every positive-scale actual normalized Galilean current belongs to L2. -/
theorem memLp_normalized_galilean_convolution
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {ν : Measure ℝ} [SFinite ν]
    {θ : P → ℝ} (hθ : Continuous θ) (hc : HasCompactSupport θ)
    (hθn : ∀ y, 0 ≤ θ y) (hmass : ∫ y, θ y = 1)
    {r : Z → ℝ} (hr : Integrable r (ν.prod volume))
    (hrn : ∀ᵐ z ∂ν.prod volume, 0 ≤ r z)
    {B : Z → F} (hB : AEStronglyMeasurable B (ν.prod volume))
    (hfinite : (∫⁻ z, (‖B z‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (r z) ∂ν.prod volume) ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun z : Z =>
      (Real.sqrt (((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2))⁻¹ •
      (((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => B (z.1, w))) z.2)) 2 (ν.prod volume) := by
  let R : Z → ℝ := fun z =>
    ((fun y : P => scaledPhaseKernel θ ε (y.1 - z.1 • y.2, y.2))
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2
  let C : Z → F := fun z =>
    ((fun y : P => scaledPhaseKernel θ ε (y.1 - z.1 • y.2, y.2))
      ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => B (z.1, w))) z.2
  have hBi : Integrable B (ν.prod volume) := integrable_field_of_real_action hr hrn hB hfinite
  have hk : Integrable (scaledPhaseKernel θ ε) volume :=
    integrable_scaledPhaseKernel (hθ.integrable_of_hasCompactSupport hc) hε
  have hRi : Integrable R (ν.prod volume) := integrable_galilean_convolution hk hr
  have hCi : Integrable C (ν.prod volume) := integrable_galilean_convolution hk hBi
  have hRn : ∀ᵐ z ∂ν.prod volume, 0 ≤ R z := by
    simpa only [R, galilean_convolution_eq_average, smul_eq_mul] using
      ae_nonneg_weighted_average continuous_galileanTranslation.measurable
        (measurePreserving_galileanTranslation ν)
        (Eventually.of_forall (scaledPhaseKernel_nonneg hθn hε)) hrn
  have hupper := lintegral_action_galilean_convolution_le hk
    (Eventually.of_forall (scaledPhaseKernel_nonneg hθn hε))
    (integral_scaledPhaseKernel hmass hε) hr hrn hBi
  exact memLp_inv_sqrt_smul_of_real_action hRi.aemeasurable hRn hCi.aestronglyMeasurable
    (ne_top_of_le_ne_top hfinite hupper)

/-- The full force-corrected normalized current belongs to local L2 at every
sufficiently small positive scale, as needed for its genuine L2 limit. -/
theorem memLp_normalized_galilean_corrected_current
    {U : V → ℝ} (hU : ContDiff ℝ ∞ U)
    {θ : P → ℝ} (hθ : Continuous θ) (hc : HasCompactSupport θ)
    (hθn : ∀ y, 0 ≤ θ y) (hmass : ∫ y, θ y = 1)
    {Q : Set P} (hQ : IsCompact Q) {T : ℝ} (hT : 0 ≤ T)
    {r : Z → ℝ}
    (hr : Integrable r (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume))
    (hrn : ∀ᵐ z ∂((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume, 0 ≤ r z)
    {B : Z → V}
    (hB : AEStronglyMeasurable B (((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume))
    (hfinite : (∫⁻ z, (‖B z‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (r z)
      ∂((volume : Measure ℝ).restrict (Ioo 0 T)).prod volume) ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) (hεone : ε ≤ 1) :
    MemLp (fun z : Z =>
      (Real.sqrt (((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2))⁻¹ •
      ((((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => B (z.1, w))) z.2) +
        (((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2) • gradient U z.2.1 -
        ((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w) • gradient U w.1)) z.2))
      2 (((volume : Measure ℝ).restrict (Ioo 0 T)).prod (volume.restrict Q)) := by
  let ν := (volume : Measure ℝ).restrict (Ioo 0 T)
  let μ := ν.prod (volume : Measure P)
  let μQ := ν.prod ((volume : Measure P).restrict Q)
  let k (t : ℝ) (y : P) := scaledPhaseKernel θ ε (y.1 - t • y.2, y.2)
  let R (z : Z) := (k z.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2
  let C (z : Z) := (k z.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => B (z.1, w))) z.2
  let E (z : Z) := galileanForceError (scaledPhaseKernel θ ε) r (gradient U) z
  have hconv : MemLp (fun z => (Real.sqrt (R z))⁻¹ • C z) 2 μ :=
    memLp_normalized_galilean_convolution hθ hc hθn hmass hr hrn hB hfinite hε
  have hlocal : MemLp (fun z => (Real.sqrt (R z))⁻¹ • C z) 2 μQ :=
    hconv.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have htime : ∀ᵐ t ∂ν, t ∈ Icc 0 T :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => ⟨ht.1.le, ht.2.le⟩
  have hmeasure : μ.restrict (Prod.snd ⁻¹' Q) = μQ := by
    dsimp only [μ, μQ]
    rw [← Set.univ_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  obtain ⟨_, _, hbound⟩ := exists_galilean_force_error_l2_bound
    ((contDiff_gradient_of_smooth hU).of_le (by simp)) hθ hc hθn hmass hQ hT htime hr hrn
  have herror : MemLp (fun z => (Real.sqrt (R z))⁻¹ • E z) 2 μQ := by
    have hh := (hbound ε hε hεone).1
    change MemLp (fun z => (Real.sqrt (R z))⁻¹ • E z) 2 (μ.restrict (Prod.snd ⁻¹' Q)) at hh
    rw [hmeasure] at hh
    exact hh
  apply (memLp_congr_ae ?_).mp (hlocal.add herror)
  filter_upwards with z
  simp only [Pi.add_apply]
  dsimp only [C, E, R, k, galileanForceError, scaledPhaseKernel]
  simp only [smul_add, smul_sub]
  abel

/-- The literal classical smoothed ordinary score belongs to global L2 after
normalization at every positive scale. Its weak derivative identity is used
to identify the convolution plus the genuine velocity-moment correction. -/
theorem memLp_normalized_galilean_score
    {ν : Measure ℝ} [SFinite ν]
    {θ : P → ℝ} (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (hθn : ∀ y, 0 ≤ θ y) (hmass : ∫ y, θ y = 1)
    {r : Z → ℝ} (hr : Integrable r (ν.prod volume))
    (hrn : ∀ᵐ z ∂ν.prod volume, 0 ≤ r z)
    {S : Z → V} (hS : AEStronglyMeasurable S (ν.prod volume))
    (hfinite : (∫⁻ z, (‖S z‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (r z) ∂ν.prod volume) ≠ ⊤)
    (hweak : ∀ᵐ t ∂ν, HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
      (fun w => r (t, w)) (fun w => S (t, w) - r (t, w) • w.2))
    {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun z : Z =>
      (Real.sqrt (((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2))⁻¹ •
      (gradient (fun v : V =>
        ((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) (z.2.1, v)) z.2.2 +
        (((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2) • z.2.2))
      2 (ν.prod volume) := by
  let k (t : ℝ) (y : P) := scaledPhaseKernel θ ε (y.1 - t • y.2, y.2)
  let R (z : Z) := (k z.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2
  let C (z : Z) := (k z.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => S (z.1, w))) z.2
  let D (z : Z) := galileanVelocityMoment (scaledPhaseKernel θ ε) r z
  have hconv : MemLp (fun z => (Real.sqrt (R z))⁻¹ • C z) 2 (ν.prod volume) :=
    memLp_normalized_galilean_convolution hθ.continuous hc hθn hmass hr hrn hS hfinite hε
  obtain ⟨_, _, hbound⟩ := exists_galilean_velocity_moment_l2_bound
    hθ.continuous hc hθn hmass hr hrn
  have hmoment : MemLp (fun z => (Real.sqrt (R z))⁻¹ • D z) 2 (ν.prod volume) :=
    (hbound ε hε).1
  apply (memLp_congr_ae ?_).mp (hconv.add hmoment)
  have hgood : ∀ᵐ z : Z ∂ν.prod volume,
      HasWeakGradientAlong (⊤ : Opens P) (ContinuousLinearMap.inr ℝ V V)
        (fun w => r (z.1, w)) (fun w => S (z.1, w) - r (z.1, w) • w.2) :=
    Measure.quasiMeasurePreserving_fst.ae hweak
  filter_upwards [hgood] with z hz
  have hkernel : ContDiff ℝ ∞ (scaledPhaseKernel θ ε) :=
    contDiff_const.mul (hθ.comp (ContDiff.const_smul ε⁻¹ contDiff_id))
  have hsupport : HasCompactSupport (scaledPhaseKernel θ ε) :=
    (hc.comp_smul (inv_ne_zero hε.ne')).mul_left
  have hid := galilean_score_identity_of_weak_score hkernel hsupport z.1 hz z.2
  dsimp only [C, D, R, k, Pi.add_apply]
  rw [show gradient (fun v : V =>
      ((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) (z.2.1, v)) z.2.2 +
      (((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2) • z.2.2 = _ from hid]
  simp only [smul_add, scaledPhaseKernel, Prod.mk.eta]

end SpaceTimeHWI.Analysis

end
