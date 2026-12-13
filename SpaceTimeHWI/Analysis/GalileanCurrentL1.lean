/-
Actual local L1 convergence of the corrected Galilean current.
-/
module

public import SpaceTimeHWI.Analysis.GalileanFields
public import SpaceTimeHWI.Analysis.NormalizedCurrentL1

/-!
# The unnormalized corrected-current limit

The actual Galilean density limit gives the square-root L2 limit. The
proved normalized corrected-current limit then recovers the actual current
in L1. Its required vacuum identity is derived: finite action gives zero
uncorrected smoothed current at zero smoothed density, while the local force
increment bound gives zero force correction there.

No global force integrability or Hessian bound is imposed, and no current
convergence or vacuum hypothesis is supplied by the caller. Integrability
of the corrected current is proved on the positive-scale tail.
-/

public section
set_option autoImplicit false

open MeasureTheory Filter
open scoped ContDiff Convolution ENNReal Topology

namespace SpaceTimeHWI.Analysis

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

/-- The literal corrected Galilean current converges in L1 on every compact
phase region along the full positive-scale limit. Its vacuum compatibility
and eventual genuine integrability are conclusions of the construction. -/
theorem eventually_integrable_and_tendsto_galilean_current_local_zero_right
    {U : V → ℝ} (hU : ContDiff ℝ ∞ U)
    {θ : P → ℝ} (hθ : Continuous θ) (hcθ : HasCompactSupport θ)
    (hθ0 : ∀ z, 0 ≤ θ z) (hmass : ∫ z, θ z = 1)
    {Q : Set P} (hQ : IsCompact Q) {T : ℝ} (hT : 0 ≤ T)
    {r : Z → ℝ}
    (hr : Integrable r (((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume))
    (hr0 : ∀ᵐ z ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume, 0 ≤ r z)
    {B : Z → V}
    (hB : AEStronglyMeasurable B (((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume))
    (hfinite : (∫⁻ z, (‖B z‖₊ : ℝ≥0∞) ^ 2 / ENNReal.ofReal (r z)
      ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume) ≠ ⊤) :
    let k : ℝ → ℝ → P → ℝ := fun ε t y =>
      (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - t • y.2, y.2))
    let R : ℝ → Z → ℝ := fun ε z =>
      (k ε z.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun y => r (z.1, y))) z.2
    let F : ℝ → Z → V := fun ε z =>
      (k ε z.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun y => B (z.1, y))) z.2 +
        R ε z • gradient U z.2.1 -
        (k ε z.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun y => r (z.1, y) • gradient U y.1)) z.2
    let μQ := ((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod (volume.restrict Q)
    Integrable B μQ ∧ (∀ᶠ ε : ℝ in 𝓝[>] 0, Integrable (F ε) μQ) ∧
    Tendsto (fun ε : ℝ => ∫ z, ‖F ε z - B z‖ ∂μQ) (𝓝[>] 0) (𝓝 0) := by
  intro k R F μQ
  let ν := (volume : Measure ℝ).restrict (Set.Ioo 0 T)
  let μ := ν.prod (volume : Measure P)
  let ε : {a : ℝ // 0 < a} → ℝ := Subtype.val
  let l : Filter {a : ℝ // 0 < a} := comap ε (𝓝 0)
  have hconv : Tendsto ε l (𝓝 0) := tendsto_comap
  have hεwithin : Tendsto ε l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hconv, Eventually.of_forall Subtype.property⟩
  have hμ : μQ ≤ μ := Measure.prod_mono le_rfl Measure.restrict_le_self
  let C : ℝ → Z → V := fun a z =>
    (k a z.1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun y => B (z.1, y))) z.2
  let E : ℝ → Z → V := fun a => galileanForceError (scaledPhaseKernel θ a) r (gradient U)
  have hF (a : ℝ) (z : Z) : F a z = C a z + E a z := add_sub_assoc _ _ _
  have hBi : Integrable B μ := integrable_field_of_real_action hr hr0 hB hfinite
  have hk (a : {a : ℝ // 0 < a}) : Integrable (scaledPhaseKernel θ (ε a)) volume :=
    integrable_scaledPhaseKernel (hθ.integrable_of_hasCompactSupport hcθ) a.property
  have hRi (a : {a : ℝ // 0 < a}) : Integrable (R (ε a)) μ :=
    integrable_galilean_convolution (hk a) hr
  have hCi (a : {a : ℝ // 0 < a}) : Integrable (C (ε a)) μ :=
    integrable_galilean_convolution (hk a) hBi
  have hRn (a : {a : ℝ // 0 < a}) : ∀ᵐ z ∂μ, 0 ≤ R (ε a) z := by
    change ∀ᵐ z : Z ∂μ, 0 ≤
      ((fun y : P => scaledPhaseKernel θ (ε a) (y.1 - z.1 • y.2, y.2))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun y => r (z.1, y))) z.2
    simpa only [galilean_convolution_eq_average, smul_eq_mul] using
      ae_nonneg_weighted_average (ν := (volume : Measure P)) continuous_galileanTranslation.measurable
        (measurePreserving_galileanTranslation ν)
        (Eventually.of_forall (scaledPhaseKernel_nonneg hθ0 a.property)) hr0
  have hCzero (a : {a : ℝ // 0 < a}) : ∀ᵐ z ∂μ, R (ε a) z = 0 → C (ε a) z = 0 := by
    have hupper := lintegral_action_galilean_convolution_le (hk a)
      (Eventually.of_forall (scaledPhaseKernel_nonneg hθ0 a.property))
      (integral_scaledPhaseKernel hmass a.property) hr hr0 hBi
    exact ae_zero_of_real_action_ne_top (hRi a).aemeasurable (hRn a)
      (hCi a).aestronglyMeasurable (ne_of_lt (hupper.trans_lt (lt_top_iff_ne_top.mpr hfinite)))
  obtain ⟨D, _hD, hbound⟩ :=
    exists_uniform_galilean_gradient_commutator_bound hU hθ hcθ hθ0 hQ hT
  have htime : ∀ᵐ z : Z ∂μ, z.1 ∈ Set.Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ ht => ⟨ht.1.le, ht.2.le⟩)
  have hslice : ∀ᵐ z : Z ∂μ, Integrable (fun y => r (z.1, y)) volume :=
    Measure.quasiMeasurePreserving_fst.ae hr.prod_right_ae
  have hslicen : ∀ᵐ z : Z ∂μ, ∀ᵐ y ∂volume, 0 ≤ r (z.1, y) :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod hr0)
  have hmemQ : ∀ᵐ z : Z ∂μQ, z.2 ∈ Q :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hQ.measurableSet)
  have hzero : ∀ᶠ a in l, ∀ᵐ z ∂μQ, R (ε a) z = 0 → F (ε a) z = 0 := by
    filter_upwards [hconv.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 from zero_lt_one))]
      with a ha
    filter_upwards [ae_mono hμ (hCzero a), ae_mono hμ htime, ae_mono hμ hslice,
      ae_mono hμ hslicen, hmemQ] with z hzC hzt hzr hzn hzQ
    intro hz
    have hE := hbound (ε a) a.property ha.le z.1 hzt (fun y => r (z.1, y)) hzr hzn z.2 hzQ
    change ‖E (ε a) z‖ ≤ (D * ε a) * R (ε a) z at hE
    rw [hz, mul_zero] at hE
    rw [hF, hzC hz, norm_le_zero_iff.mp hE, add_zero]
  have hglobal : Tendsto (fun a => ∫ z, ‖R (ε a) z - r z‖ ∂μ) l (𝓝 0) :=
    (tendsto_integral_norm_scaled_galilean_convolution hθ hcθ hθ0 hmass hr).comp hεwithin
  have hlocal : Tendsto (fun a => ∫ z, ‖R (ε a) z - r z‖ ∂μQ) l (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) _ hglobal
    intro a
    exact integral_mono_measure hμ (Eventually.of_forall fun _ => norm_nonneg _)
      ((hRi a).sub hr).norm
  have hnorm : Tendsto (fun a => eLpNorm (fun z : Z =>
      (Real.sqrt (R (ε a) z))⁻¹ • F (ε a) z - (Real.sqrt (r z))⁻¹ • B z) 2 μQ) l (𝓝 0) :=
    (tendsto_normalized_galilean_corrected_current_zero_right
      hU hθ hcθ hθ0 hmass hQ hT hr hr0 hB hfinite).comp hεwithin
  have hout := eventually_integrable_and_tendsto_l1_of_normalized_fields
    (fun a => (hRi a).mono_measure hμ) (hr.mono_measure hμ)
    (fun a => ae_mono hμ (hRn a)) (ae_mono hμ hr0) hlocal hzero
    (ae_mono hμ (ae_zero_of_real_action_ne_top hr.aemeasurable hr0 hB hfinite))
    (MemLp.mono_measure hμ (memLp_inv_sqrt_smul_of_real_action hr.aemeasurable hr0 hB hfinite)) hnorm
  have hmap : map ε l = 𝓝[>] (0 : ℝ) := by
    have hrange : Set.range (Subtype.val : {a : ℝ // 0 < a} → ℝ) = Set.Ioi 0 := by
      ext a
      exact ⟨fun ⟨b, hb⟩ => hb ▸ b.property, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩
    dsimp only [l, ε]
    rw [map_comap, hrange]
    rfl
  refine ⟨hout.1, ?_, ?_⟩
  · rw [← hmap]
    exact hout.2.1
  · rw [← hmap]
    exact tendsto_map'_iff.mpr hout.2.2

end SpaceTimeHWI.Analysis

end
