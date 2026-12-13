/-
The actual compact-local force correction vanishes in L2.
-/
module

public import SpaceTimeHWI.Analysis.GalileanForce
public import SpaceTimeHWI.Analysis.NormalizedError
public import SpaceTimeHWI.Analysis.WeightedActionAveraging
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Strong L2 control of the local force correction

The force convolution is jointly measurable even when the unbounded force
times the density is not globally integrable. Measurability follows from the
actual parameter integral and the measure-preserving Galilean translations;
existence of the convolution at almost every time and every phase point is
proved separately using the compact kernel. The local increment estimate
then bounds its literal normalized error by `C epsilon` in L2.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology Convolution ContDiff

namespace SpaceTimeHWI.Analysis

section Average

variable {P X F : Type*} [MeasurableSpace P] [MeasurableSpace X]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {ν : Measure P} {μ : Measure X} [SFinite ν] [SFinite μ]
variable {A : P → X → X} {k : P → ℝ} {f : X → F}

/-- The actual parameter average is jointly measurable without an
integrability assumption on the original field. -/
theorem aestronglyMeasurable_measurePreserving_average
    (hA : Measurable (Function.uncurry A))
    (hmp : ∀ p, MeasurePreserving (A p) μ μ)
    (hk : AEStronglyMeasurable k ν) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => ∫ p, k p • f (A p x) ∂ν) μ := by
  have hskew : MeasurePreserving (fun z : P × X => (z.1, A z.1 z.2))
      (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product hA
      (Eventually.of_forall fun p => (hmp p).map_eq)
  have hmap : QuasiMeasurePreserving (fun z : X × P => A z.2 z.1) (μ.prod ν) μ :=
    Measure.quasiMeasurePreserving_snd.comp
      (hskew.comp Measure.measurePreserving_swap).quasiMeasurePreserving
  exact (hk.comp_snd.smul (hf.comp_quasiMeasurePreserving hmap)).integral_prod_right'

/-- Fubini and the proved measure-preserving change of variables give the
actual integral of an integrable weighted average. -/
theorem integral_measurePreserving_average [CompleteSpace F]
    (hA : Measurable (Function.uncurry A))
    (hmp : ∀ p, MeasurePreserving (A p) μ μ)
    (hk : Integrable k ν) (hf : Integrable f μ) :
    (∫ x, (∫ p, k p • f (A p x) ∂ν) ∂μ) = (∫ p, k p ∂ν) • (∫ x, f x ∂μ) := by
  have hi := integrable_smul_measurePreserving_integrand hA hmp hk hf
  calc
    _ = ∫ p, (∫ x, k p • f (A p x) ∂μ) ∂ν := integral_integral_swap hi.swap
    _ = ∫ p, k p • (∫ x, f x ∂μ) ∂ν := by
      apply integral_congr_ae
      filter_upwards with p
      rw [integral_smul]
      congr 1
      have hm : AEStronglyMeasurable f (Measure.map (A p) μ) := by
        rw [(hmp p).map_eq]
        exact hf.aestronglyMeasurable
      simpa only [(hmp p).map_eq] using
        (integral_map (hmp p).measurable.aemeasurable hm).symm
    _ = _ := integral_smul_const k (∫ x, f x ∂μ)

end Average

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The literal force correction for a base Galilean kernel. -/
@[expose] noncomputable def galileanForceError (k : P → ℝ) (r : Z → ℝ)
    (G : V → F) (z : Z) : F :=
  (((fun y : P => k (y.1 - z.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
      (fun w => r (z.1, w))) z.2) • G z.2.1 -
    ((fun y : P => k (y.1 - z.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
      (fun w => r (z.1, w) • G w.1)) z.2

/-- Joint measurability of the actual force correction requires only
measurability of the density and continuity of the force. -/
theorem aestronglyMeasurable_galileanForceError {ν : Measure ℝ} [SFinite ν]
    {k : P → ℝ} (hk : AEStronglyMeasurable k volume)
    {r : Z → ℝ} (hr : AEStronglyMeasurable r (ν.prod volume))
    {G : V → F} (hG : Continuous G) :
    AEStronglyMeasurable (galileanForceError k r G) (ν.prod volume) := by
  have hforce : AEStronglyMeasurable (fun z : Z => r z • G z.2.1) (ν.prod volume) :=
    hr.smul (hG.comp continuous_snd.fst).aestronglyMeasurable
  have hdensity := aestronglyMeasurable_measurePreserving_average
    continuous_galileanTranslation.measurable (measurePreserving_galileanTranslation ν) hk hr
  have hcurrent := aestronglyMeasurable_measurePreserving_average
    continuous_galileanTranslation.measurable (measurePreserving_galileanTranslation ν) hk hforce
  apply ((hdensity.smul (hG.comp continuous_snd.fst).aestronglyMeasurable).sub hcurrent).congr
  filter_upwards with z
  change (∫ y, k y • r (galileanTranslation y z)) • G z.2.1 -
    (∫ y, k y • (r (galileanTranslation y z) • G (galileanTranslation y z).2.1)) =
      galileanForceError k r G z
  dsimp only [galileanForceError]
  rw [galilean_convolution_eq_average k r z.1 z.2,
    galilean_convolution_eq_average k (fun z : Z => r z • G z.2.1) z.1 z.2]

/-- On a compact phase set and a bounded time interval, the actual
normalized force correction belongs to L2 and is bounded by `C epsilon`
times the square root of the original total mass. -/
theorem exists_galilean_force_error_l2_bound [CompleteSpace F]
    {ν : Measure ℝ} [SFinite ν] {G : V → F} (hG : ContDiff ℝ 1 G)
    {θ : P → ℝ} (hθ : Continuous θ) (hc : HasCompactSupport θ)
    (hθn : ∀ y, 0 ≤ θ y) (hmass : ∫ y, θ y = 1)
    {Q : Set P} (hQ : IsCompact Q) {T : ℝ} (hT : 0 ≤ T)
    (htime : ∀ᵐ t ∂ν, t ∈ Set.Icc 0 T)
    {r : Z → ℝ} (hr : Integrable r (ν.prod volume))
    (hrn : ∀ᵐ z ∂ν.prod volume, 0 ≤ r z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      let q := fun z : Z =>
        (Real.sqrt (((fun y : P => scaledPhaseKernel θ ε (y.1 - z.1 • y.2, y.2))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2))⁻¹ •
          galileanForceError (scaledPhaseKernel θ ε) r G z
      MemLp q 2 ((ν.prod volume).restrict (Prod.snd ⁻¹' Q)) ∧
        eLpNorm q 2 ((ν.prod volume).restrict (Prod.snd ⁻¹' Q)) ≤
          ENNReal.ofReal ((C * ε) * Real.sqrt (∫ z, r z ∂ν.prod volume)) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_uniform_galilean_force_commutator_bound hG hθ hc hθn hQ hT
  refine ⟨C, hC, ?_⟩
  intro ε hε hεone
  let k := scaledPhaseKernel θ ε
  let R (z : Z) : ℝ :=
    ((fun y : P => k (y.1 - z.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
      (fun w => r (z.1, w))) z.2
  let μ := ν.prod (volume : Measure P)
  let μQ := μ.restrict (Prod.snd ⁻¹' Q)
  have hk : Integrable k volume :=
    integrable_scaledPhaseKernel (hθ.integrable_of_hasCompactSupport hc) hε
  have hRi : Integrable R μ := integrable_galilean_convolution hk hr
  have hRn : ∀ᵐ z ∂μ, 0 ≤ R z := by
    simpa only [R, galilean_convolution_eq_average, smul_eq_mul] using
      ae_nonneg_weighted_average continuous_galileanTranslation.measurable
        (measurePreserving_galileanTranslation ν)
        (Eventually.of_forall (scaledPhaseKernel_nonneg hθn hε)) hrn
  have hRmass : (∫ z, R z ∂μ) = ∫ z, r z ∂μ := by
    calc
      _ = (∫ y, k y) • (∫ z, r z ∂μ) := by
        simpa only [R, galilean_convolution_eq_average] using
          integral_measurePreserving_average continuous_galileanTranslation.measurable
            (measurePreserving_galileanTranslation ν) hk hr
      _ = _ := by rw [integral_scaledPhaseKernel hmass hε, one_smul]
  have hE : AEStronglyMeasurable (galileanForceError k r G) μQ :=
    (aestronglyMeasurable_galileanForceError hk.aestronglyMeasurable
      hr.aestronglyMeasurable hG.continuous).mono_measure Measure.restrict_le_self
  have htime' : ∀ᵐ z : Z ∂μ, z.1 ∈ Set.Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae htime
  have hslice : ∀ᵐ z : Z ∂μ, Integrable (fun w => r (z.1, w)) volume :=
    Measure.quasiMeasurePreserving_fst.ae hr.prod_right_ae
  have hslicen : ∀ᵐ z : Z ∂μ, ∀ᵐ w ∂volume, 0 ≤ r (z.1, w) :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod hrn)
  have hlocal : ∀ᵐ z ∂μQ, ‖galileanForceError k r G z‖ ≤ (C * ε) * R z := by
    filter_upwards [ae_restrict_of_ae htime', ae_restrict_of_ae hslice,
      ae_restrict_of_ae hslicen, ae_restrict_mem (measurable_snd hQ.measurableSet)]
      with z hzt hzr hzn hzQ
    exact hbound ε hε hεone z.1 hzt (fun w => r (z.1, w)) hzr hzn z.2 hzQ
  have hnorm := eLpNorm_inv_sqrt_smul_le_of_norm_le_mul
    hRi.integrableOn (ae_restrict_of_ae hRn) hE (mul_nonneg hC hε.le) hlocal
  have hnorm' : eLpNorm (fun z => (Real.sqrt (R z))⁻¹ • galileanForceError k r G z) 2 μQ ≤
      ENNReal.ofReal ((C * ε) * Real.sqrt (∫ z, r z ∂μ)) := by
    apply hnorm.trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hε.le)
    apply Real.sqrt_le_sqrt
    exact (setIntegral_le_integral hRi hRn).trans_eq hRmass
  exact ⟨hnorm'.trans_lt ENNReal.ofReal_lt_top, hnorm'⟩

/-- The actual normalized local force correction tends strongly to zero
along the full positive-scale limit. -/
theorem tendsto_normalized_galilean_force_error_zero_right [CompleteSpace F]
    {ν : Measure ℝ} [SFinite ν] {G : V → F} (hG : ContDiff ℝ 1 G)
    {θ : P → ℝ} (hθ : Continuous θ) (hc : HasCompactSupport θ)
    (hθn : ∀ y, 0 ≤ θ y) (hmass : ∫ y, θ y = 1)
    {Q : Set P} (hQ : IsCompact Q) {T : ℝ} (hT : 0 ≤ T)
    (htime : ∀ᵐ t ∂ν, t ∈ Set.Icc 0 T)
    {r : Z → ℝ} (hr : Integrable r (ν.prod volume))
    (hrn : ∀ᵐ z ∂ν.prod volume, 0 ≤ r z) :
    Tendsto (fun ε : ℝ => eLpNorm (fun z : Z =>
      (Real.sqrt (((fun y : P => scaledPhaseKernel θ ε (y.1 - z.1 • y.2, y.2))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2))⁻¹ •
        galileanForceError (scaledPhaseKernel θ ε) r G z)
      2 ((ν.prod volume).restrict (Prod.snd ⁻¹' Q))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ :=
    exists_galilean_force_error_l2_bound hG hθ hc hθn hmass hQ hT htime hr hrn
  have hzero : Tendsto (fun ε : ℝ =>
      ENNReal.ofReal ((C * ε) * Real.sqrt (∫ z, r z ∂ν.prod volume))) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, zero_mul, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((hid.const_mul C).mul_const
        (Real.sqrt (∫ z, r z ∂ν.prod volume)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ => bot_le)
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    (eventually_lt_nhds (show (0 : ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hεone
  exact (hbound ε hε hεone.le).2

/-- The source's literal gradient correction converges in
`L2((0,T) × Q)`, with the full scaled kernel and both actual convolutions
displayed. Only local smoothness of the potential is used. -/
theorem tendsto_normalized_galilean_gradient_error_zero_right
    {U : V → ℝ} (hU : ContDiff ℝ ∞ U)
    {θ : P → ℝ} (hθ : Continuous θ) (hc : HasCompactSupport θ)
    (hθn : ∀ y, 0 ≤ θ y) (hmass : ∫ y, θ y = 1)
    {Q : Set P} (hQ : IsCompact Q) {T : ℝ} (hT : 0 ≤ T)
    {r : Z → ℝ}
    (hr : Integrable r (((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume))
    (hrn : ∀ᵐ z ∂((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod volume, 0 ≤ r z) :
    Tendsto (fun ε : ℝ => eLpNorm (fun z : Z =>
      (Real.sqrt (((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2))⁻¹ •
      ((((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2) • gradient U z.2.1 -
        ((fun y : P => (ε ^ (2 * d))⁻¹ * θ (ε⁻¹ • (y.1 - z.1 • y.2, y.2)))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w) • gradient U w.1)) z.2))
      2 (((volume : Measure ℝ).restrict (Set.Ioo 0 T)).prod (volume.restrict Q)))
      (𝓝[>] 0) (𝓝 0) := by
  let ν := (volume : Measure ℝ).restrict (Set.Ioo 0 T)
  have htime : ∀ᵐ t ∂ν, t ∈ Set.Icc 0 T :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => ⟨ht.1.le, ht.2.le⟩
  have hmeasure : (ν.prod (volume : Measure P)).restrict (Prod.snd ⁻¹' Q) =
      ν.prod (volume.restrict Q) := by
    rw [← Set.univ_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have h := tendsto_normalized_galilean_force_error_zero_right
    ((contDiff_gradient_of_smooth hU).of_le (by simp)) hθ hc hθn hmass hQ hT htime hr hrn
  simpa only [hmeasure, galileanForceError, scaledPhaseKernel] using h

end SpaceTimeHWI.Analysis

end
