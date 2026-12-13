/-
The actual velocity commutator and its vanishing normalized L2 norm.
-/
module

public import SpaceTimeHWI.Analysis.GalileanForceL2

/-!
# The Galilean velocity moment

The actual parameter moment is identified with the ordinary velocity
commutator. Its normalized L2 norm is bounded by epsilon times a fixed
support radius and the square root of the density mass. The bound is global
in phase space and independent of time. The source weak ordinary-score
identity still requires the separate weak-gradient convolution theorem.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology Convolution

namespace SpaceTimeHWI.Analysis

section Moment

variable {P X F : Type*} [MeasurableSpace P] [MeasurableSpace X]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {ν : Measure P} {μ : Measure X} [SFinite ν] [SFinite μ]
variable {A : P → X → X} {k : P → ℝ} {r : X → ℝ} {V : P → F} {R : ℝ}

omit [CompleteSpace F] in
/-- A parameter field bounded on the kernel support gives an actual
integrable weighted moment, dominated by the actual density average. -/
theorem integrable_and_norm_measurePreserving_moment_le
    (hA : Measurable (Function.uncurry A))
    (hmp : ∀ p, MeasurePreserving (A p) μ μ)
    (hk : Integrable k ν) (hr : Integrable r μ)
    (hkn : ∀ᵐ p ∂ν, 0 ≤ k p) (hrn : ∀ᵐ x ∂μ, 0 ≤ r x)
    (hV : AEStronglyMeasurable V ν) (hbound : ∀ p ∈ Function.support k, ‖V p‖ ≤ R) :
    Integrable (fun x => ∫ p, (k p * r (A p x)) • V p ∂ν) μ ∧
      ∀ᵐ x ∂μ, ‖∫ p, (k p * r (A p x)) • V p ∂ν‖ ≤
        R * (∫ p, k p * r (A p x) ∂ν) := by
  have hiBase : Integrable (fun z : P × X => k z.1 * r (A z.1 z.2)) (ν.prod μ) :=
    integrable_smul_measurePreserving_integrand hA hmp hk hr
  have hpoint (z : P × X) : ‖(k z.1 * r (A z.1 z.2)) • V z.1‖ ≤
      R * ‖k z.1 * r (A z.1 z.2)‖ := by
    by_cases hz : k z.1 = 0
    · simp only [hz, zero_mul, zero_smul, norm_zero, mul_zero, le_refl]
    · rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left (hbound z.1 hz) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hiMoment : Integrable (fun z : P × X => (k z.1 * r (A z.1 z.2)) • V z.1)
      (ν.prod μ) :=
    (hiBase.norm.const_mul R).mono' (hiBase.aestronglyMeasurable.smul hV.comp_fst)
      (Eventually.of_forall hpoint)
  refine ⟨hiMoment.integral_prod_right, ?_⟩
  have hskew : MeasurePreserving (fun z : P × X => (z.1, A z.1 z.2))
      (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product hA
      (Eventually.of_forall fun p => (hmp p).map_eq)
  have hmap : QuasiMeasurePreserving (fun z : X × P => A z.2 z.1) (μ.prod ν) μ :=
    Measure.quasiMeasurePreserving_snd.comp
      (hskew.comp Measure.measurePreserving_swap).quasiMeasurePreserving
  filter_upwards [hiBase.prod_left_ae, Measure.ae_ae_of_ae_prod (hmap.ae hrn)] with x hx hxn
  calc
    _ ≤ ∫ p, R * (k p * r (A p x)) ∂ν := by
      apply norm_integral_le_of_norm_le (hx.const_mul R)
      filter_upwards [hkn, hxn] with p hp hpr
      simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp hpr)] using hpoint (p, x)
    _ = _ := integral_const_mul R _

end Moment

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "P" => V × V
local notation "Z" => ℝ × P

private instance phaseVolume_isAddHaarMeasure : (volume : Measure P).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

private instance phaseVolume_isNegInvariant : (volume : Measure P).IsNegInvariant where
  neg_eq_self := by
    change Measure.map (fun z : P => (-z.1, -z.2)) volume = volume
    simpa [Measure.volume_eq_prod, Prod.map_def] using
      (((volume : Measure V).measurePreserving_neg).prod
        ((volume : Measure V).measurePreserving_neg)).map_eq

/-- The actual velocity moment of the Galilean parameter average. Its
identification with the ordinary-score commutator is proved separately. -/
@[expose] noncomputable def galileanVelocityMoment (k : P → ℝ) (r : Z → ℝ) (z : Z) : V :=
  ∫ y, (k y * r (galileanTranslation y z)) • y.2

/-- The actual velocity commutator equals the actual parameter moment.
Compact support supplies integrability of the velocity-weighted local
density, even when that field is not globally integrable. -/
theorem galilean_velocity_commutator_eq_moment
    {k : P → ℝ} (hk : Continuous k) (hc : HasCompactSupport k)
    {r : Z → ℝ} (t : ℝ) (hr : LocallyIntegrable (fun w => r (t, w)) volume)
    (z : P) :
    (((fun y : P => k (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => r (t, w))) z) • z.2 -
      ((fun y : P => k (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (fun w => r (t, w) • w.2)) z = galileanVelocityMoment k r (t, z) := by
  let kt (y : P) := k (y.1 - t • y.2, y.2)
  have hkt : Continuous kt := hk.comp
    ((continuous_fst.sub (continuous_snd.const_smul t)).prodMk continuous_snd)
  have hct : HasCompactSupport kt := hc.comp_homeomorph (galileanShear t).symm
  have hi := hct.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hkt hr z
  have hiv := hct.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hkt
    (LocallyIntegrable.smul_continuous continuous_snd hr) z
  have hi' : Integrable (fun y => kt y * r (t, z - y)) volume := hi
  have hiv' : Integrable (fun y => (kt y * r (t, z - y)) • (z.2 - y.2)) volume := by
    change Integrable (fun y => kt y • (r (t, z - y) • (z.2 - y.2))) volume at hiv
    exact hiv.congr (Eventually.of_forall fun y => smul_smul (kt y) (r (t, z - y)) (z.2 - y.2))
  have hid : Integrable (fun y => (kt y * r (t, z - y)) • z.2) volume := hi'.smul_const z.2
  have heq :
      (((fun y : P => k (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => r (t, w))) z) • z.2 -
        ((fun y : P => k (y.1 - t • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (fun w => r (t, w) • w.2)) z =
        ∫ y, (kt y * r (t, z - y)) • y.2 := by
    simp only [convolution_lsmul, smul_smul]
    change (∫ y, kt y * r (t, z - y)) • z.2 -
      (∫ y, (kt y * r (t, z - y)) • (z.2 - y.2)) = _
    rw [← integral_smul_const, ← integral_sub hid hiv']
    apply integral_congr_ae
    filter_upwards with y
    rw [← smul_sub, sub_sub_cancel]
  rw [heq]
  have hchange := (measurePreserving_galileanShear (d := d) t).integral_comp
    (galileanShear t).toMeasurableEquiv.measurableEmbedding
    (fun y : P => (kt y * r (t, z - y)) • y.2)
  rw [← hchange]
  apply integral_congr_ae
  filter_upwards with y
  change (k (y.1 + t • y.2 - t • y.2, y.2) *
    r (t, (z.1 - (y.1 + t • y.2), z.2 - y.2))) • y.2 =
      (k y * r (t, (z.1 - y.1 - t • y.2, z.2 - y.2))) • y.2
  simp only [add_sub_cancel_right, Prod.mk.eta, sub_add_eq_sub_sub]

/-- The scaled velocity moment has a genuine global L2 bound after literal
normalization. This bound does not depend on the time coordinate or a compact
observation region. -/
theorem exists_galilean_velocity_moment_l2_bound
    {ν : Measure ℝ} [SFinite ν]
    {θ : P → ℝ} (hθ : Continuous θ) (hc : HasCompactSupport θ)
    (hθn : ∀ y, 0 ≤ θ y) (hmass : ∫ y, θ y = 1)
    {r : Z → ℝ} (hr : Integrable r (ν.prod volume))
    (hrn : ∀ᵐ z ∂ν.prod volume, 0 ≤ r z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      let q := fun z : Z =>
        (Real.sqrt (((fun y : P => scaledPhaseKernel θ ε (y.1 - z.1 • y.2, y.2))
          ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2))⁻¹ •
          galileanVelocityMoment (scaledPhaseKernel θ ε) r z
      MemLp q 2 (ν.prod volume) ∧ eLpNorm q 2 (ν.prod volume) ≤
        ENNReal.ofReal ((C * ε) * Real.sqrt (∫ z, r z ∂ν.prod volume)) := by
  obtain ⟨C, hC, hθbound⟩ := hc.isBounded.exists_pos_norm_le
  refine ⟨C, hC.le, ?_⟩
  intro ε hε
  let k := scaledPhaseKernel θ ε
  let R (z : Z) : ℝ :=
    ((fun y : P => k (y.1 - z.1 • y.2, y.2)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
      (fun w => r (z.1, w))) z.2
  have hk : Integrable k volume :=
    integrable_scaledPhaseKernel (hθ.integrable_of_hasCompactSupport hc) hε
  have hkn : ∀ᵐ y ∂volume, 0 ≤ k y :=
    Eventually.of_forall (scaledPhaseKernel_nonneg hθn hε)
  have hvelocity : ∀ y ∈ Function.support k, ‖y.2‖ ≤ C * ε := by
    intro y hy
    obtain ⟨w, hw, heq⟩ := support_scaledPhaseKernel_subset hε.ne' hy
    have hv : ε • w.2 = y.2 := congrArg Prod.snd heq
    rw [← hv, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left
      ((norm_snd_le w).trans (hθbound w (subset_tsupport θ hw))) hε.le).trans_eq (mul_comm ε C)
  have hMoment := integrable_and_norm_measurePreserving_moment_le
    continuous_galileanTranslation.measurable (measurePreserving_galileanTranslation ν)
    hk hr hkn hrn continuous_snd.aestronglyMeasurable hvelocity
  have hRi : Integrable R (ν.prod volume) := integrable_galilean_convolution hk hr
  have hRn : ∀ᵐ z ∂ν.prod volume, 0 ≤ R z := by
    simpa only [R, galilean_convolution_eq_average, smul_eq_mul] using
      ae_nonneg_weighted_average continuous_galileanTranslation.measurable
        (measurePreserving_galileanTranslation ν) hkn hrn
  have hRmass : (∫ z, R z ∂ν.prod volume) = ∫ z, r z ∂ν.prod volume := by
    calc
      _ = (∫ y, k y) • (∫ z, r z ∂ν.prod volume) := by
        simpa only [R, galilean_convolution_eq_average] using
          integral_measurePreserving_average continuous_galileanTranslation.measurable
            (measurePreserving_galileanTranslation ν) hk hr
      _ = _ := by rw [integral_scaledPhaseKernel hmass hε, one_smul]
  have hbound : ∀ᵐ z ∂ν.prod volume, ‖galileanVelocityMoment k r z‖ ≤ (C * ε) * R z := by
    simpa only [galileanVelocityMoment, R, galilean_convolution_eq_average, smul_eq_mul]
      using hMoment.2
  have hnorm := eLpNorm_inv_sqrt_smul_le_of_norm_le_mul hRi hRn
    hMoment.1.aestronglyMeasurable (mul_nonneg hC.le hε.le) hbound
  rw [hRmass] at hnorm
  exact ⟨hnorm.trans_lt ENNReal.ofReal_lt_top, hnorm⟩

/-- The actual normalized velocity moment vanishes in global L2 along the
full positive-scale limit, including its zero-density convention. -/
theorem tendsto_normalized_galilean_velocity_moment_zero_right
    {ν : Measure ℝ} [SFinite ν]
    {θ : P → ℝ} (hθ : Continuous θ) (hc : HasCompactSupport θ)
    (hθn : ∀ y, 0 ≤ θ y) (hmass : ∫ y, θ y = 1)
    {r : Z → ℝ} (hr : Integrable r (ν.prod volume))
    (hrn : ∀ᵐ z ∂ν.prod volume, 0 ≤ r z) :
    Tendsto (fun ε : ℝ => eLpNorm (fun z : Z =>
      (Real.sqrt (((fun y : P => scaledPhaseKernel θ ε (y.1 - z.1 • y.2, y.2))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun w => r (z.1, w))) z.2))⁻¹ •
        galileanVelocityMoment (scaledPhaseKernel θ ε) r z) 2 (ν.prod volume))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := exists_galilean_velocity_moment_l2_bound hθ hc hθn hmass hr hrn
  have hzero : Tendsto (fun ε : ℝ =>
      ENNReal.ofReal ((C * ε) * Real.sqrt (∫ z, r z ∂ν.prod volume))) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, zero_mul, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((hid.const_mul C).mul_const (Real.sqrt (∫ z, r z ∂ν.prod volume)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hbound ε hε).2

end SpaceTimeHWI.Analysis

end
