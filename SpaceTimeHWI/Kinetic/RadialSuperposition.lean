/-
Characteristic path laws from radial-integrable weak continuity equations.
-/
module

public import SpaceTimeHWI.Kinetic.CompactSuperpositionConstruction
public import SpaceTimeHWI.Kinetic.RadialEscape
public import SpaceTimeHWI.Kinetic.RadialCapLocal
public import SpaceTimeHWI.Kinetic.CompactPathTightness
public import SpaceTimeHWI.Kinetic.PathLawLimit
public import SpaceTimeHWI.Kinetic.PathLawSupport
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Removing the outer radial cap for rough superposition

Given a narrowly continuous probability curve, a Borel drift locally
integrable with `(1, B)`, a globally integrable radial quotient, and the
actual weak continuity equation, the radial cap pushes the curve to compact
localized curves with conditional cap currents.

Uniform escape bounds from `RadialEscape` combine with inner-ball current
identification from `RadialCapLocal` and the Arzelà–Ascoli tightness
criterion on `C(Icc a b, WithLp 2 (H × ℝ))` before any projection. A Prokhorov
subsequence limit recovers the lifted characteristic law via continuous
sup-norm cutoffs, and projecting onto `H` constructs the characteristic law
for the original drift at every closed time, including `a = b` and dimension
zero.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Topology
open scoped ENNReal Topology ContDiff BoundedContinuousFunction RealInnerProductSpace

namespace SpaceTimeHWI.Kinetic

section RadialSuperposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

local notation "CapSpace" => WithLp 2 (H × ℝ)

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private theorem radialCapIncl_continuous : Continuous (radialCapIncl (H := H)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
private theorem radialCapProj_continuous : Continuous (radialCapProj (H := H)) :=
  (WithLp.fstL 2 ℝ H ℝ).continuous

omit [FiniteDimensional ℝ H] in
private theorem tendsto_map_radialCap_nhds_incl
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ s, s ≤ 1 → χ s = 1)
    {L : ℕ → ℝ} (hLpos : ∀ n, 0 < L n) (hLlim : Tendsto L atTop atTop)
    (μ : ProbabilityMeasure H) :
    Tendsto (fun n => μ.map (radialCap χ (L n))) atTop
      (𝓝 (μ.map radialCapIncl)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hmap (n : ℕ) : (∫ y, f y ∂(μ.map (radialCap χ (L n)) : Measure CapSpace)) =
      ∫ x, f (radialCap χ (L n) x) ∂(μ : Measure H) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map (contDiff_radialCap hχ (L n)).continuous.measurable.aemeasurable
      f.continuous.aestronglyMeasurable
  have hlimmap : (∫ y, f y ∂(μ.map radialCapIncl : Measure CapSpace)) =
      ∫ x, f (radialCapIncl x) ∂(μ : Measure H) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map radialCapIncl_continuous.measurable.aemeasurable
      f.continuous.aestronglyMeasurable
  simp_rw [hmap, hlimmap]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · intro n
    exact (f.continuous.comp (contDiff_radialCap hχ (L n)).continuous).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Eventually.of_forall fun x => f.norm_coe_le_norm _
  · refine Eventually.of_forall fun x => ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [hLlim.eventually_ge_atTop ‖x‖] with n hn
    rw [radialCap_eq_inner hχ1 (hLpos n) hn]
    rfl

omit [FiniteDimensional ℝ H] in
private theorem occupationMeasure_incl_restrict_closedBall
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure H)) (R : ℝ) :
    let ν_incl : C(Icc a b, ProbabilityMeasure CapSpace) :=
      ⟨fun t => (ν t).map radialCapIncl,
        (ProbabilityMeasure.continuous_map radialCapIncl_continuous).comp ν.continuous⟩
    (occupationMeasure hab ν_incl).restrict {y : ℝ × CapSpace | ‖y.2‖ ≤ R} =
      ((occupationMeasure hab ν).restrict {z : ℝ × H | ‖z.2‖ ≤ R}).map
        (fun z => (z.1, radialCapIncl z.2)) := by
  intro ν_incl
  let ι₀ : ℝ × H → ℝ × CapSpace := fun z => (z.1, radialCapIncl z.2)
  have hιm : Measurable ι₀ :=
    measurable_fst.prodMk (radialCapIncl_continuous.measurable.comp measurable_snd)
  rw [occupationMeasure_map hab ν radialCapIncl_continuous]
  ext A hA
  have hSY : MeasurableSet {y : ℝ × CapSpace | ‖y.2‖ ≤ R} :=
    measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_const
  rw [Measure.restrict_apply hA, Measure.map_apply hιm (hA.inter hSY),
    Measure.map_apply hιm hA, Measure.restrict_apply (hιm hA)]
  congr 1
  ext z
  simp only [mem_preimage, mem_inter_iff, Set.mem_ofPred_eq, ι₀, norm_radialCapIncl]

private theorem integral_clamped_path_norm_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure E))
    (P : ProbabilityMeasure C(Icc a b, E))
    (hmarg : ∀ t, P.map (fun γ : C(Icc a b, E) => γ t) = ν t)
    {q : ℝ × E → E} (hq : Measurable q) (hqi : Integrable q (occupationMeasure hab ν)) :
    (∫ γ : C(Icc a b, E), (∫ t in a..b, ‖q (t, γ (projIcc a b hab t))‖)
      ∂(P : Measure C(Icc a b, E))) = ∫ z, ‖q z‖ ∂occupationMeasure hab ν := by
  have hi := integrable_clamped_path_observable_prod hab ν P hmarg hq hqi
  have he : Continuous (fun p : C(Icc a b, E) × ℝ => p.1 (projIcc a b hab p.2)) := by fun_prop
  have hm : Measurable (fun p : C(Icc a b, E) × ℝ => q (p.2, p.1 (projIcc a b hab p.2))) :=
    hq.comp (measurable_snd.prodMk he.measurable)
  simp_rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  rw [← integral_prod _ hi.norm, integral_norm_eq_lintegral_eNorm hm.aestronglyMeasurable,
    lintegral_prod _ hm.eNorm.aemeasurable,
    lintegral_clamped_path_eq_occupationMeasure hab ν P hmarg hq.eNorm,
    integral_norm_eq_lintegral_eNorm hqi.aestronglyMeasurable]

private theorem integrable_incl_restricted_drift
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure H))
    {B : ℝ × H → H} (hBm : Measurable B)
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hab ν))
    (R : ℝ) :
    let ν_incl : C(Icc a b, ProbabilityMeasure CapSpace) :=
      ⟨fun t => (ν t).map radialCapIncl,
        (ProbabilityMeasure.continuous_map radialCapIncl_continuous).comp ν.continuous⟩
    let b_incl : ℝ × CapSpace → CapSpace :=
      ({y : ℝ × CapSpace | ‖y.2‖ ≤ R}).indicator
        (fun y => radialCapIncl (B (y.1, radialCapProj y.2)))
    Measurable b_incl ∧ Integrable b_incl (occupationMeasure hab ν_incl) := by
  intro ν_incl b_incl
  let I₀ : H →L[ℝ] CapSpace :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ H ℝ)
  have hI₀ : ∀ x : H, I₀ x = radialCapIncl x := fun _ => rfl
  let ι₀ : ℝ × H → ℝ × CapSpace := fun z => (z.1, radialCapIncl z.2)
  have hι₀ : Measurable ι₀ :=
    measurable_fst.prodMk (radialCapIncl_continuous.measurable.comp measurable_snd)
  have hSY : MeasurableSet {y : ℝ × CapSpace | ‖y.2‖ ≤ R} :=
    measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_const
  have hb_base : Measurable (fun y : ℝ × CapSpace => radialCapIncl (B (y.1, radialCapProj y.2))) :=
    radialCapIncl_continuous.measurable.comp
      (hBm.comp (measurable_fst.prodMk (radialCapProj_continuous.measurable.comp measurable_snd)))
  have hbm : Measurable b_incl := hb_base.indicator hSY
  refine ⟨hbm, ?_⟩
  rw [occupationMeasure_map hab ν radialCapIncl_continuous]
  change Integrable b_incl ((occupationMeasure hab ν).map ι₀)
  rw [integrable_map_measure hbm.aestronglyMeasurable hι₀.aemeasurable]
  have hB_R : IntegrableOn B {z : ℝ × H | ‖z.2‖ ≤ R} (occupationMeasure hab ν) :=
    integrableOn_drift_closedBall_of_locallyIntegrable hab ν hJ R
  have hSH : MeasurableSet {z : ℝ × H | ‖z.2‖ ≤ R} :=
    measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_const
  have hind : Integrable ({z : ℝ × H | ‖z.2‖ ≤ R}.indicator (fun z => I₀ (B z)))
      (occupationMeasure hab ν) :=
    IntegrableOn.integrable_indicator (I₀.integrable_comp hB_R) hSH
  apply hind.congr
  exact Eventually.of_forall fun z => by
    change ({z : ℝ × H | ‖z.2‖ ≤ R}.indicator (fun z => I₀ (B z)) z) =
      b_incl (z.1, radialCapIncl z.2)
    dsimp only [b_incl]
    by_cases hz : ‖z.2‖ ≤ R
    · have hzmem : z ∈ ({z : ℝ × H | ‖z.2‖ ≤ R} : Set (ℝ × H)) := hz
      have hymem : (z.1, radialCapIncl z.2) ∈ ({y : ℝ × CapSpace | ‖y.2‖ ≤ R} : Set (ℝ × CapSpace)) := by
        change ‖radialCapIncl z.2‖ ≤ R
        rwa [norm_radialCapIncl]
      rw [indicator_of_mem hzmem, indicator_of_mem hymem, hI₀]
      rfl
    · have hzmem : z ∉ ({z : ℝ × H | ‖z.2‖ ≤ R} : Set (ℝ × H)) := hz
      have hymem : (z.1, radialCapIncl z.2) ∉ ({y : ℝ × CapSpace | ‖y.2‖ ≤ R} : Set (ℝ × CapSpace)) := by
        change ¬ ‖radialCapIncl z.2‖ ≤ R
        rwa [norm_radialCapIncl]
      rw [indicator_of_notMem hzmem, indicator_of_notMem hymem]

private theorem exists_excess_thresholds_on_ball
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure H))
    {B : ℝ × H → H}
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hab ν))
    (R : ℝ) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ m : ℕ,
      (∫⁻ z in {z : ℝ × H | ‖z.2‖ ≤ R},
        ENNReal.ofReal (max (‖B z‖ - C m) 0) ∂occupationMeasure hab ν) ≤
          (4⁻¹ : ℝ≥0∞) ^ m := by
  let S_H : Set (ℝ × H) := {z : ℝ × H | ‖z.2‖ ≤ R}
  let η_R : Measure (ℝ × H) := (occupationMeasure hab ν).restrict S_H
  have hB_R : Integrable B η_R :=
    integrableOn_drift_closedBall_of_locallyIntegrable hab ν hJ R
  have hlim : Tendsto (fun k : ℕ => ∫ z, max (‖B z‖ - (k : ℝ)) 0 ∂η_R) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence (μ := η_R)
      (F := fun (k : ℕ) (z : ℝ × H) => max (‖B z‖ - (k : ℝ)) 0)
      (f := fun _ => (0 : ℝ)) (bound := fun z => ‖B z‖)
      (fun k => ((hB_R.aestronglyMeasurable.norm.sub aestronglyMeasurable_const).sup
        aestronglyMeasurable_const))
      hB_R.norm
      (fun k => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (norm_nonneg _))
      (Eventually.of_forall fun z => by
        apply tendsto_const_nhds.congr'
        obtain ⟨N, hN⟩ := exists_nat_ge ‖B z‖
        filter_upwards [eventually_ge_atTop N] with k hk
        have hle : ‖B z‖ - (k : ℝ) ≤ 0 := sub_nonpos.mpr (hN.trans (Nat.cast_le.mpr hk))
        exact (max_eq_right hle).symm)
    simpa only [integral_zero] using ht
  have hex (m : ℕ) : ∃ k : ℕ,
      (∫ z, max (‖B z‖ - (k : ℝ)) 0 ∂η_R) ≤ ((4⁻¹ : ℝ) ^ m) := by
    have hpos : (0 : ℝ) < (4⁻¹ : ℝ) ^ m := by positivity
    exact (hlim.eventually (eventually_le_nhds hpos)).exists
  choose k hk using hex
  refine ⟨fun m => (k m : ℝ), fun m => Nat.cast_nonneg _, ?_⟩
  intro m
  have hi : Integrable (fun z => max (‖B z‖ - (k m : ℝ)) 0) η_R :=
    (hB_R.norm.sub (integrable_const _)).sup (integrable_const 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => le_max_right _ _)]
  have hpow : ENNReal.ofReal ((4⁻¹ : ℝ) ^ m) = (4⁻¹ : ℝ≥0∞) ^ m := by
    rw [ENNReal.ofReal_pow (by positivity)]
    congr 1
    rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [← hpow]
  exact ENNReal.ofReal_le_ofReal (hk m)

private theorem isTightMeasureSet_radialCap_laws
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure H))
    {B : ℝ × H → H} (hBm : Measurable B)
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hab ν))
    (hrad : Integrable (fun z => |⟪B z, z.2⟫| / (1 + ‖z.2‖ ^ 2)) (occupationMeasure hab ν))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχb : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1)
    (hχ1 : ∀ s, s ≤ 1 → χ s = 1) (hχ0 : ∀ s, 2 ≤ s → χ s = 0)
    (hχd0 : ∀ s, s < 1 ∨ 2 < s → deriv χ s = 0)
    {C : ℝ} (hC : 0 ≤ C) (hχd : ∀ s, |deriv χ s| ≤ C)
    (L : ℕ → ℝ) (hLpos : ∀ n, 0 < L n) (hLlim : Tendsto L atTop atTop)
    (P : ℕ → ProbabilityMeasure C(Icc a b, CapSpace))
    (hmarg : ∀ n t, (P n).map (fun γ : C(Icc a b, CapSpace) => γ t) =
      (ν t).map (radialCap χ (L n)))
    (hchar : ∀ n, ∀ᵐ γ ∂(P n : Measure C(Icc a b, CapSpace)),
      AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun s => γ (projIcc a b hab s))
          (conditionalCurrent (occupationMeasure hab ν)
            (fun z => (z.1, radialCap χ (L n) z.2))
            (fun z => fderiv ℝ (radialCap χ (L n)) z.2 (B z))
            (t, γ (projIcc a b hab t))) t) :
    IsTightMeasureSet (range (fun n => (P n : Measure C(Icc a b, CapSpace)))) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2
  intro ε hε
  by_cases htop : ε = ⊤
  · exact ⟨∅, isCompact_empty, fun _ _ => htop ▸ le_top⟩
  let δ : ℝ≥0∞ := ε / 2
  have hδpos : 0 < δ := ENNReal.half_pos hε.ne'
  obtain ⟨R, hRpos, hRbound⟩ := exists_radius_radialCap_path_escape_le hab ν hBm hJ hrad
    hχ hχb hχ1 hχ0 hχd0 hC hχd hδpos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hLlim.eventually_gt_atTop (2 * R))
  obtain ⟨Cm, hCm0, hCm_tail⟩ := exists_excess_thresholds_on_ball hab ν hJ R
  obtain ⟨M, hMpos, hMlt⟩ := ENNReal.exists_nat_pos_inv_mul_lt (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    hδpos.ne'
  have hMdiv : (2 : ℝ≥0∞) / M ≤ δ := by
    rw [ENNReal.div_eq_inv_mul]
    exact hMlt.le
  let r_mod : ℕ → ℝ := fun m => (M : ℝ) * (1 / 2 : ℝ) ^ m
  have hr_mod : Tendsto r_mod atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [r_mod, mul_zero] using tendsto_const_nhds.mul hpow
  let K_tail : Set C(Icc a b, CapSpace) :=
    {γ : C(Icc a b, CapSpace) | (∀ t, ‖γ t‖ ≤ R) ∧
      ∀ m s t, dist (γ s) (γ t) ≤ Cm m * dist s t + r_mod m}
  have hK_tail : IsCompact K_tail :=
    isCompact_continuousMap_radius_affine_moduli R Cm r_mod hCm0 hr_mod
  have htail_compl (n : ℕ) (hn : N₀ ≤ n) :
      (P n : Measure C(Icc a b, CapSpace)) K_tailᶜ ≤ ε := by
    let ν' : C(Icc a b, ProbabilityMeasure CapSpace) :=
      ⟨fun t => (ν t).map (radialCap χ (L n)),
        (ProbabilityMeasure.continuous_map (contDiff_radialCap hχ (L n)).continuous).comp ν.continuous⟩
    let Φ : ℝ × H → ℝ × CapSpace := fun z => (z.1, radialCap χ (L n) z.2)
    let G : ℝ × H → CapSpace := fun z => fderiv ℝ (radialCap χ (L n)) z.2 (B z)
    let B' := conditionalCurrent (occupationMeasure hab ν) Φ G
    have hGm : Measurable G :=
      ((contDiff_radialCap hχ (L n)).continuous_fderiv_apply (by simp)).measurable.comp
        (measurable_snd.prodMk hBm)
    have hB'm : Measurable B' := (stronglyMeasurable_conditionalCurrent hGm.stronglyMeasurable).measurable
    have hΦm : Measurable Φ :=
      measurable_fst.prodMk ((contDiff_radialCap hχ (L n)).continuous.measurable.comp measurable_snd)
    have hGi : Integrable G (occupationMeasure hab ν) :=
      integrable_compact_differential_current hab ν (contDiff_radialCap hχ (L n))
        (hasCompactSupport_fderiv_radialCap hχ0 (hLpos n)) hJ
    have hB'i : Integrable B' (occupationMeasure hab ν') := by
      rw [occupationMeasure_map hab ν (contDiff_radialCap hχ (L n)).continuous]
      exact integrable_conditionalCurrent hΦm.aemeasurable hGi
    let S_Y : Set (ℝ × CapSpace) := {y : ℝ × CapSpace | ‖y.2‖ ≤ R}
    have hSY : MeasurableSet S_Y :=
      measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_const
    let J (m : ℕ) (γ : C(Icc a b, CapSpace)) : ℝ≥0∞ :=
      ∫⁻ t in Icc a b, S_Y.indicator
        (fun y => ENNReal.ofReal (max (‖B' y‖ - Cm m) 0))
        (t, γ (projIcc a b hab t))
    let F (γ : C(Icc a b, CapSpace)) : ℝ≥0∞ := ∑' m : ℕ, (2 : ℝ≥0∞) ^ m * J m γ
    have hJmeas (m : ℕ) : Measurable (J m) := by
      have he : Continuous (fun p : C(Icc a b, CapSpace) × ℝ => p.1 (projIcc a b hab p.2)) := by
        fun_prop
      have hm : Measurable (Function.uncurry fun (γ : C(Icc a b, CapSpace)) (t : ℝ) =>
          S_Y.indicator (fun y => ENNReal.ofReal (max (‖B' y‖ - Cm m) 0))
            (t, γ (projIcc a b hab t))) :=
        ((((hB'm.norm.sub_const (Cm m)).max measurable_const).ennreal_ofReal).indicator hSY).comp
          (measurable_snd.prodMk he.measurable)
      exact hm.lintegral_prod_right
    have hFmeas : Measurable F := Measurable.tsum fun m => measurable_const.mul (hJmeas m)
    have hJmean (m : ℕ) :
        (∫⁻ γ, J m γ ∂(P n : Measure C(Icc a b, CapSpace))) ≤ (4⁻¹ : ℝ≥0∞) ^ m := by
      let q : ℝ × CapSpace → ℝ≥0∞ :=
        S_Y.indicator (fun y => ENNReal.ofReal (max (‖B' y‖ - Cm m) 0))
      have hqm : Measurable q :=
        (((hB'm.norm.sub_const (Cm m)).max measurable_const).ennreal_ofReal).indicator hSY
      rw [lintegral_clamped_path_eq_occupationMeasure hab ν' (P n) (hmarg n) hqm]
      rw [lintegral_indicator hSY]
      have hloc := ae_conditionalCurrent_radialCap_eq_inner hab ν hBm hJ hχ hχ1 hχ0 hRpos.le
        (hN₀ n hn)
      have hcongr : (∫⁻ y in S_Y, ENNReal.ofReal (max (‖B' y‖ - Cm m) 0)
          ∂occupationMeasure hab ν') =
          ∫⁻ y in S_Y, ENNReal.ofReal (max (‖B (y.1, radialCapProj y.2)‖ - Cm m) 0)
            ∂occupationMeasure hab ν' := by
        apply lintegral_congr_ae
        exact (ae_restrict_iff' hSY).2 (hloc.mono fun y hy hyS => by
          dsimp only
          rw [show B' y = radialCapIncl (B (y.1, radialCapProj y.2)) from hy hyS,
            norm_radialCapIncl])
      rw [hcongr, occupationMeasure_radialCap_restrict_closedBall hab ν hχ hχ1 hRpos.le (hN₀ n hn)]
      let ι₀ : ℝ × H → ℝ × CapSpace := fun z => (z.1, radialCapIncl z.2)
      have hι₀ : Measurable ι₀ :=
        measurable_fst.prodMk (radialCapIncl_continuous.measurable.comp measurable_snd)
      have hobs : Measurable (fun y : ℝ × CapSpace =>
          ENNReal.ofReal (max (‖B (y.1, radialCapProj y.2)‖ - Cm m) 0)) :=
        (((hBm.comp (measurable_fst.prodMk (radialCapProj_continuous.measurable.comp measurable_snd))).norm.sub_const
          (Cm m)).max measurable_const).ennreal_ofReal
      rw [lintegral_map hobs hι₀]
      exact hCm_tail m
    have hFmean : (∫⁻ γ, F γ ∂(P n : Measure C(Icc a b, CapSpace))) ≤ 2 := by
      calc
        (∫⁻ γ, F γ ∂(P n : Measure C(Icc a b, CapSpace))) =
            ∑' m : ℕ, ∫⁻ γ, (2 : ℝ≥0∞) ^ m * J m γ ∂(P n : Measure C(Icc a b, CapSpace)) :=
          lintegral_tsum (fun m => (measurable_const.mul (hJmeas m)).aemeasurable)
        _ = ∑' m : ℕ, (2 : ℝ≥0∞) ^ m * ∫⁻ γ, J m γ ∂(P n : Measure C(Icc a b, CapSpace)) := by
          congr 1
          funext m
          exact lintegral_const_mul _ (hJmeas m)
        _ ≤ ∑' m : ℕ, (2 : ℝ≥0∞) ^ m * (4⁻¹ : ℝ≥0∞) ^ m :=
          tsum_le_tsum (fun m => mul_le_mul' le_rfl (hJmean m))
        _ = ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ m := by
          congr 1
          funext m
          rw [← mul_pow]
          congr 1
          apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).1
          simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
          norm_num
        _ = 2 := ENNReal.tsum_geometric_two
    have hmarkov : (P n : Measure C(Icc a b, CapSpace)) {γ | (M : ℝ≥0∞) ≤ F γ} ≤ δ := by
      calc
        _ ≤ (∫⁻ γ, F γ ∂(P n : Measure C(Icc a b, CapSpace))) / M :=
          meas_ge_le_lintegral_div hFmeas.aemeasurable (by simp [hMpos.ne']) (by simp)
        _ ≤ 2 / M := ENNReal.div_le_div_right hFmean _
        _ ≤ δ := hMdiv
    have hesc : (P n : Measure C(Icc a b, CapSpace)) {γ | R < ‖γ‖} ≤ δ :=
      hRbound (hLpos n) (P n) (hmarg n) (hchar n)
    have hsub : (P n : Measure C(Icc a b, CapSpace)) K_tailᶜ ≤
        (P n : Measure C(Icc a b, CapSpace)) {γ | R < ‖γ‖} +
          (P n : Measure C(Icc a b, CapSpace)) {γ | (M : ℝ≥0∞) ≤ F γ} := by
      have hae : ∀ᵐ γ ∂(P n : Measure C(Icc a b, CapSpace)),
          γ ∈ K_tailᶜ → γ ∈ {γ | R < ‖γ‖} ∪ {γ | (M : ℝ≥0∞) ≤ F γ} := by
        filter_upwards [hchar n,
          ae_intervalIntegrable_clamped_path_observable hab ν' (P n) (hmarg n) hB'm hB'i]
          with γ hγ hγi
        intro hγK
        by_contra hnot
        simp only [mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hnot
        apply hγK
        have hnorm_t : ∀ t : Icc a b, ‖γ t‖ ≤ R := fun t => (γ.norm_coe_le_norm t).trans hnot.1
        refine ⟨hnorm_t, ?_⟩
        intro m s t
        have hdet := dist_le_linear_add_excess_of_characteristic hab hγ.1 hγi hγ.2 (Cm m)
          s s.property t t.property
        simp only [projIcc_val, Subtype.dist_eq] at hdet ⊢
        have hw : (2 : ℝ≥0∞) ^ m * J m γ ≤ M :=
          (le_tsum (fun k : ℕ => (2 : ℝ≥0∞) ^ k * J k γ) m).trans hnot.2.le
        have hJm_eq : J m γ = ∫⁻ u in Icc a b,
            ENNReal.ofReal (max (‖B' (u, γ (projIcc a b hab u))‖ - Cm m) 0) := by
          apply setLIntegral_congr_fun measurableSet_Icc
          intro u _
          have hu : (u, γ (projIcc a b hab u)) ∈ S_Y := hnorm_t (projIcc a b hab u)
          exact indicator_of_mem hu _
        have hi_real : Integrable
            (fun u => max (‖B' (u, γ (projIcc a b hab u))‖ - Cm m) 0)
            (volume.restrict (Icc a b)) :=
          (((intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hγi).norm.sub
            (integrable_const (Cm m))).sup (integrable_const 0)
        have hnonneg : 0 ≤ ∫ u in Icc a b,
            max (‖B' (u, γ (projIcc a b hab u))‖ - Cm m) 0 :=
          integral_nonneg fun _ => le_max_right _ _
        have hreal : (J m γ).toReal = ∫ u in Icc a b,
            max (‖B' (u, γ (projIcc a b hab u))‖ - Cm m) 0 := by
          rw [hJm_eq, ← ofReal_integral_eq_lintegral_ofReal hi_real
            (Eventually.of_forall fun _ => le_max_right _ _), ENNReal.toReal_ofReal hnonneg]
        have hwreal : (2 : ℝ) ^ m * (J m γ).toReal ≤ M := by
          simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
            ENNReal.toReal_natCast] using ENNReal.toReal_mono (by simp) hw
        have htail_le : (∫ u in Icc a b,
            max (‖B' (u, γ (projIcc a b hab u))‖ - Cm m) 0) ≤ r_mod m := by
          rw [← hreal]
          have hdiv := (le_div_iff₀' (pow_pos (by norm_num : (0 : ℝ) < 2) m)).2 hwreal
          rw [div_eq_mul_inv, ← inv_pow, ← one_div] at hdiv
          exact hdiv
        exact hdet.trans (add_le_add le_rfl htail_le)
      exact (measure_mono_ae hae).trans (measure_union_le _ _)
    calc
      (P n : Measure C(Icc a b, CapSpace)) K_tailᶜ ≤
          (P n : Measure C(Icc a b, CapSpace)) {γ | R < ‖γ‖} +
            (P n : Measure C(Icc a b, CapSpace)) {γ | (M : ℝ≥0∞) ≤ F γ} := hsub
      _ ≤ δ + δ := add_le_add hesc hmarkov
      _ = ε := ENNReal.add_halves ε
  have hsingle (k : ℕ) : ∃ K : Set C(Icc a b, CapSpace), IsCompact K ∧
      (P k : Measure C(Icc a b, CapSpace)) Kᶜ ≤ ε := by
    have ht : IsTightMeasureSet ({(P k : Measure C(Icc a b, CapSpace))} :
        Set (Measure C(Icc a b, CapSpace))) :=
      isTightMeasureSet_singleton
    obtain ⟨K, hK, hKbound⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ht ε hε
    exact ⟨K, hK, hKbound _ (mem_singleton _)⟩
  choose K_fin hK_fin_comp hK_fin_bound using hsingle
  let K_all : Set C(Icc a b, CapSpace) :=
    K_tail ∪ ⋃ k ∈ Finset.range N₀, K_fin k
  have hK_all : IsCompact K_all :=
    hK_tail.union (Finset.isCompact_biUnion (Finset.range N₀) (fun k _ => hK_fin_comp k))
  refine ⟨K_all, hK_all, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : N₀ ≤ n
  · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans (htail_compl n hn)
  · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr (lt_of_not_ge hn)
    have hsub : K_fin n ⊆ K_all :=
      (subset_biUnion_of_mem (u := K_fin) hmem).trans subset_union_right
    exact (measure_mono (compl_subset_compl.mpr hsub)).trans (hK_fin_bound n)

omit [MeasurableSpace H] [BorelSpace H] in
private theorem continuous_cutoff_bounded_defect
    {a b : ℝ} (hab : a ≤ b) (R : ℝ) (G : (ℝ × CapSpace) →ᵇ CapSpace) (t : Icc a b) :
    Continuous (fun γ : C(Icc a b, CapSpace) =>
      max 0 (min 1 (R - ‖γ‖)) *
        min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
          ∫ u in a..(t : ℝ), G (u, γ (projIcc a b hab u))‖) := by
  have hφ : Continuous (fun γ : C(Icc a b, CapSpace) => max 0 (min 1 (R - ‖γ‖))) :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hdef : Continuous (fun γ : C(Icc a b, CapSpace) =>
      min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
        ∫ u in a..(t : ℝ), G (u, γ (projIcc a b hab u))‖) :=
    continuous_const.min
      (((continuous_eval.comp (continuous_id.prodMk continuous_const)).sub
        (continuous_eval.comp (continuous_id.prodMk continuous_const))).sub
        (continuous_path_integral_boundedContinuous hab G a (t : ℝ))).norm
  exact hφ.mul hdef

private theorem stronglyMeasurable_clamped_path_intervalIntegral_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {a b : ℝ} (hab : a ≤ b) {q : ℝ × E → E} (hq : Measurable q) (t : Icc a b) :
    StronglyMeasurable (fun γ : C(Icc a b, E) =>
      ∫ u in a..(t : ℝ), q (u, γ (projIcc a b hab u))) := by
  have he : Continuous (fun p : C(Icc a b, E) × ℝ => p.1 (projIcc a b hab p.2)) := by
    fun_prop
  have hm_prod : Measurable (fun p : C(Icc a b, E) × ℝ => q (p.2, p.1 (projIcc a b hab p.2))) :=
    hq.comp (measurable_snd.prodMk he.measurable)
  simp_rw [intervalIntegral.integral_of_le t.property.1]
  exact hm_prod.stronglyMeasurable.integral_prod_right'

private theorem integrable_cutoff_measurable_defect
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {a b : ℝ} (hab : a ≤ b) (P : ProbabilityMeasure C(Icc a b, E))
    (R : ℝ) {q : ℝ × E → E} (hq : Measurable q) (t : Icc a b) :
    Integrable (fun γ : C(Icc a b, E) =>
      max 0 (min 1 (R - ‖γ‖)) *
        min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
          ∫ u in a..(t : ℝ), q (u, γ (projIcc a b hab u))‖)
      (P : Measure C(Icc a b, E)) := by
  have hintm := stronglyMeasurable_clamped_path_intervalIntegral_aux hab hq t
  have hφ : Continuous (fun γ : C(Icc a b, E) => max 0 (min 1 (R - ‖γ‖))) :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hm : Measurable (fun γ : C(Icc a b, E) =>
      max 0 (min 1 (R - ‖γ‖)) *
        min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
          ∫ u in a..(t : ℝ), q (u, γ (projIcc a b hab u))‖) :=
    hφ.measurable.mul (measurable_const.min
      (((ContinuousMap.measurable_eval t).sub
        (ContinuousMap.measurable_eval ⟨a, le_rfl, hab⟩)).sub hintm.measurable).norm)
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun γ => ?_)
  have hφ0 : 0 ≤ max 0 (min 1 (R - ‖γ‖)) := le_max_left _ _
  have hφ1 : max 0 (min 1 (R - ‖γ‖)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hmin0 : 0 ≤ min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
      ∫ u in a..(t : ℝ), q (u, γ (projIcc a b hab u))‖ :=
    le_min zero_le_one (norm_nonneg _)
  rw [Real.norm_of_nonneg (mul_nonneg hφ0 hmin0)]
  exact (mul_le_mul hφ1 (min_le_left _ _) hmin0 zero_le_one).trans_eq (mul_one 1)

private theorem ae_localized_endpoint_identity_of_radialCap_limit
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure H))
    {B : ℝ × H → H} (hBm : Measurable B)
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hab ν))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ s, s ≤ 1 → χ s = 1) (hχ0 : ∀ s, 2 ≤ s → χ s = 0)
    (L : ℕ → ℝ) (_hLpos : ∀ n, 0 < L n) (hLlim : Tendsto L atTop atTop)
    (νs : ℕ → C(Icc a b, ProbabilityMeasure CapSpace))
    (hνs_def : ∀ n t, νs n t = (ν t).map (radialCap χ (L n)))
    (bs : ℕ → ℝ × CapSpace → CapSpace)
    (hbs_def : ∀ n, bs n = conditionalCurrent (occupationMeasure hab ν)
      (fun z => (z.1, radialCap χ (L n) z.2))
      (fun z => fderiv ℝ (radialCap χ (L n)) z.2 (B z)))
    (hbs_m : ∀ n, Measurable (bs n))
    (hbs_int : ∀ n, Integrable (bs n) (occupationMeasure hab (νs n)))
    (Ps : ℕ → ProbabilityMeasure C(Icc a b, CapSpace))
    (hPs_marg : ∀ n t, (Ps n).map (fun γ : C(Icc a b, CapSpace) => γ t) = νs n t)
    (hPs_char : ∀ n, ∀ᵐ γ ∂(Ps n : Measure C(Icc a b, CapSpace)),
      AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun s => γ (projIcc a b hab s))
          (bs n (t, γ (projIcc a b hab t))) t)
    {P_inf : ProbabilityMeasure C(Icc a b, CapSpace)}
    {f : ℕ → ℕ} (hf_mono : StrictMono f) (hP_lim : Tendsto (Ps ∘ f) atTop (𝓝 P_inf))
    (hP_marg : ∀ t : Icc a b, P_inf.map (fun γ : C(Icc a b, CapSpace) => γ t) =
      (ν t).map radialCapIncl)
    (N : ℕ) (t : Icc a b) :
    ∀ᵐ γ : C(Icc a b, CapSpace) ∂(P_inf : Measure C(Icc a b, CapSpace)),
      ‖γ‖ ≤ (N : ℝ) →
        γ t - γ ⟨a, le_rfl, hab⟩ =
          ∫ u in a..(t : ℝ), radialCapIncl (B (u, radialCapProj (γ (projIcc a b hab u)))) := by
  let ν_incl : C(Icc a b, ProbabilityMeasure CapSpace) :=
    ⟨fun t => (ν t).map radialCapIncl,
      (ProbabilityMeasure.continuous_map radialCapIncl_continuous).comp ν.continuous⟩
  have hP_marg_incl (s : Icc a b) : P_inf.map (fun γ : C(Icc a b, CapSpace) => γ s) = ν_incl s :=
    hP_marg s
  let b_inf : ℝ × CapSpace → CapSpace :=
    fun y => radialCapIncl (B (y.1, radialCapProj y.2))
  let R : ℝ := (N : ℝ) + 1
  have hRpos : 0 < R := by positivity
  let S_Y : Set (ℝ × CapSpace) := {y : ℝ × CapSpace | ‖y.2‖ ≤ R}
  have hSY : MeasurableSet S_Y :=
    measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_const
  let b_R : ℝ × CapSpace → CapSpace := S_Y.indicator b_inf
  obtain ⟨hb_Rm, hb_Ri⟩ := integrable_incl_restricted_drift hab ν hBm hJ R
  change Measurable b_R at hb_Rm
  change Integrable b_R (occupationMeasure hab ν_incl) at hb_Ri
  let φ : C(Icc a b, CapSpace) → ℝ := fun γ => max 0 (min 1 (R - ‖γ‖))
  have hφ0 (γ : C(Icc a b, CapSpace)) : 0 ≤ φ γ := le_max_left _ _
  have hφ1 (γ : C(Icc a b, CapSpace)) : φ γ ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hzero : (∫ γ : C(Icc a b, CapSpace),
      φ γ * min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
        ∫ u in a..(t : ℝ), b_R (u, γ (projIcc a b hab u))‖
          ∂(P_inf : Measure C(Icc a b, CapSpace))) = 0 := by
    apply le_antisymm ?_ (integral_nonneg fun γ =>
      mul_nonneg (hφ0 γ) (le_min zero_le_one (norm_nonneg _)))
    apply le_of_forall_pos_le_add
    intro ε hε
    have hδ : 0 < ε / 2 := half_pos hε
    obtain ⟨G, hG_err, _hGi⟩ := hb_Ri.exists_boundedContinuous_integral_sub_le hδ
    let F_G : C(C(Icc a b, CapSpace), ℝ) :=
      ⟨fun γ => φ γ * min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
          ∫ u in a..(t : ℝ), G (u, γ (projIcc a b hab u))‖,
        continuous_cutoff_bounded_defect hab R G t⟩
    have hFG_0 (γ : C(Icc a b, CapSpace)) : 0 ≤ F_G γ :=
      mul_nonneg (hφ0 γ) (le_min zero_le_one (norm_nonneg _))
    have hFG_1 (γ : C(Icc a b, CapSpace)) : F_G γ ≤ 1 :=
      (mul_le_mul (hφ1 γ) (min_le_left _ _)
        (le_min zero_le_one (norm_nonneg _)) zero_le_one).trans_eq (mul_one 1)
    let FG_bcf : C(Icc a b, CapSpace) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound F_G 1 (by
      intro γ δ'
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith only [hFG_0 γ, hFG_0 δ', hFG_1 γ, hFG_1 δ'])
    have hFG_tendsto : Tendsto (fun k => ∫ γ, FG_bcf γ ∂(Ps (f k) : Measure C(Icc a b, CapSpace)))
        atTop (𝓝 (∫ γ, FG_bcf γ ∂(P_inf : Measure C(Icc a b, CapSpace)))) :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction FG_bcf).continuousAt.tendsto.comp
        hP_lim
    obtain ⟨K_idx, hK_idx⟩ :=
      eventually_atTop.1 ((hLlim.comp hf_mono.tendsto_atTop).eventually_gt_atTop (2 * R))
    have hk_bound (k : ℕ) (hk : K_idx ≤ k) :
        (∫ γ, FG_bcf γ ∂(Ps (f k) : Measure C(Icc a b, CapSpace))) ≤
          ∫ y, ‖b_R y - G y‖ ∂occupationMeasure hab ν_incl := by
      let n := f k
      have hRn : 2 * R < L n := hK_idx k hk
      have hGn_int : Integrable (fun y => S_Y.indicator (fun y => ‖bs n y - G y‖) y)
          (occupationMeasure hab (νs n)) :=
        ((hbs_int n).sub (G.integrable _)).norm.indicator hSY
      have hGn_m : Measurable (fun y => S_Y.indicator (fun y => ‖bs n y - G y‖) y) :=
        ((hbs_m n).sub G.continuous.measurable).norm.indicator hSY
      have heq_n := ae_endpoint_integral_of_characteristics hab (νs n) (Ps n) (hPs_marg n)
        (hbs_m n) (hbs_int n) (hPs_char n)
      have hprod_n : Integrable (fun p : C(Icc a b, CapSpace) × ℝ =>
          S_Y.indicator (fun y => ‖bs n y - G y‖) (p.2, p.1 (projIcc a b hab p.2)))
          ((Ps n : Measure C(Icc a b, CapSpace)).prod (volume.restrict (Icc a b))) :=
        integrable_clamped_path_real_prod hab (νs n) (Ps n) (hPs_marg n) hGn_m hGn_int
      have hpath_n : Integrable (fun γ : C(Icc a b, CapSpace) =>
          ∫ u in a..b, S_Y.indicator (fun y => ‖bs n y - G y‖)
            (u, γ (projIcc a b hab u)))
          (Ps n : Measure C(Icc a b, CapSpace)) := by
        simp_rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
        exact hprod_n.integral_prod_left
      have htonelli_n : (∫ γ : C(Icc a b, CapSpace),
          (∫ u in a..b, S_Y.indicator (fun y => ‖bs n y - G y‖)
            (u, γ (projIcc a b hab u)))
          ∂(Ps n : Measure C(Icc a b, CapSpace))) =
          ∫ y in S_Y, ‖bs n y - G y‖ ∂occupationMeasure hab (νs n) := by
        simp_rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
        rw [← integral_prod _ hprod_n]
        have he : Continuous (fun p : C(Icc a b, CapSpace) × ℝ => p.1 (projIcc a b hab p.2)) := by
          fun_prop
        have hm_obs : Measurable (fun p : C(Icc a b, CapSpace) × ℝ =>
            ENNReal.ofReal (S_Y.indicator (fun y => ‖bs n y - G y‖)
              (p.2, p.1 (projIcc a b hab p.2)))) :=
          (hGn_m.comp (measurable_snd.prodMk he.measurable)).ennreal_ofReal
        have hnn : ∀ p : C(Icc a b, CapSpace) × ℝ,
            0 ≤ S_Y.indicator (fun y => ‖bs n y - G y‖) (p.2, p.1 (projIcc a b hab p.2)) :=
          fun _ => indicator_nonneg (fun _ _ => norm_nonneg _) _
        have hnn' : ∀ y : ℝ × CapSpace,
            0 ≤ S_Y.indicator (fun y => ‖bs n y - G y‖) y :=
          fun _ => indicator_nonneg (fun _ _ => norm_nonneg _) _
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hprod_n.aestronglyMeasurable,
          lintegral_prod _ hm_obs.aemeasurable]
        have hocc_eq : (∫⁻ γ, (∫⁻ t in Icc a b,
            ENNReal.ofReal (S_Y.indicator (fun y => ‖bs n y - G y‖) (t, γ (projIcc a b hab t))))
            ∂(Ps n : Measure C(Icc a b, CapSpace))) =
            ∫⁻ y, ENNReal.ofReal (S_Y.indicator (fun y => ‖bs n y - G y‖) y)
              ∂occupationMeasure hab (νs n) :=
          lintegral_clamped_path_eq_occupationMeasure hab (νs n) (Ps n) (hPs_marg n)
            hGn_m.ennreal_ofReal
        rw [hocc_eq, ← ofReal_integral_eq_lintegral_ofReal hGn_int (Eventually.of_forall hnn'),
          ENNReal.toReal_ofReal (integral_nonneg hnn'), integral_indicator hSY]
      have hmono_n : (∫ γ, FG_bcf γ ∂(Ps n : Measure C(Icc a b, CapSpace))) ≤
          ∫ γ : C(Icc a b, CapSpace),
            (∫ u in a..b, S_Y.indicator (fun y => ‖bs n y - G y‖)
              (u, γ (projIcc a b hab u)))
            ∂(Ps n : Measure C(Icc a b, CapSpace)) := by
        apply integral_mono_ae (FG_bcf.integrable _) hpath_n
        filter_upwards [heq_n,
          ae_intervalIntegrable_clamped_path_observable hab (νs n) (Ps n) (hPs_marg n)
            (hbs_m n) (hbs_int n)] with γ hγ hγi
        by_cases hR : R ≤ ‖γ‖
        · have hφz : φ γ = 0 := max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hR))
          change φ γ * _ ≤ _
          rw [hφz, zero_mul]
          exact intervalIntegral.integral_nonneg_of_forall hab
            (fun _ => indicator_nonneg (fun _ _ => norm_nonneg _) _)
        · have hlt : ‖γ‖ < R := lt_of_not_ge hR
          have hsub : uIcc a (t : ℝ) ⊆ uIcc a b := uIcc_subset_uIcc_left (Icc_subset_uIcc t.property)
          have hGi_path : IntervalIntegrable (fun u => G (u, γ (projIcc a b hab u))) volume a b :=
            (G.continuous.comp (continuous_id.prodMk (γ.continuous.comp continuous_projIcc))).intervalIntegrable _ _
          have hind_eq : (fun u => S_Y.indicator (fun y => ‖bs n y - G y‖)
              (u, γ (projIcc a b hab u))) =
              fun u => ‖bs n (u, γ (projIcc a b hab u)) - G (u, γ (projIcc a b hab u))‖ := by
            funext u
            have hu : (u, γ (projIcc a b hab u)) ∈ S_Y :=
              (γ.norm_coe_le_norm (projIcc a b hab u)).trans hlt.le
            exact indicator_of_mem hu _
          rw [hind_eq]
          have hbound1 : FG_bcf γ ≤ min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
              ∫ u in a..(t : ℝ), G (u, γ (projIcc a b hab u))‖ :=
            mul_le_of_le_one_left (le_min zero_le_one (norm_nonneg _)) (hφ1 γ)
          refine hbound1.trans ?_
          rw [hγ t, ← intervalIntegral.integral_sub (hγi.mono_set hsub) (hGi_path.mono_set hsub)]
          exact (min_le_right _ _).trans
            ((intervalIntegral.norm_integral_le_integral_norm t.property.1).trans
              (intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2
                (Eventually.of_forall fun _ => norm_nonneg _) (hγi.sub hGi_path).norm))
      have hν_eq : νs n = ⟨fun t => (ν t).map (radialCap χ (L n)),
          (ProbabilityMeasure.continuous_map (contDiff_radialCap hχ (L n)).continuous).comp ν.continuous⟩ :=
        DFunLike.coe_injective (funext (hνs_def n))
      have hloc_pre := ae_conditionalCurrent_radialCap_eq_inner hab ν hBm hJ hχ hχ1 hχ0 hRpos.le hRn
      have hloc : ∀ᵐ y ∂occupationMeasure hab (νs n), ‖y.2‖ ≤ R → bs n y = b_inf y := by
        simpa only [hbs_def n, ← hν_eq] using hloc_pre
      have h1 : (∫ y in S_Y, ‖bs n y - G y‖ ∂occupationMeasure hab (νs n)) =
          ∫ y in S_Y, ‖b_inf y - G y‖ ∂occupationMeasure hab (νs n) := by
        apply setIntegral_congr_ae hSY
        filter_upwards [hloc] with y hy hyS
        rw [hy hyS]
      have h2 : (∫ y in S_Y, ‖b_inf y - G y‖ ∂occupationMeasure hab (νs n)) =
          ∫ y in S_Y, ‖b_inf y - G y‖ ∂occupationMeasure hab ν_incl := by
        rw [hν_eq, occupationMeasure_radialCap_restrict_closedBall hab ν hχ hχ1 hRpos.le hRn,
          occupationMeasure_incl_restrict_closedBall hab ν R]
      have h3 : (∫ y in S_Y, ‖b_inf y - G y‖ ∂occupationMeasure hab ν_incl) =
          ∫ y in S_Y, ‖b_R y - G y‖ ∂occupationMeasure hab ν_incl := by
        apply setIntegral_congr_ae hSY
        exact Eventually.of_forall fun y hyS => by simp only [b_R, indicator_of_mem hyS]
      have hle_total : (∫ y in S_Y, ‖b_R y - G y‖ ∂occupationMeasure hab ν_incl) ≤
          ∫ y, ‖b_R y - G y‖ ∂occupationMeasure hab ν_incl :=
        setIntegral_le_integral ((hb_Ri.sub (G.integrable _)).norm)
          (Eventually.of_forall fun _ => norm_nonneg _)
      exact (hmono_n.trans_eq htonelli_n).trans ((h1.trans (h2.trans h3)).trans_le hle_total)
    have hFG_lim : (∫ γ, FG_bcf γ ∂(P_inf : Measure C(Icc a b, CapSpace))) ≤
        ∫ y, ‖b_R y - G y‖ ∂occupationMeasure hab ν_incl :=
      le_of_tendsto hFG_tendsto (eventually_atTop.mpr ⟨K_idx, hk_bound⟩)
    have hP_bRi := ae_intervalIntegrable_clamped_path_observable hab ν_incl P_inf hP_marg_incl
      hb_Rm hb_Ri
    have hP_path_err : (∫ γ : C(Icc a b, CapSpace),
        (∫ u in a..b, ‖b_R (u, γ (projIcc a b hab u)) - G (u, γ (projIcc a b hab u))‖)
        ∂(P_inf : Measure C(Icc a b, CapSpace))) =
        ∫ y, ‖b_R y - G y‖ ∂occupationMeasure hab ν_incl :=
      integral_clamped_path_norm_eq hab ν_incl P_inf hP_marg_incl
        (q := fun y => b_R y - G y) (hb_Rm.sub G.continuous.measurable) (hb_Ri.sub (G.integrable _))
    have hP_err_int : Integrable (fun γ : C(Icc a b, CapSpace) =>
        ∫ u in a..b, ‖b_R (u, γ (projIcc a b hab u)) - G (u, γ (projIcc a b hab u))‖)
        (P_inf : Measure C(Icc a b, CapSpace)) := by
      simp_rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
      exact (integrable_clamped_path_observable_prod hab ν_incl P_inf hP_marg_incl
        (q := fun y => b_R y - G y) (hb_Rm.sub G.continuous.measurable)
        (hb_Ri.sub (G.integrable _))).integral_norm_prod_left
    have hP_loc_int := integrable_cutoff_measurable_defect hab P_inf R hb_Rm t
    have hP_compare : (∫ γ : C(Icc a b, CapSpace),
        φ γ * min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
          ∫ u in a..(t : ℝ), b_R (u, γ (projIcc a b hab u))‖
            ∂(P_inf : Measure C(Icc a b, CapSpace))) ≤
        (∫ γ, FG_bcf γ ∂(P_inf : Measure C(Icc a b, CapSpace))) +
          ∫ γ : C(Icc a b, CapSpace),
            (∫ u in a..b, ‖b_R (u, γ (projIcc a b hab u)) - G (u, γ (projIcc a b hab u))‖)
            ∂(P_inf : Measure C(Icc a b, CapSpace)) := by
      rw [← integral_add (FG_bcf.integrable _) hP_err_int]
      apply integral_mono_ae hP_loc_int ((FG_bcf.integrable _).add hP_err_int)
      filter_upwards [hP_bRi] with γ hγR
      have hGi : IntervalIntegrable (fun u => G (u, γ (projIcc a b hab u))) volume a b :=
        (G.continuous.comp (continuous_id.prodMk (γ.continuous.comp continuous_projIcc))).intervalIntegrable _ _
      have hsub : uIcc a (t : ℝ) ⊆ uIcc a b := uIcc_subset_uIcc_left (Icc_subset_uIcc t.property)
      let δ_err := ∫ u in a..b, ‖b_R (u, γ (projIcc a b hab u)) - G (u, γ (projIcc a b hab u))‖
      have hδ_nn : 0 ≤ δ_err := intervalIntegral.integral_nonneg_of_forall hab (fun _ => norm_nonneg _)
      have herr : ‖(∫ u in a..(t : ℝ), G (u, γ (projIcc a b hab u))) -
          ∫ u in a..(t : ℝ), b_R (u, γ (projIcc a b hab u))‖ ≤ δ_err := by
        rw [norm_sub_rev, ← intervalIntegral.integral_sub (hγR.mono_set hsub) (hGi.mono_set hsub)]
        exact (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans
          (intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2
            (Eventually.of_forall fun _ => norm_nonneg _) (hγR.sub hGi).norm)
      have htri := norm_add_le
        (γ t - γ ⟨a, le_rfl, hab⟩ - ∫ u in a..(t : ℝ), G (u, γ (projIcc a b hab u)))
        ((∫ u in a..(t : ℝ), G (u, γ (projIcc a b hab u))) -
          ∫ u in a..(t : ℝ), b_R (u, γ (projIcc a b hab u)))
      rw [sub_add_sub_cancel] at htri
      have htri' : ‖γ t - γ ⟨a, le_rfl, hab⟩ - ∫ u in a..(t : ℝ), b_R (u, γ (projIcc a b hab u))‖ ≤
          ‖γ t - γ ⟨a, le_rfl, hab⟩ - ∫ u in a..(t : ℝ), G (u, γ (projIcc a b hab u))‖ + δ_err :=
        htri.trans (add_le_add le_rfl herr)
      have hmin : min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
            ∫ u in a..(t : ℝ), b_R (u, γ (projIcc a b hab u))‖ ≤
          min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
            ∫ u in a..(t : ℝ), G (u, γ (projIcc a b hab u))‖ + δ_err := by
        by_cases hs : ‖γ t - γ ⟨a, le_rfl, hab⟩ -
            ∫ u in a..(t : ℝ), G (u, γ (projIcc a b hab u))‖ ≤ 1
        · rw [min_eq_right hs]
          exact (min_le_right _ _).trans htri'
        · rw [min_eq_left (le_of_lt (lt_of_not_ge hs))]
          exact (min_le_left _ _).trans (le_add_of_nonneg_right hδ_nn)
      calc
        φ γ * min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
            ∫ u in a..(t : ℝ), b_R (u, γ (projIcc a b hab u))‖ ≤
            φ γ * (min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
              ∫ u in a..(t : ℝ), G (u, γ (projIcc a b hab u))‖ + δ_err) :=
          mul_le_mul_of_nonneg_left hmin (hφ0 γ)
        _ = FG_bcf γ + φ γ * δ_err := by dsimp [FG_bcf, F_G]; ring
        _ ≤ FG_bcf γ + δ_err := add_le_add le_rfl (mul_le_of_le_one_left hδ_nn (hφ1 γ))
    linarith only [hP_compare, hFG_lim, hP_path_err, hG_err]
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun γ => mul_nonneg (hφ0 γ) (le_min zero_le_one (norm_nonneg _)))
    (integrable_cutoff_measurable_defect hab P_inf R hb_Rm t)).mp hzero
  filter_upwards [hae_zero] with γ hγ hγN
  have hφ_one : φ γ = 1 := by
    change max 0 (min 1 (R - ‖γ‖)) = 1
    have h1 : 1 ≤ R - ‖γ‖ := by dsimp [R]; linarith only [hγN]
    rw [min_eq_left h1, max_eq_right zero_le_one]
  rw [hφ_one, one_mul] at hγ
  have hnorm0 : ‖γ t - γ ⟨a, le_rfl, hab⟩ -
      ∫ u in a..(t : ℝ), b_R (u, γ (projIcc a b hab u))‖ = 0 := by
    by_contra hne
    have hpos := lt_min zero_lt_one (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))
    rw [hγ] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  have hind_eq : (fun u => b_R (u, γ (projIcc a b hab u))) =
      fun u => b_inf (u, γ (projIcc a b hab u)) := by
    funext u
    have hu : (u, γ (projIcc a b hab u)) ∈ S_Y :=
      (γ.norm_coe_le_norm (projIcc a b hab u)).trans (hγN.trans (by dsimp [R]; linarith))
    exact indicator_of_mem hu _
  rw [hind_eq] at hnorm0
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Every radial-integrable, locally full-drift integrable weak continuity
equation admits a genuine continuous-path characteristic law on `[a, b]` with
every prescribed marginal, endpoint integral identity, absolute continuity,
and a.e. ODE. Both endpoints, `a = b`, and dimension zero are retained. -/
theorem exists_characteristic_law_of_radial_weak_curve
    {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure H))
    {B : ℝ × H → H} (hBm : Measurable B)
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hab ν))
    (hrad : Integrable (fun z => |⟪B z, z.2⟫| / (1 + ‖z.2‖) ^ 2)
      (occupationMeasure hab ν))
    (hweak : HasWeakContinuityEquation
      ⟨Ioo a b ×ˢ (univ : Set H), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hab ν) B) :
    ∃ Q : ProbabilityMeasure C(Icc a b, H),
      (∀ t : Icc a b, Q.map (fun γ : C(Icc a b, H) => γ t) = ν t) ∧
      ∀ᵐ γ : C(Icc a b, H) ∂(Q : Measure C(Icc a b, H)),
        (∀ t : Icc a b, γ t - γ ⟨a, le_rfl, hab⟩ =
          ∫ u in a..(t : ℝ), B (u, γ (projIcc a b hab u))) ∧
        AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => γ (projIcc a b hab s))
            (B (t, γ (projIcc a b hab t))) t := by
  obtain ⟨χ, C, hC, hχ, _hχanti, hχb, hχ1, hχ0, hχd0, hχd⟩ :=
    Analysis.exists_smooth_energy_cutoff_profile
  let L : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hLpos (n : ℕ) : 0 < L n := by positivity
  have hLlim : Tendsto L atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  let νs : ℕ → C(Icc a b, ProbabilityMeasure CapSpace) := fun n =>
    ⟨fun t => (ν t).map (radialCap χ (L n)),
      (ProbabilityMeasure.continuous_map (contDiff_radialCap hχ (L n)).continuous).comp ν.continuous⟩
  let bs : ℕ → ℝ × CapSpace → CapSpace := fun n =>
    conditionalCurrent (occupationMeasure hab ν)
      (fun z => (z.1, radialCap χ (L n) z.2))
      (fun z => fderiv ℝ (radialCap χ (L n)) z.2 (B z))
  have hcap (n : ℕ) := probabilityCurve_weakContinuityEquation_radialCap hab ν hBm hJ hweak
    hχ hχ0 (hLpos n)
  have hconstruct (n : ℕ) : ∃ Pn : ProbabilityMeasure C(Icc a b, CapSpace),
      (∀ t : Icc a b, Pn.map (fun γ : C(Icc a b, CapSpace) => γ t) = νs n t) ∧
      ∀ᵐ γ : C(Icc a b, CapSpace) ∂(Pn : Measure C(Icc a b, CapSpace)),
        AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => γ (projIcc a b hab s))
            (bs n (t, γ (projIcc a b hab t))) t := by
    obtain ⟨K, hK, hνK⟩ := (hcap n).2.2.2
    obtain ⟨Pn, hPnmarg, hPnchar⟩ := exists_characteristic_law_of_compact_weak_curve hab (νs n)
      (hcap n).1 (hcap n).2.1 (hcap n).2.2.1 hK hνK
    exact ⟨Pn, hPnmarg, hPnchar.mono fun _ hγ => hγ.2⟩
  choose Ps hPs_marg hPs_char using hconstruct
  have hrad_sq : Integrable (fun z => |⟪B z, z.2⟫| / (1 + ‖z.2‖ ^ 2)) (occupationMeasure hab ν) :=
    integrable_radial_squared_denominator hBm hrad
  have htight := isTightMeasureSet_radialCap_laws hab ν hBm hJ hrad_sq hχ hχb hχ1 hχ0 hχd0 hC hχd
    L hLpos hLlim Ps hPs_marg hPs_char
  let ν_incl : C(Icc a b, ProbabilityMeasure CapSpace) :=
    ⟨fun t => (ν t).map radialCapIncl,
      (ProbabilityMeasure.continuous_map radialCapIncl_continuous).comp ν.continuous⟩
  have hν_lim (t : Icc a b) :
      Tendsto (fun n => (Ps n).map (fun γ : C(Icc a b, CapSpace) => γ t))
        atTop (𝓝 (ν_incl t)) := by
    have heq : (fun n => (Ps n).map (fun γ : C(Icc a b, CapSpace) => γ t)) =
        fun n => (ν t).map (radialCap χ (L n)) := by
      funext n
      exact hPs_marg n t
    rw [heq]
    exact tendsto_map_radialCap_nhds_incl hχ hχ1 hLpos hLlim (ν t)
  obtain ⟨P_inf, f, hf_mono, hP_lim, hP_marg⟩ :=
    exists_subsequence_continuous_path_law_with_marginals Ps htight ν_incl hν_lim
  have hP_marg_incl (s : Icc a b) : P_inf.map (fun γ : C(Icc a b, CapSpace) => γ s) = ν_incl s :=
    hP_marg s
  let b_inf : ℝ × CapSpace → CapSpace :=
    fun y => radialCapIncl (B (y.1, radialCapProj y.2))
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (Icc a b)
  have hSae : ∀ᵐ γ : C(Icc a b, CapSpace) ∂(P_inf : Measure C(Icc a b, CapSpace)),
      ∀ N : ℕ, ∀ t ∈ S, ‖γ‖ ≤ (N : ℝ) →
        γ t - γ ⟨a, le_rfl, hab⟩ =
          ∫ u in a..(t : ℝ), b_inf (u, γ (projIcc a b hab u)) := by
    refine ae_all_iff.2 fun N => (ae_ball_iff hSc).2 fun t _ => ?_
    exact ae_localized_endpoint_identity_of_radialCap_limit hab ν hBm hJ hχ hχ1 hχ0
      L hLpos hLlim νs (fun _ _ => rfl) bs (fun _ => rfl)
      (fun n => (hcap n).1) (fun n => (hcap n).2.1) Ps hPs_marg hPs_char
      hf_mono hP_lim hP_marg N t
  have hInt_ae : ∀ᵐ γ : C(Icc a b, CapSpace) ∂(P_inf : Measure C(Icc a b, CapSpace)),
      ∀ N : ℕ, IntervalIntegrable
        (fun u => ({y : ℝ × CapSpace | ‖y.2‖ ≤ (N : ℝ)}).indicator b_inf
          (u, γ (projIcc a b hab u))) volume a b := by
    rw [ae_all_iff]
    intro N
    obtain ⟨hmN, hiN⟩ := integrable_incl_restricted_drift hab ν hBm hJ N
    exact ae_intervalIntegrable_clamped_path_observable hab ν_incl P_inf hP_marg hmN hiN
  have hP_inf_char : ∀ᵐ γ : C(Icc a b, CapSpace) ∂(P_inf : Measure C(Icc a b, CapSpace)),
      IntervalIntegrable (fun u => b_inf (u, γ (projIcc a b hab u))) volume a b ∧
      (∀ t : Icc a b, γ t - γ ⟨a, le_rfl, hab⟩ =
        ∫ u in a..(t : ℝ), b_inf (u, γ (projIcc a b hab u))) ∧
      AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun s => γ (projIcc a b hab s))
          (b_inf (t, γ (projIcc a b hab t))) t := by
    filter_upwards [hSae, hInt_ae] with γ hγS hγI
    obtain ⟨N, hN⟩ := exists_nat_ge ‖γ‖
    have hind_eq : (fun u => ({y : ℝ × CapSpace | ‖y.2‖ ≤ (N : ℝ)}).indicator b_inf
        (u, γ (projIcc a b hab u))) =
        fun u => b_inf (u, γ (projIcc a b hab u)) := by
      funext u
      have hu : (u, γ (projIcc a b hab u)) ∈ {y : ℝ × CapSpace | ‖y.2‖ ≤ (N : ℝ)} :=
        (γ.norm_coe_le_norm (projIcc a b hab u)).trans hN
      exact indicator_of_mem hu _
    have hγIi : IntervalIntegrable (fun u => b_inf (u, γ (projIcc a b hab u))) volume a b := by
      simpa only [hind_eq] using hγI N
    have hprim : AbsolutelyContinuousOnInterval
        (fun t => ∫ u in a..t, b_inf (u, γ (projIcc a b hab u))) a b :=
      Analysis.absolutelyContinuousOnInterval_vectorPrimitive hγIi left_mem_uIcc
    have hpc : Continuous (fun t : Icc a b =>
        ∫ u in a..(t : ℝ), b_inf (u, γ (projIcc a b hab u))) :=
      hprim.continuousOn.comp_continuous continuous_subtype_val
        (fun t => Icc_subset_uIcc t.property)
    have hall := Set.EqOn.closure (fun t ht => hγS N t ht hN) (γ.continuous.sub continuous_const) hpc
    rw [hSd.closure_eq] at hall
    have hevery (t : Icc a b) : γ t - γ ⟨a, le_rfl, hab⟩ =
        ∫ u in a..(t : ℝ), b_inf (u, γ (projIcc a b hab u)) := hall (mem_univ t)
    refine ⟨hγIi, hevery, Analysis.ac_ae_hasDerivAt_of_intervalIntegral_eq hab hγIi ?_⟩
    intro t ht
    simpa only [projIcc_of_mem hab ht, projIcc_left] using hevery ⟨t, ht⟩
  let π_proj : CapSpace →L[ℝ] H := WithLp.fstL 2 ℝ H ℝ
  let I₀ : H →L[ℝ] CapSpace :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ H ℝ)
  have hI₀_eq (x : H) : I₀ x = radialCapIncl x := rfl
  have hπ_incl (x : H) : π_proj (I₀ x) = x := rfl
  have hrange_closed : IsClosed (range (radialCapIncl (H := H))) := by
    have heq : range (radialCapIncl (H := H)) = {y : CapSpace | y.snd = 0} := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        rfl
      · intro hy
        change y.snd = 0 at hy
        refine ⟨y.fst, ?_⟩
        apply WithLp.equiv 2 (H × ℝ) |>.injective
        ext <;> simp [radialCapIncl, hy]
    rw [heq]
    exact isClosed_eq (WithLp.sndL 2 ℝ H ℝ).continuous continuous_const
  have hsupport : ∀ᵐ γ : C(Icc a b, CapSpace) ∂(P_inf : Measure C(Icc a b, CapSpace)),
      ∀ t : Icc a b, γ t ∈ range (radialCapIncl (H := H)) := by
    apply ae_all_time_mem_closed_of_marginals P_inf hrange_closed
    intro t
    have hmt : P_inf.map (fun γ : C(Icc a b, CapSpace) => γ t) = (ν t).map radialCapIncl :=
      hP_marg t
    rw [hmt, ProbabilityMeasure.map_apply' _ radialCapIncl_continuous.measurable.aemeasurable
      hrange_closed.measurableSet.compl]
    have hempty : radialCapIncl ⁻¹' (range (radialCapIncl (H := H)))ᶜ = (∅ : Set H) := by
      ext x
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      exact mem_range_self x
    rw [hempty, measure_empty]
  let project : C(Icc a b, CapSpace) → C(Icc a b, H) :=
    π_proj.compLeftContinuous ℝ (Icc a b)
  let lift : C(Icc a b, H) → C(Icc a b, CapSpace) :=
    I₀.compLeftContinuous ℝ (Icc a b)
  have hlift_apply (γ : C(Icc a b, H)) (t : Icc a b) : lift γ t = I₀ (γ t) := rfl
  have hproj_cont : Continuous project := (π_proj.compLeftContinuous ℝ (Icc a b)).continuous
  have hlift_cont : Continuous lift := (I₀.compLeftContinuous ℝ (Icc a b)).continuous
  let Q : ProbabilityMeasure C(Icc a b, H) := P_inf.map project
  refine ⟨Q, ?_, ?_⟩
  · intro t
    apply Subtype.ext
    change ((P_inf : Measure C(Icc a b, CapSpace)).map project).map (fun γ : C(Icc a b, H) => γ t) =
      (ν t : Measure H)
    rw [Measure.map_map (ContinuousMap.measurable_eval t) hproj_cont.measurable]
    have hcomp : (fun γ : C(Icc a b, H) => γ t) ∘ project =
        radialCapProj ∘ (fun γ : C(Icc a b, CapSpace) => γ t) := rfl
    rw [hcomp, ← Measure.map_map radialCapProj_continuous.measurable (ContinuousMap.measurable_eval t)]
    have heval : (P_inf : Measure C(Icc a b, CapSpace)).map (fun γ : C(Icc a b, CapSpace) => γ t) =
        (ν t : Measure H).map radialCapIncl := congrArg Subtype.val (hP_marg t)
    rw [heval, Measure.map_map radialCapProj_continuous.measurable radialCapIncl_continuous.measurable]
    have hid : radialCapProj ∘ radialCapIncl = (id : H → H) := by
      funext x
      exact radialCapProj_incl x
    rw [hid, Measure.map_id]
  · have hrec : (Q : Measure C(Icc a b, H)).map lift = (P_inf : Measure C(Icc a b, CapSpace)) := by
      change ((P_inf : Measure C(Icc a b, CapSpace)).map project).map lift = _
      rw [Measure.map_map hlift_cont.measurable hproj_cont.measurable]
      have hid : lift ∘ project =ᵐ[(P_inf : Measure C(Icc a b, CapSpace))] id := by
        filter_upwards [hsupport] with γ hγ
        apply ContinuousMap.ext
        intro t
        obtain ⟨x, hx⟩ := hγ t
        change I₀ (π_proj (γ t)) = γ t
        rw [← hx, ← hI₀_eq, hπ_incl]
      rw [Measure.map_congr hid, Measure.map_id]
    have hcharQ := ae_of_ae_map hlift_cont.measurable.aemeasurable
      (show ∀ᵐ γ : C(Icc a b, CapSpace) ∂(Q : Measure C(Icc a b, H)).map lift,
        IntervalIntegrable (fun u => b_inf (u, γ (projIcc a b hab u))) volume a b ∧
        (∀ t : Icc a b, γ t - γ ⟨a, le_rfl, hab⟩ =
          ∫ u in a..(t : ℝ), b_inf (u, γ (projIcc a b hab u))) ∧
        AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => γ (projIcc a b hab s))
            (b_inf (t, γ (projIcc a b hab t))) t by rw [hrec]; exact hP_inf_char)
    filter_upwards [hcharQ] with γ hγ
    have hb_eq (u : ℝ) : π_proj (b_inf (u, lift γ (projIcc a b hab u))) =
        B (u, γ (projIcc a b hab u)) := by
      change π_proj (radialCapIncl (B (u, radialCapProj (I₀ (γ (projIcc a b hab u)))))) = _
      rw [← hI₀_eq, hπ_incl]
      rfl
    have hb_eq' (u : ℝ) : π_proj (b_inf (u, I₀ (γ (projIcc a b hab u)))) =
        B (u, γ (projIcc a b hab u)) := hb_eq u
    refine ⟨?_, ?_, ?_⟩
    · intro t
      have hsub : uIcc a (t : ℝ) ⊆ uIcc a b := uIcc_subset_uIcc_left (Icc_subset_uIcc t.property)
      have hcomm := π_proj.intervalIntegral_comp_comm (hγ.1.mono_set hsub)
      have hteq := congrArg π_proj (hγ.2.1 t)
      change π_proj (I₀ (γ t) - I₀ (γ ⟨a, le_rfl, hab⟩)) = _ at hteq
      rw [map_sub, hπ_incl, hπ_incl, ← hcomm] at hteq
      simpa only [hb_eq] using hteq
    · have hac := π_proj.lipschitzWith.comp_absolutelyContinuousOnInterval hγ.2.2.1
      simpa only [Function.comp_def, hlift_apply, hπ_incl] using hac
    · filter_upwards [hγ.2.2.2] with t ht
      have hder := π_proj.hasFDerivAt.comp_hasDerivAt t ht
      simpa only [Function.comp_def, hlift_apply, hπ_incl, hb_eq'] using hder

end RadialSuperposition

end SpaceTimeHWI.Kinetic

end