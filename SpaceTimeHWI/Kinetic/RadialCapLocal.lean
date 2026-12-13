/-
Local identification of the conditional radial-cap current on inner balls.
-/
module

public import SpaceTimeHWI.Kinetic.RadialCapCurve
public import SpaceTimeHWI.Kinetic.ConditionalCurrent
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local identification on inner balls

For any radius `r ≥ 0` and cap scale `L > 2 r`, the radial cap maps the inner
ball `{‖x‖ ≤ r}` bijectively onto the embedded inner ball `{‖y‖ ≤ r}` with
second coordinate zero, while every point with `‖x‖ ≥ L` has image norm at
least `L / √2 > r`. Consequently no exterior point enters the inner ball of
radius `r`.

On those inner preimages the cap differential is the literal inclusion `i₀`.
Therefore the conditional cap current agrees with `i₀ ∘ B ∘ (id × π)` almost
everywhere on the inner ball, and the restricted occupation measure is the
pushforward of the original restricted occupation measure. Local integrability
of the original current on compact spacetime balls gives genuine integrability
on every inner ball without assuming global full-drift `L¹`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Topology ContDiff

namespace SpaceTimeHWI.Kinetic

section CapGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inclusion of `H` as the zero-extra-coordinate slice in `WithLp 2 (H × ℝ)`. -/
@[expose] noncomputable def radialCapIncl (x : H) : WithLp 2 (H × ℝ) :=
  WithLp.toLp 2 (x, (0 : ℝ))

/-- Projection from `WithLp 2 (H × ℝ)` onto the `H` coordinate. -/
@[expose] noncomputable def radialCapProj (y : WithLp 2 (H × ℝ)) : H :=
  (WithLp.ofLp y).1

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
theorem radialCapProj_incl (x : H) : radialCapProj (radialCapIncl x) = x := rfl

omit [InnerProductSpace ℝ H] in
theorem norm_radialCapIncl (x : H) : ‖radialCapIncl x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [radialCapIncl, WithLp.prod_norm_sq_eq_of_L2]
  change ‖x‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 = ‖x‖ ^ 2
  simp

/-- When `2 * r < L`, a point maps into the closed ball of radius `r` iff the
input point itself lies in the closed ball of radius `r`. -/
theorem norm_radialCap_le_iff {χ : ℝ → ℝ}
    (hχ1 : ∀ s, s ≤ 1 → χ s = 1) {r L : ℝ} (hr : 0 ≤ r) (hrL : 2 * r < L) (x : H) :
    ‖radialCap χ L x‖ ≤ r ↔ ‖x‖ ≤ r := by
  have hL : 0 < L := by linarith only [hr, hrL]
  constructor
  · intro hx
    by_contra hgt
    have hrx : r < ‖x‖ := lt_of_not_ge hgt
    by_cases hxL : ‖x‖ ≤ L
    · rw [radialCap_eq_inner hχ1 hL hxL] at hx
      change ‖radialCapIncl x‖ ≤ r at hx
      rw [norm_radialCapIncl] at hx
      linarith only [hrx, hx]
    · have hLx : L ≤ ‖x‖ := le_of_not_ge hxL
      have hlow := radialCap_norm_sq_lower χ hL hLx
      have hsq : ‖radialCap χ L x‖ ^ 2 ≤ r ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hr).mpr hx
      have hr2 : r ^ 2 < L ^ 2 / 2 := by
        nlinarith only [hr, hrL]
      linarith only [hlow, hsq, hr2]
  · intro hx
    have hxL : ‖x‖ ≤ L := hx.trans (by linarith only [hr, hrL])
    rw [radialCap_eq_inner hχ1 hL hxL]
    change ‖radialCapIncl x‖ ≤ r
    rw [norm_radialCapIncl]
    exact hx

/-- On the open ball of radius `L`, the cap differential is the literal
inclusion `radialCapIncl`. -/
theorem fderiv_radialCap_eq_incl {χ : ℝ → ℝ}
    (hχ1 : ∀ s, s ≤ 1 → χ s = 1) {L : ℝ} (hL : 0 < L)
    {x : H} (hx : ‖x‖ < L) (v : H) :
    fderiv ℝ (radialCap χ L) x v = radialCapIncl v := by
  let I₀ : H →L[ℝ] WithLp 2 (H × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ H ℝ)
  have hI₀ : ∀ y, I₀ y = radialCapIncl y := fun _ => rfl
  have heq : radialCap χ L =ᶠ[𝓝 x] I₀ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds
      (show x ∈ Metric.ball (0 : H) L by simpa only [Metric.mem_ball, dist_zero_right] using hx)]
      with y hy
    have hyL : ‖y‖ ≤ L := le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hy)
    rw [radialCap_eq_inner hχ1 hL hyL, hI₀]
    rfl
  have hd : HasFDerivAt (radialCap χ L) I₀ x :=
    I₀.hasFDerivAt.congr_of_eventuallyEq heq
  rw [hd.fderiv]
  exact hI₀ v

end CapGeometry

section LocalCurrent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- Original full-drift integrability on each spatial closed ball follows from
spacetime local integrability and compact support in time. -/
theorem integrableOn_drift_closedBall_of_locallyIntegrable
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure H))
    {B : ℝ × H → H}
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hab ν))
    (r : ℝ) :
    IntegrableOn B {z : ℝ × H | ‖z.2‖ ≤ r} (occupationMeasure hab ν) := by
  let K : Set (ℝ × H) := Icc a b ×ˢ Metric.closedBall (0 : H) r
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 r)
  have hKi : IntegrableOn B K (occupationMeasure hab ν) := (hJ.integrableOn_isCompact hK).snd
  have hrestrict : (occupationMeasure hab ν).restrict {z : ℝ × H | ‖z.2‖ ≤ r} =
      (occupationMeasure hab ν).restrict K := by
    apply Measure.restrict_congr_set
    filter_upwards [ae_mem_time_interval_occupationMeasure hab ν] with z hz
    simp only [K, mem_prod, mem_Icc, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun hr => ⟨⟨hz.1.le, hz.2.le⟩, hr⟩, fun h => h.2⟩
  rwa [IntegrableOn, hrestrict]

omit [FiniteDimensional ℝ H] in
/-- On any inner ball `{‖y.2‖ ≤ r}` with `2 * r < L`, the capped occupation
measure is the pushforward of the original restricted occupation measure under
`radialCapIncl`. -/
theorem occupationMeasure_radialCap_restrict_closedBall
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure H))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ s, s ≤ 1 → χ s = 1)
    {r L : ℝ} (hr : 0 ≤ r) (hrL : 2 * r < L) :
    let ν' : C(Icc a b, ProbabilityMeasure (WithLp 2 (H × ℝ))) :=
      ⟨fun t => (ν t).map (radialCap χ L),
        (ProbabilityMeasure.continuous_map (contDiff_radialCap hχ L).continuous).comp ν.continuous⟩
    (occupationMeasure hab ν').restrict {y : ℝ × WithLp 2 (H × ℝ) | ‖y.2‖ ≤ r} =
      ((occupationMeasure hab ν).restrict {z : ℝ × H | ‖z.2‖ ≤ r}).map
        (fun z => (z.1, radialCapIncl z.2)) := by
  intro ν'
  have hL : 0 < L := by linarith only [hr, hrL]
  let Φ : ℝ × H → ℝ × WithLp 2 (H × ℝ) := fun z => (z.1, radialCap χ L z.2)
  let ι₀ : ℝ × H → ℝ × WithLp 2 (H × ℝ) := fun z => (z.1, radialCapIncl z.2)
  have hΦm : Measurable Φ :=
    measurable_fst.prodMk ((contDiff_radialCap hχ L).continuous.measurable.comp measurable_snd)
  have hιm : Measurable ι₀ :=
    measurable_fst.prodMk
      ((WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).symm.continuous.measurable.comp
        (measurable_snd.prodMk measurable_const))
  have hmap : occupationMeasure hab ν' = (occupationMeasure hab ν).map Φ :=
    occupationMeasure_map hab ν (contDiff_radialCap hχ L).continuous
  rw [hmap]
  ext A hA
  have hSY : MeasurableSet {y : ℝ × WithLp 2 (H × ℝ) | ‖y.2‖ ≤ r} :=
    measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_const
  have hSH : MeasurableSet {z : ℝ × H | ‖z.2‖ ≤ r} :=
    measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_const
  rw [Measure.restrict_apply hA, Measure.map_apply hΦm (hA.inter hSY),
    Measure.map_apply hιm hA, Measure.restrict_apply (hιm hA)]
  congr 1
  ext z
  simp only [mem_preimage, mem_inter_iff, Set.mem_ofPred_eq, Φ, ι₀]
  constructor
  · rintro ⟨hzA, hzS⟩
    have hzr : ‖z.2‖ ≤ r := (norm_radialCap_le_iff hχ1 hr hrL z.2).mp hzS
    have hzL : ‖z.2‖ ≤ L := hzr.trans (by linarith only [hr, hrL])
    have heq : radialCap χ L z.2 = radialCapIncl z.2 := radialCap_eq_inner hχ1 hL hzL
    rw [heq] at hzA
    exact ⟨hzA, hzr⟩
  · rintro ⟨hzA, hzr⟩
    have hzL : ‖z.2‖ ≤ L := hzr.trans (by linarith only [hr, hrL])
    have heq : radialCap χ L z.2 = radialCapIncl z.2 := radialCap_eq_inner hχ1 hL hzL
    refine ⟨?_, ?_⟩
    · rwa [heq]
    · exact (norm_radialCap_le_iff hχ1 hr hrL z.2).mpr hzr

/-- On each inner ball `{‖y.2‖ ≤ r}` with `2 * r < L`, the conditional cap
current equals `radialCapIncl (B (y.1, radialCapProj y.2))` almost everywhere
under the capped occupation measure. -/
theorem ae_conditionalCurrent_radialCap_eq_inner
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure H))
    {B : ℝ × H → H} (hBm : Measurable B)
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hab ν))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ s, s ≤ 1 → χ s = 1) (hχ0 : ∀ s, 2 ≤ s → χ s = 0)
    {r L : ℝ} (hr : 0 ≤ r) (hrL : 2 * r < L) :
    let ν' : C(Icc a b, ProbabilityMeasure (WithLp 2 (H × ℝ))) :=
      ⟨fun t => (ν t).map (radialCap χ L),
        (ProbabilityMeasure.continuous_map (contDiff_radialCap hχ L).continuous).comp ν.continuous⟩
    let B' := conditionalCurrent (occupationMeasure hab ν)
      (fun z => (z.1, radialCap χ L z.2))
      (fun z => fderiv ℝ (radialCap χ L) z.2 (B z))
    ∀ᵐ y ∂occupationMeasure hab ν', ‖y.2‖ ≤ r →
      B' y = radialCapIncl (B (y.1, radialCapProj y.2)) := by
  intro ν' B'
  have hL : 0 < L := by linarith only [hr, hrL]
  let η := occupationMeasure hab ν
  let η' := occupationMeasure hab ν'
  let Φ : ℝ × H → ℝ × WithLp 2 (H × ℝ) := fun z => (z.1, radialCap χ L z.2)
  let G : ℝ × H → WithLp 2 (H × ℝ) := fun z => fderiv ℝ (radialCap χ L) z.2 (B z)
  let ι₀ : ℝ × H → ℝ × WithLp 2 (H × ℝ) := fun z => (z.1, radialCapIncl z.2)
  let B₀ : ℝ × WithLp 2 (H × ℝ) → WithLp 2 (H × ℝ) :=
    fun y => radialCapIncl (B (y.1, radialCapProj y.2))
  let S_Y : Set (ℝ × WithLp 2 (H × ℝ)) := {y | ‖y.2‖ ≤ r}
  let S_H : Set (ℝ × H) := {z | ‖z.2‖ ≤ r}
  have hSY : MeasurableSet S_Y :=
    measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_const
  have hSH : MeasurableSet S_H :=
    measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_const
  have hΦm : Measurable Φ :=
    measurable_fst.prodMk ((contDiff_radialCap hχ L).continuous.measurable.comp measurable_snd)
  have hιm : Measurable ι₀ :=
    measurable_fst.prodMk
      ((WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).symm.continuous.measurable.comp
        (measurable_snd.prodMk measurable_const))
  have hGm : Measurable G :=
    ((contDiff_radialCap hχ L).continuous_fderiv_apply (by simp)).measurable.comp
      (measurable_snd.prodMk hBm)
  have hGi : Integrable G η :=
    integrable_compact_differential_current hab ν (contDiff_radialCap hχ L)
      (hasCompactSupport_fderiv_radialCap hχ0 hL) hJ
  have hmap : η' = η.map Φ := occupationMeasure_map hab ν (contDiff_radialCap hχ L).continuous
  have hB'i : Integrable B' η' := by
    rw [hmap]
    exact integrable_conditionalCurrent hΦm.aemeasurable hGi
  have hB'i_res : Integrable B' (η'.restrict S_Y) := hB'i.restrict
  have hB_res : Integrable B (η.restrict S_H) :=
    integrableOn_drift_closedBall_of_locallyIntegrable hab ν hJ r
  let I₀ : H →L[ℝ] WithLp 2 (H × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ H ℝ)
  have hI₀ : ∀ x : H, I₀ x = radialCapIncl x := fun _ => rfl
  have hB₀m : Measurable B₀ := by
    have hπ : Continuous (fun y : ℝ × WithLp 2 (H × ℝ) => (y.1, radialCapProj y.2)) :=
      continuous_fst.prodMk ((WithLp.fstL 2 ℝ H ℝ).continuous.comp continuous_snd)
    exact I₀.continuous.measurable.comp (hBm.comp hπ.measurable)
  have hB₀i_res : Integrable B₀ (η'.restrict S_Y) := by
    rw [occupationMeasure_radialCap_restrict_closedBall hab ν hχ hχ1 hr hrL]
    rw [integrable_map_measure hB₀m.aestronglyMeasurable hιm.aemeasurable]
    have hcomp : B₀ ∘ ι₀ = fun z => I₀ (B z) := by
      funext z
      rfl
    rw [hcomp]
    exact I₀.integrable_comp hB_res
  have hset : ∀ T : Set (ℝ × WithLp 2 (H × ℝ)), MeasurableSet T →
      (η'.restrict S_Y) T < ⊤ →
      (∫ y in T, B' y ∂(η'.restrict S_Y)) = ∫ y in T, B₀ y ∂(η'.restrict S_Y) := by
    intro T hT _hfin
    have hTS : MeasurableSet (T ∩ S_Y) := hT.inter hSY
    let op : (ℝ × WithLp 2 (H × ℝ)) → WithLp 2 (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ) :=
      (T ∩ S_Y).indicator (fun _ => ContinuousLinearMap.id ℝ (WithLp 2 (H × ℝ)))
    have hop_meas : StronglyMeasurable op :=
      stronglyMeasurable_const.indicator hTS
    have hop_bdd : ∀ y, ‖op y‖ ≤ 1 := fun y => by
      dsimp only [op]
      by_cases hy : y ∈ T ∩ S_Y
      · rw [indicator_of_mem hy]
        exact ContinuousLinearMap.norm_id_le
      · rw [indicator_of_notMem hy]
        exact (ContinuousLinearMap.opNorm_le_iff zero_le_one).2 fun v => by
          simp only [zero_apply, norm_zero, one_mul]
          exact norm_nonneg v
    have hpair := integral_conditionalCurrent_pairing hΦm.aemeasurable hGi hop_meas hop_bdd
    have hleft : (∫ y in T, B' y ∂(η'.restrict S_Y)) =
        ∫ y, op y (B' y) ∂(η.map Φ) := by
      rw [Measure.restrict_restrict hT, ← hmap, ← integral_indicator hTS]
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        dsimp only [op]
        by_cases hy : y ∈ T ∩ S_Y
        · simp [hy]
        · simp [hy]
    have hright_lhs : (∫ z, op (Φ z) (G z) ∂η) =
        ∫ z in ι₀ ⁻¹' T ∩ S_H, I₀ (B z) ∂η := by
      have hpre : Φ ⁻¹' (T ∩ S_Y) = ι₀ ⁻¹' T ∩ S_H := by
        ext z
        simp only [mem_preimage, mem_inter_iff, Φ, ι₀, S_Y, S_H, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hzT, hzS⟩
          have hzr : ‖z.2‖ ≤ r := (norm_radialCap_le_iff hχ1 hr hrL z.2).mp hzS
          have hzL : ‖z.2‖ ≤ L := hzr.trans (by linarith only [hr, hrL])
          have heq : radialCap χ L z.2 = radialCapIncl z.2 := radialCap_eq_inner hχ1 hL hzL
          rw [heq] at hzT
          exact ⟨hzT, hzr⟩
        · rintro ⟨hzT, hzr⟩
          have hzL : ‖z.2‖ ≤ L := hzr.trans (by linarith only [hr, hrL])
          have heq : radialCap χ L z.2 = radialCapIncl z.2 := radialCap_eq_inner hχ1 hL hzL
          refine ⟨?_, (norm_radialCap_le_iff hχ1 hr hrL z.2).mpr hzr⟩
          rwa [heq]
      have hpre_meas : MeasurableSet (ι₀ ⁻¹' T ∩ S_H) := (hιm hT).inter hSH
      rw [← integral_indicator hpre_meas]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        dsimp only [op]
        by_cases hz : z ∈ ι₀ ⁻¹' T ∩ S_H
        · have hzΦ : Φ z ∈ T ∩ S_Y := by
            simpa only [mem_preimage, ← hpre] using hz
          have hzL : ‖z.2‖ < L := lt_of_le_of_lt hz.2 (by linarith only [hr, hrL])
          rw [indicator_of_mem hzΦ, indicator_of_mem hz]
          simp only [ContinuousLinearMap.id_apply, G, fderiv_radialCap_eq_incl hχ1 hL hzL, hI₀]
        · have hzΦ : Φ z ∉ T ∩ S_Y := by
            simpa only [mem_preimage, ← hpre] using hz
          rw [indicator_of_notMem hzΦ, indicator_of_notMem hz, zero_apply]
    have hright : (∫ y in T, B₀ y ∂(η'.restrict S_Y)) =
        ∫ z in ι₀ ⁻¹' T ∩ S_H, I₀ (B z) ∂η := by
      rw [occupationMeasure_radialCap_restrict_closedBall hab ν hχ hχ1 hr hrL,
        Measure.restrict_map hιm hT, Measure.restrict_restrict (hιm hT)]
      rw [integral_map hιm.aemeasurable hB₀m.aestronglyMeasurable]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => rfl
    rw [hleft, hpair, hright_lhs, hright]
  have hae : B' =ᵐ[η'.restrict S_Y] B₀ :=
    Integrable.ae_eq_of_forall_setIntegral_eq B' B₀ hB'i_res hB₀i_res hset
  exact (ae_restrict_iff' hSY).mp hae

end LocalCurrent

end SpaceTimeHWI.Kinetic

end