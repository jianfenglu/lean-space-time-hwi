/-
Radial escape bounds for actual characteristic path laws.
-/
module

public import SpaceTimeHWI.Kinetic.RadialCapCurve
public import SpaceTimeHWI.Kinetic.PathLawCharacteristics
public import SpaceTimeHWI.Analysis.VectorPrimitive
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform radial escape control from the radial observable

For an actual characteristic law whose radial drift quotient is integrable
under its occupation measure, the logarithmic radius `log (1 + ‖x‖²)`
controls path escape uniformly without any global full-drift `L¹` bound or
extra initial logarithmic moment.

The deterministic precursor uses absolute continuity of `log (1 + ‖Z t‖²)`
along an actual characteristic curve. Tonelli's theorem on the clamped path
and Markov's inequality with a positive logarithmic gap then bound the tail
of the path supremum norm by the initial radial tail plus the normalized
radial occupation integral. Combining this with the radius-independent radial
cap current bound yields uniform compact containment for all radial-cap
characteristic laws.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal Topology ContDiff RealInnerProductSpace

namespace SpaceTimeHWI.Kinetic

section ScalarPathTonelli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] in
/-- Joint path-time integrability for scalar observables under an actual
occupation measure, proved via `lintegral_clamped_path_eq_occupationMeasure`. -/
theorem integrable_clamped_path_real_prod
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure E))
    (P : ProbabilityMeasure C(Icc a b, E))
    (hmarg : ∀ t, P.map (fun γ : C(Icc a b, E) => γ t) = ν t)
    {q : ℝ × E → ℝ} (hq : Measurable q) (hqi : Integrable q (occupationMeasure hab ν)) :
    Integrable (fun p : C(Icc a b, E) × ℝ => q (p.2, p.1 (projIcc a b hab p.2)))
      ((P : Measure C(Icc a b, E)).prod (volume.restrict (Icc a b))) := by
  have he : Continuous (fun p : C(Icc a b, E) × ℝ => p.1 (projIcc a b hab p.2)) := by
    fun_prop
  have hm : Measurable (fun p : C(Icc a b, E) × ℝ => q (p.2, p.1 (projIcc a b hab p.2))) :=
    hq.comp (measurable_snd.prodMk he.measurable)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change (∫⁻ p : C(Icc a b, E) × ℝ,
    ‖q (p.2, p.1 (projIcc a b hab p.2))‖ₑ
      ∂((P : Measure C(Icc a b, E)).prod (volume.restrict (Icc a b)))) < ⊤
  rw [lintegral_prod _ hm.eNorm.aemeasurable,
    lintegral_clamped_path_eq_occupationMeasure hab ν P hmarg hq.eNorm]
  exact hqi.hasFiniteIntegral

omit [NormedSpace ℝ E] in
/-- An integrable scalar occupation observable is interval integrable along
almost every actual continuous path with those marginals. -/
theorem ae_intervalIntegrable_clamped_path_real
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure E))
    (P : ProbabilityMeasure C(Icc a b, E))
    (hmarg : ∀ t, P.map (fun γ : C(Icc a b, E) => γ t) = ν t)
    {q : ℝ × E → ℝ} (hq : Measurable q) (hqi : Integrable q (occupationMeasure hab ν)) :
    ∀ᵐ γ : C(Icc a b, E) ∂(P : Measure C(Icc a b, E)),
      IntervalIntegrable (fun t => q (t, γ (projIcc a b hab t))) volume a b := by
  filter_upwards [(integrable_clamped_path_real_prod hab ν P hmarg hq hqi).prod_right_ae]
    with γ hγ
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hγ

end ScalarPathTonelli

section Deterministic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem hasDerivAt_log_one_add_norm_sq {Z : ℝ → H} {d : H} {t : ℝ}
    (hZ : HasDerivAt Z d t) :
    HasDerivAt (fun s => Real.log (1 + ‖Z s‖ ^ 2))
      ((2 * ⟪d, Z t⟫) / (1 + ‖Z t‖ ^ 2)) t := by
  have hsq : HasFDerivAt (fun x : H => 1 + ‖x‖ ^ 2) (2 • innerSL ℝ (Z t)) (Z t) :=
    (hasStrictFDerivAt_norm_sq (Z t)).hasFDerivAt.const_add 1
  have hcomp : HasDerivAt (fun s => 1 + ‖Z s‖ ^ 2) (2 * ⟪d, Z t⟫) t := by
    have h := hsq.comp_hasDerivAt t hZ
    rw [two_smul, add_apply, innerSL_apply_apply, real_inner_comm d (Z t), ← two_mul] at h
    exact h
  exact hcomp.log (by positivity)

private theorem absolutelyContinuousOnInterval_log_one_add_norm_sq
    {Z : ℝ → H} {a b : ℝ} (hZ : AbsolutelyContinuousOnInterval Z a b) :
    AbsolutelyContinuousOnInterval (fun t => Real.log (1 + ‖Z t‖ ^ 2)) a b := by
  let φ : H → ℝ := fun x => Real.log (1 + ‖x‖ ^ 2)
  have hφ : ContDiff ℝ 1 φ :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).log (fun x => by positivity)
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hZ.continuousOn)
    hφ.locallyLipschitz.locallyLipschitzOn
  exact hL.comp_absolutelyContinuousOnInterval (fun t ht => ⟨t, ht, rfl⟩) hZ

/-- Deterministic logarithmic radial bound along an actual absolutely continuous
characteristic curve with integrable radial quotient. -/
theorem log_one_add_norm_sq_le_of_characteristic
    {Z D : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hZ : AbsolutelyContinuousOnInterval Z a b)
    (hDi : IntervalIntegrable (fun t => |⟪D t, Z t⟫| / (1 + ‖Z t‖ ^ 2)) volume a b)
    (hODE : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt Z (D t) t) :
    ∀ t ∈ Icc a b,
      Real.log (1 + ‖Z t‖ ^ 2) ≤
        Real.log (1 + ‖Z a‖ ^ 2) +
          2 * ∫ s in Icc a b, |⟪D s, Z s⟫| / (1 + ‖Z s‖ ^ 2) := by
  let f : ℝ → ℝ := fun s => Real.log (1 + ‖Z s‖ ^ 2)
  have hf : AbsolutelyContinuousOnInterval f a b :=
    absolutelyContinuousOnInterval_log_one_add_norm_sq hZ
  have hderiv : ∀ᵐ s ∂volume.restrict (Icc a b),
      HasDerivAt f ((2 * ⟪D s, Z s⟫) / (1 + ‖Z s‖ ^ 2)) s := by
    filter_upwards [hODE] with s hs
    exact hasDerivAt_log_one_add_norm_sq hs
  have hbound : IntervalIntegrable (fun s => (2 * ⟪D s, Z s⟫) / (1 + ‖Z s‖ ^ 2)) volume a b := by
    have heq : deriv f =ᵐ[volume.restrict (uIoc a b)]
        fun s => (2 * ⟪D s, Z s⟫) / (1 + ‖Z s‖ ^ 2) := by
      rw [uIoc_of_le hab]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hderiv] with s hs
      exact hs.deriv
    exact hf.intervalIntegrable_deriv.congr_ae heq
  intro t ht
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hsubu : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc_left (Icc_subset_uIcc ht)
  have hFTC := Analysis.intervalIntegral_eq_sub_of_ac_ae_hasDerivAt ht.1
    (hf.mono hsubu) (hbound.mono_set hsubu)
    (ae_restrict_of_ae_restrict_of_subset hsub hderiv)
  have hle : f t - f a ≤ ∫ s in a..t, 2 * (|⟪D s, Z s⟫| / (1 + ‖Z s‖ ^ 2)) := by
    rw [← hFTC]
    apply intervalIntegral.integral_mono_ae ht.1 (hbound.mono_set hsubu)
      ((hDi.const_mul 2).mono_set hsubu)
    exact Eventually.of_forall fun s => by
      have hpos : 0 < 1 + ‖Z s‖ ^ 2 := by positivity
      change (2 * ⟪D s, Z s⟫) / (1 + ‖Z s‖ ^ 2) ≤ 2 * (|⟪D s, Z s⟫| / (1 + ‖Z s‖ ^ 2))
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (le_abs_self _) hpos.le) (by norm_num)
  have hmono : (∫ s in a..t, 2 * (|⟪D s, Z s⟫| / (1 + ‖Z s‖ ^ 2))) ≤
      ∫ s in a..b, 2 * (|⟪D s, Z s⟫| / (1 + ‖Z s‖ ^ 2)) :=
    intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
      (Eventually.of_forall fun s => by positivity) (hDi.const_mul 2)
  have heq : (∫ s in a..b, 2 * (|⟪D s, Z s⟫| / (1 + ‖Z s‖ ^ 2))) =
      2 * ∫ s in Icc a b, |⟪D s, Z s⟫| / (1 + ‖Z s‖ ^ 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc]
  linarith only [hle, hmono, heq]

end Deterministic

section PathLaw

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
/-- The path supremum norm exceeds `R > 0` iff some time value exceeds `R`. -/
theorem setOf_norm_gt_eq_exists_eval_gt {a b : ℝ} (_hab : a ≤ b)
    {R : ℝ} (hR : 0 < R) :
    {γ : C(Icc a b, H) | R < ‖γ‖} = {γ : C(Icc a b, H) | ∃ t : Icc a b, R < ‖γ t‖} := by
  ext γ
  constructor
  · intro hγ
    by_contra hnot
    exact (not_le.mpr hγ) ((ContinuousMap.norm_le γ hR.le).2
      fun t => le_of_not_gt fun ht => hnot ⟨t, ht⟩)
  · rintro ⟨t, ht⟩
    exact ht.trans_le (γ.norm_coe_le_norm t)

/-- Radial escape bound for an actual characteristic path law, assuming only
occupation integrability of the radial quotient `|⟪B(t,x), x⟫| / (1 + ‖x‖²)`. -/
theorem measure_path_escape_le_initial_tail_add_radial
    {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure H))
    (P : ProbabilityMeasure C(Icc a b, H))
    (hmarg : ∀ t : Icc a b,
      P.map (fun γ : C(Icc a b, H) => γ t) = ν t)
    {B : ℝ × H → H} (hBm : Measurable B)
    (hrad : Integrable
      (fun z => |inner ℝ (B z) z.2| / (1 + ‖z.2‖ ^ 2))
      (occupationMeasure hab ν))
    (hchar : ∀ᵐ γ ∂(P : Measure C(Icc a b, H)),
      AbsolutelyContinuousOnInterval
        (fun t => γ (projIcc a b hab t)) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun s => γ (projIcc a b hab s))
          (B (t, γ (projIcc a b hab t))) t)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    (P : Measure C(Icc a b, H)) {γ | R < ‖γ‖} ≤
      (ν ⟨a, le_rfl, hab⟩ : Measure H) {x | r < ‖x‖} +
        ENNReal.ofReal
          ((2 * ∫ z, |inner ℝ (B z) z.2| / (1 + ‖z.2‖ ^ 2)
              ∂occupationMeasure hab ν) /
            (Real.log (1 + R ^ 2) - Real.log (1 + r ^ 2))) := by
  let t₀ : Icc a b := ⟨a, le_rfl, hab⟩
  let q : ℝ × H → ℝ := fun z => |⟪B z, z.2⟫| / (1 + ‖z.2‖ ^ 2)
  have hq : Measurable q :=
    (continuous_abs.measurable.comp (hBm.inner measurable_snd)).div
      (measurable_const.add (measurable_snd.norm.pow_const 2))
  have hqnn (z : ℝ × H) : 0 ≤ q z := div_nonneg (abs_nonneg _) (by positivity)
  let J : C(Icc a b, H) → ℝ≥0∞ := fun γ =>
    ∫⁻ t in Icc a b, ENNReal.ofReal (q (t, γ (projIcc a b hab t)))
  have hJ : Measurable J := by
    have he : Continuous (fun p : C(Icc a b, H) × ℝ => p.1 (projIcc a b hab p.2)) := by
      fun_prop
    exact (hq.comp (measurable_snd.prodMk he.measurable)).ennreal_ofReal.lintegral_prod_right
  have hJtonelli : (∫⁻ γ, J γ ∂(P : Measure C(Icc a b, H))) =
      ∫⁻ z, ENNReal.ofReal (q z) ∂occupationMeasure hab ν :=
    lintegral_clamped_path_eq_occupationMeasure hab ν P hmarg hq.ennreal_ofReal
  have hJeq : (∫⁻ γ, J γ ∂(P : Measure C(Icc a b, H))) =
      ENNReal.ofReal (∫ z, q z ∂occupationMeasure hab ν) := by
    rw [hJtonelli, ofReal_integral_eq_lintegral_ofReal hrad (Eventually.of_forall hqnn)]
  have hRpos : 0 < R := lt_of_le_of_lt hr hrR
  have hgap : 0 < Real.log (1 + R ^ 2) - Real.log (1 + r ^ 2) := by
    rw [sub_pos]
    exact Real.log_lt_log (by positivity) (by nlinarith only [hr, hrR])
  let δ : ℝ := (Real.log (1 + R ^ 2) - Real.log (1 + r ^ 2)) / 2
  have hδ : 0 < δ := half_pos hgap
  have hsplit : {γ : C(Icc a b, H) | R < ‖γ‖} ⊆
      {γ : C(Icc a b, H) | r < ‖γ t₀‖} ∪
        {γ : C(Icc a b, H) | ‖γ t₀‖ ≤ r ∧ R < ‖γ‖} := by
    intro γ hγ
    by_cases ht : r < ‖γ t₀‖
    · exact Or.inl ht
    · exact Or.inr ⟨not_lt.mp ht, hγ⟩
  have hinit : (P : Measure C(Icc a b, H)) {γ | r < ‖γ t₀‖} =
      (ν t₀ : Measure H) {x | r < ‖x‖} := by
    rw [← hmarg t₀, ProbabilityMeasure.map_apply' _
      (ContinuousMap.measurable_eval t₀).aemeasurable
      (measurableSet_lt measurable_const measurable_norm)]
    rfl
  have hpath_int := ae_intervalIntegrable_clamped_path_real hab ν P hmarg hq hrad
  have hmarkov_sub : (P : Measure C(Icc a b, H)) {γ | ‖γ t₀‖ ≤ r ∧ R < ‖γ‖} ≤
      (P : Measure C(Icc a b, H)) {γ | ENNReal.ofReal δ ≤ J γ} := by
    apply measure_mono_ae
    filter_upwards [hchar, hpath_int] with γ hγ hγi
    rintro ⟨hγ0, hγR⟩
    have hγR' : γ ∈ {γ : C(Icc a b, H) | R < ‖γ‖} := hγR
    rw [setOf_norm_gt_eq_exists_eval_gt hab hRpos] at hγR'
    obtain ⟨t, htR⟩ := hγR'
    have hdet := log_one_add_norm_sq_le_of_characteristic hab hγ.1 hγi hγ.2
      (t : ℝ) t.property
    simp only [projIcc_val, projIcc_left] at hdet
    have hlog0 : Real.log (1 + ‖γ t₀‖ ^ 2) ≤ Real.log (1 + r ^ 2) :=
      Real.log_le_log (by positivity) (by
        have hsq : ‖γ t₀‖ ^ 2 ≤ r ^ 2 := (sq_le_sq₀ (norm_nonneg _) hr).mpr hγ0
        linarith only [hsq])
    have hlogt : Real.log (1 + R ^ 2) < Real.log (1 + ‖γ t‖ ^ 2) :=
      Real.log_lt_log (by positivity) (by
        have hsq : R ^ 2 < ‖γ t‖ ^ 2 := (sq_lt_sq₀ hRpos.le (norm_nonneg _)).mpr htR
        linarith only [hsq])
    have hreal : δ ≤ ∫ s in Icc a b, q (s, γ (projIcc a b hab s)) := by
      dsimp only [δ]
      linarith only [hdet, hlog0, hlogt]
    have hint_on : Integrable (fun s => q (s, γ (projIcc a b hab s)))
        (volume.restrict (Icc a b)) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hγi
    have hJreal : ENNReal.ofReal (∫ s in Icc a b, q (s, γ (projIcc a b hab s))) = J γ :=
      ofReal_integral_eq_lintegral_ofReal hint_on (Eventually.of_forall fun _ => hqnn _)
    rw [← hJreal]
    exact ENNReal.ofReal_le_ofReal hreal
  have hmarkov : (P : Measure C(Icc a b, H)) {γ | ‖γ t₀‖ ≤ r ∧ R < ‖γ‖} ≤
      ENNReal.ofReal ((2 * ∫ z, q z ∂occupationMeasure hab ν) /
        (Real.log (1 + R ^ 2) - Real.log (1 + r ^ 2))) := by
    calc
      (P : Measure C(Icc a b, H)) {γ | ‖γ t₀‖ ≤ r ∧ R < ‖γ‖} ≤
          (P : Measure C(Icc a b, H)) {γ | ENNReal.ofReal δ ≤ J γ} := hmarkov_sub
      _ ≤ (∫⁻ γ, J γ ∂(P : Measure C(Icc a b, H))) / ENNReal.ofReal δ :=
          meas_ge_le_lintegral_div hJ.aemeasurable (ENNReal.ofReal_pos.mpr hδ).ne'
            ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (∫ z, q z ∂occupationMeasure hab ν) / ENNReal.ofReal δ := by
          rw [hJeq]
      _ = ENNReal.ofReal ((∫ z, q z ∂occupationMeasure hab ν) / δ) :=
          (ENNReal.ofReal_div_of_pos hδ).symm
      _ = ENNReal.ofReal ((2 * ∫ z, q z ∂occupationMeasure hab ν) /
            (Real.log (1 + R ^ 2) - Real.log (1 + r ^ 2))) := by
          congr 1
          dsimp only [δ]
          rw [div_div_eq_mul_div, mul_comm (∫ z, q z ∂occupationMeasure hab ν) 2]
  calc
    (P : Measure C(Icc a b, H)) {γ | R < ‖γ‖} ≤
        (P : Measure C(Icc a b, H)) {γ | r < ‖γ t₀‖} +
          (P : Measure C(Icc a b, H)) {γ | ‖γ t₀‖ ≤ r ∧ R < ‖γ‖} :=
        (measure_mono hsplit).trans (measure_union_le _ _)
    _ ≤ _ := add_le_add hinit.le hmarkov

/-- Uniform radial escape bound for all actual radial-cap characteristic laws,
with one constant independent of the cap radius `L > 0`. -/
theorem measure_radialCap_path_escape_le
    {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure H))
    {B : ℝ × H → H} (hBm : Measurable B)
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hab ν))
    (hrad : Integrable (fun z => |⟪B z, z.2⟫| / (1 + ‖z.2‖ ^ 2)) (occupationMeasure hab ν))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχb : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1)
    (hχ1 : ∀ s, s ≤ 1 → χ s = 1) (hχ0 : ∀ s, 2 ≤ s → χ s = 0)
    (hχd0 : ∀ s, s < 1 ∨ 2 < s → deriv χ s = 0)
    {C : ℝ} (hC : 0 ≤ C) (hχd : ∀ s, |deriv χ s| ≤ C)
    {L : ℝ} (hL : 0 < L)
    (P : ProbabilityMeasure C(Icc a b, WithLp 2 (H × ℝ)))
    (hmarg : ∀ t : Icc a b,
      P.map (fun γ : C(Icc a b, WithLp 2 (H × ℝ)) => γ t) =
        (ν t).map (radialCap χ L))
    (hchar : ∀ᵐ γ ∂(P : Measure C(Icc a b, WithLp 2 (H × ℝ))),
      AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b),
        HasDerivAt (fun s => γ (projIcc a b hab s))
          (conditionalCurrent (occupationMeasure hab ν)
            (fun z => (z.1, radialCap χ L z.2))
            (fun z => fderiv ℝ (radialCap χ L) z.2 (B z))
            (t, γ (projIcc a b hab t))) t)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    (P : Measure C(Icc a b, WithLp 2 (H × ℝ))) {γ | R < ‖γ‖} ≤
      (ν ⟨a, le_rfl, hab⟩ : Measure H) {x | r < ‖x‖} +
        ENNReal.ofReal
          ((2 * (4 + 24 * C) * ∫ z, |⟪B z, z.2⟫| / (1 + ‖z.2‖ ^ 2)
              ∂occupationMeasure hab ν) /
            (Real.log (1 + R ^ 2) - Real.log (1 + r ^ 2))) := by
  let ν' : C(Icc a b, ProbabilityMeasure (WithLp 2 (H × ℝ))) :=
    ⟨fun t => (ν t).map (radialCap χ L),
      (ProbabilityMeasure.continuous_map (contDiff_radialCap hχ L).continuous).comp ν.continuous⟩
  let Φ : ℝ × H → ℝ × WithLp 2 (H × ℝ) := fun z => (z.1, radialCap χ L z.2)
  let G : ℝ × H → WithLp 2 (H × ℝ) := fun z => fderiv ℝ (radialCap χ L) z.2 (B z)
  let B' := conditionalCurrent (occupationMeasure hab ν) Φ G
  have hG : Measurable G :=
    ((contDiff_radialCap hχ L).continuous_fderiv_apply (by simp)).measurable.comp
      (measurable_snd.prodMk hBm)
  have hB'm : Measurable B' :=
    (stronglyMeasurable_conditionalCurrent hG.stronglyMeasurable).measurable
  have hrad' := integral_radialCap_current_le hab ν hJ hrad hχ hχb hχ1 hχ0 hχd0 hC hχd hL
  have hbase := measure_path_escape_le_initial_tail_add_radial hab ν' P hmarg hB'm
    hrad'.1 hchar hr hrR
  have hinit : (ν' ⟨a, le_rfl, hab⟩ : Measure (WithLp 2 (H × ℝ))) {y | r < ‖y‖} ≤
      (ν ⟨a, le_rfl, hab⟩ : Measure H) {x | r < ‖x‖} := by
    change ((ν ⟨a, le_rfl, hab⟩).map (radialCap χ L) : Measure (WithLp 2 (H × ℝ)))
        {y | r < ‖y‖} ≤ _
    rw [ProbabilityMeasure.map_apply' _ (contDiff_radialCap hχ L).continuous.measurable.aemeasurable
      (measurableSet_lt measurable_const measurable_norm)]
    apply measure_mono
    intro x hx
    exact lt_of_lt_of_le hx (norm_radialCap_le hχb hχ1 hL x)
  have hgap : 0 < Real.log (1 + R ^ 2) - Real.log (1 + r ^ 2) := by
    rw [sub_pos]
    exact Real.log_lt_log (by positivity) (by nlinarith only [hr, hrR])
  have hsec : ENNReal.ofReal
      ((2 * ∫ y, |⟪B' y, y.2⟫| / (1 + ‖y.2‖ ^ 2) ∂occupationMeasure hab ν') /
        (Real.log (1 + R ^ 2) - Real.log (1 + r ^ 2))) ≤
      ENNReal.ofReal
        ((2 * (4 + 24 * C) * ∫ z, |⟪B z, z.2⟫| / (1 + ‖z.2‖ ^ 2)
            ∂occupationMeasure hab ν) /
          (Real.log (1 + R ^ 2) - Real.log (1 + r ^ 2))) := by
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ hgap.le
    calc
      2 * ∫ y, |⟪B' y, y.2⟫| / (1 + ‖y.2‖ ^ 2) ∂occupationMeasure hab ν' ≤
          2 * ((4 + 24 * C) * ∫ z, |⟪B z, z.2⟫| / (1 + ‖z.2‖ ^ 2)
            ∂occupationMeasure hab ν) :=
        mul_le_mul_of_nonneg_left hrad'.2 (by norm_num)
      _ = 2 * (4 + 24 * C) * ∫ z, |⟪B z, z.2⟫| / (1 + ‖z.2‖ ^ 2)
            ∂occupationMeasure hab ν := by ring
  exact hbase.trans (add_le_add hinit hsec)

/-- Uniform compact containment radius for any sequence of actual radial-cap
characteristic laws, derived solely from initial tightness and the radial
occupation integral. -/
theorem exists_radius_radialCap_path_escape_le
    {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure H))
    {B : ℝ × H → H} (hBm : Measurable B)
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hab ν))
    (hrad : Integrable (fun z => |⟪B z, z.2⟫| / (1 + ‖z.2‖ ^ 2)) (occupationMeasure hab ν))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχb : ∀ s, 0 ≤ χ s ∧ χ s ≤ 1)
    (hχ1 : ∀ s, s ≤ 1 → χ s = 1) (hχ0 : ∀ s, 2 ≤ s → χ s = 0)
    (hχd0 : ∀ s, s < 1 ∨ 2 < s → deriv χ s = 0)
    {C : ℝ} (hC : 0 ≤ C) (hχd : ∀ s, |deriv χ s| ≤ C)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧
      ∀ {L : ℝ}, 0 < L →
        ∀ (P : ProbabilityMeasure C(Icc a b, WithLp 2 (H × ℝ))),
        (∀ t : Icc a b,
          P.map (fun γ : C(Icc a b, WithLp 2 (H × ℝ)) => γ t) =
            (ν t).map (radialCap χ L)) →
        (∀ᵐ γ ∂(P : Measure C(Icc a b, WithLp 2 (H × ℝ))),
          AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
          ∀ᵐ t ∂volume.restrict (Icc a b),
            HasDerivAt (fun s => γ (projIcc a b hab s))
              (conditionalCurrent (occupationMeasure hab ν)
                (fun z => (z.1, radialCap χ L z.2))
                (fun z => fderiv ℝ (radialCap χ L) z.2 (B z))
                (t, γ (projIcc a b hab t))) t) →
        (P : Measure C(Icc a b, WithLp 2 (H × ℝ))) {γ | R < ‖γ‖} ≤ ε := by
  by_cases htop : ε = ⊤
  · exact ⟨1, zero_lt_one, fun _ _ _ _ => htop ▸ le_top⟩
  have hεhalf : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  let ν₀ : Measure H := (ν ⟨a, le_rfl, hab⟩ : Measure H)
  let S : ℕ → Set H := fun n => {x : H | (n : ℝ) < ‖x‖}
  have hS_meas (n : ℕ) : NullMeasurableSet (S n) ν₀ :=
    (measurableSet_lt measurable_const measurable_norm).nullMeasurableSet
  have hS_anti : Antitone S := by
    intro m n hmn x hx
    change (m : ℝ) < ‖x‖
    change (n : ℝ) < ‖x‖ at hx
    exact lt_of_le_of_lt (Nat.cast_le.mpr hmn) hx
  have hS_fin : ∃ n : ℕ, ν₀ (S n) ≠ ⊤ := ⟨0, measure_ne_top ν₀ _⟩
  have hS_inter : (⋂ n : ℕ, S n) = ∅ := by
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, S, Set.mem_ofPred_eq]
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    exact ⟨n, not_lt.mpr hn⟩
  have hlim : Tendsto (fun n : ℕ => ν₀ (S n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hS_inter, measure_empty] using
      tendsto_measure_iInter_atTop hS_meas hS_anti hS_fin
  obtain ⟨n, hn⟩ := (hlim.eventually (eventually_le_nhds hεhalf)).exists
  let r : ℝ := n
  have hr : 0 ≤ r := Nat.cast_nonneg n
  let M : ℝ := 2 * (4 + 24 * C) * ∫ z, |⟪B z, z.2⟫| / (1 + ‖z.2‖ ^ 2)
    ∂occupationMeasure hab ν
  have hM : 0 ≤ M := by
    have hi : 0 ≤ ∫ z, |⟪B z, z.2⟫| / (1 + ‖z.2‖ ^ 2) ∂occupationMeasure hab ν :=
      integral_nonneg fun z => div_nonneg (abs_nonneg _) (by positivity)
    have h4 : 0 ≤ 4 + 24 * C := by linarith only [hC]
    exact mul_nonneg (mul_nonneg (by norm_num) h4) hi
  have hδreal : 0 < (ε / 2).toReal := ENNReal.toReal_pos hεhalf.ne' (ENNReal.div_ne_top htop (by norm_num))
  let δ : ℝ := (ε / 2).toReal
  have hRlog : ∃ R : ℝ, r < R ∧ 0 < R ∧
      M / (Real.log (1 + R ^ 2) - Real.log (1 + r ^ 2)) ≤ δ := by
    let target : ℝ := Real.log (1 + r ^ 2) + M / δ + 1
    let R : ℝ := max (r + 1) (Real.exp (target / 2))
    have hRr : r < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hRpos : 0 < R := lt_of_le_of_lt hr hRr
    have hRexp : Real.exp target ≤ 1 + R ^ 2 := by
      have he : Real.exp (target / 2) ≤ R := le_max_right _ _
      have hsq : Real.exp target ≤ R ^ 2 := by
        rw [show target = target / 2 + target / 2 by ring, Real.exp_add, ← sq]
        exact (sq_le_sq₀ (Real.exp_pos _).le hRpos.le).mpr he
      linarith only [hsq]
    have hlog : target ≤ Real.log (1 + R ^ 2) := by
      rw [← Real.log_exp target]
      exact Real.log_le_log (Real.exp_pos _) hRexp
    have hgap : M / δ < Real.log (1 + R ^ 2) - Real.log (1 + r ^ 2) := by
      dsimp only [target] at hlog
      linarith only [hlog]
    have hgap_pos : 0 < Real.log (1 + R ^ 2) - Real.log (1 + r ^ 2) :=
      lt_of_le_of_lt (div_nonneg hM hδreal.le) hgap
    refine ⟨R, hRr, hRpos, ?_⟩
    rw [div_le_iff₀ hgap_pos]
    calc
      M = (M / δ) * δ := (div_mul_cancel₀ M hδreal.ne').symm
      _ ≤ (Real.log (1 + R ^ 2) - Real.log (1 + r ^ 2)) * δ :=
        mul_le_mul_of_nonneg_right hgap.le hδreal.le
      _ = δ * (Real.log (1 + R ^ 2) - Real.log (1 + r ^ 2)) := mul_comm _ _
  obtain ⟨R, hrR, hRpos, hMR⟩ := hRlog
  refine ⟨R, hRpos, ?_⟩
  intro L hL P hmarg hchar
  have h1 := measure_radialCap_path_escape_le hab ν hBm hJ hrad hχ hχb hχ1 hχ0 hχd0 hC hχd hL
    P hmarg hchar hr hrR
  have h2 : ENNReal.ofReal (M / (Real.log (1 + R ^ 2) - Real.log (1 + r ^ 2))) ≤ ε / 2 := by
    calc
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hMR
      _ = ε / 2 := ENNReal.ofReal_toReal (ENNReal.div_ne_top htop (by norm_num))
  calc
    (P : Measure C(Icc a b, WithLp 2 (H × ℝ))) {γ | R < ‖γ‖} ≤
        ν₀ (S n) + ENNReal.ofReal (M / (Real.log (1 + R ^ 2) - Real.log (1 + r ^ 2))) := h1
    _ ≤ ε / 2 + ε / 2 := add_le_add hn h2
    _ = ε := ENNReal.add_halves ε

end PathLaw

end SpaceTimeHWI.Kinetic

end