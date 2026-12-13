/-
Actual characteristics of a weak path-law limit under L1 occupation compatibility.
-/
module

public import SpaceTimeHWI.Kinetic.PathLawLimit
public import SpaceTimeHWI.Kinetic.WeakContinuityEquation
public import SpaceTimeHWI.Analysis.VectorPrimitive
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Tactic.Linarith

/-!
# A genuine global L1 characteristic-law limit criterion

Tonelli transfers integrability under the actual occupation law to almost
every actual path. Bounded continuous drift approximations give continuous
truncated endpoint defects. Their weak-law limits and the explicit occupation
error comparison force zero defect for the limiting Borel drift. A countable
dense set of times, continuity of the integral primitive, and the vector FTC
then give all-time integral identities, absolute continuity, and the a.e. ODE.

These ordinary providers concern actual approximating laws already constructed.
They assume global L1 integrability of the full drifts and a stated occupation
approximation estimate. Construction of regularized weak curves and that
estimate is still required. The source only supplies local full-drift and
global radial integrability, so localization is also still required for A.5.
No source superposition existence is asserted by this criterion.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace Topology
open scoped ENNReal Topology BoundedContinuousFunction

namespace SpaceTimeHWI.Kinetic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] in
private theorem measurable_clamped_path_observable
    {F : Type*} [MeasurableSpace F] {a b : ℝ} (hab : a ≤ b)
    {q : ℝ × E → F} (hq : Measurable q) :
    Measurable (fun p : C(Icc a b, E) × ℝ => q (p.2, p.1 (projIcc a b hab p.2))) := by
  have he : Continuous (fun p : C(Icc a b, E) × ℝ => p.1 (projIcc a b hab p.2)) := by
    fun_prop
  exact hq.comp (measurable_snd.prodMk he.measurable)

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Tonelli identifies actual clamped-path integrals with their prescribed
occupation law, retaining infinite values and both time endpoints. -/
theorem lintegral_clamped_path_eq_occupationMeasure
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure E))
    (P : ProbabilityMeasure C(Icc a b, E))
    (hmarg : ∀ t, P.map (fun γ : C(Icc a b, E) => γ t) = ν t)
    {q : ℝ × E → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ γ : C(Icc a b, E), (∫⁻ t in Icc a b,
      q (t, γ (projIcc a b hab t))) ∂(P : Measure C(Icc a b, E))) =
      ∫⁻ z, q z ∂occupationMeasure hab ν := by
  rw [lintegral_lintegral_swap (measurable_clamped_path_observable hab hq).aemeasurable,
    lintegral_occupationMeasure hab ν hq, restrict_Ioo_eq_restrict_Icc]
  apply lintegral_congr
  intro t
  change (∫⁻ γ : C(Icc a b, E), q (t, γ (projIcc a b hab t))
      ∂(P : Measure C(Icc a b, E))) =
    ∫⁻ x, q (t, x) ∂(ν (projIcc a b hab t) : Measure E)
  rw [← hmarg, ProbabilityMeasure.toMeasure_map]
  exact (lintegral_map (hq.comp (measurable_const.prodMk measurable_id))
    (ContinuousMap.measurable_eval _)).symm

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Integrability under the actual occupation law gives genuine joint
path-time integrability; it is established before any Fubini step. -/
theorem integrable_clamped_path_observable_prod
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure E))
    (P : ProbabilityMeasure C(Icc a b, E))
    (hmarg : ∀ t, P.map (fun γ : C(Icc a b, E) => γ t) = ν t)
    {q : ℝ × E → E} (hq : Measurable q) (hqi : Integrable q (occupationMeasure hab ν)) :
    Integrable (fun p : C(Icc a b, E) × ℝ => q (p.2, p.1 (projIcc a b hab p.2)))
      ((P : Measure C(Icc a b, E)).prod (volume.restrict (Icc a b))) := by
  have hm := measurable_clamped_path_observable hab hq
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change (∫⁻ p : C(Icc a b, E) × ℝ,
    ‖q (p.2, p.1 (projIcc a b hab p.2))‖ₑ
      ∂((P : Measure C(Icc a b, E)).prod (volume.restrict (Icc a b)))) < ⊤
  rw [lintegral_prod _ hm.eNorm.aemeasurable,
    lintegral_clamped_path_eq_occupationMeasure hab ν P hmarg hq.eNorm]
  exact hqi.hasFiniteIntegral

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- An integrable occupation observable is interval integrable along almost
every actual path with those marginals. -/
theorem ae_intervalIntegrable_clamped_path_observable
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure E))
    (P : ProbabilityMeasure C(Icc a b, E))
    (hmarg : ∀ t, P.map (fun γ : C(Icc a b, E) => γ t) = ν t)
    {q : ℝ × E → E} (hq : Measurable q) (hqi : Integrable q (occupationMeasure hab ν)) :
    ∀ᵐ γ : C(Icc a b, E) ∂(P : Measure C(Icc a b, E)),
      IntervalIntegrable (fun t => q (t, γ (projIcc a b hab t))) volume a b := by
  filter_upwards [(integrable_clamped_path_observable_prod hab ν P hmarg hq hqi).prod_right_ae]
    with γ hγ
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hγ

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem integral_clamped_path_norm_eq_occupationMeasure
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure E))
    (P : ProbabilityMeasure C(Icc a b, E))
    (hmarg : ∀ t, P.map (fun γ : C(Icc a b, E) => γ t) = ν t)
    {q : ℝ × E → E} (hq : Measurable q) (hqi : Integrable q (occupationMeasure hab ν)) :
    (∫ γ : C(Icc a b, E), (∫ t in a..b, ‖q (t, γ (projIcc a b hab t))‖)
      ∂(P : Measure C(Icc a b, E))) = ∫ z, ‖q z‖ ∂occupationMeasure hab ν := by
  have hi := integrable_clamped_path_observable_prod hab ν P hmarg hq hqi
  have hm := measurable_clamped_path_observable hab hq
  simp_rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  rw [← integral_prod _ hi.norm, integral_norm_eq_lintegral_eNorm hm.aestronglyMeasurable,
    lintegral_prod _ hm.eNorm.aemeasurable,
    lintegral_clamped_path_eq_occupationMeasure hab ν P hmarg hq.eNorm,
    integral_norm_eq_lintegral_eNorm hqi.aestronglyMeasurable]

omit [CompleteSpace E] in
private theorem stronglyMeasurable_path_intervalIntegral
    {a b s t : ℝ} (hab : a ≤ b) (hst : s ≤ t)
    {q : ℝ × E → E} (hq : Measurable q) :
    StronglyMeasurable (fun γ : C(Icc a b, E) =>
      ∫ r in s..t, q (r, γ (projIcc a b hab r))) := by
  simp_rw [intervalIntegral.integral_of_le hst]
  exact (measurable_clamped_path_observable hab hq).stronglyMeasurable.integral_prod_right'

omit [CompleteSpace E] in
private theorem integrable_bounded_path_defect
    {a b : ℝ} (hab : a ≤ b) (P : ProbabilityMeasure C(Icc a b, E))
    {q : ℝ × E → E} (hq : Measurable q) (t : Icc a b) :
    Integrable (fun γ : C(Icc a b, E) =>
      min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
        ∫ r in a..(t : ℝ), q (r, γ (projIcc a b hab r))‖)
      (P : Measure C(Icc a b, E)) := by
  have hm : Measurable (fun γ : C(Icc a b, E) =>
      min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
        ∫ r in a..(t : ℝ), q (r, γ (projIcc a b hab r))‖) :=
    measurable_const.min (((ContinuousMap.measurable_eval t).sub
      (ContinuousMap.measurable_eval ⟨a, le_rfl, hab⟩)).sub
        (stronglyMeasurable_path_intervalIntegral hab t.property.1 hq).measurable).norm
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun γ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (norm_nonneg _))]
    exact min_le_left _ _

omit [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private theorem bounded_path_defect_le_error
    {a b : ℝ} (hab : a ≤ b) (γ : C(Icc a b, E)) (t : Icc a b)
    {q r : ℝ × E → E}
    (hq : IntervalIntegrable (fun u => q (u, γ (projIcc a b hab u))) volume a b)
    (hr : IntervalIntegrable (fun u => r (u, γ (projIcc a b hab u))) volume a b)
    (heq : γ t - γ ⟨a, le_rfl, hab⟩ =
      ∫ u in a..(t : ℝ), q (u, γ (projIcc a b hab u))) :
    min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
      ∫ u in a..(t : ℝ), r (u, γ (projIcc a b hab u))‖ ≤
        ∫ u in a..b, ‖q (u, γ (projIcc a b hab u)) - r (u, γ (projIcc a b hab u))‖ := by
  have hsub : uIcc a (t : ℝ) ⊆ uIcc a b := uIcc_subset_uIcc_left (Icc_subset_uIcc t.property)
  rw [heq, ← intervalIntegral.integral_sub (hq.mono_set hsub) (hr.mono_set hsub)]
  calc
    _ ≤ ‖∫ u in a..(t : ℝ),
        q (u, γ (projIcc a b hab u)) - r (u, γ (projIcc a b hab u))‖ := min_le_right _ _
    _ ≤ ∫ u in a..(t : ℝ),
        ‖q (u, γ (projIcc a b hab u)) - r (u, γ (projIcc a b hab u))‖ :=
      intervalIntegral.norm_integral_le_integral_norm t.property.1
    _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2
      (Eventually.of_forall fun _ => norm_nonneg _) (hq.sub hr).norm

omit [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private theorem bounded_path_defect_le_defect_add_error
    {a b : ℝ} (hab : a ≤ b) (γ : C(Icc a b, E)) (t : Icc a b)
    {q r : ℝ × E → E}
    (hq : IntervalIntegrable (fun u => q (u, γ (projIcc a b hab u))) volume a b)
    (hr : IntervalIntegrable (fun u => r (u, γ (projIcc a b hab u))) volume a b) :
    min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
      ∫ u in a..(t : ℝ), q (u, γ (projIcc a b hab u))‖ ≤
        min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
          ∫ u in a..(t : ℝ), r (u, γ (projIcc a b hab u))‖ +
            ∫ u in a..b, ‖q (u, γ (projIcc a b hab u)) - r (u, γ (projIcc a b hab u))‖ := by
  let δ := ∫ u in a..b, ‖q (u, γ (projIcc a b hab u)) - r (u, γ (projIcc a b hab u))‖
  have hδ : 0 ≤ δ := intervalIntegral.integral_nonneg_of_forall hab (fun _ => norm_nonneg _)
  have hsub : uIcc a (t : ℝ) ⊆ uIcc a b := uIcc_subset_uIcc_left (Icc_subset_uIcc t.property)
  have herr : ‖(∫ u in a..(t : ℝ), r (u, γ (projIcc a b hab u))) -
      ∫ u in a..(t : ℝ), q (u, γ (projIcc a b hab u))‖ ≤ δ := by
    rw [norm_sub_rev, ← intervalIntegral.integral_sub (hq.mono_set hsub) (hr.mono_set hsub)]
    exact (intervalIntegral.norm_integral_le_integral_norm t.property.1).trans
      (intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2
        (Eventually.of_forall fun _ => norm_nonneg _) (hq.sub hr).norm)
  have hn := norm_add_le
    (γ t - γ ⟨a, le_rfl, hab⟩ - ∫ u in a..(t : ℝ), r (u, γ (projIcc a b hab u)))
    ((∫ u in a..(t : ℝ), r (u, γ (projIcc a b hab u))) -
      ∫ u in a..(t : ℝ), q (u, γ (projIcc a b hab u)))
  rw [sub_add_sub_cancel] at hn
  have hn' := hn.trans (add_le_add le_rfl herr)
  by_cases hsmall : ‖γ t - γ ⟨a, le_rfl, hab⟩ -
      ∫ u in a..(t : ℝ), r (u, γ (projIcc a b hab u))‖ ≤ 1
  · rw [min_eq_right hsmall]
    exact (min_le_right _ _).trans hn'
  · rw [min_eq_left (le_of_lt (lt_of_not_ge hsmall))]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right hδ)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem integrable_clamped_path_norm_integral
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure E))
    (P : ProbabilityMeasure C(Icc a b, E))
    (hmarg : ∀ t, P.map (fun γ : C(Icc a b, E) => γ t) = ν t)
    {q : ℝ × E → E} (hq : Measurable q) (hqi : Integrable q (occupationMeasure hab ν)) :
    Integrable (fun γ : C(Icc a b, E) =>
      ∫ t in a..b, ‖q (t, γ (projIcc a b hab t))‖)
        (P : Measure C(Icc a b, E)) := by
  simp_rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact (integrable_clamped_path_observable_prod hab ν P hmarg hq hqi).integral_norm_prod_left

/-- Actual absolutely continuous characteristics and occupation integrability
give the endpoint integral identity simultaneously at every closed time. -/
theorem ae_endpoint_integral_of_characteristics
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure E))
    (P : ProbabilityMeasure C(Icc a b, E))
    (hmarg : ∀ t, P.map (fun γ : C(Icc a b, E) => γ t) = ν t)
    {q : ℝ × E → E} (hq : Measurable q) (hqi : Integrable q (occupationMeasure hab ν))
    (hchar : ∀ᵐ γ : C(Icc a b, E) ∂(P : Measure C(Icc a b, E)),
      AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => γ (projIcc a b hab s))
            (q (t, γ (projIcc a b hab t))) t) :
    ∀ᵐ γ : C(Icc a b, E) ∂(P : Measure C(Icc a b, E)),
      ∀ t : Icc a b, γ t - γ ⟨a, le_rfl, hab⟩ =
        ∫ u in a..(t : ℝ), q (u, γ (projIcc a b hab u)) := by
  filter_upwards [hchar, ae_intervalIntegrable_clamped_path_observable hab ν P hmarg hq hqi]
    with γ hγ hγi
  intro t
  have hsub : Icc a (t : ℝ) ⊆ Icc a b := Icc_subset_Icc le_rfl t.property.2
  have hsubu : uIcc a (t : ℝ) ⊆ uIcc a b :=
    uIcc_subset_uIcc_left (Icc_subset_uIcc t.property)
  have hFTC := Analysis.intervalIntegral_eq_sub_of_ac_ae_hasDerivAt t.property.1
    (hγ.1.mono hsubu) (hγi.mono_set hsubu)
    (ae_restrict_of_ae_restrict_of_subset hsub hγ.2)
  simpa only [projIcc_val, projIcc_left] using hFTC.symm

omit [CompleteSpace E] in
private theorem integral_bounded_path_defect_le_occupation_error
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure E))
    (P : ProbabilityMeasure C(Icc a b, E))
    (hmarg : ∀ t, P.map (fun γ : C(Icc a b, E) => γ t) = ν t)
    {q : ℝ × E → E} (hq : Measurable q) (hqi : Integrable q (occupationMeasure hab ν))
    (heq : ∀ᵐ γ : C(Icc a b, E) ∂(P : Measure C(Icc a b, E)),
      ∀ t : Icc a b, γ t - γ ⟨a, le_rfl, hab⟩ =
        ∫ u in a..(t : ℝ), q (u, γ (projIcc a b hab u)))
    (B : (ℝ × E) →ᵇ E) (t : Icc a b) :
    (∫ γ : C(Icc a b, E), min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
      ∫ u in a..(t : ℝ), B (u, γ (projIcc a b hab u))‖
        ∂(P : Measure C(Icc a b, E))) ≤
          ∫ z, ‖q z - B z‖ ∂occupationMeasure hab ν := by
  have hB := BoundedContinuousFunction.integrable (occupationMeasure hab ν) B
  have hi := integrable_clamped_path_norm_integral hab ν P hmarg (q := fun z => q z - B z)
    (hq.sub B.continuous.measurable) (hqi.sub hB)
  rw [← integral_clamped_path_norm_eq_occupationMeasure hab ν P hmarg (q := fun z => q z - B z)
    (hq.sub B.continuous.measurable) (hqi.sub hB)]
  apply integral_mono_ae (integrable_bounded_path_defect hab P B.continuous.measurable t) hi
  filter_upwards [heq, ae_intervalIntegrable_clamped_path_observable hab ν P hmarg hq hqi]
    with γ hγ hγi
  have hBi : IntervalIntegrable (fun u => B (u, γ (projIcc a b hab u))) volume a b :=
    (B.continuous.comp (continuous_id.prodMk (γ.continuous.comp continuous_projIcc))).intervalIntegrable _ _
  exact bounded_path_defect_le_error hab γ t hγi hBi (hγ t)

omit [CompleteSpace E] in
private theorem integral_path_defect_le_bounded_defect_add_error
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure E))
    (P : ProbabilityMeasure C(Icc a b, E))
    (hmarg : ∀ t, P.map (fun γ : C(Icc a b, E) => γ t) = ν t)
    {q : ℝ × E → E} (hq : Measurable q) (hqi : Integrable q (occupationMeasure hab ν))
    (B : (ℝ × E) →ᵇ E) (t : Icc a b) :
    (∫ γ : C(Icc a b, E), min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
      ∫ u in a..(t : ℝ), q (u, γ (projIcc a b hab u))‖
        ∂(P : Measure C(Icc a b, E))) ≤
      (∫ γ : C(Icc a b, E), min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
        ∫ u in a..(t : ℝ), B (u, γ (projIcc a b hab u))‖
          ∂(P : Measure C(Icc a b, E))) + ∫ z, ‖q z - B z‖ ∂occupationMeasure hab ν := by
  have hB := BoundedContinuousFunction.integrable (occupationMeasure hab ν) B
  have hi := integrable_clamped_path_norm_integral hab ν P hmarg (q := fun z => q z - B z)
    (hq.sub B.continuous.measurable) (hqi.sub hB)
  have hDi := integrable_bounded_path_defect hab P B.continuous.measurable t
  rw [← integral_clamped_path_norm_eq_occupationMeasure hab ν P hmarg (q := fun z => q z - B z)
    (hq.sub B.continuous.measurable) (hqi.sub hB), ← integral_add hDi hi]
  apply integral_mono_ae (integrable_bounded_path_defect hab P hq t) (hDi.add hi)
  filter_upwards [ae_intervalIntegrable_clamped_path_observable hab ν P hmarg hq hqi]
    with γ hγi
  have hBi : IntervalIntegrable (fun u => B (u, γ (projIcc a b hab u))) volume a b :=
    (B.continuous.comp (continuous_id.prodMk (γ.continuous.comp continuous_projIcc))).intervalIntegrable _ _
  exact bounded_path_defect_le_defect_add_error hab γ t hγi hBi

/-- Actual characteristic laws converge to characteristics of the limiting
Borel drift when their occupation L1 errors against every bounded continuous
field satisfy the stated comparison. Pathwise integrability, all-time integral
identities, absolute continuity, and the a.e. limiting ODE are conclusions. -/
theorem ae_characteristics_of_occupation_L1_compatible_limit
    {a b : ℝ} (hab : a ≤ b)
    (νs : ℕ → C(Icc a b, ProbabilityMeasure E)) (ν : C(Icc a b, ProbabilityMeasure E))
    (Ps : ℕ → ProbabilityMeasure C(Icc a b, E)) (P : ProbabilityMeasure C(Icc a b, E))
    (hPs : ∀ n t, (Ps n).map (fun γ : C(Icc a b, E) => γ t) = νs n t)
    (hP : ∀ t, P.map (fun γ : C(Icc a b, E) => γ t) = ν t)
    (hlim : Tendsto Ps atTop (𝓝 P))
    {bs : ℕ → ℝ × E → E} {b₀ : ℝ × E → E}
    (hbs : ∀ n, Measurable (bs n)) (hb₀ : Measurable b₀)
    (hbsi : ∀ n, Integrable (bs n) (occupationMeasure hab (νs n)))
    (hb₀i : Integrable b₀ (occupationMeasure hab ν))
    (hchar : ∀ n, ∀ᵐ γ : C(Icc a b, E) ∂(Ps n : Measure C(Icc a b, E)),
      AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => γ (projIcc a b hab s))
            (bs n (t, γ (projIcc a b hab t))) t)
    (hcompat : ∀ B : (ℝ × E) →ᵇ E, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, (∫ z, ‖bs n z - B z‖ ∂occupationMeasure hab (νs n)) ≤
        (∫ z, ‖b₀ z - B z‖ ∂occupationMeasure hab ν) + ε) :
    ∀ᵐ γ : C(Icc a b, E) ∂(P : Measure C(Icc a b, E)),
      (∀ t : Icc a b, γ t - γ ⟨a, le_rfl, hab⟩ =
        ∫ u in a..(t : ℝ), b₀ (u, γ (projIcc a b hab u))) ∧
      AbsolutelyContinuousOnInterval (fun t => γ (projIcc a b hab t)) a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b),
          HasDerivAt (fun s => γ (projIcc a b hab s))
            (b₀ (t, γ (projIcc a b hab t))) t := by
  have heqn (n : ℕ) := ae_endpoint_integral_of_characteristics hab (νs n) (Ps n)
    (hPs n) (hbs n) (hbsi n) (hchar n)
  have hzero (t : Icc a b) : (∫ γ : C(Icc a b, E),
      min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
        ∫ u in a..(t : ℝ), b₀ (u, γ (projIcc a b hab u))‖
          ∂(P : Measure C(Icc a b, E))) = 0 := by
    apply le_antisymm ?_ (integral_nonneg fun _ => le_min zero_le_one (norm_nonneg _))
    apply le_of_forall_pos_le_add
    intro ε hε
    have hδ : 0 < ε / 3 := by linarith
    obtain ⟨B, herr, _hBi⟩ := hb₀i.exists_boundedContinuous_integral_sub_le hδ
    have hBlim : (∫ γ : C(Icc a b, E),
        min 1 ‖γ t - γ ⟨a, le_rfl, hab⟩ -
          ∫ u in a..(t : ℝ), B (u, γ (projIcc a b hab u))‖
            ∂(P : Measure C(Icc a b, E))) ≤
              (∫ z, ‖b₀ z - B z‖ ∂occupationMeasure hab ν) + ε / 3 := by
      apply le_of_tendsto
        (tendsto_integral_bounded_path_defect hab B ⟨a, le_rfl, hab⟩ t hlim)
      filter_upwards [hcompat B (ε / 3) hδ] with n hn
      exact (integral_bounded_path_defect_le_occupation_error hab (νs n) (Ps n)
        (hPs n) (hbs n) (hbsi n) (heqn n) B t).trans hn
    have hcompare := integral_path_defect_le_bounded_defect_add_error hab ν P hP hb₀ hb₀i B t
    linarith only [hcompare, hBlim, herr]
  have hendpoint (t : Icc a b) : ∀ᵐ γ : C(Icc a b, E) ∂(P : Measure C(Icc a b, E)),
      γ t - γ ⟨a, le_rfl, hab⟩ =
        ∫ u in a..(t : ℝ), b₀ (u, γ (projIcc a b hab u)) := by
    have hz := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => le_min zero_le_one (norm_nonneg _))
      (integrable_bounded_path_defect hab P hb₀ t)).mp (hzero t)
    filter_upwards [hz] with γ hγ
    have hn : ‖γ t - γ ⟨a, le_rfl, hab⟩ -
        ∫ u in a..(t : ℝ), b₀ (u, γ (projIcc a b hab u))‖ = 0 := by
      by_contra hn
      have hp := lt_min zero_lt_one (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))
      rw [hγ] at hp
      exact (lt_irrefl (0 : ℝ)) hp
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (Icc a b)
  have hSae : ∀ᵐ γ : C(Icc a b, E) ∂(P : Measure C(Icc a b, E)),
      ∀ t ∈ S, γ t - γ ⟨a, le_rfl, hab⟩ =
        ∫ u in a..(t : ℝ), b₀ (u, γ (projIcc a b hab u)) :=
    (ae_ball_iff hSc).2 (fun t _ => hendpoint t)
  filter_upwards [hSae, ae_intervalIntegrable_clamped_path_observable hab ν P hP hb₀ hb₀i]
    with γ hγ hγi
  have hprim : AbsolutelyContinuousOnInterval
      (fun t => ∫ u in a..t, b₀ (u, γ (projIcc a b hab u))) a b :=
    Analysis.absolutelyContinuousOnInterval_vectorPrimitive hγi left_mem_uIcc
  have hpc : Continuous (fun t : Icc a b =>
      ∫ u in a..(t : ℝ), b₀ (u, γ (projIcc a b hab u))) :=
    hprim.continuousOn.comp_continuous continuous_subtype_val
      (fun t => Icc_subset_uIcc t.property)
  have hall := Set.EqOn.closure hγ (γ.continuous.sub continuous_const) hpc
  rw [hSd.closure_eq] at hall
  have hevery (t : Icc a b) : γ t - γ ⟨a, le_rfl, hab⟩ =
      ∫ u in a..(t : ℝ), b₀ (u, γ (projIcc a b hab u)) := hall (mem_univ t)
  refine ⟨hevery, Analysis.ac_ae_hasDerivAt_of_intervalIntegral_eq hab hγi ?_⟩
  intro t ht
  simpa only [projIcc_of_mem hab ht, projIcc_left] using hevery ⟨t, ht⟩

end SpaceTimeHWI.Kinetic

end
