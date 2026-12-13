/-
Positive stationary-background regularization of actual probability currents.
-/
module

public import SpaceTimeHWI.Kinetic.CurrentConvolution
public import SpaceTimeHWI.Kinetic.StationaryExtension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith

/-!
# Positive probability currents and their literal quotient equation

Mixing an actual smooth density-current with a stationary smooth probability
background preserves its genuine weak equation and all closed-time probability
laws. The stationary equation is derived from endpoint cancellation. A positive
background removes vacuum and makes the literal spatial-current/density quotient
smooth everywhere. The exact mixture law is proved by measure algebra and narrow
continuity by bounded continuous pairings.

These ordinary providers do not yet assert approximation convergence or rough
superposition. No equation for an approximant is assumed as a source premise.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Topology ENNReal ContDiff Distributions

namespace SpaceTimeHWI.Kinetic

section Mixture

variable {E I : Type*} [TopologicalSpace E] [PseudoMetrizableSpace E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace I]

omit [PseudoMetrizableSpace E] in
/-- Convex mixing with a fixed actual probability law preserves narrow
continuity and has the exact mixture measure at every index. -/
theorem exists_probabilityCurve_mixture (ν : C(I, ProbabilityMeasure E))
    (τ : ProbabilityMeasure E) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ ν' : C(I, ProbabilityMeasure E), ∀ t,
      (ν' t : Measure E) = ENNReal.ofReal (1 - δ) • (ν t : Measure E) +
        ENNReal.ofReal δ • (τ : Measure E) := by
  have hδc : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  let μ : I → Measure E := fun t =>
    ENNReal.ofReal (1 - δ) • (ν t : Measure E) + ENNReal.ofReal δ • (τ : Measure E)
  have hp (t : I) : IsProbabilityMeasure (μ t) := by
    constructor
    change (ENNReal.ofReal (1 - δ) • (ν t : Measure E) +
      ENNReal.ofReal δ • (τ : Measure E)) univ = 1
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hδc hδ0]
    simp
  let ν' : I → ProbabilityMeasure E := fun t => ⟨μ t, hp t⟩
  have hc : Continuous ν' := by
    apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
    intro f
    have heq (t : I) : (∫ x, f x ∂(ν' t : Measure E)) =
        (1 - δ) • (∫ x, f x ∂(ν t : Measure E)) + δ • (∫ x, f x ∂(τ : Measure E)) := by
      change (∫ x, f x ∂(ENNReal.ofReal (1 - δ) • (ν t : Measure E) +
        ENNReal.ofReal δ • (τ : Measure E))) = _
      rw [integral_add_measure ((f.integrable (μ := (ν t : Measure E))).smul_measure ENNReal.ofReal_ne_top)
        ((f.integrable (μ := (τ : Measure E))).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal hδc, ENNReal.toReal_ofReal hδ0]
    simp_rw [heq]
    have hcf : Continuous (fun t : I => ∫ x, f x ∂(ν t : Measure E)) :=
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp ν.continuous
    change Continuous (fun t : I => (1 - δ) * (∫ x, f x ∂(ν t : Measure E)) +
      δ * (∫ x, f x ∂(τ : Measure E)))
    exact (continuous_const.mul hcf).add continuous_const
  exact ⟨⟨ν', hc⟩, fun _ => rfl⟩

end Mixture

section Currents

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
private theorem weak_current_linear_combination {Ω : Opens (ℝ × E)} {μ : Measure (ℝ × E)}
    {J K : ℝ × E → ℝ × E}
    (hJ : Analysis.HasWeakDivergenceZero Ω μ J)
    (hK : Analysis.HasWeakDivergenceZero Ω μ K) (c d : ℝ) :
    Analysis.HasWeakDivergenceZero Ω μ (fun z => c • J z + d • K z) := by
  refine ⟨(hJ.1.smul c).add (hK.1.smul d), fun φ => ?_⟩
  simp only [map_add, map_smul]
  have h1 : IntegrableOn (fun z => c • fderiv ℝ φ z (J z)) Ω μ :=
    (hJ.test_integrable φ).smul c
  have h2 : IntegrableOn (fun z => d • fderiv ℝ φ z (K z)) Ω μ :=
    (hK.test_integrable φ).smul d
  rw [integral_add h1 h2, integral_smul, integral_smul, hJ.2 φ, hK.2 φ]
  simp

/-- A stationary actual probability curve satisfies its genuine zero-drift
equation. Its endpoint cancellation is derived from the scalar FTC. -/
theorem hasWeakContinuityEquation_stationary_probability
    {a b : ℝ} (hab : a ≤ b) (τ : ProbabilityMeasure E) :
    let ν : C(Icc a b, ProbabilityMeasure E) := ⟨fun _ => τ, continuous_const⟩
    HasWeakContinuityEquation
      ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hab ν) (fun _ => 0) := by
  intro ν
  have hη : occupationMeasure hab ν = (volume.restrict (Ioo a b)).prod (τ : Measure E) := by
    rw [occupationMeasure, ← Measure.compProd_const]
    rfl
  refine ⟨(integrable_const _).locallyIntegrable.locallyIntegrableOn _, fun φ => ?_⟩
  change (∫ z in Ioo a b ×ˢ (univ : Set E),
    fderiv ℝ φ z ((1 : ℝ), (0 : E)) ∂occupationMeasure hab ν) = 0
  rw [occupationMeasure_restrict_time_interval]
  let Φ : 𝓓((⊤ : Opens (ℝ × E)), ℝ) :=
    { toFun := φ
      contDiff' := φ.contDiff
      hasCompactSupport' := φ.hasCompactSupport
      tsupport_subset' := subset_univ _ }
  have hφa (x : E) : Φ (a, x) = 0 := by
    change φ (a, x) = 0
    by_contra hx
    have hm := φ.tsupport_subset (subset_tsupport φ hx)
    exact (lt_irrefl a) hm.1.1
  have hφb (x : E) : Φ (b, x) = 0 := by
    change φ (b, x) = 0
    by_contra hx
    have hm := φ.tsupport_subset (subset_tsupport φ hx)
    exact (lt_irrefl b) hm.1.2
  change (∫ z, fderiv ℝ Φ z ((1 : ℝ), (0 : E)) ∂occupationMeasure hab ν) = 0
  rw [hη, integral_stationary_test_current_eq_sub τ hab Φ]
  simp only [hφa, hφb, integral_zero, sub_self]

/-- The actual stationary density current has zero weak divergence. The
normalization assumption describes a probability law, not a PDE premise. -/
theorem hasWeakDivergenceZero_stationary_density
    {a b : ℝ} (hab : a ≤ b) (σ : Measure E) [SFinite σ]
    {p : E → ℝ} (hp : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hpmass : ∫ x, p x ∂σ = 1) :
    Analysis.HasWeakDivergenceZero
      ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
      ((volume : Measure ℝ).prod σ) (fun z => (p z.2, (0 : E))) := by
  have hprob : IsProbabilityMeasure (σ.withDensity (fun x => ENNReal.ofReal (p x))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hpmass)
        (Eventually.of_forall hp0), hpmass, ENNReal.ofReal_one]
  let τ : ProbabilityMeasure E := ⟨σ.withDensity (fun x => ENNReal.ofReal (p x)), hprob⟩
  let ν : C(Icc a b, ProbabilityMeasure E) := ⟨fun _ => τ, continuous_const⟩
  have hweak := hasWeakContinuityEquation_stationary_probability hab τ
  change HasWeakContinuityEquation _ (occupationMeasure hab ν) (fun _ => 0) at hweak
  rw [occupationMeasure_eq_withDensity_indicator hab ν σ (hp.comp measurable_snd)
    (fun _ => rfl)] at hweak
  have hr : Measurable ((Ioo a b ×ˢ (univ : Set E)).indicator (fun z => p z.2)) :=
    (hp.comp measurable_snd).indicator (measurableSet_Ioo.prod MeasurableSet.univ)
  have hr0 : ∀ z : ℝ × E,
      0 ≤ (Ioo a b ×ˢ (univ : Set E)).indicator (fun z => p z.2) z :=
    indicator_nonneg (fun z _ => hp0 z.2)
  have hd := (hasWeakContinuityEquation_withDensity_ofReal_iff hr.aemeasurable
    (Eventually.of_forall hr0)).mp hweak
  apply hd.congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod
    (MeasurableSet.univ : MeasurableSet (univ : Set E)))] with z hz
  change z ∈ Ioo a b ×ˢ (univ : Set E) at hz
  simp only [indicator_of_mem hz, smul_zero]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem withDensity_ofReal_mixture (σ : Measure E)
    {r p : E → ℝ} (hr : Measurable r) (hp : Measurable p)
    (hr0 : ∀ x, 0 ≤ r x) (hp0 : ∀ x, 0 ≤ p x)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    σ.withDensity (fun x => ENNReal.ofReal ((1 - δ) * r x + δ * p x)) =
      ENNReal.ofReal (1 - δ) • σ.withDensity (fun x => ENNReal.ofReal (r x)) +
        ENNReal.ofReal δ • σ.withDensity (fun x => ENNReal.ofReal (p x)) := by
  have hδc : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
  have heq : (fun x => ENNReal.ofReal ((1 - δ) * r x + δ * p x)) =
      ENNReal.ofReal (1 - δ) • (fun x => ENNReal.ofReal (r x)) +
        ENNReal.ofReal δ • (fun x => ENNReal.ofReal (p x)) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ENNReal.ofReal_add (mul_nonneg hδc (hr0 x)) (mul_nonneg hδ0 (hp0 x)),
      ENNReal.ofReal_mul hδc, ENNReal.ofReal_mul hδ0]
  have hm : Measurable (ENNReal.ofReal (1 - δ) • (fun x => ENNReal.ofReal (r x))) := by
    change Measurable (fun x => ENNReal.ofReal (1 - δ) * ENNReal.ofReal (r x))
    exact measurable_const.mul hr.ennreal_ofReal
  rw [heq, withDensity_add_left hm,
    withDensity_smul _ hr.ennreal_ofReal, withDensity_smul _ hp.ennreal_ofReal]

/-- A smooth current with a strictly positive time component yields a smooth
literal quotient drift and its genuine equation under the prescribed actual
probability curve. -/
theorem smooth_positive_quotient_current
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure E))
    (σ : Measure E) [SFinite σ] {J : ℝ × E → ℝ × E}
    (hsmooth : ContDiff ℝ ∞ J)
    (hweak : Analysis.HasWeakDivergenceZero
      ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
      ((volume : Measure ℝ).prod σ) J)
    (hpos : ∀ z, 0 < (J z).1)
    (hlaw : ∀ t : Icc a b, (ν t : Measure E) =
      σ.withDensity (fun x => ENNReal.ofReal ((J (t, x)).1))) :
    ContDiff ℝ ∞ (fun z => ((J z).1)⁻¹ • (J z).2) ∧
      HasWeakContinuityEquation
        ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
        (occupationMeasure hab ν) (fun z => ((J z).1)⁻¹ • (J z).2) := by
  have hr : Measurable ((Ioo a b ×ˢ (univ : Set E)).indicator (fun z => (J z).1)) :=
    hsmooth.continuous.measurable.fst.indicator (measurableSet_Ioo.prod MeasurableSet.univ)
  have hr0 : ∀ z, 0 ≤ (Ioo a b ×ˢ (univ : Set E)).indicator (fun z => (J z).1) z :=
    indicator_nonneg (fun z _ => (hpos z).le)
  refine ⟨(hsmooth.fst.inv fun z => (hpos z).ne').smul hsmooth.snd, ?_⟩
  rw [occupationMeasure_eq_withDensity_indicator hab ν σ hsmooth.continuous.measurable.fst hlaw]
  apply (hasWeakContinuityEquation_withDensity_ofReal_iff hr.aemeasurable
    (Eventually.of_forall hr0)).mpr
  apply hweak.congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod
    (MeasurableSet.univ : MeasurableSet (univ : Set E)))] with z hz
  change z ∈ Ioo a b ×ˢ (univ : Set E) at hz
  rw [indicator_of_mem hz, smul_smul, mul_inv_cancel₀ (hpos z).ne', one_smul]

/-- A positive stationary probability background gives the actual mixed
probability curve, a positive smooth current and its smooth literal quotient
equation. Every closed-time law is retained exactly. -/
theorem exists_positive_smooth_current_probability_curve
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure E))
    (σ : Measure E) [SFinite σ] {J : ℝ × E → ℝ × E}
    (hsmooth : ContDiff ℝ ∞ J)
    (hweak : Analysis.HasWeakDivergenceZero
      ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
      ((volume : Measure ℝ).prod σ) J)
    (h0 : ∀ z, 0 ≤ (J z).1)
    (hlaw : ∀ t : Icc a b, (ν t : Measure E) =
      σ.withDensity (fun x => ENNReal.ofReal ((J (t, x)).1)))
    {p : E → ℝ} (hp : ContDiff ℝ ∞ p) (hp0 : ∀ x, 0 < p x)
    (hpmass : ∫ x, p x ∂σ = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let J' : ℝ × E → ℝ × E := fun z => (1 - δ) • J z + δ • (p z.2, (0 : E))
    ContDiff ℝ ∞ J' ∧ (∀ z, 0 < (J' z).1) ∧
      ContDiff ℝ ∞ (fun z => ((J' z).1)⁻¹ • (J' z).2) ∧
      ∃ ν' : C(Icc a b, ProbabilityMeasure E),
        (∀ t : Icc a b, (ν' t : Measure E) =
          ENNReal.ofReal (1 - δ) • (ν t : Measure E) +
            ENNReal.ofReal δ • σ.withDensity (fun x => ENNReal.ofReal (p x))) ∧
        (∀ t : Icc a b, (ν' t : Measure E) =
          σ.withDensity (fun x => ENNReal.ofReal ((J' (t, x)).1))) ∧
        HasWeakContinuityEquation
          ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
          (occupationMeasure hab ν') (fun z => ((J' z).1)⁻¹ • (J' z).2) := by
  intro J'
  have hprob : IsProbabilityMeasure (σ.withDensity (fun x => ENNReal.ofReal (p x))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hpmass)
        (Eventually.of_forall fun x => (hp0 x).le), hpmass, ENNReal.ofReal_one]
  let τ : ProbabilityMeasure E := ⟨σ.withDensity (fun x => ENNReal.ofReal (p x)), hprob⟩
  obtain ⟨ν', hν'⟩ := exists_probabilityCurve_mixture ν τ hδ0.le hδ1
  have hbg : ContDiff ℝ ∞ (fun z : ℝ × E => (p z.2, (0 : E))) :=
    (hp.comp contDiff_snd).prodMk contDiff_const
  have hs : ContDiff ℝ ∞ J' :=
    (ContDiff.const_smul (1 - δ) hsmooth).add (ContDiff.const_smul δ hbg)
  have hpos (z : ℝ × E) : 0 < (J' z).1 := by
    change 0 < (1 - δ) * (J z).1 + δ * p z.2
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hδ1) (h0 z)) (mul_pos hδ0 (hp0 z.2))
  have hweak' : Analysis.HasWeakDivergenceZero
      ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
      ((volume : Measure ℝ).prod σ) J' :=
    weak_current_linear_combination hweak
      (hasWeakDivergenceZero_stationary_density hab σ hp.continuous.measurable
        (fun x => (hp0 x).le) hpmass) (1 - δ) δ
  have hlaw' (t : Icc a b) : (ν' t : Measure E) =
      σ.withDensity (fun x => ENNReal.ofReal ((J' (t, x)).1)) := by
    rw [hν' t, hlaw t]
    change ENNReal.ofReal (1 - δ) • σ.withDensity (fun x => ENNReal.ofReal ((J (t, x)).1)) +
      ENNReal.ofReal δ • σ.withDensity (fun x => ENNReal.ofReal (p x)) =
      σ.withDensity (fun x => ENNReal.ofReal ((1 - δ) * (J (t, x)).1 + δ * p x))
    exact (withDensity_ofReal_mixture σ
      (hsmooth.continuous.measurable.fst.comp (measurable_const.prodMk measurable_id))
      hp.continuous.measurable (fun x => h0 (t, x)) (fun x => (hp0 x).le) hδ0.le hδ1).symm
  have hq := smooth_positive_quotient_current hab ν' σ hs hweak' hpos hlaw'
  exact ⟨hs, hpos, hq.1, ν', hν', hlaw', hq.2⟩

end Currents
end SpaceTimeHWI.Kinetic
