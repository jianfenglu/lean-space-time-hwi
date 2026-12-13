/-
Actual probability curves and weak equations from measure-current smoothing.
-/
module

public import SpaceTimeHWI.Kinetic.SmoothedOccupation
public import SpaceTimeHWI.Kinetic.MeasureCurrentConvolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Tactic.Linarith

/-!
# The normalized regularized continuity equation

Product-kernel convolution of the actual occupation current produces a smooth
current whose first component is the exact normalized probability density.
The nonnegative kernel proves that a zero first component forces the entire
current to vanish. This justifies the literal spatial-current/density quotient
and its genuine weak equation under the constructed curve's occupation measure.

The input curve may be singular. No regularized equation is assumed, and only
local integrability of the original full current is used. The quotient is
measurable; smoothness across vacuum and a characteristic law remain separate
obligations.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Topology ENNReal ContDiff Convolution

namespace SpaceTimeHWI.Kinetic

section ActualMeasureRegularization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem product_kernel_tsupport_subset
    {χ : ℝ → ℝ} {ψ : E → ℝ} :
    tsupport (fun z : ℝ × E => χ z.1 * ψ z.2) ⊆ tsupport χ ×ˢ tsupport ψ := by
  apply closure_minimal _ ((isClosed_tsupport χ).prod (isClosed_tsupport ψ))
  intro z hz
  have hne : χ z.1 * ψ z.2 ≠ 0 := hz
  exact ⟨subset_tsupport _ ((mul_ne_zero_iff.mp hne).1),
    subset_tsupport _ ((mul_ne_zero_iff.mp hne).2)⟩

/-- Product-kernel smoothing of the original occupation current produces a
smooth current, the true buffered equation, exact vacuum behavior and an
actual narrowly continuous probability curve. No original Lebesgue density
is needed. -/
theorem exists_smooth_measure_current_probability_curve
    {c a b d ε : ℝ} (hcd : c ≤ d) (hca : c + ε < a) (hbd : b < d - ε)
    (ν : C(Icc c d, ProbabilityMeasure E))
    (σ : Measure E) [SFinite σ] [σ.IsAddHaarMeasure]
    {B : ℝ × E → E}
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hcd ν))
    (h : HasWeakContinuityEquation
      ⟨Ioo c d ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hcd ν) B)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hχ0 : ∀ t, 0 ≤ χ t) (hχmass : ∫ s, χ s = 1)
    (hχsupport : ∀ s ∈ tsupport χ, |s| ≤ ε)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψmass : ∫ x, ψ x ∂σ = 1) :
    let η := occupationMeasure hcd ν
    let μ : Measure (ℝ × E) := (volume : Measure ℝ).prod σ
    let k := fun z : ℝ × E => χ z.1 * ψ z.2
    let L : (ℝ × E) →L[ℝ] ℝ →L[ℝ] (ℝ × E) :=
      (ContinuousLinearMap.lsmul ℝ ℝ).flip
    let J := (fun z => ((1 : ℝ), B z)) ⋆[L, η] k
    ContDiff ℝ ∞ J ∧
      Analysis.HasWeakDivergenceZero
        ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩ μ J ∧
      (∀ p, 0 ≤ (J p).1) ∧
      (∀ p, (J p).1 = 0 → J p = 0) ∧
      ∃ ν' : C(Icc a b, ProbabilityMeasure E), ∀ t : Icc a b,
        (ν' t : Measure E) = σ.withDensity (fun x => ENNReal.ofReal ((J (t, x)).1)) := by
  intro η μ k L J
  have hk : ContDiff ℝ ∞ k :=
    (hχ.comp contDiff_fst).mul (hψ.comp contDiff_snd)
  have hc : HasCompactSupport k :=
    (hcχ.isCompact.prod hcψ.isCompact).of_isClosed_subset
      (isClosed_tsupport _) product_kernel_tsupport_subset
  have hkt : ∀ y ∈ tsupport k, |y.1| ≤ ε := fun y hy =>
    hχsupport y.1 (product_kernel_tsupport_subset hy).1
  have hsub : ∀ y ∈ tsupport k, ∀ x ∈ Ioo a b ×ˢ (univ : Set E),
      x - y ∈ Ioo c d ×ˢ (univ : Set E) := by
    intro y hy x hx
    have hy' := abs_le.mp (hkt y hy)
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · change c < x.1 - y.1
      linarith [hx.1.1]
    · change x.1 - y.1 < d
      linarith [hx.1.2]
  have hsm := smooth_weak_measure_current_convolution
    (Ω' := ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩)
    (μ := μ) h hJ hk hc hsub
  have hfirst (p : ℝ × E) : (J p).1 =
      ∫ z, χ (p.1 - z.1) * ψ (p.2 - z.2) ∂η := by
    have hi := hc.convolutionExists_right L hJ hk.continuous p
    have heq := ((ContinuousLinearMap.fst ℝ ℝ E).integral_comp_comm hi).symm
    change (∫ z, k (p - z) • ((1 : ℝ), B z) ∂η).1 =
      ∫ z, k (p - z) * 1 ∂η at heq
    simpa only [J, convolution_def, L, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.lsmul_apply, mul_one, k, Prod.fst_sub, Prod.snd_sub] using heq
  obtain ⟨ν', hν'⟩ := exists_narrow_product_kernel_probability_curve hcd hca hbd ν σ
    hχ.continuous hcχ hχ0 hχmass (fun s hs => hχsupport s (subset_tsupport χ hs))
    hψ.continuous hcψ hψ0 hψmass
  refine ⟨hsm.1, hsm.2, ?_, ?_, ν', ?_⟩
  · intro p
    rw [hfirst]
    exact integral_nonneg fun z => mul_nonneg (hχ0 _) (hψ0 _)
  · intro p hp
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hk.continuous
    have hi : Integrable (fun z => k (p - z)) η :=
      (integrable_const C).mono'
        (hk.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun z => hC (p - z))
    have hki0 : ∀ z, 0 ≤ k (p - z) := fun z => mul_nonneg (hχ0 _) (hψ0 _)
    have hm : (∫ z, k (p - z) ∂η) = 0 := (hfirst p).symm.trans hp
    have hz : (fun z => k (p - z)) =ᵐ[η] 0 :=
      (integral_eq_zero_iff_of_nonneg hki0 hi).mp hm
    have heq : (fun z => k (p - z) • ((1 : ℝ), B z)) =ᵐ[η] 0 := by
      filter_upwards [hz] with z hz
      change k (p - z) • ((1 : ℝ), B z) = 0
      change k (p - z) = 0 at hz
      rw [hz, zero_smul]
    change (∫ z, k (p - z) • ((1 : ℝ), B z) ∂η) = 0
    rw [integral_congr_ae heq]
    simp
  · intro t
    rw [hν' t]
    congr 1
    funext x
    rw [hfirst]

private theorem weak_continuity_quotient_current
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure E))
    (σ : Measure E) [SFinite σ] {J : ℝ × E → ℝ × E}
    (hweak : Analysis.HasWeakDivergenceZero
      ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
      ((volume : Measure ℝ).prod σ) J)
    (hJ : Measurable J) (h0 : ∀ p, 0 ≤ (J p).1)
    (hvac : ∀ p, (J p).1 = 0 → J p = 0)
    (hlaw : ∀ t : Icc a b, (ν t : Measure E) =
      σ.withDensity (fun x => ENNReal.ofReal ((J (t, x)).1))) :
    Measurable (fun p => ((J p).1)⁻¹ • (J p).2) ∧
      HasWeakContinuityEquation
        ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
        (occupationMeasure hab ν) (fun p => ((J p).1)⁻¹ • (J p).2) := by
  have hfactor (p : ℝ × E) :
      ((J p).1, (J p).1 • (((J p).1)⁻¹ • (J p).2)) = J p := by
    apply Prod.ext
    · rfl
    · change (J p).1 • (((J p).1)⁻¹ • (J p).2) = (J p).2
      by_cases hp : (J p).1 = 0
      · rw [hvac p hp]
        simp
      · rw [smul_smul, mul_inv_cancel₀ hp, one_smul]
  have hr : Measurable ((Ioo a b ×ˢ (univ : Set E)).indicator (fun p => (J p).1)) :=
    hJ.fst.indicator (measurableSet_Ioo.prod MeasurableSet.univ)
  have hr0 : ∀ p, 0 ≤ (Ioo a b ×ˢ (univ : Set E)).indicator (fun p => (J p).1) p :=
    indicator_nonneg (fun p _ => h0 p)
  refine ⟨hJ.fst.inv.smul hJ.snd, ?_⟩
  rw [occupationMeasure_eq_withDensity_indicator hab ν σ hJ.fst hlaw]
  apply (hasWeakContinuityEquation_withDensity_ofReal_iff hr.aemeasurable
    (Eventually.of_forall hr0)).mpr
  apply hweak.congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (MeasurableSet.univ :
    MeasurableSet (univ : Set E)))] with p hp
  change p ∈ Ioo a b ×ˢ (univ : Set E) at hp
  rw [indicator_of_mem hp]
  exact (hfactor p).symm

/-- The normalized smoothed probability curve satisfies the actual weak
continuity equation for the literal current/density quotient. Vacuum values
are justified by the kernel-average zero-density identity. The drift is
measurable; smoothness across vacuum is not asserted. -/
theorem exists_regularized_weak_continuity_curve
    {c a b d ε : ℝ} (hcd : c ≤ d) (hab : a ≤ b) (hca : c + ε < a) (hbd : b < d - ε)
    (ν : C(Icc c d, ProbabilityMeasure E))
    (σ : Measure E) [SFinite σ] [σ.IsAddHaarMeasure]
    {B : ℝ × E → E}
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hcd ν))
    (h : HasWeakContinuityEquation
      ⟨Ioo c d ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hcd ν) B)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hχ0 : ∀ t, 0 ≤ χ t) (hχmass : ∫ s, χ s = 1)
    (hχsupport : ∀ s ∈ tsupport χ, |s| ≤ ε)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψmass : ∫ x, ψ x ∂σ = 1) :
    let η := occupationMeasure hcd ν
    let k := fun z : ℝ × E => χ z.1 * ψ z.2
    let L : (ℝ × E) →L[ℝ] ℝ →L[ℝ] (ℝ × E) :=
      (ContinuousLinearMap.lsmul ℝ ℝ).flip
    let J := (fun z => ((1 : ℝ), B z)) ⋆[L, η] k
    ContDiff ℝ ∞ J ∧
      Measurable (fun p => ((J p).1)⁻¹ • (J p).2) ∧
      ∃ ν' : C(Icc a b, ProbabilityMeasure E),
        (∀ t : Icc a b, (ν' t : Measure E) =
          σ.withDensity (fun x => ENNReal.ofReal ((J (t, x)).1))) ∧
        HasWeakContinuityEquation
          ⟨Ioo a b ×ˢ (univ : Set E), isOpen_Ioo.prod isOpen_univ⟩
          (occupationMeasure hab ν') (fun p => ((J p).1)⁻¹ • (J p).2) := by
  intro η k L J
  obtain ⟨hsmooth, hweak, h0, hvac, ν', hlaw⟩ :=
    exists_smooth_measure_current_probability_curve hcd hca hbd ν σ hJ h
      hχ hcχ hχ0 hχmass hχsupport hψ hcψ hψ0 hψmass
  have hq := weak_continuity_quotient_current hab ν' σ hweak hsmooth.continuous.measurable
    h0 hvac hlaw
  exact ⟨hsmooth, hq.1, ν', hlaw, hq.2⟩

end ActualMeasureRegularization

end SpaceTimeHWI.Kinetic
end
