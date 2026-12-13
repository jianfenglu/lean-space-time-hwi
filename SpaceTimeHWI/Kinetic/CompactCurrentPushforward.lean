/-
Weak continuity equations under compactly localized maps.
-/
module

public import SpaceTimeHWI.Kinetic.ConditionalCurrent
public import SpaceTimeHWI.Kinetic.ContinuityEquationLift
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-!
# Compact pushforwards with constructed conditional currents

A smooth spatial map which is constant outside a compact set has a compactly
supported differential. The differential applied to a locally integrable
original current becomes globally integrable on the actual finite occupation
time interval. Its conditional mean defines the genuine current of the
pushed probability curve.

Pulling back a compact test requires subtracting the value at the exterior
constant. That subtraction makes the spatial pullback compact; its time-only
term integrates to zero by the probability time marginal and the fundamental
theorem of calculus. The resulting weak equation is derived from the original
one without injectivity, a density, or global original-force integrability.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped Topology ContDiff Distributions ProbabilityTheory

namespace SpaceTimeHWI.Kinetic

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- A compactly supported differential makes the original full drift genuinely
integrable after applying that differential. The actual occupation time
interval supplies the compact time coordinate. -/
theorem integrable_compact_differential_current {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure X)) {B : ℝ × X → X} {f : X → Y}
    (hf : ContDiff ℝ ∞ f) (hdf : HasCompactSupport (fderiv ℝ f))
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hab ν)) :
    Integrable (fun z => fderiv ℝ f z.2 (B z)) (occupationMeasure hab ν) := by
  let K : Set (ℝ × X) := Icc a b ×ˢ tsupport (fderiv ℝ f)
  have hK : IsCompact K := isCompact_Icc.prod hdf.isCompact
  have hbi' : IntegrableOn B K (occupationMeasure hab ν) :=
    (hJ.integrableOn_isCompact hK).snd
  have hbi : Integrable (K.indicator B) (occupationMeasure hab ν) :=
    hbi'.integrable_indicator hK.measurableSet
  have hd := hf.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hdf.exists_bound_of_continuous hd
  have hi : Integrable (fun z : ℝ × X => fderiv ℝ f z.2 (K.indicator B z))
      (occupationMeasure hab ν) :=
    (ContinuousLinearMap.id ℝ (X →L[ℝ] Y)).integrable_of_bilin_of_bdd_left C
      (hd.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => hC z.2) hbi
  apply hi.congr
  filter_upwards [ae_mem_time_interval_occupationMeasure hab ν] with z hz
  by_cases hx : z.2 ∈ tsupport (fderiv ℝ f)
  · rw [indicator_of_mem (show z ∈ K from ⟨⟨hz.1.le, hz.2.le⟩, hx⟩)]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_apply, zero_apply]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
private theorem exists_compact_pullback_test {a b : ℝ} {f : X → Y} {c : Y}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport (fun x => f x - c))
    (φ : 𝓓(⟨Ioo a b ×ˢ (univ : Set Y), isOpen_Ioo.prod isOpen_univ⟩, ℝ)) :
    ∃ ψ : 𝓓(⟨Ioo a b ×ˢ (univ : Set X), isOpen_Ioo.prod isOpen_univ⟩, ℝ),
      (∀ z : ℝ × X, ψ z = φ (z.1, f z.2) - φ (z.1, c)) ∧
      ∀ (z w : ℝ × X), fderiv ℝ ψ z w =
        fderiv ℝ φ (z.1, f z.2) (w.1, fderiv ℝ f z.2 w.2) -
          fderiv ℝ φ (z.1, c) (w.1, (0 : Y)) := by
  let ψ₀ : ℝ × X → ℝ := fun z => φ (z.1, f z.2) - φ (z.1, c)
  let Kt : Set ℝ := Prod.fst '' tsupport φ
  let Kx : Set X := tsupport (fun x => f x - c)
  have hKt : IsCompact Kt := φ.hasCompactSupport.image continuous_fst
  have hK : IsCompact (Kt ×ˢ Kx) := hKt.prod hc.isCompact
  have hs : Function.support ψ₀ ⊆ Kt ×ˢ Kx := by
    intro z hz
    have ht : z.1 ∈ Kt := by
      by_cases hφ : φ (z.1, f z.2) = 0
      · have hn : φ (z.1, c) ≠ 0 := by
          intro hzero
          exact hz (by simp only [ψ₀, hφ, hzero, sub_self])
        exact ⟨(z.1, c), subset_tsupport φ hn, rfl⟩
      · exact ⟨(z.1, f z.2), subset_tsupport φ hφ, rfl⟩
    refine ⟨ht, ?_⟩
    by_contra hx
    have heq : f z.2 = c := sub_eq_zero.mp
      (image_eq_zero_of_notMem_tsupport (f := fun x => f x - c) hx)
    exact hz (by simp only [ψ₀, heq, sub_self])
  have hts : tsupport ψ₀ ⊆ Kt ×ˢ Kx := closure_minimal hs hK.isClosed
  have hsm : ContDiff ℝ ∞ ψ₀ :=
    (φ.contDiff.comp (contDiff_fst.prodMk (hf.comp contDiff_snd))).sub
      (φ.contDiff.comp (contDiff_fst.prodMk contDiff_const))
  let ψ : 𝓓(⟨Ioo a b ×ˢ (univ : Set X), isOpen_Ioo.prod isOpen_univ⟩, ℝ) :=
    { toFun := ψ₀
      contDiff' := hsm
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact hK hs
      tsupport_subset' := by
        intro z hz
        obtain ⟨p, hp, hpt⟩ := (hts hz).1
        refine ⟨?_, mem_univ _⟩
        rw [← hpt]
        exact (φ.tsupport_subset hp).1 }
  refine ⟨ψ, fun _ => rfl, ?_⟩
  intro z w
  have hF : HasFDerivAt (fun q : ℝ × X => (q.1, f q.2))
      ((ContinuousLinearMap.fst ℝ ℝ X).prod
        ((fderiv ℝ f z.2).comp (ContinuousLinearMap.snd ℝ ℝ X))) z :=
    hasFDerivAt_fst.prodMk
      ((hf.differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd)
  have hC : HasFDerivAt (fun q : ℝ × X => (q.1, c))
      ((ContinuousLinearMap.fst ℝ ℝ X).prod 0) z :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_const c z)
  have hder := ((φ.contDiff.differentiable (by simp) (z.1, f z.2)).hasFDerivAt.comp z hF).sub
    ((φ.contDiff.differentiable (by simp) (z.1, c)).hasFDerivAt.comp z hC)
  change HasFDerivAt ψ₀ _ z at hder
  change fderiv ℝ ψ₀ z w = _
  rw [hder.fderiv]
  rfl

omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem integrable_and_zero_time_only_test_current {a b : ℝ} (hab : a ≤ b)
    (ν : C(Icc a b, ProbabilityMeasure X)) (c : Y)
    (φ : 𝓓(⟨Ioo a b ×ˢ (univ : Set Y), isOpen_Ioo.prod isOpen_univ⟩, ℝ)) :
    Integrable (fun z => fderiv ℝ φ (z.1, c) ((1 : ℝ), (0 : Y)))
      (occupationMeasure hab ν) ∧
      (∫ z, fderiv ℝ φ (z.1, c) ((1 : ℝ), (0 : Y)) ∂occupationMeasure hab ν) = 0 := by
  have hd := φ.contDiff.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (φ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous hd
  have hi : Integrable (fun z : ℝ × X => fderiv ℝ φ (z.1, c) ((1 : ℝ), (0 : Y)))
      (occupationMeasure hab ν) :=
    (ContinuousLinearMap.id ℝ ((ℝ × Y) →L[ℝ] ℝ)).integrable_of_bilin_of_bdd_left C
      (hd.comp (continuous_fst.prodMk continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun z => hC (z.1, c)) (integrable_const _)
  refine ⟨hi, ?_⟩
  rw [integral_occupationMeasure hab ν hi]
  simp only [integral_const, probReal_univ, one_smul]
  have hI : (∫ t in Ioo a b, fderiv ℝ φ (t, c) ((1 : ℝ), (0 : Y))) =
      φ (b, c) - φ (a, c) := by
    rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t _
      exact ((φ.contDiff.differentiable (by simp) (t, c)).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t c))
    · exact ((hd.clm_apply continuous_const).comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  rw [hI]
  have ha : φ (a, c) = 0 := by
    by_contra hn
    exact (lt_irrefl a) (φ.tsupport_subset (subset_tsupport φ hn)).1.1
  have hb : φ (b, c) = 0 := by
    by_contra hn
    exact (lt_irrefl b) (φ.tsupport_subset (subset_tsupport φ hn)).1.2
  rw [ha, hb, sub_self]


/-- A smooth map constant outside a compact set produces an actual narrowly
continuous pushed probability curve. Its current is constructed by conditional
disintegration, and its true weak equation follows from the original equation
and a compact pullback test with the exterior time-only term removed. -/
theorem probabilityCurve_weakContinuityEquation_compact_pushforward
    {a b : ℝ} (hab : a ≤ b) (ν : C(Icc a b, ProbabilityMeasure X))
    {B : ℝ × X → X} {f : X → Y} {c : Y}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport (fun x => f x - c))
    (hB : Measurable B)
    (hJ : LocallyIntegrable (fun z => ((1 : ℝ), B z)) (occupationMeasure hab ν))
    (hweak : HasWeakContinuityEquation
      ⟨Ioo a b ×ˢ (univ : Set X), isOpen_Ioo.prod isOpen_univ⟩
      (occupationMeasure hab ν) B) :
    let ν' : C(Icc a b, ProbabilityMeasure Y) :=
      ⟨fun t => (ν t).map f, (ProbabilityMeasure.continuous_map hf.continuous).comp ν.continuous⟩
    let B' := conditionalCurrent (occupationMeasure hab ν)
      (fun z => (z.1, f z.2)) (fun z => fderiv ℝ f z.2 (B z))
    Measurable B' ∧ Integrable B' (occupationMeasure hab ν') ∧
      HasWeakContinuityEquation
        ⟨Ioo a b ×ˢ (univ : Set Y), isOpen_Ioo.prod isOpen_univ⟩
        (occupationMeasure hab ν') B' := by
  intro ν' B'
  let η := occupationMeasure hab ν
  let Φ : ℝ × X → ℝ × Y := fun z => (z.1, f z.2)
  let G : ℝ × X → Y := fun z => fderiv ℝ f z.2 (B z)
  have hΦ : Measurable Φ := measurable_fst.prodMk (hf.continuous.measurable.comp measurable_snd)
  have hG : Measurable G :=
    ((hf.continuous_fderiv_apply (by simp)).measurable.comp (measurable_snd.prodMk hB))
  have hdf : HasCompactSupport (fderiv ℝ f) := by
    have heq : fderiv ℝ (fun x => f x - c) = fderiv ℝ f := by
      funext x
      exact fderiv_sub_const _
    rw [← heq]
    exact hc.fderiv ℝ
  have hi : Integrable G η := integrable_compact_differential_current hab ν hf hdf hJ
  have hmap : occupationMeasure hab ν' = η.map Φ := occupationMeasure_map hab ν hf.continuous
  have hBi : Integrable B' (occupationMeasure hab ν') := by
    rw [hmap]
    exact integrable_conditionalCurrent hΦ.aemeasurable hi
  refine ⟨(stronglyMeasurable_conditionalCurrent hG.stronglyMeasurable).measurable, hBi,
    ((integrable_const (1 : ℝ)).prodMk hBi).locallyIntegrable.locallyIntegrableOn _, ?_⟩
  intro φ
  change (∫ y in Ioo a b ×ˢ (univ : Set Y), fderiv ℝ φ y (1, B' y)
    ∂occupationMeasure hab ν') = 0
  rw [occupationMeasure_restrict_time_interval hab ν']
  obtain ⟨ψ, _, hder⟩ := exists_compact_pullback_test hf hc φ
  have hψi := Analysis.HasWeakDivergenceZero.test_integrable hweak ψ
  change Integrable (fun z => fderiv ℝ ψ z ((1 : ℝ), B z))
    ((occupationMeasure hab ν).restrict (Ioo a b ×ˢ (univ : Set X))) at hψi
  rw [occupationMeasure_restrict_time_interval hab ν] at hψi
  have hψ0 := hweak.2 ψ
  change (∫ z in Ioo a b ×ˢ (univ : Set X), fderiv ℝ ψ z ((1 : ℝ), B z)
    ∂occupationMeasure hab ν) = 0 at hψ0
  rw [occupationMeasure_restrict_time_interval hab ν] at hψ0
  obtain ⟨hci, hc0⟩ := integrable_and_zero_time_only_test_current hab ν c φ
  obtain ⟨C, hC⟩ := (φ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (φ.contDiff.continuous_fderiv (by simp))
  calc
    _ = ∫ y, fderiv ℝ φ y (conditionalCurrent η Φ (fun z => ((1 : ℝ), G z)) y)
        ∂η.map Φ := by
      rw [hmap]
      apply integral_congr_ae
      filter_upwards [ae_conditionalCurrent_unit_prod hΦ.aemeasurable hi] with y hy
      change fderiv ℝ φ y (1, conditionalCurrent η Φ G y) =
        fderiv ℝ φ y (conditionalCurrent η Φ (fun z => ((1 : ℝ), G z)) y)
      rw [hy]
    _ = ∫ z, fderiv ℝ φ (Φ z) ((1 : ℝ), G z) ∂η :=
      integral_conditionalCurrent_pairing hΦ.aemeasurable ((integrable_const _).prodMk hi)
        (φ.contDiff.continuous_fderiv (by simp)).stronglyMeasurable hC
    _ = ∫ z, (fderiv ℝ ψ z ((1 : ℝ), B z) +
        fderiv ℝ φ (z.1, c) ((1 : ℝ), (0 : Y))) ∂η := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change fderiv ℝ φ (z.1, f z.2) ((1 : ℝ), fderiv ℝ f z.2 (B z)) =
          fderiv ℝ ψ z ((1 : ℝ), B z) + fderiv ℝ φ (z.1, c) ((1 : ℝ), (0 : Y))
        rw [hder z (1, B z)]
        exact (sub_add_cancel _ _).symm
    _ = (∫ z, fderiv ℝ ψ z ((1 : ℝ), B z) ∂η) +
        ∫ z, fderiv ℝ φ (z.1, c) ((1 : ℝ), (0 : Y)) ∂η := integral_add hψi hci
    _ = 0 := by rw [hψ0, hc0, zero_add]

end SpaceTimeHWI.Kinetic
end
