/-
Actual compact-parameter averaging of locally integrable weak currents.
-/
module

public import SpaceTimeHWI.Analysis.WeakDivergence
import SpaceTimeHWI.Analysis.MeasurePreservingAverage
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

public section

open MeasureTheory Filter TopologicalSpace
open scoped Distributions ContDiff

namespace SpaceTimeHWI.Analysis

section LocalTranslations

variable {P X F : Type*}
  [TopologicalSpace P] [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ν : Measure P} {μ : Measure X} [SFinite ν] [SFinite μ]
  {Ω : Opens X} {A : P → X → X} {k : P → ℝ} {f : X → F}

omit [SecondCountableTopology P] in
/-- Compact parameter support and a compact observation region require
integrability only on their actual compact image under the transformations. -/
theorem integrable_local_measurePreserving_integrand
    (hA : Continuous (Function.uncurry A))
    (hmp : ∀ p, MeasurePreserving (A p) μ μ)
    (hΩ : ∀ p, Set.MapsTo (A p) Ω Ω)
    (hk : Integrable k ν) (hc : HasCompactSupport k)
    (hf : LocallyIntegrableOn f Ω μ)
    {K : Set X} (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
    Integrable (fun q : P × X => k q.1 • f (A q.1 q.2)) (ν.prod (μ.restrict K)) := by
  let L : Set X := (Function.uncurry A) '' (tsupport k ×ˢ K)
  have hL : IsCompact L := (hc.prod hK).image hA
  have hLΩ : L ⊆ Ω := by
    rintro x ⟨⟨p, z⟩, ⟨_hp, hz⟩, rfl⟩
    exact hΩ p (hKΩ hz)
  have hfi : Integrable (L.indicator f) μ :=
    (hf.integrableOn_compact_subset hLΩ hL).integrable_indicator hL.measurableSet
  have hi := integrable_smul_measurePreserving_integrand hA.measurable hmp hk hfi
  have hiK : Integrable (fun q : P × X => k q.1 • (L.indicator f) (A q.1 q.2))
      (ν.prod (μ.restrict K)) :=
    hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  apply hiK.congr
  have hgood : ∀ᵐ q : P × X ∂ν.prod (μ.restrict K), q.2 ∈ K :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hK.measurableSet)
  filter_upwards [hgood] with q hq
  by_cases hkq : k q.1 = 0
  · simp only [hkq, zero_smul]
  · have hmem : A q.1 q.2 ∈ L :=
      ⟨q, ⟨subset_tsupport k hkq, hq⟩, rfl⟩
    rw [Set.indicator_of_mem hmem]

end LocalTranslations

section WeakAverage

variable {P X : Type*} [MeasurableSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  {ν : Measure P} {μ : Measure X} [SFinite ν] [SFinite μ]
  {Ω : Opens X} {J : P → X → X} {k : P → ℝ}

/-- Averaging genuinely weakly divergence-free currents is legitimate once
their weighted representatives are proved product-integrable on every compact
observation region. The Galilean application derives this hypothesis from
compact parameter support and original local integrability. -/
theorem hasWeakDivergenceZero_parameter_average
    (hJ : ∀ᵐ p ∂ν, HasWeakDivergenceZero Ω μ (J p))
    (hi : ∀ K : Set X, K ⊆ Ω → IsCompact K →
      Integrable (fun q : X × P => k q.2 • J q.2 q.1) ((μ.restrict K).prod ν)) :
    HasWeakDivergenceZero Ω μ (fun x => ∫ p, k p • J p x ∂ν) := by
  have havg : LocallyIntegrableOn (fun x => ∫ p, k p • J p x ∂ν) Ω μ := by
    rw [locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed]
    intro K hKΩ hK
    exact (hi K hKΩ hK).integral_prod_left
  refine ⟨havg, ?_⟩
  intro φ
  let K := tsupport φ
  have hK : IsCompact K := φ.hasCompactSupport
  have hKΩ : K ⊆ Ω := φ.tsupport_subset
  have hiK := hi K hKΩ hK
  have hdf : Continuous (fderiv ℝ φ) := φ.contDiff.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hdf.continuousOn
  have hbound : ∀ᵐ q : X × P ∂(μ.restrict K).prod ν, ‖fderiv ℝ φ q.1‖ ≤ C := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hK.measurableSet)]
      with q hq
    exact hC q.1 hq
  have hpair : Integrable (fun q : X × P => fderiv ℝ φ q.1 (k q.2 • J q.2 q.1))
      ((μ.restrict K).prod ν) :=
    (ContinuousLinearMap.id ℝ (X →L[ℝ] ℝ)).integrable_of_bilin_of_bdd_left C
      hdf.aestronglyMeasurable.comp_fst hbound hiK
  have hrestrict (F : X → X) :
      (∫ x in Ω, fderiv ℝ φ x (F x) ∂μ) = ∫ x in K, fderiv ℝ φ x (F x) ∂μ := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet hKΩ
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ hx.2, zero_apply]
  calc
    (∫ x in Ω, fderiv ℝ φ x (∫ p, k p • J p x ∂ν) ∂μ) =
        ∫ x in K, fderiv ℝ φ x (∫ p, k p • J p x ∂ν) ∂μ := hrestrict _
    _ = ∫ x in K, ∫ p, fderiv ℝ φ x (k p • J p x) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [hiK.prod_right_ae] with x hx
      exact ((fderiv ℝ φ x).integral_comp_comm hx).symm
    _ = ∫ p, ∫ x in K, fderiv ℝ φ x (k p • J p x) ∂μ ∂ν :=
      integral_integral_swap hpair
    _ = 0 := by
      have heq : (fun p => ∫ x in K, fderiv ℝ φ x (k p • J p x) ∂μ) =ᵐ[ν] 0 := by
        filter_upwards [hJ] with p hp
        simp only [Pi.zero_apply, map_smul, smul_eq_mul]
        rw [integral_const_mul, ← hrestrict (J p), hp.2 φ, mul_zero]
      rw [integral_congr_ae heq]
      simp

end WeakAverage

end SpaceTimeHWI.Analysis

end
