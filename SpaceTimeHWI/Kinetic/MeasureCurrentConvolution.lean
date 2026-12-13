/-
Convolution of weak currents under arbitrary input measures.
-/
module

public import SpaceTimeHWI.Kinetic.CurrentConvolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Smooth weak currents from possibly singular measures

The original current is integrated against its own measure, which need not
be translation invariant or admit a Lebesgue density. The output current is
a smooth function relative to a Haar reference measure. Compact test and
kernel supports localize every Fubini argument to a compact input image.

The weak equation is derived by translating the original compact tests.
Only local integrability of the original current is required.
-/

public section

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology Distributions ContDiff Convolution Pointwise

namespace SpaceTimeHWI.Kinetic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {η μ : Measure X} [SFinite η] [SFinite μ]
  [μ.IsAddHaarMeasure]

private theorem integrable_measure_convolution_integrand
    {F : X → X} {k : X → ℝ} (hF : Integrable F η) (hk : Integrable k μ) :
    Integrable (fun q : X × X => k (q.2 - q.1) • F q.1) (η.prod μ) := by
  have hskew : MeasurePreserving (fun q : X × X => (q.1, q.2 - q.1))
      (η.prod μ) (η.prod μ) :=
    (MeasurePreserving.id η).skew_product (continuous_snd.sub continuous_fst).measurable
      (Eventually.of_forall fun z => (measurePreserving_sub_right μ z).map_eq)
  have hi : Integrable (fun q : X × X => k q.2 • F q.1) (η.prod μ) := by
    simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using (hk.smul_prod hF).swap
  exact hskew.integrable_comp_of_integrable hi

/-- Smoothing an actual measure-valued weak current preserves its equation.
The original current needs only local integrability under its own measure;
that measure need not have a Lebesgue density. -/
theorem smooth_weak_measure_current_convolution
    {Ω Ω' : Opens X} {J : X → X} {k : X → ℝ}
    (h : Analysis.HasWeakDivergenceZero Ω η J)
    (hJ : LocallyIntegrable J η)
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (hsub : ∀ y ∈ tsupport k, ∀ x ∈ Ω', x - y ∈ Ω) :
    let L : X →L[ℝ] ℝ →L[ℝ] X := (ContinuousLinearMap.lsmul ℝ ℝ).flip
    ContDiff ℝ ∞ (J ⋆[L, η] k) ∧
      Analysis.HasWeakDivergenceZero Ω' μ (J ⋆[L, η] k) := by
  intro L
  have hsmooth : ContDiff ℝ ∞ (J ⋆[L, η] k) :=
    hc.contDiff_convolution_right L hJ hk
  refine ⟨hsmooth, hsmooth.continuous.locallyIntegrable.locallyIntegrableOn _, ?_⟩
  intro φ
  let K := tsupport φ
  let A := (fun q : X × X => q.1 - q.2) '' (K ×ˢ tsupport k)
  have hK : IsCompact K := φ.hasCompactSupport
  have hA : IsCompact A := (hK.prod hc.isCompact).image (continuous_fst.sub continuous_snd)
  have hJA : Integrable (A.indicator J) η :=
    (hJ.integrableOn_isCompact hA).integrable_indicator hA.measurableSet
  have hki : Integrable k μ := hk.continuous.integrable_of_hasCompactSupport hc
  have hprod : Integrable (fun q : X × X => k (q.1 - q.2) • (A.indicator J) q.2)
      (μ.prod η) := by
    simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using
      (integrable_measure_convolution_integrand (μ := μ) hJA hki).swap
  have hdφ : Continuous (fderiv ℝ φ) := φ.contDiff.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := (φ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous hdφ
  have hpairA : Integrable
      (fun q : X × X => fderiv ℝ φ q.1 (k (q.1 - q.2) • (A.indicator J) q.2))
      (μ.prod η) :=
    (ContinuousLinearMap.id ℝ (X →L[ℝ] ℝ)).integrable_of_bilin_of_bdd_left C
      hdφ.aestronglyMeasurable.comp_fst (Eventually.of_forall fun q => hC q.1) hprod
  have hpair : Integrable
      (fun q : X × X => fderiv ℝ φ q.1 (k (q.1 - q.2) • J q.2)) (μ.prod η) := by
    apply hpairA.congr
    exact Eventually.of_forall fun q => by
      change fderiv ℝ φ q.1 (k (q.1 - q.2) • (A.indicator J) q.2) =
        fderiv ℝ φ q.1 (k (q.1 - q.2) • J q.2)
      by_cases hq : q.1 ∈ K
      · by_cases hkq : k (q.1 - q.2) = 0
        · simp only [hkq, zero_smul, map_zero]
        · have hz : q.2 ∈ A :=
            ⟨(q.1, q.1 - q.2), ⟨hq, subset_tsupport k hkq⟩, sub_sub_cancel q.1 q.2⟩
          rw [indicator_of_mem hz]
      · rw [fderiv_of_notMem_tsupport ℝ hq]
        rfl
  have hplus : MeasurePreserving (fun q : X × X => (q.1, q.1 + q.2))
      (η.prod μ) (η.prod μ) :=
    (MeasurePreserving.id η).skew_product (continuous_fst.add continuous_snd).measurable
      (Eventually.of_forall fun z => (measurePreserving_add_left μ z).map_eq)
  have hshift : Integrable
      (fun q : X × X => k q.2 * fderiv ℝ φ (q.1 + q.2) (J q.1)) (η.prod μ) := by
    simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, add_sub_cancel_left, map_smul, smul_eq_mul] using
      hplus.integrable_comp_of_integrable hpair.swap
  have hvanish (y : X) (hy : y ∈ tsupport k) :
      (∫ z, fderiv ℝ φ (z + y) (J z) ∂η) = 0 := by
    let ψ : 𝓓(Ω, ℝ) :=
      { toFun := fun z => φ (z + y)
        contDiff' := φ.contDiff.comp (contDiff_id.add contDiff_const)
        hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight y)
        tsupport_subset' := by
          intro z hz
          have hz' := φ.tsupport_subset
            (tsupport_comp_subset_preimage φ (continuous_id.add continuous_const) hz)
          have hmem := hsub y hy (z + y) hz'
          change z + y - y ∈ (Ω : Set X) at hmem
          simpa only [add_sub_cancel_right] using hmem }
    have hderiv (z : X) : fderiv ℝ ψ z = fderiv ℝ φ (z + y) := by
      apply HasFDerivAt.fderiv
      change HasFDerivAt (fun w : X => φ (w + y)) (fderiv ℝ φ (z + y)) z
      simpa using!
        ((φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt.comp z
          ((hasFDerivAt_id z).add_const y))
    calc
      _ = ∫ z, fderiv ℝ ψ z (J z) ∂η := by
        apply integral_congr_ae
        exact Eventually.of_forall fun z => by
          change fderiv ℝ φ (z + y) (J z) = fderiv ℝ ψ z (J z)
          rw [hderiv]
      _ = ∫ z in Ω, fderiv ℝ ψ z (J z) ∂η := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        rw [fderiv_of_notMem_tsupport ℝ (fun hs => hz (ψ.tsupport_subset hs)), zero_apply]
      _ = 0 := h.2 ψ
  have hrestriction :
      (∫ x in Ω', fderiv ℝ φ x ((J ⋆[L, η] k) x) ∂μ) =
        ∫ x, fderiv ℝ φ x ((J ⋆[L, η] k) x) ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun hs => hx (φ.tsupport_subset hs)), zero_apply]
  rw [hrestriction]
  calc
    _ = ∫ x, ∫ z, fderiv ℝ φ x (k (x - z) • J z) ∂η ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x =>
        ((fderiv ℝ φ x).integral_comp_comm
          (hc.convolutionExists_right L hJ hk.continuous x)).symm
    _ = ∫ z, ∫ x, fderiv ℝ φ x (k (x - z) • J z) ∂μ ∂η :=
      integral_integral_swap hpair
    _ = ∫ z, ∫ y, k y * fderiv ℝ φ (z + y) (J z) ∂μ ∂η := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change (∫ x, fderiv ℝ φ x (k (x - z) • J z) ∂μ) =
          ∫ y, k y * fderiv ℝ φ (z + y) (J z) ∂μ
        rw [← integral_add_left_eq_self (fun x => fderiv ℝ φ x (k (x - z) • J z)) z]
        simp only [add_sub_cancel_left, map_smul, smul_eq_mul]
    _ = ∫ y, ∫ z, k y * fderiv ℝ φ (z + y) (J z) ∂η ∂μ :=
      integral_integral_swap hshift
    _ = 0 := by
      have heq : (fun y => ∫ z, k y * fderiv ℝ φ (z + y) (J z) ∂η) =ᵐ[μ] 0 := by
        exact Eventually.of_forall fun y => by
          change (∫ z, k y * fderiv ℝ φ (z + y) (J z) ∂η) = 0
          rw [integral_const_mul]
          by_cases hy : y ∈ tsupport k
          · rw [hvanish y hy, mul_zero]
          · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
      rw [integral_congr_ae heq]
      simp

end SpaceTimeHWI.Kinetic
end
