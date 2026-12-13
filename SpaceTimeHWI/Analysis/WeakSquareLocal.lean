/-
Compact localization of the actual weak square rule.
-/
module

public import SpaceTimeHWI.Analysis.WeakSquare
import SpaceTimeHWI.Analysis.WeakGradientProduct
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A local weak square rule

Local square integrability suffices for the genuine weak square rule. For
each test, an actual smooth compact cutoff equals one near both the test
support and its directional derivative support. The smooth multiplier rule
constructs the localized weak gradient, whose two terms are actually in L2.
The global square rule then gives the original local distributional identity.
-/

public section

set_option autoImplicit false

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology ContDiff Distributions RealInnerProductSpace

namespace SpaceTimeHWI.Analysis

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
  [Measure.IsAddHaarMeasure (volume : Measure X)]
  [Measure.IsNegInvariant (volume : Measure X)]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [Measure.IsAddHaarMeasure (volume : Measure X)]
    [Measure.IsNegInvariant (volume : Measure X)] in
private theorem memLp_two_smul_left_of_locallyIntegrable_norm_sq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → F} {a : X → ℝ} (hf : AEStronglyMeasurable f volume)
    (hfsq : LocallyIntegrable (fun x => ‖f x‖ ^ 2) volume)
    (ha : Continuous a) (hca : HasCompactSupport a) :
    MemLp (fun x => a x • f x) 2 := by
  apply (memLp_two_iff_integrable_sq_norm (ha.aestronglyMeasurable.smul hf)).mpr
  have hc2 : HasCompactSupport (fun x => a x ^ 2) :=
    hca.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  have hi := hfsq.integrable_smul_left_of_hasCompactSupport (ha.pow 2) hc2
  refine hi.congr (Eventually.of_forall fun x => ?_)
  change a x ^ 2 * ‖f x‖ ^ 2 = ‖a x • f x‖ ^ 2
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

omit [Measure.IsAddHaarMeasure (volume : Measure X)]
    [Measure.IsNegInvariant (volume : Measure X)] in
private theorem memLp_two_smul_right_of_locallyIntegrable_sq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : X → ℝ} {a : X → F} (hu : AEStronglyMeasurable u volume)
    (husq : LocallyIntegrable (fun x => u x ^ 2) volume)
    (ha : Continuous a) (hca : HasCompactSupport a) :
    MemLp (fun x => u x • a x) 2 := by
  apply (memLp_two_iff_integrable_sq_norm (hu.smul ha.aestronglyMeasurable)).mpr
  have hc2 : HasCompactSupport (fun x => ‖a x‖ ^ 2) :=
    hca.comp_left (g := fun y : F => ‖y‖ ^ 2) (by simp)
  have hi := husq.integrable_smul_right_of_hasCompactSupport (ha.norm.pow 2) hc2
  refine hi.congr (Eventually.of_forall fun x => ?_)
  change u x ^ 2 * ‖a x‖ ^ 2 = ‖u x • a x‖ ^ 2
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The genuine weak square rule only requires local square integrability
of the original function and its actual weak directional gradient. -/
theorem HasWeakGradientAlong.square_of_locallyIntegrable_sq
    {L : V →L[ℝ] X} {u : X → ℝ} {G : X → V}
    (h : HasWeakGradientAlong (⊤ : Opens X) L u G)
    (hu2 : LocallyIntegrable (fun x => u x ^ 2) volume)
    (hG2 : LocallyIntegrable (fun x => ‖G x‖ ^ 2) volume) :
    HasWeakGradientAlong (⊤ : Opens X) L (fun x => u x ^ 2)
      (fun x => (2 * u x) • G x) := by
  have hu_loc : LocallyIntegrable u volume := locallyIntegrableOn_univ.mp h.1
  have hG_loc : LocallyIntegrable G volume := locallyIntegrableOn_univ.mp h.2.1
  have hu_meas := hu_loc.aestronglyMeasurable
  have hG_meas := hG_loc.aestronglyMeasurable
  have hu_norm2 : LocallyIntegrable (fun x => ‖u x‖ ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using hu2
  have hprod : LocallyIntegrable (fun x => (2 * u x) • G x) volume := by
    apply locallyIntegrable_iff.mpr
    intro K hK
    have huK : MemLp u 2 (volume.restrict K) :=
      (memLp_two_iff_integrable_sq hu_meas.restrict).mpr (hu2.integrableOn_isCompact hK)
    have hGK : MemLp G 2 (volume.restrict K) :=
      (memLp_two_iff_integrable_sq_norm hG_meas.restrict).mpr
        (hG2.integrableOn_isCompact hK)
    have hi : Integrable (fun x => u x • G x) (volume.restrict K) :=
      memLp_one_iff_integrable.mp
        ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).memLp_of_bilin 1 huK hGK)
    exact (hi.smul (2 : ℝ)).congr (Eventually.of_forall fun x => smul_smul (2 : ℝ) (u x) (G x))
  refine ⟨hu2.locallyIntegrableOn _, hprod.locallyIntegrableOn _, ?_⟩
  intro φ v
  let ψ : 𝓓((⊤ : Opens X), ℝ) := TestFunction.lineDerivCLM ℝ (L v) φ
  have hψ (x : X) : ψ x = fderiv ℝ φ x (L v) := by
    rw [TestFunction.lineDerivCLM_eq_fderivCLM,
      TestFunction.fderivCLM_apply_of_le φ (by simp)]
  let K : Set X := tsupport φ ∪ tsupport ψ
  have hK : IsCompact K := φ.hasCompactSupport.union ψ.hasCompactSupport
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_ball_lt 0 (0 : X)
  let χ : ContDiffBump (0 : X) :=
    { rIn := r
      rOut := r + 1
      rIn_pos := hr
      rIn_lt_rOut := lt_add_one r }
  let H : X → V := fun x =>
    (InnerProductSpace.toDual ℝ V).symm ((fderiv ℝ χ x).comp L)
  have hχsmooth : ContDiff ℝ ∞ (χ : X → ℝ) := χ.contDiff
  have hH : Continuous H :=
    (InnerProductSpace.toDual ℝ V).symm.continuous.comp
      ((hχsmooth.continuous_fderiv (by simp)).clm_comp_const L)
  have hcH : HasCompactSupport H :=
    (χ.hasCompactSupport.fderiv ℝ).comp_left
      (g := fun A : X →L[ℝ] ℝ => (InnerProductSpace.toDual ℝ V).symm (A.comp L)) (by simp)
  have huχ : MemLp (fun x => χ x * u x) 2 :=
    memLp_two_smul_left_of_locallyIntegrable_norm_sq hu_meas hu_norm2
      χ.continuous χ.hasCompactSupport
  have hGχ : MemLp (fun x => χ x • G x + u x • H x) 2 :=
    (memLp_two_smul_left_of_locallyIntegrable_norm_sq hG_meas hG2
      χ.continuous χ.hasCompactSupport).add
      (memLp_two_smul_right_of_locallyIntegrable_sq hu_meas hu2 hH hcH)
  have hχ := (h.mul_smooth hχsmooth).square_of_memLp huχ hGχ
  have hone (x : X) (hx : x ∈ K) : χ x = 1 :=
    χ.one_of_mem_closedBall (Metric.ball_subset_closedBall (hKr hx))
  have hzero (x : X) (hx : x ∈ K) : H x = 0 := by
    have heq : fderiv ℝ χ x = 0 := by
      have hd := (χ.eventuallyEq_one_of_mem_ball (hKr hx)).fderiv_eq (𝕜 := ℝ)
      change fderiv ℝ (χ : X → ℝ) x = fderiv ℝ (fun _ : X => (1 : ℝ)) x at hd
      simpa only [fderiv_const_apply] using hd
    simp only [H, heq, ContinuousLinearMap.zero_comp, map_zero]
  have htest := hχ.2.2 φ v
  have hleft : (∫ x in (⊤ : Opens X), (χ x * u x) ^ 2 * fderiv ℝ φ x (L v)) =
      ∫ x in (⊤ : Opens X), u x ^ 2 * fderiv ℝ φ x (L v) := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ K
    · rw [hone x hx, one_mul]
    · have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => hx (.inr hmem))
      rw [← hψ, hψ0, mul_zero, mul_zero]
  have hright :
      (∫ x in (⊤ : Opens X), φ x * ⟪(2 * (χ x * u x)) • (χ x • G x + u x • H x), v⟫) =
        ∫ x in (⊤ : Opens X), φ x * ⟪(2 * u x) • G x, v⟫ := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ K
    · rw [hone x hx, hzero x hx, one_mul, one_smul, smul_zero, add_zero]
    · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => hx (.inl hmem))
      rw [hφ0, zero_mul, zero_mul]
  rw [hleft, hright] at htest
  exact htest

end SpaceTimeHWI.Analysis

end
